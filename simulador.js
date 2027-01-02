/* Simulador de fondeada (26-dic-2026).
   window.rkSimulador(container, datos, {cuenta: id})  -> dibuja todo dentro de container (cuenta opcional).
   datos = sim_datos.json (lo genera privado/investigacion_ftmo/F27_RANKING_COMPLETO/simulador_datos.py).

   Motor: copia fiel de motor.sim_funded (F27, Python) cuenta por cuenta, con el plan sugerido del ranking.
   Mercado real: NQ 1 minuto. Las fondeadas se operan ENCADENADAS: la 1.a entra a las 9:30 ET y cada una entra donde
   salió la anterior, en la misma dirección; salen en objetivo, stop, piso del drawdown o al cierre (16:00). */
(function () {
  'use strict';
  var INF = 1e18, DLL_F = 0.90;

  // ------------------------------------------------------------------ utilidades
  function nz(v, d) { return v === null || v === undefined ? d : v; }
  function L5(x, def) {
    if (x === null || x === undefined) x = def;
    if (x === null || x === undefined) return null;
    if (!Array.isArray(x)) x = [x];
    var o = new Float64Array(5);
    for (var i = 0; i < 5; i++) { var v = x[Math.min(i, x.length - 1)]; o[i] = v === null || v === undefined ? (def === undefined || def === null ? INF : def) : v; }
    return o;
  }
  function mulberry32(a) {
    return function () {
      a |= 0; a = a + 0x6D2B79F5 | 0;
      var t = Math.imul(a ^ a >>> 15, 1 | a);
      t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t;
      return ((t ^ t >>> 14) >>> 0) / 4294967296;
    };
  }

  // reglas de la fondeada -> numeros listos para el motor
  function prepF(f, dllf) {
    dllf = dllf || DLL_F;
    var tr = f.trail || 'eod';
    return {
      raw: f, D: f.D, trail: tr === 'intra' ? 1 : (tr === 'static' ? 2 : 0),
      lt: f.lock_trig === undefined || f.lock_trig === null ? null : f.lock_trig, lf: nz(f.lock_floor, 100),
      fa: f.floor_after === undefined ? null : f.floor_after,
      dllRaw: nz(f.dll, null), dll: f.dll ? f.dll * dllf : INF, dll2: f.dll2 ? [nz(f.dll2[0], INF), nz(f.dll2[1], INF / DLL_F)] : null, dllf: dllf,
      rr: f.rr || INF, fcap: f.floatcap || INF, n: f.n || 0, q: f.q || 0,
      cons: L5(f.cons), cmin: L5(f.cmin, 0), cap: L5(f.cap, INF), freq: L5(f.freq, 1),
      pct: f.pct || 0, B: f.B || 0, new2x: !!f.new2x,
      minprofit: f.minprofit === undefined || f.minprofit === null ? -INF : f.minprofit,
      minpay: f.minpay, maxN: nz(f.maxN, 5), neto: f.split * (1 - (f.fee || 0)),
      reset: !!f.reset_tras_retiro, ttot: f.tope_total || INF,
      gmax: f.gmax && f.gmax.v ? f.gmax : null      // ganancia máxima por día (solo se aplica en el mercado real)
    };
  }
  // plan guardado del ranking (formato motor.py) -> plan del simulador
  function polDeRanking(pol, F) {
    return {
      A: pol.A, sig: pol.sig === 'all' || pol.sig === null ? INF : pol.sig,
      slb: pol.slb === 'all' || pol.slb === null ? INF : pol.slb,
      K: pol.K === null || pol.K === undefined ? INF : pol.K, emb: !!pol.embudo, big: pol.big || 0,
      bigSL: INF, tpq: Math.max(F.q, 100), modoMin: false, sinGrande: false
    };
  }
  function nuevaCuenta(s) {
    s = s || {};
    s.p = 0; s.hw = 0; s.locked = false; s.ffix = 0; s.alive = true; s.done = false; s.npay = 0; s.rec = 0; s.cs = 0;
    s.best = 0; s.wd = 0; s.dsp = 0; s.bigdone = false; s.maxpay = 0; s.paid = 0; s.base0 = 0; s.hinch = false;
    s.ultimo = null; s.cerradaGm = false;
    return s;
  }
  function floorOf(F, s) {
    if (F.trail === 2) return s.locked ? s.ffix : -F.D;
    return s.locked ? s.ffix : s.hw - F.D;
  }
  function pIntra(p, hw, room, TP, SL, D, locked, lt, lf) {
    var st = SL / (SL + TP), top = p + TP, hwp = Math.max(hw, p);
    var a = hwp > p ? room / (room + (hwp - p)) : 1.0;
    var lockpk = lt;
    var seg2 = Math.max(Math.min(top, lockpk) - hwp, 0);
    var b = Math.exp(-seg2 / D);
    var c3 = top > lockpk ? (lockpk - lf) / Math.max(top - lf, 1e-9) : 1.0;
    var allin = top <= hwp ? room / (room + TP) : a * b * c3;
    if (locked) allin = room / (room + TP);
    var small = SL < room - 1e-6, okst = TP <= D - SL;
    return small ? (okst ? st : Math.min(st, allin)) : allin;
  }

  /* Un dia de una cuenta (igual que una vuelta del for de motor.sim_funded).
     Devuelve 0 = pidio retiro (no opera), 1 = espera (no opera), 2 = opero. trade() hace el trade y actualiza todo. */
  function dia(F, P, s, trade, ctx) {
    s.dsp++;
    var k = s.npay < 4 ? s.npay : 4;
    var floor = floorOf(F, s);
    var cyc = s.p - s.cs, capk = F.cap[k];
    var amt = capk;
    if (F.pct) amt = Math.min(amt, F.pct * s.p);
    amt = Math.min(amt, s.p - F.B);
    if (F.new2x) amt = Math.min(amt, 2 * cyc);
    var left = F.ttot - s.paid;
    amt = Math.min(amt, left);
    // P.montoX (solo "mi propio plan"): monto fijo de cada retiro; en el embudo también es lo que hay que poder sacar
    var mX = P.montoX ? Math.max(Math.min(P.montoX, capk), F.minpay) : 0;
    var Aeff = P.emb ? (mX || F.minpay) : Math.max(Math.min(P.A, capk), F.minpay);
    var base = s.wd >= F.n && cyc >= F.cmin[k] - 1e-9 && s.p >= F.minprofit && cyc > 0;
    if (base && F.cons) base = s.best <= F.cons[k] * cyc + 1e-9;
    if (base) base = (amt >= Aeff - 1e-9) || (left <= Aeff && amt >= left - 1e-9 && amt > 0);
    var elig = base && s.dsp >= F.freq[k];
    if (elig) {
      var X = mX ? Math.min(amt, mX) : (P.modoMin ? Math.min(amt, Aeff) : amt);
      s.rec += X * F.neto;
      if (X > s.maxpay) s.maxpay = X;
      s.p -= X; s.npay++;
      s.cs = s.p; s.best = 0; s.wd = 0; s.dsp = 0; s.paid += X;
      s.ultimo = X;
      if (F.reset) {
        s.hw = s.p; s.base0 = s.p; s.locked = false;
        if (F.trail === 2) { s.ffix = s.p - F.D; s.locked = true; }
      } else if (F.fa === 'current') {
        if (!s.locked) s.ffix = floor;
        s.locked = true;
      } else if (F.fa !== null) {
        s.ffix = F.fa; s.locked = true;
      }
      if (s.npay >= F.maxN || s.paid >= F.ttot - 1e-6) s.done = true;
      return 0;
    }
    if (base) return 1;
    // ---- opera
    var room = s.p - floor;
    Aeff = Math.max(Math.min(P.A, capk), F.minpay);     // como el motor: aqui no se usa el minimo del embudo
    var Lr = s.cs + F.cmin[k];
    Lr = Math.max(Lr, F.B + Aeff);
    if (F.pct) Lr = Math.max(Lr, Aeff / F.pct);
    if (F.new2x) Lr = Math.max(Lr, s.cs + Aeff / 2);
    Lr = Math.max(Lr, F.minprofit);
    var wneed = Math.max(0, F.n - s.wd);
    var Lb = Lr - Math.max(0, wneed - 1) * F.q;
    var need = Lb - s.p;
    var build = need > 1e-6;
    if (P.emb) { build = s.npay === 0 && !s.bigdone; need = P.big - s.p; }
    var TPb = Math.min(need, P.K);
    if (F.cons) TPb = Math.min(TPb, Math.max(F.cons[k] * (Lr - s.cs), F.q));
    if (wneed > 0) TPb = Math.max(TPb, F.q);
    TPb = Math.max(TPb, 1);
    var SLb = P.emb ? Math.min(P.bigSL, room) : Math.min(P.slb, room);
    var qual = !build && wneed > 0;
    var fix = !build && !qual && F.cons !== null && s.best > F.cons[k] * cyc;
    var TPq = P.tpq;
    var TPf = F.cons ? Math.max(Math.min(s.best, s.best / F.cons[k] - cyc + 1), 50) : TPq;
    var TP = build ? TPb : (qual ? TPq : (fix ? TPf : TPq));
    var sg = Math.min(P.sig, room);
    var SL = build ? SLb : sg;
    var dcur = F.dll;
    if (F.dll2 && s.p >= F.dll2[0]) dcur = F.dll2[1] * F.dllf;
    SL = Math.min(SL, room, dcur, F.rr * TP, F.fcap);
    SL = Math.max(SL, 1e-6);
    trade(F, P, s, TP, SL, room, floor, build, ctx);
    return 2;
  }

  // trade con moneda justa (la matematica)
  function tradeMate(F, P, s, TP, SL, room, floor, build, ctx) {
    var prob = F.trail === 1
      ? pIntra(s.p, s.hw, room, TP, SL, F.D, s.locked, F.lt === null ? INF : F.lt + s.base0, F.lf + s.base0)
      : SL / (SL + TP);
    var win = ctx.rnd() < prob;
    s.p += win ? TP : -SL;
    if (win) { if (TP > s.best) s.best = TP; if (TP >= F.q - 1e-9) s.wd++; }
    if (P.emb && build) { s.bigdone = true; if (win) s.hinch = true; }
    if (F.trail === 1) { if (win && s.p > s.hw) s.hw = s.p; }
    else if (F.trail === 0) { if (s.p > s.hw) s.hw = s.p; }
    if (F.lt !== null && !s.locked && s.hw >= F.lt + s.base0) { s.ffix = F.lf + s.base0; s.locked = true; }
    var dead = s.p <= floor + 1e-6;
    if (F.trail === 1 && !win && SL >= room - 1e-6) dead = true;
    if (dead) s.alive = false;
  }

  function runMath(F, P, N, H, seed) {
    var rnd = mulberry32(seed || 12345), ctx = { rnd: rnd };
    var s = {}, sumRec = 0, nCob = 0, sumRet = 0, nTope = 0, sumRecCob = 0, nHinch = 0, maxPay = 0;
    for (var i = 0; i < N; i++) {
      nuevaCuenta(s);
      if (P.sinGrande) s.bigdone = true;
      for (var d = 0; d < H; d++) {
        if (!s.alive || s.done) break;
        dia(F, P, s, tradeMate, ctx);
      }
      sumRec += s.rec; sumRet += s.npay;
      if (s.npay >= 1) { nCob++; sumRecCob += s.rec; }
      if (s.npay >= F.maxN) nTope++;
      if (s.hinch) nHinch++;
      if (s.maxpay > maxPay) maxPay = s.maxpay;
    }
    return { media: sumRec / N, p_retiro: nCob / N, retiros: sumRet / N, p_tope: nTope / N,
      si_cobra: nCob ? sumRecCob / nCob : 0, p_hinch: nHinch / N, ret_max: maxPay };
  }

  // ------------------------------------------------------------------ MERCADO REAL
  function regsDe(txt) {
    var toks = txt.split(',');
    var r = new Int32Array(toks.length);
    r[0] = -parseInt(toks[0], 36);
    var M = 0;
    for (var j = 1; j < toks.length; j += 2) {
      M += parseInt(toks[j], 36);
      r[j] = M; r[j + 1] = M - parseInt(toks[j + 1], 36);
    }
    return r;
  }
  /* cada día: r/c = una COMPRA a las 9:30; v = {r, c} una VENTA (si los datos la traen); moneda = cara o sello fijo del día */
  function decodeMercado(mk) {
    var dias = [];
    var base = mk.base, dv = mk.dias_v || null, coin = mulberry32(20231101);
    for (var i = 0; i < mk.dias.length; i++) {
      var e = mk.dias[i];
      var dt = new Date((base + e[0]) * 86400000);
      var iso = dt.toISOString().slice(0, 10);
      var c = parseInt(e[1], 36);
      dias.push({ f: iso, ym: iso.slice(0, 7), r: regsDe(e[2]), c: c, fin: e[3] || 959,
        v: dv && dv[i] ? { r: regsDe(dv[i]), c: -c } : null, moneda: coin() < 0.5 });
    }
    return dias;
  }

  /* resultado de una compra a las 9:30 en el dia dd: TP y barrera de abajo en $; k = $ por cuarto de punto.
     barrera(M$) -> nivel en $ (x <= nivel = sale). Devuelve tipo 'tp' | 'sl' | 'cierre', pnl y pico ($). */
  /* ch (encadenado, opcional): {sg, fase, X, fin}. La cuenta entra en el tramo sg al nivel X (cuartos de punto desde la
     apertura): fase 'M' = antes del máximo de ese tramo, 'L' = antes de su mínimo. Al salir, ch queda donde salió
     (ahí entra la cuenta siguiente); si cierra a las 16:00, ch.fin = true (el día se acabó). */
  function salidaDia(dd, TP, k, barrera, out, ch) {
    var r = dd.r, nseg = (r.length + 1) >> 1, M = 0, sg0 = ch ? ch.sg : 0, X = ch ? ch.X : 0, f0 = ch ? ch.fase : 'L';
    for (var sg = sg0; sg < nseg; sg++) {
      if (sg > 0 && !(sg === sg0 && f0 === 'L')) {
        var Mv = (r[2 * sg - 1] - X) * k;
        if (Mv > M) M = Mv;
        if (Mv >= TP - 1e-9) { out.tipo = 'tp'; out.pnl = TP; out.pico = TP; if (ch) { ch.sg = sg; ch.fase = 'M'; ch.X = X + TP / k; } return out; }
      }
      var L = barrera(M);
      if ((r[2 * sg] - X) * k <= L + 1e-9) { out.tipo = 'sl'; out.pnl = L; out.pico = M; if (ch) { ch.sg = sg; ch.fase = 'L'; ch.X = X + L / k; } return out; }
    }
    out.tipo = 'cierre'; out.pnl = (dd.c - X) * k; out.pico = M; if (ch) ch.fin = true; return out;
  }

  function tradeMercado(F, P, s, TP, SL, room, floor, build, ctx) {
    var dd0 = ctx.dias[ctx.i], venta = !!dd0.v && (ctx.dir === 'v' || (ctx.dir === 'a' && dd0.moneda));
    var dd = venta ? dd0.v : dd0;
    var con = build ? ctx.cGrande : ctx.cChico;
    var k = (ctx.ppu || 2) * con / 4;            // MNQ: $2 por punto por contrato (CFD US100: $1 por punto por lote); datos en cuartos de punto
    var p0 = s.p, hit = false, o = ctx.out;
    var lt = F.lt === null ? null : F.lt + s.base0, lf = F.lf + s.base0;
    if (F.trail === 1) {
      salidaDia(dd, TP, k, function (M) {
        var E = Math.max(s.hw, p0 + M);
        if (lt !== null && !s.locked && E >= lt - 1e-9) { s.locked = true; s.ffix = lf; }
        var fl = s.locked ? s.ffix : E - F.D;
        var L = Math.max(-SL, fl - p0);
        hit = fl - p0 >= -SL - 1e-9;
        return L;
      }, o, ctx.ch);
      if (o.tipo !== 'sl') hit = false;
    } else {
      salidaDia(dd, TP, k, function () { return -SL; }, o, ctx.ch);
    }
    var pnl = o.pnl, gm = F.gmax, gmTipo = null;
    // ganancia máxima por día de la firma (el motor del ranking no la tiene: solo aquí)
    if (gm && pnl >= gm.v - 1e-9) {
      gmTipo = gm.tipo;
      if (gm.tipo === 'tope') { pnl = gm.v; if (o.pico > gm.v) o.pico = gm.v; }
    }
    s.p = p0 + pnl;
    if (pnl > 1e-9) { if (pnl > s.best) s.best = pnl; if (pnl >= F.q - 1e-9) s.wd++; }
    if (P.emb && build) {
      if (o.tipo !== 'cierre' || s.p >= P.big - 1e-6) s.bigdone = true;   // si cerro a las 16:00 sin resolver, sigue buscando el dia grande
      if (o.tipo === 'tp') s.hinch = true;
    }
    if (F.trail === 1) { if (p0 + o.pico > s.hw) s.hw = p0 + o.pico; }
    else if (F.trail === 0) { if (s.p > s.hw) s.hw = s.p; }
    if (lt !== null && !s.locked && s.hw >= lt) { s.ffix = lf; s.locked = true; }
    var dead;
    if (F.trail === 1) dead = hit || s.p <= floorOf(F, s) + 1e-6;
    else dead = s.p <= floor + 1e-6;
    if (dead) s.alive = false;
    if (gmTipo === 'cierra' && s.alive) {
      // Blue Guardian Zero: un día de $8,000 o más cierra la cuenta y eliges cobrar un pago fijo (se toma el pago)
      s.rec += gm.pago || 0; s.npay++; s.ultimo = gm.pago || 0; if ((gm.pago || 0) > s.maxpay) s.maxpay = gm.pago || 0;
      s.done = true; s.cerradaGm = true;
    }
    ctx.ult = { tipo: o.tipo, pnl: pnl, build: build, TP: TP, SL: SL, con: con, venta: venta, gm: gmTipo };
  }

  /* una cuenta que arranca el dia i0 y sigue hasta quemarse, terminar o acabar los datos.
     ppu = $ por punto por contrato/lote (2 = MNQ, por defecto; 1 = lote de CFD US100). */
  function runMercado(F, P, dias, i0, cGrande, cChico, conDetalle, ppu, dir) {
    var s = nuevaCuenta({});
    if (P.sinGrande) s.bigdone = true;
    var ctx = { dias: dias, i: i0, cGrande: cGrande, cChico: cChico, out: {}, ppu: ppu || 2, dir: dir || 'c' };
    var pagos = [], trades = 0, i = i0, hinchFecha = null, lineas = conDetalle ? [] : null;
    for (; i < dias.length; i++) {
      if (!s.alive || s.done) break;
      ctx.i = i; ctx.ult = null;
      var npay0 = s.npay, h0 = s.hinch;
      var r = dia(F, P, s, tradeMercado, ctx);
      if (r === 0) pagos.push({ f: dias[i].f, bruto: s.ultimo, neto: s.ultimo * F.neto });
      if (r === 2 && ctx.ult && ctx.ult.gm === 'cierra' && s.cerradaGm) pagos.push({ f: dias[i].f, bruto: s.ultimo, neto: s.ultimo, cierre: true });
      if (r === 2) trades++;
      if (s.hinch && !h0) hinchFecha = dias[i].f;
      if (lineas) lineas.push({ f: dias[i].f, r: r, t: ctx.ult, p: s.p, pago: r === 0 ? s.ultimo : null, vivo: s.alive });
    }
    var estado = !s.alive ? 'quemada' : (s.cerradaGm ? 'cerrada' : (s.done ? 'terminó' : 'sigue viva'));
    return { rec: s.rec, npay: s.npay, pagos: pagos, dias: i - i0, trades: trades, estado: estado,
      hinch: s.hinch, hinchFecha: hinchFecha, fin: dias[Math.min(i, dias.length) - 1].f, saldo: s.p, lineas: lineas };
  }

  /* ENCADENADO (Andrés, 2-ene-2027): todas las fondeadas vivas operan el mismo día, una detrás de otra y en la misma
     dirección. La primera entra a las 9:30; cada una entra donde salió la anterior (al tocar objetivo o stop). Si una
     llega al cierre de las 16:00 sin salir, las que faltan no operan ese día. starts = día de arranque de cada cuenta. */
  function runLote(F, P, dias, starts, cGrande, cChico, ppu, dir, conDetalle) {
    var N = starts.length, cs = [], a, i, imin = dias.length;
    for (a = 0; a < N; a++) {
      var s0 = nuevaCuenta({}); if (P.sinGrande) s0.bigdone = true;
      cs.push({ s: s0, i0: starts[a], pagos: [], trades: 0, hinchFecha: null, ult: starts[a], lineas: conDetalle ? [] : null });
      if (starts[a] < imin) imin = starts[a];
    }
    var ctx = { dias: dias, i: 0, cGrande: cGrande, cChico: cChico, out: {}, ppu: ppu || 2, dir: dir || 'c', ch: null };
    var sinDia = false, noOpera = function () { sinDia = true; }, maxV = 0, maxVf = null;
    for (i = imin; i < dias.length; i++) {
      var ch = { sg: 0, fase: 'L', X: 0, fin: false }, vivas = 0, act = 0;
      ctx.i = i; ctx.ch = ch;
      for (a = 0; a < N; a++) {
        var c = cs[a], s = c.s;
        if (i < c.i0) { vivas++; continue; }
        if (!s.alive || s.done) continue;
        vivas++; act++;
        ctx.ult = null; sinDia = false;
        var h0 = s.hinch, r = dia(F, P, s, ch.fin ? noOpera : tradeMercado, ctx);
        if (sinDia) { s.dsp--; continue; }            // el día ya se acabó para la cadena: esta cuenta no opera (no cuenta)
        c.ult = i;
        if (r === 0) c.pagos.push({ f: dias[i].f, bruto: s.ultimo, neto: s.ultimo * F.neto });
        if (r === 2 && ctx.ult && ctx.ult.gm === 'cierra' && s.cerradaGm) c.pagos.push({ f: dias[i].f, bruto: s.ultimo, neto: s.ultimo, cierre: true });
        if (r === 2) c.trades++;
        if (s.hinch && !h0) c.hinchFecha = dias[i].f;
        if (c.lineas) c.lineas.push({ f: dias[i].f, r: r, t: ctx.ult, p: s.p, pago: r === 0 ? s.ultimo : null, vivo: s.alive });
      }
      if (act > maxV) { maxV = act; maxVf = dias[i].f; }
      if (!vivas) break;
    }
    var outL = cs.map(function (c) {
      var s = c.s, fin = Math.min(Math.max(c.ult, c.i0), dias.length - 1);
      return { rec: s.rec, npay: s.npay, pagos: c.pagos, dias: fin - c.i0 + 1, trades: c.trades,
        estado: !s.alive ? 'quemada' : (s.cerradaGm ? 'cerrada' : (s.done ? 'terminó' : 'sigue viva')),
        hinch: s.hinch, hinchFecha: c.hinchFecha, inicio: dias[c.i0].f, fin: dias[fin].f, saldo: s.p, lineas: c.lineas };
    });
    outL.maxVivas = maxV; outL.maxVivasF = maxVf;     // cuántas fondeadas llegaron a estar vivas a la vez (y cuándo)
    return outL;
  }

  function costoCuentaM(e) {
    if (e.precio === null || e.precio === undefined) return null;
    var meses = e.mensual && !e.directa ? Math.max(1, Math.ceil(e.dias / 21)) : 1;
    return { meses: meses, porEval: e.precio * meses, activ: e.directa ? 0 : (e.activ || 0) };
  }
  function sigMes(ym) { var y = +ym.slice(0, 4), m = +ym.slice(5, 7) + 1; if (m > 12) { m = 1; y++; } return y + '-' + (m < 10 ? '0' : '') + m; }
  /* Lote mensual en el Nasdaq real (lo usan el simulador y la columna del ranking):
     cada mes de `lista` se compran `evals` evaluaciones; pasan evals × P (repartido en enteros mes a mes) y cada fondeada
     arranca ~días para pasar después. Todas se operan ENCADENADAS. Devuelve tandas (por mes de compra) y flujo por mes. */
  function loteMensual(e, F, P, dias, lista, evals, cg, cc, ppu, dir, conDetalle) {
    var c = costoCuentaM(e), NF = e.directa ? evals : evals * e.P, costoMes = c ? evals * c.porEval + NF * c.activ : null;
    var dEval = e.directa ? 0 : Math.max(0, Math.round(e.dias || 0));
    var starts = [], dueno = [], acum = 0, prev = 0, tandas = [];
    lista.forEach(function (i0, m) {
      acum += NF; var hasta = Math.floor(acum + 1e-9), k = hasta - prev; prev = hasta;
      var i1 = Math.min(i0 + dEval, dias.length - 1);
      tandas.push({ ym: dias[i0].ym, n: k, cuentas: [] });
      for (var j = 0; j < k; j++) { starts.push(i1); dueno.push(m); }
    });
    var res = starts.length ? runLote(F, P, dias, starts, cg, cc, ppu, dir, conDetalle) : [];
    res.forEach(function (r, a) { tandas[dueno[a]].cuentas.push(r); });
    var M = [], idx = {}, ymFin = dias[dias.length - 1].ym, ym = tandas[0].ym;
    for (var g = 0; g < 400; g++) { idx[ym] = M.length; M.push({ ym: ym, inv: 0, cob: 0 }); if (ym >= ymFin) break; ym = sigMes(ym); }
    var tot = 0, nCob = 0, nF = res.length, minA = 0, a2 = 0, recK = -1, pos = 0;
    tandas.forEach(function (t) {
      t.rec = 0; t.cob = 0; t.npay = 0;
      M[idx[t.ym]].inv += costoMes || 0;
      t.cuentas.forEach(function (r) {
        t.rec += r.rec; t.npay += r.npay; if (r.npay) { t.cob++; nCob++; }
        r.pagos.forEach(function (p) { var k2 = idx[p.f.slice(0, 7)]; if (k2 !== undefined) M[k2].cob += p.neto; });
      });
      tot += t.rec;
    });
    // las compras se pagan al empezar el mes y los retiros llegan después: el peor momento cuenta la compra antes del cobro
    M.forEach(function (m, i) { m.neto = m.cob - m.inv; if (a2 - m.inv < minA) minA = a2 - m.inv; a2 += m.neto; m.acum = a2; if (recK < 0 && a2 >= 0 && m.cob > 0) recK = i; if (m.neto > 0) pos++; });
    var inv = (costoMes || 0) * lista.length;
    return { tandas: tandas, meses: M, NF: NF, maxVivas: res.maxVivas || 0, maxVivasF: res.maxVivasF || null, costoMes: costoMes, c: c, dEval: dEval, n: lista.length, tot: tot, inv: inv,
      neto: tot - inv, x: inv > 0 ? tot / inv : null, nF: nF, nCob: nCob, pCob: nF ? nCob / nF : null, minA: minA, recK: recK, pos: pos };
  }
  // meses de arranque: el primer día de trading de cada mes completo de los datos
  function arranquesDe(dias) {
    var out = [], ultimoMes = dias[dias.length - 1].ym, visto = {};
    for (var i = 0; i < dias.length; i++) { var ym = dias[i].ym; if (!visto[ym] && ym !== ultimoMes) { visto[ym] = 1; out.push(i); } }
    return out;
  }

  // ------------------------------------------------------------------ UI
  var CSS = '' +
    '.rks{display:flex;flex-direction:column;gap:14px;min-width:0;max-width:100%}' +
    '.rks *{box-sizing:border-box}' +
    '.rks [hidden]{display:none!important}' +
    '.rks h3{margin:0 0 8px;font-size:17px}.rks h4{margin:14px 0 6px;font-size:14px}' +
    '.rks .note{font-size:13px;color:var(--muted);line-height:1.5}' +
    '.rks .hint{font-size:12.5px;color:var(--muted);margin-top:4px;line-height:1.45}' +
    '.rks .capl{font-size:12.5px;color:var(--amber);margin-top:4px;line-height:1.4}' +
    '.rks .capl:empty,.rks .rks-ok:empty,.rks .pts:empty{display:none}' +
    '.rks .rks-ok{font-size:12.5px;color:var(--ink);margin-top:6px;line-height:1.45}' +
    '.rks .rks-row{display:flex;flex-wrap:wrap;gap:12px;align-items:flex-start}' +
    '.rks .rks-f{display:flex;flex-direction:column;gap:4px;min-width:0;flex:1 1 180px}' +
    '.rks .rks-f.w2{flex:2 1 280px}' +
    '.rks label{font-size:12.5px;color:var(--muted)}' +
    '.rks input[type=number],.rks input[type=search],.rks select{font:inherit;font-size:15px;min-height:40px;padding:7px 10px;border:1px solid var(--line2);border-radius:10px;background:var(--card2);color:var(--ink);width:100%;min-width:0}' +
    '.rks input:focus,.rks select:focus{outline:none;border-color:var(--accent);box-shadow:0 0 0 3px var(--accent-bg)}' +
    '.rks input:disabled{opacity:.55}' +
    '.rks fieldset{border:1px solid var(--line);border-radius:12px;padding:10px 12px 12px;margin:12px 0 0;min-width:0}' +
    '.rks legend{font-weight:600;font-size:14px;padding:0 6px;color:var(--ink)}' +
    '.rks .pts{font-size:12px;color:var(--faint,var(--muted))}' +
    '.rks .seg{display:flex;flex-wrap:wrap;gap:6px}' +
    '.rks .seg button,.rks .btn2{font:inherit;font-size:13.5px;min-height:36px;padding:6px 14px;border-radius:999px;border:1px solid var(--line2);background:var(--card2);color:var(--ink);cursor:pointer;text-align:left}' +
    '.rks .seg button.on{background:var(--accent-bg);border-color:var(--accent);font-weight:600}' +
    '.rks .btn2.sm{font-size:12.5px;min-height:30px;padding:4px 12px}' +
    // reglas en palabras simples
    '.rks .rules{background:var(--card2);border:1px solid var(--line);border-radius:12px;padding:10px 14px 12px;margin-top:12px}' +
    '.rks .rules h4{margin:0 0 2px;font-size:14px;color:var(--ink);font-weight:600}' +
    '.rks .rules ul{margin:2px 0 0 18px;padding:0}.rks .rules li{margin:3px 0;font-size:13.5px;line-height:1.45}' +
    '.rks .frase{font-size:15px;line-height:1.55;background:var(--card2);border:1px solid var(--line);border-radius:12px;padding:10px 14px}' +
    '.rks .frase+.frase{margin-top:8px}' +
    '.rks .rks-tam{margin-top:10px;font-size:12.5px;color:var(--muted);display:flex;flex-wrap:wrap;gap:6px 10px;align-items:center}' +
    '.rks .rks-aviso{font-size:14px;line-height:1.5;border-left:3px solid var(--red-ink,#ff8f80);background:var(--red-bg,rgba(255,90,70,.14));border-radius:0 10px 10px 0;padding:8px 12px;margin-top:10px}' +
    // resultados
    '.rks .head{background:var(--card2);border:1px solid var(--line);border-radius:12px;padding:12px 14px;margin-top:4px}' +
    '.rks .head .l1{font-size:18px;line-height:1.4;font-weight:600}' +
    '.rks .head .l2{font-size:15px;line-height:1.4;margin-top:6px}' +
    '.rks .kpis{display:flex;flex-wrap:wrap;gap:10px;margin-top:10px}' +
    '.rks .kpi{flex:1 1 160px;min-width:0;background:var(--card2);border:1px solid var(--line);border-radius:12px;padding:10px 12px;display:flex;flex-direction:column}' +
    '.rks .kpi .k{font-size:12px;color:var(--muted)}' +
    '.rks .kpi .v{font-size:19px;font-weight:700;margin-top:4px;overflow-wrap:anywhere}' +
    '.rks .kpi .s{font-size:11.5px;color:var(--muted);margin-top:3px}' +
    '.rks .rks-inf{display:inline}' +
    '.rks .rks-inf>summary{display:inline;list-style:none;cursor:pointer;color:var(--muted);padding:0 3px;min-height:0}' +
    '.rks .rks-inf>summary::-webkit-details-marker{display:none}' +
    '.rks .rks-inf>div{font-size:12px;line-height:1.45;color:var(--muted);margin-top:4px;font-weight:400}' +
    '.rks .pos{color:var(--accent-ink,var(--accent))}.rks .neg{color:var(--red-ink,#ff8f80)}' +
    '.rks .patron{font-size:13.5px;line-height:1.5;border-left:3px solid var(--amber);background:var(--amber-bg);border-radius:0 10px 10px 0;padding:8px 12px;margin-top:10px}' +
    '.rks .table-wrap{max-width:100%;overflow-x:auto;-webkit-overflow-scrolling:touch;border:1px solid var(--line);border-radius:10px;margin-top:8px}' +
    '.rks table{width:100%;border-collapse:collapse;font-size:13px}' +
    '.rks th,.rks td{padding:6px 8px;border-bottom:1px solid var(--line);text-align:left;vertical-align:top}' +
    '.rks th{background:var(--card2);color:var(--muted);font-weight:500;font-size:12px}' +
    '.rks td.n,.rks th.n{text-align:right;white-space:nowrap}' +
    '.rks .rks-fold{margin-top:12px;border-top:1px solid var(--line);padding-top:6px}.rks .rks-fold>summary{font-weight:600;font-size:14px}.rks .card>.rks-fold:first-child{margin-top:0;border-top:0;padding-top:0}' +
    '.rks details summary{cursor:pointer;color:var(--accent-ink,var(--accent));min-height:28px;padding:4px 0;display:inline-block}' +
    '.rks .tag{font-size:11px;padding:1px 7px;border-radius:8px;background:var(--card2);border:1px solid var(--line2);white-space:nowrap}' +
    '.rks .tag.q{background:var(--red-bg,rgba(255,90,70,.14));border-color:transparent}' +
    '.rks .tag.v{background:var(--blue-bg,rgba(25,201,255,.14));border-color:transparent}' +
    '.rks .tag.ok{background:var(--accent-bg);border-color:transparent}' +
    '.rks .tag.am{background:var(--amber-bg);border-color:transparent}' +
    '.rks ul{margin:4px 0 0 18px;padding:0}.rks li{margin:2px 0}' +
    '.rks .verd{font-size:17px;line-height:1.5;padding:12px 14px;border-radius:12px;background:var(--card2);border:2px solid var(--line)}' +
    '.rks .verd.ok{border-color:var(--accent)}.rks .verd.mal{border-color:var(--red-ink,#ff8f80)}' +
    '.rks .graf{margin-top:8px}.rks .graf svg{width:100%;height:auto;display:block}' +
    '.rks .ley{display:flex;flex-wrap:wrap;gap:6px 16px;font-size:12.5px;color:var(--muted);margin-top:6px}' +
    '.rks .ley i{display:inline-block;width:12px;height:12px;border-radius:3px;margin-right:6px;vertical-align:-1px}' +
    '.rks .tiempo{font-size:11.5px;color:var(--faint,var(--muted));margin-top:10px}' +
    '@media (max-width:600px){.rks input[type=number],.rks input[type=search],.rks select{font-size:16px}.rks .kpi{flex:1 1 140px}.rks .kpi .v{font-size:17px}' +
    '.rks .rks-f,.rks .rks-f.w2{flex:1 1 100%}.rks .head .l1{font-size:16.5px}' +
    '.rks table.rks-ancha{min-width:560px}.rks table.rks-media{min-width:440px}}';

  function esc(t) { return String(t === null || t === undefined ? '' : t).replace(/[&<>"]/g, function (c) { return { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]; }); }
  function $m(x) { if (x === null || x === undefined || !isFinite(x)) return '—'; var n = Math.round(x); return (n < 0 ? '−$' : '$') + Math.abs(n).toLocaleString('en-US'); }
  function f1(x) { return (Math.round(x * 10) / 10).toLocaleString('en-US', { minimumFractionDigits: 1, maximumFractionDigits: 1 }); }
  function pts(x) { var v = Math.round(x * 4) / 4; return v.toLocaleString('en-US', { maximumFractionDigits: 2 }); }
  var MESES = ['ene', 'feb', 'mar', 'abr', 'may', 'jun', 'jul', 'ago', 'sep', 'oct', 'nov', 'dic'];
  function mesTxt(ym) { return MESES[+ym.slice(5, 7) - 1] + ' ' + ym.slice(0, 4); }
  function fechaTxt(iso) { return +iso.slice(8, 10) + ' ' + MESES[+iso.slice(5, 7) - 1] + ' ' + iso.slice(2, 4); }
  function r50(v) { return Math.max(50, Math.round(v / 50) * 50); }

  function nombreCuenta(e) {
    var n = e.n || e.id;
    if (e.firma && n.toLowerCase().indexOf(e.firma.toLowerCase()) !== 0) n = e.firma + ' · ' + n;
    return n;
  }
  function esCfd(e) { return !!e && e.mk === 'cfd'; }
  function nivel(v) { return v === 0 ? 'el saldo inicial' : (v > 0 ? '+' : '') + $m(v); }

  /* ganancia máxima por día de la firma, en palabras */
  function gmaxTxt(F) {
    var g = F.gmax; if (!g) return '';
    if (g.tipo === 'cierra') return 'Ganancia máxima por día: si un día ganas ' + $m(g.v) + ' o más, la cuenta se cierra y eliges cobrar ' + $m(g.pago || 0) + ' o pasar a Live.';
    if (g.tipo === 'tope') return 'Ganancia máxima por día: ' + $m(g.v) + '. Lo que ganes de más ese día no cuenta.';
    return 'Si un día ganas ' + $m(g.v) + ' o más, la cuenta pasa a Live.';
  }
  /* aviso debajo de un objetivo cuando un solo trade llega a la ganancia máxima por día */
  function gmaxAviso(F, TP) {
    var g = F.gmax; if (!g || !(TP >= g.v - 1e-9)) return '';
    if (g.tipo === 'cierra') return 'Ojo: un día de ' + $m(g.v) + ' o más cierra esta cuenta (te pagan ' + $m(g.pago || 0) + ' o pasas a Live). En el mercado real se simula así: la cuenta termina con ese pago. La matemática no lo tiene en cuenta.';
    if (g.tipo === 'tope') return 'Ojo: esta cuenta no deja ganar más de ' + $m(g.v) + ' en un día; lo de más se descuenta. En el mercado real el día se recorta a ' + $m(g.v) + '; la matemática no lo tiene en cuenta.';
    return 'Ojo: un día de ' + $m(g.v) + ' o más pasa esta cuenta a Live (lo que pasa después no se simula).';
  }

  /* reglas de la fondeada en palabras simples: { pierde: [...], retiro: [...] } (solo las que aplican) */
  function reglasSimples(F) {
    var pierde = [], ret = [];
    pierde.push(F.trail === 1 ? 'Pierdes la cuenta si bajas ' + $m(F.D) + ' desde tu punto más alto, medido en vivo durante el trade (drawdown intradía).'
      : (F.trail === 2 ? 'Pierdes la cuenta si bajas ' + $m(F.D) + ' por debajo del saldo inicial (drawdown fijo: no sube).'
        : 'Pierdes la cuenta si bajas ' + $m(F.D) + ' desde tu saldo más alto al cierre del día (drawdown de fin de día).'));
    if (F.lt !== null) pierde.push('Cuando llegas a +' + $m(F.lt) + ', ese límite se queda fijo en ' + nivel(F.lf) + ' y ya no sube.');
    if (F.fa !== null && !F.reset && (F.lt === null || F.fa !== F.lf)) pierde.push(F.fa === 'current' ? 'Después del primer retiro el límite se queda fijo donde esté.' : 'Después del primer retiro el límite se queda fijo en ' + nivel(F.fa) + '.');
    if (F.reset) pierde.push('Después de cada retiro el límite vuelve a empezar ' + $m(F.D) + ' por debajo del saldo nuevo.');
    if (F.dllRaw) pierde.push('Límite de pérdida diaria: ' + $m(F.dllRaw) +
      (F.dll2 ? (F.dll2[1] >= INF / 10 ? ' (desaparece cuando vas más de +' + $m(F.dll2[0]) + ')' : ' (pasa a ' + $m(F.dll2[1]) + ' cuando vas más de +' + $m(F.dll2[0]) + ')') : '') +
      '. Por seguridad el simulador nunca pone un stop de más de ' + $m(F.dll) + ' (el ' + Math.round(F.dllf * 100) + '%).');
    if (F.rr < INF / 10) pierde.push('El stop no puede ser más de ' + F.rr + ' veces el objetivo (regla ' + F.rr + ':1).');
    if (F.fcap < INF / 10) pierde.push('Pérdida máxima por trade: ' + $m(F.fcap) + '.');
    if (F.gmax) pierde.push(gmaxTxt(F));

    if (F.B) ret.push('Saldo mínimo: después de retirar, el saldo tiene que quedar sobre +' + $m(F.B) + ' (solo puedes sacar lo que pase de ahí).');
    if (F.minprofit > 0 && F.minprofit < INF / 10 && F.minprofit !== F.B) ret.push('Tienes que ir al menos +' + $m(F.minprofit) + ' para pedir un retiro.');
    if (F.cmin[0] > 1) ret.push('Tienes que ganar al menos ' + $m(F.cmin[0]) + ' desde el último retiro.');
    ret.push(F.n ? 'Días mínimos: ' + F.n + ' días ganando al menos ' + $m(F.q) + ' cada uno, antes de cada retiro.' : 'No pide días mínimos: pides el retiro apenas tengas el dinero.');
    if (F.cons) ret.push('Consistencia: tu mejor día no puede pasar del ' + Math.round(F.cons[0] * 100) + '% de lo ganado desde el último retiro.');
    var cap = F.cap[0] >= INF / 10 ? 'sin máximo' : 'máximo ' + $m(F.cap[0]) + (F.cap[4] !== F.cap[0] ? ' (después ' + (F.cap[4] >= INF / 10 ? 'sin máximo' : $m(F.cap[4])) + ')' : '');
    ret.push('Retiro mínimo ' + $m(F.minpay) + ', ' + cap + (F.pct && F.pct < 1 ? ', y no más del ' + Math.round(F.pct * 100) + '% de la ganancia' : '') +
      (F.new2x ? ', y no más del doble de lo ganado desde el último retiro' : '') + '.');
    if (F.freq[0] > 1) ret.push('Entre un retiro y otro tienes que esperar ' + F.freq[0] + ' días de trading.');
    var fee = F.raw.fee || 0;
    ret.push('Te quedas con el ' + Math.round((F.raw.split || 0) * 100) + '% de cada retiro' + (fee ? ', menos ' + Math.round(fee * 100) + '% de comisión (te queda el ' + Math.round(F.neto * 100) + '%)' : '') + '.');
    ret.push('Máximo ' + F.maxN + ' retiros' + (F.ttot < INF / 10 ? ' o ' + $m(F.ttot) + ' en total' : '') + '.');
    return { pierde: pierde, retiro: ret };
  }

  // límite diario (ya al 90%) con saldo p
  function dllAl(F, p) { return F.dll2 && p >= F.dll2[0] ? F.dll2[1] * F.dllf : F.dll; }
  // el primer trade que haría el motor con este plan en una fondeada nueva (chico = como si el día grande ya pasó)
  function primerTrade(F, P, chico) {
    var s = nuevaCuenta({}), out = null;
    if (P.sinGrande || chico) s.bigdone = true;
    dia(F, P, s, function (F2, P2, s2, TP, SL, room, floor, build) { out = { TP: TP, SL: SL, room: room, build: build }; }, {});
    return out || { TP: 0, SL: 0, room: F.D, build: false };
  }
  /* el trade siguiente si GANAS el primero (con el mismo motor: drawdown, congelamiento y retiro incluidos).
     Sirve para decir el stop real de los días chicos después del día grande. */
  function segundoTrade(F, P) {
    var s = nuevaCuenta({}), out = null;
    if (P.sinGrande) s.bigdone = true;
    dia(F, P, s, tradeMate, { rnd: function () { return 0; } });
    if (!s.alive) return null;
    var capt = function (F2, P2, s2, TP, SL, room, floor, build) { out = { TP: TP, SL: SL, room: room, build: build }; };
    for (var j = 0; j < 40 && !out && !s.done; j++) dia(F, P, s, capt, {});
    return out;
  }
  // stop de un día chico al arrancar la cuenta (luego se recorta o crece con el margen que quede)
  function slChico(F, P) { return Math.max(Math.min(P.sig, F.D, dllAl(F, 0), F.rr * P.tpq, F.fcap), 1e-6); }
  // el stop real de los días chicos: después del día grande (si lo hay) o al arrancar
  function chicoReal(F, P) {
    if (P.emb) {
      if (!P.sinGrande) { var t2 = segundoTrade(F, P); if (t2 && !t2.build) return { TP: t2.TP, SL: t2.SL, room: t2.room, despues: true }; }
      var t = primerTrade(F, P, true); return { TP: t.TP, SL: t.SL, room: t.room, despues: false };
    }
    return { TP: P.tpq, SL: slChico(F, P), room: F.D, despues: false };
  }
  function porQue(F, SL, TP, room) {
    if (F.dllRaw && Math.abs(SL - dllAl(F, 0)) < 0.5) return 'por el límite diario de ' + $m(F.dllRaw) + ' (se usa máximo el ' + Math.round(F.dllf * 100) + '%)';
    if (Math.abs(SL - room) < 0.5) return 'porque es todo lo que hay hasta el límite de pérdida de la cuenta';
    if (F.rr < INF / 10 && Math.abs(SL - F.rr * TP) < 0.5) return 'porque la cuenta no deja un stop de más de ' + F.rr + ' veces el objetivo';
    if (F.fcap < INF / 10 && Math.abs(SL - F.fcap) < 0.5) return 'porque la cuenta limita la pérdida por trade a ' + $m(F.fcap);
    return 'por las reglas de la cuenta';
  }
  function retiroDe(pol, F) { return Math.max(Math.min(pol.A, F.cap[0]), F.minpay); }
  function riesgo(SL, TP) { var k = SL / Math.max(TP, 1); return k >= 10 ? ' Ojo: eso es arriesgar unas ' + Math.round(k) + ' veces lo que buscas cada día: un solo día perdido borra muchos días ganados.' : ''; }

  /* stop de los días chicos en palabras (lo que de verdad simula el motor) */
  function txtStopChico(F, P) {
    var r = chicoReal(F, P);
    if (P.sig >= INF / 10 && r.SL >= r.room - 0.5) {
      return 'stop = todo lo que te quede hasta el límite de pérdida (' + (r.despues ? 'unos <b>' + $m(r.SL) + '</b> después de ganar el día grande, y sube con cada día ganado'
        : 'al empezar <b>' + $m(r.SL) + '</b>') + ')';
    }
    return 'stop de <b>' + $m(r.SL) + '</b>' + (r.SL < P.sig - 0.5 ? ' (' + porQue(F, r.SL, r.TP, r.room) + ')' : '') + (r.despues ? ' después del día grande' : '');
  }
  function avisoChico(F, P) { var r = chicoReal(F, P); return riesgo(r.SL, r.TP); }

  /* cuándo se puede pedir el primer retiro con este plan */
  function primerRetiro(F, P) {
    var cap0 = F.cap[0], mX = P.montoX ? Math.max(Math.min(P.montoX, cap0), F.minpay) : 0;
    var Ae = P.emb ? (mX || F.minpay) : Math.max(Math.min(P.A, cap0), F.minpay);
    var X = Math.max(F.B + Ae, F.pct ? Ae / F.pct : 0, F.new2x ? Ae / 2 : 0, F.cmin[0], F.minprofit > 0 && F.minprofit < INF / 10 ? F.minprofit : 0, 1);
    var amt = Math.min(cap0, F.pct ? F.pct * X : INF, X - F.B, F.new2x ? 2 * X : INF, F.ttot);
    var saca = mX ? Math.min(amt, mX) : amt;
    var txt = 'Primer retiro posible cuando vas <b>+' + $m(X) + '</b> sobre el saldo inicial' +
      (F.n ? ' y llevas ' + F.n + ' días ganando al menos ' + $m(F.q) : '') +
      (F.cons ? ' (y tu mejor día no pasa del ' + Math.round(F.cons[0] * 100) + '% de lo ganado' + (P.emb && !P.sinGrande && P.big > 0 ? ': con un día grande de ' + $m(P.big) + ' necesitas ir +' + $m(P.big / F.cons[0]) : '') + ')' : '') +
      ': ahí sacas ' + $m(saca) + (P.montoX || saca >= INF / 10 ? '' : ' o más si ya vas más arriba') + ' (te quedan ' + $m(saca * F.neto) + ').';
    return { X: X, saca: saca, txt: txt };
  }

  /* el plan del ranking en UNA frase con números concretos (HTML) */
  function rkFrase(pol, F) {
    var P = polDeRanking(pol, F), t = primerTrade(F, P);
    var stopTxt = function (sl, TP, room, todo) {
      return '<b>' + $m(sl) + '</b>' + (todo || sl < (P.emb ? P.bigSL : P.slb) - 0.5 ? ' (' + porQue(F, sl, TP, room) + ')' : '');
    };
    if (P.emb) {
      return 'Primer trade (día grande): buscas <b>+' + $m(t.TP) + '</b> con stop de ' + stopTxt(t.SL, t.TP, t.room, true) + '. Si lo ganas, ' +
        (F.n ? 'haces los ' + F.n + ' días mínimos buscando ' + $m(P.tpq) + ' por día' : 'los días que falten buscas ' + $m(P.tpq) + ' por día') +
        ' con ' + txtStopChico(F, P) + ' y retiras el máximo apenas puedas.' + avisoChico(F, P);
    }
    var A = retiroDe(P, F);
    var colchon = F.B && Math.abs(t.TP - (A + F.B)) < 0.5 ? ' = ' + $m(A) + ' + el saldo mínimo de ' + $m(F.B)
      : (F.new2x && Math.abs(t.TP - A / 2) < 0.5 ? ', la mitad, porque la cuenta deja retirar el doble de lo ganado' : '');
    return 'Cada día buscas lo que te falta para poder retirar <b>' + $m(A) + '</b>' +
      (P.K < INF / 10 ? ', pero nunca más de <b>' + $m(P.K) + '</b> por trade' : '') +
      ' (primer trade: <b>+' + $m(t.TP) + '</b>' + colchon + '), con stop de ' + stopTxt(t.SL, t.TP, t.room, P.slb >= INF / 10) + '. ' +
      (F.n ? 'Después haces los ' + F.n + ' días mínimos de ' + $m(P.tpq) + ' con ' + txtStopChico(F, P) + '. ' : '') +
      'Cuando puedes, retiras el máximo.' + (F.n ? avisoChico(F, P) : '');
  }

  function dinero(e, r) {
    var c = costoCuentaM(e), P = e.P;
    var rec = 10 * P * r.media;
    var pag = c ? 10 * c.porEval + 10 * P * c.activ : null;
    return { pasan: 10 * P, pag: pag, rec: rec, gan: pag === null ? null : rec - pag, x: pag ? rec / pag : null,
      cobran: 10 * P * r.p_retiro, quem: 10 - 10 * P * r.p_retiro,
      noPasan: 10 - 10 * P, quemF: 10 * P * (1 - r.p_retiro) };
  }

  /* lotes de CFD para que el stop del trade quede en ~100 puntos (US100: $1 por punto por lote) */
  function lotesPara(sl) { return Math.max(0.01, Math.round(sl / 100 * 100) / 100); }
  function lotesDePlan(F, P) {
    var big = primerTrade(F, P), ch = chicoReal(F, P);
    return { g: lotesPara(big.SL), c: lotesPara(ch.SL) };
  }

  // localStorage (todo con el prefijo rks:)
  function lsGet(k) { try { var v = window.localStorage && localStorage.getItem('rks:' + k); return v ? JSON.parse(v) : null; } catch (e) { return null; } }
  function lsSet(k, v) { try { if (window.localStorage) { if (v === null) localStorage.removeItem('rks:' + k); else localStorage.setItem('rks:' + k, JSON.stringify(v)); } } catch (e) { /* sin espacio o bloqueado */ } }

  /* ================================================================== UI (2-ene-2027, Andrés: simple y clara)
     Solo el plan sugerido del ranking. Arriba: qué se simula; luego: ¿funciona?, ¿coincide con el ranking?,
     cómo se comportó mes a mes (gráfica y tabla). El detalle y la matemática quedan escondidos abajo. */
  window.rkSimulador = function (container, datos, opts) {
    if (!container || !datos) return;
    var uid = 'rks' + Math.random().toString(36).slice(2, 7);
    if (!document.getElementById('rks-css')) {
      var st = document.createElement('style'); st.id = 'rks-css'; st.textContent = CSS; document.head.appendChild(st);
    }
    var dllf = datos.DLL_F || DLL_F;
    var cuentas = datos.cuentas.filter(function (e) { return datos.fondeadas[e.fund] && datos.fondeadas[e.fund].best; })
      .sort(function (a, b) { return nombreCuenta(a).localeCompare(nombreCuenta(b), 'es', { numeric: true }); });
    var porId = {}; cuentas.forEach(function (e) { porId[e.id] = e; });
    var hayCfd = cuentas.some(esCfd);
    var dias = decodeMercado(datos.mercado);
    var hayVentas = !!(dias.length && dias[0].v);
    var arranques = arranquesDe(dias);
    var Fcache = {};
    function getF(fid) { return Fcache[fid] || (Fcache[fid] = prepF(datos.fondeadas[fid], dllf)); }
    var pedida = opts && opts.cuenta && porId[opts.cuenta] ? opts.cuenta : null;   // cuenta pedida desde el ranking (botón Simular)
    var ultimaGuardada = lsGet('cuenta');
    var def = pedida || (ultimaGuardada && porId[ultimaGuardada] ? ultimaGuardada : null) ||
      ['LF_off40_50', 'LF_off50_50', 'LF_on40_50'].filter(function (k) { return porId[k]; })[0] || cuentas[0].id;
    var id = function (x) { return uid + '-' + x; };

    container.innerHTML =
      '<div class="rks">' +
      // ---- 1. la cuenta y su plan
      '<div class="card"><h3>🎯 Simulador de fondeada</h3>' +
      '<div class="note">Elige una cuenta y mira si el plan sugerido funciona en el Nasdaq real y si coincide con el ranking.</div>' +
      '<div class="rks-row" style="margin-top:12px">' +
      '<div class="rks-f"><label for="' + id('q') + '">Buscar cuenta</label><input type="search" id="' + id('q') + '" placeholder="Ej.: lucid flex 50" autocomplete="off"></div>' +
      '<div class="rks-f w2"><label for="' + id('cta') + '">Cuenta (evaluación → fondeada)</label><select id="' + id('cta') + '"></select></div>' +
      '</div><div id="' + id('info') + '" class="note" style="margin-top:10px"></div>' +
      '<details class="rks-fold"><summary>Ver las reglas de esta fondeada</summary><div class="rules" id="' + id('reglas') + '"></div></details>' +
      '<h4>📋 Plan sugerido: así se opera la fondeada</h4>' +
      '<div class="frase" id="' + id('rkTxt') + '"></div><div class="rks-ok" id="' + id('rkPr1') + '"></div><div class="capl" id="' + id('rkAv') + '"></div>' +
      '<div class="rks-tam"><span id="' + id('tamTxt') + '"></span><button type="button" class="btn2 sm" id="' + id('irTam') + '">Cambiar contratos</button></div></div>' +

      // ---- 2. qué simulamos
      '<div class="card"><h3>🧪 Qué simulamos</h3>' +
      '<div class="rks-row"><div class="rks-f"><label for="' + id('nf') + '">Evaluaciones que compras cada mes</label>' +
      '<input type="number" inputmode="numeric" min="1" step="1" id="' + id('nf') + '" value="10"><span class="pts" id="' + id('nfeq') + '"></span></div></div>' +
      '<div class="note" style="margin-top:10px">Periodo</div>' +
      '<div class="seg" role="radiogroup" aria-label="Periodo">' +
      '<button type="button" role="radio" data-per="3" aria-checked="true" class="on">Últimos 3 años</button>' +
      '<button type="button" role="radio" data-per="1" aria-checked="false">Último año</button></div>' +
      '<div class="note" style="margin-top:8px">Dirección de los trades</div>' +
      '<div class="seg" role="radiogroup" aria-label="Dirección del trade">' +
      '<button type="button" role="radio" data-dir="c" aria-checked="true" class="on">Compras</button>' +
      '<button type="button" role="radio" data-dir="v" aria-checked="false"' + (hayVentas ? '' : ' disabled') + '>Ventas</button>' +
      '<button type="button" role="radio" data-dir="a" aria-checked="false"' + (hayVentas ? '' : ' disabled') + '>Al azar (moneda)</button></div>' +
      '<div class="hint">Ojo: de 2023 a 2026 el Nasdaq subió mucho, así que las compras salen mejor que la matemática. Prueba “Ventas” o “Al azar” para ver el otro lado.</div>' +
      '<div class="frase" id="' + id('qs') + '" style="margin-top:12px"></div></div>' +

      // ---- 3. resultado
      '<div class="card"><h3>📊 Resultado</h3><div id="' + id('R') + '">Calculando…</div>' +
      '<details class="rks-fold"><summary>Ver cada tanda de fondeadas (detalle día por día)</summary><div id="' + id('B') + '"></div></details>' +
      '<details class="rks-fold" id="' + id('tamF') + '"><summary>Cambiar contratos</summary><fieldset id="' + id('tamFs') + '"><legend>Tamaño de la posición</legend>' +
      '<div class="hint" style="margin:0 0 8px">La matemática es en dólares: esto solo cambia el mercado real (cuántos puntos son tu objetivo y tu stop).</div>' +
      '<div class="rks-row">' +
      '<div class="rks-f" id="' + id('fcg') + '"><label for="' + id('cg') + '" id="' + id('cgl') + '">Contratos MNQ</label><input type="number" inputmode="numeric" min="1" step="1" id="' + id('cg') + '" value="10"><span class="pts" id="' + id('cgp') + '"></span></div>' +
      '<div class="rks-f" id="' + id('fcc') + '"><label for="' + id('cc') + '" id="' + id('ccl') + '">Contratos MNQ</label><input type="number" inputmode="numeric" min="1" step="1" id="' + id('cc') + '" value="5"><span class="pts" id="' + id('ccp') + '"></span></div>' +
      '</div><div class="hint" id="' + id('uni') + '"></div>' +
      '<button type="button" class="btn2 sm" id="' + id('lotAuto') + '" style="margin-top:8px" hidden>Volver a los lotes automáticos (~100 puntos de stop)</button></fieldset></details>' +
      '<div class="tiempo" id="' + id('tiempo') + '"></div></div>' +

      // ---- 4. la matemática del ranking
      '<div class="card"><details class="rks-fold"><summary>Ver la matemática del ranking (moneda justa, 10,000 simulaciones)</summary><div id="' + id('A') + '"></div></details></div>' +
      '</div>';

    var el = function (x) { return document.getElementById(id(x)); };
    var sel = el('cta'), q = el('q');
    var periodo = 3, dir = 'c', lotesManual = false, cuentaActual = null, sumA = null, ultimoA = null;

    function llenar(filtro) {
      var f = (filtro || '').toLowerCase().split(/\s+/).filter(Boolean);
      var cur = sel.value || def, hay = false, grupos = { fut: '', cfd: '' };
      cuentas.forEach(function (e) {
        var t = (nombreCuenta(e) + ' ' + (e.tam / 1000) + 'k ' + e.id + (esCfd(e) ? ' cfd us100' : '')).toLowerCase();
        if (f.every(function (w) { return t.indexOf(w) >= 0; })) {
          grupos[esCfd(e) ? 'cfd' : 'fut'] += '<option value="' + esc(e.id) + '"' + (e.id === cur ? ' selected' : '') + '>' + esc(nombreCuenta(e)) + (e.directa ? ' (directa)' : '') + (esCfd(e) ? ' · CFD' : '') + '</option>';
          if (e.id === cur) hay = true;
        }
      });
      var html = !hayCfd ? grupos.fut : (grupos.fut ? '<optgroup label="Futuros (MNQ)">' + grupos.fut + '</optgroup>' : '') +
        (grupos.cfd ? '<optgroup label="CFD (lotes de US100)">' + grupos.cfd + '</optgroup>' : '');
      sel.innerHTML = html || '<option value="">(nada coincide)</option>';
      if (!hay && html) sel.selectedIndex = 0;
    }
    function actual() { var e = porId[sel.value]; return e ? { e: e, F: getF(e.fund), b: datos.fondeadas[e.fund].best } : null; }
    function planDe(c) { return polDeRanking(c.b.pol, c.F); }
    function marcar(sel2, on) {
      [].forEach.call(container.querySelectorAll(sel2), function (o) { var si = on(o); o.classList.toggle('on', si); o.setAttribute('aria-checked', si ? 'true' : 'false'); });
    }
    function leer() {
      var g = function (x) { var v = parseFloat(el(x).value); return isFinite(v) && v > 0 ? v : null; };
      var cfd = esCfd(porId[sel.value]);
      var lotes = function (v, d) { return Math.max(0.01, Math.round((v || d) * 100) / 100); };
      return { cGrande: cfd ? lotes(g('cg'), 1) : Math.max(1, Math.round(g('cg') || 10)),
        cChico: cfd ? lotes(g('cc'), 1) : Math.max(1, Math.round(g('cc') || 5)),
        nf: Math.max(1, Math.round(g('nf') || 10)), ppu: cfd ? 1 : 2, dir: dir };
    }
    /* futuros = contratos MNQ ($2/punto), CFD = lotes de US100 ($1/punto por lote, con decimales) */
    var mkActual = 'fut', guardFut = null;
    function tipoContrato(e) {
      var mk = esCfd(e) ? 'cfd' : 'fut';
      if (mk === mkActual) return;
      if (mk === 'cfd') {
        guardFut = { cg: el('cg').value, cc: el('cc').value };
        ['cg', 'cc'].forEach(function (x) { var i = el(x); i.step = '0.01'; i.min = '0.01'; i.setAttribute('inputmode', 'decimal'); });
      } else {
        ['cg', 'cc'].forEach(function (x) { var i = el(x); i.step = '1'; i.min = '1'; i.setAttribute('inputmode', 'numeric'); });
        el('cg').value = guardFut ? guardFut.cg : 10; el('cc').value = guardFut ? guardFut.cc : 5;
      }
      mkActual = mk;
    }
    function ponerLotes(c) { var L = lotesDePlan(c.F, planDe(c)); el('cg').value = L.g; el('cc').value = L.c; }

    function infoCuenta(e, F) {
      var c = costoCuentaM(e);
      var precio = c ? $m(e.precio) + (e.mensual ? '/mes' : '') + (c.activ ? ' + ' + $m(c.activ) + ' activación' : '') : 'sin precio verificado';
      el('info').innerHTML = '<b>' + esc(nombreCuenta(e)) + '</b> · ' + (esCfd(e) ? 'CFD (se opera en lotes de US100) · ' : '') + (e.tam / 1000) + 'K · precio ' + precio +
        (e.directa ? ' · cuenta directa (sin evaluación)' : ' · la pasan ' + f1(10 * e.P) + ' de 10' + (e.dias ? ' (en ~' + f1(e.dias) + ' días)' : '')) +
        '<br>Fondeada: <b>' + esc(F.raw.nom) + '</b>';
      var r = reglasSimples(F), li = function (x) { return '<li>' + esc(x) + '</li>'; };
      el('reglas').innerHTML = '<h4>Reglas de esta fondeada en palabras simples</h4>' +
        '<div class="note" style="margin-top:6px"><b>Cuándo la pierdes</b></div><ul>' + r.pierde.map(li).join('') + '</ul>' +
        '<div class="note" style="margin-top:6px"><b>Qué necesitas para retirar</b></div><ul>' + r.retiro.map(li).join('') + '</ul>' +
        (F.raw.nota ? '<details><summary>Nota completa de la ficha</summary><div class="note">' + esc(F.raw.nota) + '</div></details>' : '');
    }

    /* textos del plan (rápido: antes del cálculo) */
    function refrescar() {
      var c = actual(); if (!c) return;
      if (esCfd(c.e) && !lotesManual) ponerLotes(c);
      var u = leer(), P = planDe(c), t = primerTrade(c.F, P);
      el('rkTxt').innerHTML = rkFrase(c.b.pol, c.F);
      el('rkPr1').innerHTML = primerRetiro(c.F, P).txt;
      el('rkAv').textContent = gmaxAviso(c.F, t.TP);
      el('lotAuto').hidden = !(esCfd(c.e) && lotesManual);
      tamanos(c.e, c.F, u, P);
    }
    function tamanos(e, F, u, P) {
      var cfd = esCfd(e), uni = cfd ? 'Lotes US100' : 'Contratos MNQ', ppu = u.ppu;
      var grande = !P.emb || !P.sinGrande, chico = P.emb || F.n > 0 || !!F.cons;
      var un = function (v) { return cfd ? v + ' lote' + (v === 1 ? '' : 's') : v + ' MNQ'; };
      el('cgl').textContent = uni + (P.emb ? ' · primer trade (día grande)' : ' · trades para llegar al retiro');
      el('ccl').textContent = uni + (P.emb ? ' · los demás días' : (F.n ? ' · días mínimos' : ' · días chicos para cumplir la consistencia'));
      el('fcg').hidden = !grande; el('fcc').hidden = !chico;
      var p2 = function (v, c) { return pts(v / (ppu * c)); };
      if (grande) {
        var t = primerTrade(F, P);
        el('cgp').textContent = (P.emb ? '' : 'Primer trade: ') + 'objetivo ' + $m(t.TP) + ' = ' + p2(t.TP, u.cGrande) + ' puntos · stop ' + $m(t.SL) + ' = ' + p2(t.SL, u.cGrande) + ' puntos';
      }
      if (chico) {
        var ch = chicoReal(F, P);
        el('ccp').textContent = 'objetivo ' + $m(ch.TP) + ' = ' + p2(ch.TP, u.cChico) + ' puntos · stop ' + $m(ch.SL) + ' = ' + p2(ch.SL, u.cChico) + ' puntos' + (ch.despues ? ' (después del día grande)' : '');
      }
      el('uni').textContent = cfd ? '1 lote de US100 = $1 por punto (con decimales, de 0.01 en 0.01).' + (lotesManual ? '' : ' Los lotes se ponen solos para que el stop quede en ~100 puntos; si los cambias, se quedan los tuyos.') : '1 contrato MNQ = $2 por punto.';
      el('tamTxt').textContent = 'Mercado real: ' + (grande ? un(u.cGrande) + (P.emb ? ' en el día grande' : ' en los trades para llegar al retiro') : '') +
        (grande && chico ? ' · ' : '') + (chico ? un(u.cChico) + ' en los días chicos' : '') + '.';
    }

    var kpi = function (k, v, s) { return '<div class="kpi"><div class="k">' + k + '</div><div class="v">' + v + '</div>' + (s ? '<div class="s">' + s + '</div>' : '') + '</div>'; };
    var gan = function (v) { return v === null || v === undefined ? '—' : '<span class="' + (v >= 0 ? 'pos' : 'neg') + '">' + $m(v) + '</span>'; };

    /* ---- la matemática del ranking (escondida abajo) */
    function seccionA(e, F, rU) {
      var d = dinero(e, rU), ev = e.directa ? 'cuentas' : 'evaluaciones';
      sumA = { x: d.x, gan: d.gan, p: rU.p_retiro };
      el('A').innerHTML = '<div class="head">' + (d.x === null
        ? '<div class="l1">Esta cuenta no tiene precio verificado: cada fondeada deja en promedio ' + $m(rU.media) + '.</div>'
        : '<div class="l1">Con el plan sugerido, por cada $1 que pagas recibes <span class="' + (d.x >= 1 ? 'pos' : 'neg') + '">$' + d.x.toFixed(2) + '</span></div>' +
          '<div class="l2">Ganancia neta por cada 10 ' + ev + ': <b>' + gan(d.gan) + '</b> <span class="note">(recibes ' + $m(d.rec) + ' − pagas ' + $m(d.pag) + ')</span></div>') + '</div>' +
        '<div class="kpis">' +
        kpi('Promedio que deja cada fondeada', $m(rU.media), 'si cobra: ' + $m(rU.si_cobra)) +
        kpi('Cobran (de 10 fondeadas)', f1(10 * rU.p_retiro), '') +
        (e.directa ? '' : kpi('No pasan la evaluación (de 10)', f1(d.noPasan), 'dato del ranking')) +
        kpi('Pasan pero se queman sin cobrar (de 10 ' + ev + ')', f1(d.quemF), '') +
        kpi('Retiros por fondeada', f1(rU.retiros), 'máximo de la cuenta: ' + F.maxN) +
        '</div><div class="hint">Cada trade gana con probabilidad stop ÷ (stop + objetivo), 1 trade por día, hasta 250 días. ' +
        'Es el mismo cálculo del ranking, con otras simulaciones al azar: puede cambiar unos centavos por cada $1.</div>';
    }

    /* ---- gráfica: barras = neto de cada mes, línea = acumulado (mismo eje, todo en $) */
    function kfmt(v) { var a = Math.abs(v), s = v < 0 ? '−' : ''; return s + '$' + (a >= 1000 ? (Math.round(a / 100) / 10).toLocaleString('en-US') + 'K' : Math.round(a)); }
    function pasoLindo(x) { if (!(x > 0)) return 1; var p = Math.pow(10, Math.floor(Math.log(x) / Math.LN10)), f = x / p; return (f <= 1 ? 1 : f <= 2 ? 2 : f <= 5 ? 5 : 10) * p; }
    function grafico(M) {
      var W = 720, H = 270, L = 58, R = 10, T = 12, B = 30, pw = W - L - R, ph = H - T - B, n = M.length;
      var vals = [0]; M.forEach(function (m) { vals.push(m.neto, m.acum); });
      var mn = Math.min.apply(null, vals), mx = Math.max.apply(null, vals);
      var paso = pasoLindo((mx - mn || 1) / 4), lo = Math.floor(mn / paso) * paso, hi = Math.ceil(mx / paso) * paso;
      if (hi === lo) hi = lo + paso;
      var y = function (v) { return T + ph * (hi - v) / (hi - lo); }, bw = pw / n, s = '';
      for (var t = lo; t <= hi + 1e-6; t += paso) {
        s += '<line x1="' + L + '" x2="' + (W - R) + '" y1="' + y(t).toFixed(1) + '" y2="' + y(t).toFixed(1) + '" style="stroke:var(--line);stroke-width:' + (Math.abs(t) < 1e-6 ? 1.6 : 1) + '"/>' +
          '<text x="' + (L - 6) + '" y="' + (y(t) + 4).toFixed(1) + '" text-anchor="end" style="font-size:11px;fill:var(--muted)">' + kfmt(t) + '</text>';
      }
      var cada = Math.max(1, Math.ceil(n / 12)), pth = '';
      M.forEach(function (m, i) {
        var x = L + i * bw, y0 = y(0), y1 = y(m.neto), w = Math.max(1, bw * 0.62), cx = x + bw / 2;
        s += '<rect x="' + (x + bw * 0.19).toFixed(1) + '" y="' + Math.min(y0, y1).toFixed(1) + '" width="' + w.toFixed(1) + '" height="' + Math.max(1, Math.abs(y1 - y0)).toFixed(1) + '" rx="2" style="fill:' + (m.neto >= 0 ? 'var(--accent)' : 'var(--red-ink,#ff8f80)') + '"/>';
        pth += (i ? 'L' : 'M') + cx.toFixed(1) + ' ' + y(m.acum).toFixed(1);
        if (i % cada === 0) s += '<text x="' + cx.toFixed(1) + '" y="' + (H - 10) + '" text-anchor="middle" style="font-size:11px;fill:var(--muted)">' + MESES[+m.ym.slice(5, 7) - 1] + ' ' + m.ym.slice(2, 4) + '</text>';
      });
      s += '<path d="' + pth + '" style="fill:none;stroke:var(--amber,#f0b429);stroke-width:2.2"/>';
      M.forEach(function (m, i) {
        var cx = L + i * bw + bw / 2;
        s += '<circle cx="' + cx.toFixed(1) + '" cy="' + y(m.acum).toFixed(1) + '" r="3" style="fill:var(--amber,#f0b429);stroke:var(--card);stroke-width:1.5"/>' +
          '<rect x="' + (L + i * bw).toFixed(1) + '" y="' + T + '" width="' + bw.toFixed(1) + '" height="' + ph + '" style="fill:transparent"><title>' + mesTxt(m.ym) +
          '\nInvertiste: ' + $m(m.inv) + '\nCobraste: ' + $m(m.cob) + '\nNeto del mes: ' + $m(m.neto) + '\nAcumulado: ' + $m(m.acum) + '</title></rect>';
      });
      return '<div class="ley"><span><i style="background:var(--accent)"></i>Neto del mes (ganaste)</span><span><i style="background:var(--red-ink,#ff8f80)"></i>Neto del mes (perdiste)</span>' +
        '<span><i style="background:var(--amber,#f0b429);height:3px;vertical-align:3px"></i>Acumulado (lo que llevas ganado o perdido)</span></div>' +
        '<div class="graf"><svg viewBox="0 0 ' + W + ' ' + H + '" role="img" aria-label="Neto de cada mes y acumulado">' + s + '</svg></div>' +
        '<div class="hint">Pasa el dedo o el mouse por un mes para ver sus números.</div>';
    }

    /* ---- límites de la firma (cuántas compras al mes, evaluaciones activas y fondeadas a la vez) */
    function avisosLimite(e, u, Lr) {
      var av = [], lt = e.lim || {};
      if (lt.compras && u.nf > lt.compras) av.push('La firma deja comprar máximo <b>' + lt.compras + '</b> de estas evaluaciones al mes y aquí compras <b>' + u.nf + '</b>.');
      if (lt.evals && u.nf > lt.evals) av.push('La firma deja tener máximo <b>' + lt.evals + '</b> evaluaciones activas a la vez y aquí compras <b>' + u.nf + '</b> de una vez.');
      var maxT = 0; Lr.tandas.forEach(function (t) { if (t.n > maxT) maxT = t.n; });
      if (lt.fondmes && maxT > lt.fondmes) av.push('Un mes te dan <b>' + maxT + '</b> fondeadas nuevas y la firma entrega máximo <b>' + lt.fondmes + '</b> al mes.');
      if (lt.fond && Lr.maxVivas > lt.fond) av.push('Llegaste a tener <b>' + Lr.maxVivas + '</b> fondeadas vivas a la vez (' + fechaTxt(Lr.maxVivasF) + ') y la firma deja máximo <b>' + lt.fond + '</b>.');
      var fit = e.nfit > 0 ? ' Con <b>' + e.nfit + '</b> evaluaciones al mes sí cabe.' : (e.nfit === 0 ? ' Ni con 1 evaluación al mes cabe todo el tiempo.' : '');
      return av.length ? '<div class="rks-aviso">⚠️ <b>Ojo con los límites de la firma:</b> ' + av.join(' ') + (lt.txt ? ' <span class="note">(' + esc(lt.txt) + ')</span>' : '') +
        ' En la vida real no podrías hacerlo así: baja las evaluaciones por mes.' + (u.nf > (e.nfit || 0) ? fit : '') + '</div>' : '';
    }

    /* ---- mercado real: el lote mensual encadenado */
    function seccionB(e, F, u) {
      var c = actual(), P = planDe(c);
      var lista = periodo === 3 ? arranques.slice(-36) : arranques.slice(-12);
      var Lr = loteMensual(e, F, P, dias, lista, u.nf, u.cGrande, u.cChico, u.ppu, u.dir, true);
      pintarClaro(e, F, u, Lr);
      pintarTandas(e, F, u, P, Lr);
    }
    function pintarClaro(e, F, u, Lr) {
      var nom = esc(nombreCuenta(e)), ev = e.directa ? 'cuentas' : 'evaluaciones', M = Lr.meses, n = Lr.n, t0 = Lr.tandas;
      var NFt = f1(Lr.NF).replace(/\.0$/, '');
      var dTxt = u.dir === 'c' ? 'comprando' : (u.dir === 'v' ? 'vendiendo' : 'comprando o vendiendo al azar (una moneda por día)');
      el('qs').innerHTML = 'Cada mes compras <b>' + u.nf + ' ' + ev + '</b> de <b>' + nom + '</b>' +
        (Lr.costoMes === null ? ' (sin precio verificado)' : ' = <b>' + $m(Lr.costoMes) + ' al mes</b>' + (Lr.c && Lr.c.activ ? ' (con las activaciones)' : '')) + '. ' +
        (e.directa ? '' : 'De esas pasan en promedio <b>' + NFt + '</b> (dato del ranking: ' + f1(10 * e.P) + ' de 10; unos meses pasan más y otros menos) y la fondeada arranca unos <b>' + Lr.dEval + ' días</b> después. ') +
        'Las fondeadas se operan con el <b>plan sugerido</b> en el Nasdaq real, ' + dTxt + ', <b>encadenadas</b>: a las 9:30 de NY entra la primera y cada una entra donde salió la anterior, en la misma dirección. ' +
        'Compras durante <b>' + n + ' meses</b> (' + mesTxt(t0[0].ym) + ' a ' + mesTxt(t0[n - 1].ym) + ') y se cuentan los retiros hasta ' + fechaTxt(dias[dias.length - 1].f) + '.' +
        (e.nrec > 0 ? '<div class="hint">' + e.nrec + ' ' + ev + ' es el lote con el que el ranking dice que recuperas la inversión (90%). Puedes cambiar el número arriba.</div>' : '');
      el('nfeq').textContent = Lr.costoMes === null ? '' : '= ' + $m(Lr.costoMes) + ' al mes';
      var lim = avisosLimite(e, u, Lr);
      if (Lr.costoMes === null) { el('R').innerHTML = lim + '<div class="verd">Esta cuenta no tiene precio verificado: no se puede saber si recuperas la inversión.</div>' + grafico(M); return; }
      var neto = Lr.neto, ok = neto > 0;
      var v = '<div class="verd ' + (ok ? 'ok' : 'mal') + '">' + (ok ? '✅ Sí funciona: ' : '❌ No funciona: ') +
        'en ' + n + ' meses habrías ' + (ok ? 'ganado' : 'perdido') + ' <b>' + $m(Math.abs(neto)) + '</b> (' + gan(neto / n) + ' por mes en promedio). ' +
        (Lr.recK >= 0 ? 'Recuperaste lo invertido en el <b>mes ' + (Lr.recK + 1) + '</b> (' + mesTxt(M[Lr.recK].ym) + ').' : 'Nunca recuperaste lo invertido.') + '</div>';
      var cmp = '';
      if (sumA && sumA.x !== null && Lr.x !== null) {
        var dif = sumA.x > 0 ? Lr.x / sumA.x - 1 : 0, ad = Math.abs(dif);
        var fr = ad <= 0.2 ? '🟢 <b>Coincide con el ranking</b> (diferencia de ' + Math.round(100 * ad) + '%).'
          : (dif > 0 ? '🔵 <b>En el Nasdaq real salió mejor que el ranking</b> (' + Math.round(100 * ad) + '% más por cada $1).'
            : '🟠 <b>En el Nasdaq real salió peor que el ranking</b> (' + Math.round(100 * ad) + '% menos por cada $1).');
        cmp = '<h4>¿Coincide con el ranking?</h4><div class="frase">' + fr + (u.dir === 'c' && dif > 0.2 ? ' <span class="note">Ojo: comprando, el Nasdaq que subió mucho ayuda. Prueba “Al azar”.</span>' : '') + '</div>' +
          '<div class="table-wrap"><table class="rks-media"><tr><th></th><th class="n">Ranking (matemática)</th><th class="n">Nasdaq real</th></tr>' +
          '<tr><td>Por cada $1 que pagas, recibes</td><td class="n">$' + sumA.x.toFixed(2) + '</td><td class="n"><b>$' + Lr.x.toFixed(2) + '</b></td></tr>' +
          '<tr><td>Ganancia neta por cada 10 ' + ev + '</td><td class="n">' + gan(sumA.gan) + '</td><td class="n"><b>' + gan(10 * neto / (u.nf * n)) + '</b></td></tr>' +
          '<tr><td>Fondeadas que cobran al menos 1 retiro (de 10)</td><td class="n">' + f1(10 * sumA.p) + '</td><td class="n"><b>' + (Lr.pCob === null ? '—' : f1(10 * Lr.pCob)) + '</b></td></tr>' +
          '</table></div>';
      }
      var kp = '<div class="kpis">' +
        kpi('Invertiste en total', '<span class="neg">' + $m(Lr.inv) + '</span>', $m(Lr.costoMes) + ' al mes × ' + n + ' meses') +
        kpi('Cobraste en total', '<span class="pos">' + $m(Lr.tot) + '</span>', 'retiros ya con el split') +
        kpi('Ganancia neta', gan(neto), gan(neto / n) + ' por mes') +
        kpi('Lo máximo que pusiste de tu bolsillo', $m(-Lr.minA), 'el peor momento, antes de que los retiros pagaran las compras') +
        kpi('Meses en que ganaste', Lr.pos + ' de ' + M.length, 'cobraste más de lo que pagaste ese mes') +
        kpi('Fondeadas vivas a la vez (máximo)', String(Lr.maxVivas), e.lim && e.lim.fond ? 'la firma deja ' + e.lim.fond : '') +
        '</div>';
      var tb = '<h4>Mes por mes</h4><div class="table-wrap"><table class="rks-media"><tr><th>Mes</th><th class="n">Invertiste</th><th class="n">Cobraste</th><th class="n">Neto del mes</th><th class="n">Acumulado</th></tr>' +
        M.map(function (m) { return '<tr><td>' + mesTxt(m.ym) + '</td><td class="n">' + $m(m.inv) + '</td><td class="n">' + $m(m.cob) + '</td><td class="n">' + gan(m.neto) + '</td><td class="n"><b>' + gan(m.acum) + '</b></td></tr>'; }).join('') +
        '</table></div><div class="hint">Las cuentas que siguen vivas al final de los datos todavía podrían cobrar más: eso no se cuenta.</div>';
      el('R').innerHTML = lim + v + kp + '<h4>Cómo se comportó en el tiempo</h4>' + grafico(M) + cmp + tb;
    }
    function pintarTandas(e, F, u, P, Lr) {
      var gm = F.gmax, cfd = esCfd(e), grande = P.emb && !P.sinGrande, filasB = [];
      var h = '<div class="note" style="margin-top:12px">Cada fila es lo que compraste un mes: cuántas fondeadas salieron, cuántas cobraron y cuánto dejaron (aunque vivan varios meses). ' +
        (gm ? esc(gmaxTxt(F)) + (gm.tipo === 'cierra' ? ' Aquí se toma el pago y la cuenta termina.' : (gm.tipo === 'tope' ? ' Aquí el día se recorta a ' + $m(gm.v) + '.' : ' Aquí solo se marca ese día.')) : '') + '</div>' +
        '<div class="table-wrap"><table class="rks-ancha"><tr><th>Compraste en</th><th class="n">Fondeadas</th><th class="n">Cobraron</th><th class="n">Retiros</th><th class="n">Recibido</th><th class="n">Neto de la tanda</th><th>Cómo terminaron</th></tr>';
      Lr.tandas.forEach(function (t) {
        var cnt = { quemada: 0, 'sigue viva': 0, 'terminó': 0, cerrada: 0 };
        t.cuentas.forEach(function (r) { cnt[r.estado]++; });
        var est = [];
        if (cnt.quemada) est.push('<span class="tag q">' + cnt.quemada + ' quemada' + (cnt.quemada > 1 ? 's' : '') + '</span>');
        if (cnt['sigue viva']) est.push('<span class="tag v">' + cnt['sigue viva'] + ' viva' + (cnt['sigue viva'] > 1 ? 's' : '') + '</span>');
        if (cnt['terminó']) est.push('<span class="tag ok">' + cnt['terminó'] + ' con el máx. de retiros</span>');
        if (cnt.cerrada) est.push('<span class="tag ok">' + cnt.cerrada + ' cerrada' + (cnt.cerrada > 1 ? 's' : '') + ' por el día máximo</span>');
        var det = '';
        if (t.cuentas.length) {
          var r = t.cuentas[0];
          det = ' <details><summary>ver la 1.ª</summary><div class="note">' +
            (grande ? (r.hinch ? 'Día grande ganado el ' + fechaTxt(r.hinchFecha) + '. ' : 'No ganó el día grande. ') : '') +
            (r.pagos.length ? 'Retiros: ' + r.pagos.map(function (p) { return fechaTxt(p.f) + ' ' + $m(p.bruto) + (p.cierre ? ' (pago por cerrar la cuenta)' : ' (te quedan ' + $m(p.neto) + ')'); }).join(' · ') : 'Sin retiros.') +
            ' Arrancó el ' + fechaTxt(r.inicio) + ' y terminó el ' + fechaTxt(r.fin) + ' con saldo ' + (r.saldo >= 0 ? '+' : '') + $m(r.saldo) + ' sobre el inicial. ' + r.trades + ' trades.' +
            '</div><div data-dia="' + filasB.length + '"></div></details>';
          filasB.push(r);
        }
        var netoT = Lr.costoMes === null ? null : t.rec - Lr.costoMes;
        h += '<tr><td>' + mesTxt(t.ym) + '</td><td class="n">' + t.n + '</td><td class="n">' + t.cob + '</td><td class="n">' + t.npay + '</td><td class="n">' + $m(t.rec) + '</td><td class="n">' + gan(netoT) +
          '</td><td>' + (t.n ? est.join(' ') : '<span class="note">no pasó ninguna ese mes</span>') + det + '</td></tr>';
      });
      h += '</table></div><details style="margin-top:6px"><summary>Cómo se simula el mercado real</summary><div class="note">' +
        '<b>Encadenado:</b> todas las fondeadas vivas operan el mismo día, una detrás de otra y en la misma dirección. La primera entra a las 9:30 de NY; ' +
        'cuando toca su objetivo o su stop, la siguiente entra en ese mismo precio. Si una llega al cierre de las 16:00 sin salir, las que faltan no operan ese día. ' +
        'La evaluación no se simula en el mercado: pasan las que dice el ranking (en promedio), repartidas en cuentas enteras mes a mes. ' +
        'Cada trade sale en el objetivo, en el stop, en el piso del drawdown (en las intradía, con el pico real del trade) o al cierre. ' +
        (u.dir === 'v' ? 'Ventas: el mismo camino del precio visto al revés (gana si baja). ' : (u.dir === 'a' ? 'Al azar: cada día se tira una moneda (la misma para toda la cadena) para comprar o vender. ' : '')) +
        (cfd ? 'Cuenta CFD operada en el US100, simulado con el NQ de 1 minuto (el US100 sigue al Nasdaq 100; puede haber pequeñas diferencias de precio, spread y horario); 1 lote = $1 por punto. '
          : 'NQ de 1 minuto convertido a MNQ ($2 por punto por contrato). ') +
        'Sin comisiones ni deslizamiento. Dentro de cada vela de 1 minuto se supone apertura → mínimo → máximo → cierre si la vela sube, y apertura → máximo → mínimo → cierre si baja. ' +
        'El día del retiro no se opera (igual que la matemática).' + (grande ? ' Si el día grande cierra a las 16:00 sin tocar objetivo ni stop, al día siguiente se sigue buscando llegar a +' + $m(P.big) + '.' : '') + '</div></details>';
      el('B').innerHTML = h;
      el('B')._filas = filasB; el('B')._uni = cfd ? ' lotes US100' : ' MNQ'; el('B')._gm = gm;
    }

    // detalle día por día: se dibuja solo al abrir "ver" (para no cargar el teléfono)
    el('B').addEventListener('toggle', function (ev) {
      var d = ev.target; if (!d.open) return;
      var box = d.querySelector('[data-dia]'); if (!box || box.childNodes.length) return;
      var r = el('B')._filas[+box.getAttribute('data-dia')], gm = el('B')._gm;
      box.innerHTML = '<div class="table-wrap" style="max-height:60vh;overflow:auto"><table class="rks-media"><tr><th>Día</th><th>Qué pasó</th><th class="n">Resultado</th><th class="n">Saldo</th></tr>' +
        r.lineas.map(function (l) {
          var q2 = l.r === 0 ? 'Retiro de ' + $m(l.pago) : (l.r === 1 ? 'Espera (sin operar)' :
            (l.t.build ? 'Día grande' : 'Día chico') + (l.t.venta ? ' (venta)' : '') + ' ' + l.t.con + (el('B')._uni || ' MNQ') + ' · TP ' + $m(l.t.TP) + ' / SL ' + $m(l.t.SL) + ' → ' +
            (l.t.tipo === 'tp' ? 'objetivo' : (l.t.tipo === 'sl' ? (l.vivo ? 'stop' : 'stop / piso: quemada') : (l.vivo ? 'cierre 16:00' : 'cierre: quemada'))) +
            (l.t.gm === 'tope' && gm ? ' (recortado a la ganancia máxima del día, ' + $m(gm.v) + ')' : '') +
            (l.t.gm === 'cierra' && gm ? ' → día de ' + $m(gm.v) + ' o más: la cuenta se cierra y cobras ' + $m(gm.pago) : '') +
            (l.t.gm === 'live' && gm ? ' (en la firma, este día pasa la cuenta a Live)' : ''));
          return '<tr><td>' + fechaTxt(l.f) + '</td><td>' + q2 + '</td><td class="n">' + (l.r === 2 ? gan(l.t.pnl) : '') + '</td><td class="n">' + $m(l.p) + '</td></tr>';
        }).join('') + '</table></div>';
    }, true);

    function calcular() {
      var c = actual(); if (!c) return;
      var u = leer(), t0 = performance.now();
      if (!ultimoA || ultimoA !== c.e.id) {
        seccionA(c.e, c.F, runMath(c.F, planDe(c), 10000, 250, 7));
        ultimoA = c.e.id;
      }
      seccionB(c.e, c.F, u);
      el('tiempo').textContent = 'Calculado en ' + Math.round(performance.now() - t0) + ' ms.';
    }
    var tm = null;
    function pronto() { refrescar(); clearTimeout(tm); tm = setTimeout(calcular, 300); }
    function cambioCuenta() {
      var c = actual(); if (!c) return;
      if (c.e.id === cuentaActual) { pronto(); return; }      // misma cuenta (p. ej. al escribir en el buscador)
      cuentaActual = c.e.id; lotesManual = false;
      tipoContrato(c.e); infoCuenta(c.e, c.F);
      el('nf').value = c.e.nrec > 0 ? c.e.nrec : 10;           // el lote del ranking para recuperar la inversión (90%)
      lsSet('cuenta', c.e.id);
      pronto();
    }
    q.addEventListener('input', function () { llenar(q.value); cambioCuenta(); });
    sel.addEventListener('change', cambioCuenta);
    ['cg', 'cc'].forEach(function (x) {
      el(x).addEventListener('input', function () { lotesManual = true; pronto(); });
      el(x).addEventListener('change', function () { var u = leer(); el(x).value = x === 'cg' ? u.cGrande : u.cChico; lotesManual = true; pronto(); });
    });
    el('nf').addEventListener('input', pronto); el('nf').addEventListener('change', pronto);
    el('lotAuto').addEventListener('click', function () { lotesManual = false; pronto(); });
    el('irTam').addEventListener('click', function () {
      el('tamF').open = true;
      var fs = el('tamFs'); if (fs.scrollIntoView) fs.scrollIntoView({ behavior: 'smooth', block: 'center' });
    });
    [].forEach.call(container.querySelectorAll('[data-per]'), function (b) {
      b.addEventListener('click', function () { periodo = +b.getAttribute('data-per'); marcar('[data-per]', function (o) { return o === b; }); calcular(); });
    });
    [].forEach.call(container.querySelectorAll('[data-dir]'), function (b) {
      b.addEventListener('click', function () { if (b.disabled) return; dir = b.getAttribute('data-dir'); marcar('[data-dir]', function (o) { return o === b; }); calcular(); });
    });

    llenar('');
    sel.value = def;
    var c0 = actual();
    if (c0) {
      cuentaActual = c0.e.id;
      tipoContrato(c0.e); infoCuenta(c0.e, c0.F);
      el('nf').value = c0.e.nrec > 0 ? c0.e.nrec : 10;
      if (!pedida) lsSet('cuenta', c0.e.id);
      refrescar(); calcular();
    }
  };

  // para pruebas y para la columna del ranking (node)
  window.rkSimulador.motor = { dia: dia, tradeMate: tradeMate, nuevaCuenta: nuevaCuenta, prepF: prepF, polDeRanking: polDeRanking, runMath: runMath,
    decodeMercado: decodeMercado, salidaDia: salidaDia, runMercado: runMercado, runLote: runLote, loteMensual: loteMensual, arranquesDe: arranquesDe,
    dinero: dinero, costoCuenta: costoCuentaM, primerTrade: primerTrade, chicoReal: chicoReal, primerRetiro: primerRetiro, lotesDePlan: lotesDePlan };
})();
