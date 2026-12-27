/* Simulador de fondeada (26-dic-2026).
   window.rkSimulador(container, datos, {cuenta: id})  -> dibuja todo dentro de container (cuenta opcional).
   datos = sim_datos.json (lo genera privado/investigacion_ftmo/F27_RANKING_COMPLETO/simulador_datos.py).

   Motor: copia fiel de motor.sim_funded (F27, Python) cuenta por cuenta, con dos cambios que pide el plan del usuario:
   - el objetivo de los dias chicos lo pone el usuario (en el motor es max(q, 100));
   - el stop del dia grande lo pone el usuario (en el motor es todo el margen);
   - retiro "lo minimo apenas se pueda" (saca el retiro minimo) o "el maximo permitido" (como el motor).
   Mercado real: NQ 1 minuto, compra a las 9:30 ET, sale en objetivo, stop, piso del drawdown o al cierre (16:00). */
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
      reset: !!f.reset_tras_retiro, ttot: f.tope_total || INF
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
  // plan del usuario
  function polUsuario(u, F) {
    return {
      A: 500 * (F.raw.tam || 50000) / 50000, sig: u.slChico, slb: INF, K: INF, emb: true, big: u.grande ? u.tpGrande : 0,
      bigSL: u.slGrande, tpq: u.tpChico, modoMin: u.retiro === 'min', sinGrande: !u.grande
    };
  }

  function nuevaCuenta(s) {
    s = s || {};
    s.p = 0; s.hw = 0; s.locked = false; s.ffix = 0; s.alive = true; s.done = false; s.npay = 0; s.rec = 0; s.cs = 0;
    s.best = 0; s.wd = 0; s.dsp = 0; s.bigdone = false; s.maxpay = 0; s.paid = 0; s.base0 = 0; s.hinch = false;
    s.ultimo = null;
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
    var Aeff = P.emb ? F.minpay : Math.max(Math.min(P.A, capk), F.minpay);
    var base = s.wd >= F.n && cyc >= F.cmin[k] - 1e-9 && s.p >= F.minprofit && cyc > 0;
    if (base && F.cons) base = s.best <= F.cons[k] * cyc + 1e-9;
    if (base) base = (amt >= Aeff - 1e-9) || (left <= Aeff && amt >= left - 1e-9 && amt > 0);
    var elig = base && s.dsp >= F.freq[k];
    if (elig) {
      var X = P.modoMin ? Math.min(amt, Aeff) : amt;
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
  function decodeMercado(mk) {
    var dias = [];
    var base = mk.base;
    for (var i = 0; i < mk.dias.length; i++) {
      var e = mk.dias[i];
      var toks = e[2].split(',');
      var r = new Int32Array(toks.length);
      r[0] = -parseInt(toks[0], 36);
      var M = 0;
      for (var j = 1; j < toks.length; j += 2) {
        M += parseInt(toks[j], 36);
        r[j] = M; r[j + 1] = M - parseInt(toks[j + 1], 36);
      }
      var dt = new Date((base + e[0]) * 86400000);
      var iso = dt.toISOString().slice(0, 10);
      dias.push({ f: iso, ym: iso.slice(0, 7), r: r, c: parseInt(e[1], 36), fin: e[3] || 959 });
    }
    return dias;
  }

  /* resultado de una compra a las 9:30 en el dia dd: TP y barrera de abajo en $; k = $ por cuarto de punto.
     barrera(M$) -> nivel en $ (x <= nivel = sale). Devuelve tipo 'tp' | 'sl' | 'cierre', pnl y pico ($). */
  function salidaDia(dd, TP, k, barrera, out) {
    var r = dd.r, nseg = (r.length + 1) >> 1, M = 0;
    for (var sg = 0; sg < nseg; sg++) {
      if (sg > 0) {
        M = r[2 * sg - 1] * k;
        if (M >= TP - 1e-9) { out.tipo = 'tp'; out.pnl = TP; out.pico = TP; return out; }
      }
      var L = barrera(M);
      if (r[2 * sg] * k <= L + 1e-9) { out.tipo = 'sl'; out.pnl = L; out.pico = M; return out; }
    }
    out.tipo = 'cierre'; out.pnl = dd.c * k; out.pico = M; return out;
  }

  function tradeMercado(F, P, s, TP, SL, room, floor, build, ctx) {
    var dd = ctx.dias[ctx.i];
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
      }, o);
      if (o.tipo !== 'sl') hit = false;
    } else {
      salidaDia(dd, TP, k, function () { return -SL; }, o);
    }
    var pnl = o.pnl;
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
    ctx.ult = { tipo: o.tipo, pnl: pnl, build: build, TP: TP, SL: SL, con: con };
  }

  /* una cuenta que arranca el dia i0 y sigue hasta quemarse, terminar o acabar los datos.
     ppu = $ por punto por contrato/lote (2 = MNQ, por defecto; 1 = lote de CFD US100). */
  function runMercado(F, P, dias, i0, cGrande, cChico, conDetalle, ppu) {
    var s = nuevaCuenta({});
    if (P.sinGrande) s.bigdone = true;
    var ctx = { dias: dias, i: i0, cGrande: cGrande, cChico: cChico, out: {}, ppu: ppu || 2 };
    var pagos = [], trades = 0, i = i0, hinchFecha = null, lineas = conDetalle ? [] : null;
    for (; i < dias.length; i++) {
      if (!s.alive || s.done) break;
      ctx.i = i; ctx.ult = null;
      var npay0 = s.npay, h0 = s.hinch;
      var r = dia(F, P, s, tradeMercado, ctx);
      if (r === 0) pagos.push({ f: dias[i].f, bruto: s.ultimo, neto: s.ultimo * F.neto });
      if (r === 2) trades++;
      if (s.hinch && !h0) hinchFecha = dias[i].f;
      if (lineas) lineas.push({ f: dias[i].f, r: r, t: ctx.ult, p: s.p, pago: r === 0 ? s.ultimo : null, vivo: s.alive });
    }
    var estado = !s.alive ? 'quemada' : (s.done ? 'terminó' : 'sigue viva');
    return { rec: s.rec, npay: s.npay, pagos: pagos, dias: i - i0, trades: trades, estado: estado,
      hinch: s.hinch, hinchFecha: hinchFecha, fin: dias[Math.min(i, dias.length) - 1].f, saldo: s.p, lineas: lineas };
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
    '.rks .capl:empty{display:none}' +
    '.rks .rks-row{display:flex;flex-wrap:wrap;gap:12px;align-items:flex-start}' +
    '.rks .rks-f{display:flex;flex-direction:column;gap:4px;min-width:0;flex:1 1 180px}' +
    '.rks .rks-f.w2{flex:2 1 280px}' +
    '.rks label{font-size:12.5px;color:var(--muted)}' +
    '.rks input[type=number],.rks input[type=search],.rks select{font:inherit;font-size:15px;min-height:40px;padding:7px 10px;border:1px solid var(--line2);border-radius:10px;background:var(--card2);color:var(--ink);width:100%;min-width:0}' +
    '.rks input:focus,.rks select:focus{outline:none;border-color:var(--accent);box-shadow:0 0 0 3px var(--accent-bg)}' +
    '.rks input[type=range]{width:100%;min-height:32px;margin:2px 0;accent-color:var(--accent)}' +
    '.rks fieldset{border:1px solid var(--line);border-radius:12px;padding:10px 12px 12px;margin:12px 0 0;min-width:0}' +
    '.rks legend{font-weight:600;font-size:14px;padding:0 6px;color:var(--ink)}' +
    '.rks .pts{font-size:12px;color:var(--faint,var(--muted))}' +
    '.rks .seg{display:flex;flex-wrap:wrap;gap:6px}' +
    '.rks .seg button,.rks .btn2{font:inherit;font-size:13.5px;min-height:36px;padding:6px 14px;border-radius:999px;border:1px solid var(--line2);background:var(--card2);color:var(--ink);cursor:pointer}' +
    '.rks .seg button.on{background:var(--accent-bg);border-color:var(--accent);font-weight:600}' +
    '.rks .btn2.sm{font-size:12.5px;min-height:30px;padding:4px 12px}' +
    // reglas en palabras simples
    '.rks .rules{background:var(--card2);border:1px solid var(--line);border-radius:12px;padding:10px 14px 12px;margin-top:12px}' +
    '.rks .rules h4{margin:0 0 2px;font-size:14px;color:var(--ink);font-weight:600}' +
    '.rks .rules ul{margin:2px 0 0 18px;padding:0}.rks .rules li{margin:3px 0;font-size:13.5px;line-height:1.45}' +
    // botones grandes para elegir el plan
    '.rks .choice{display:flex;flex-wrap:wrap;gap:10px}' +
    '.rks .choice button{flex:1 1 200px;text-align:left;font:inherit;padding:12px 14px;border-radius:12px;border:1px solid var(--line2);background:var(--card2);color:var(--ink);cursor:pointer;min-height:60px}' +
    '.rks .choice button b{display:block;font-size:15px}' +
    '.rks .choice button span{display:block;font-size:12.5px;color:var(--muted);margin-top:3px;font-weight:400}' +
    '.rks .choice button.on{border-color:var(--accent);background:var(--accent-bg)}' +
    '.rks .choice button.on b::before{content:"● ";color:var(--accent)}' +
    '.rks .choice button:disabled{opacity:.45;cursor:not-allowed}' +
    '.rks .rks-panel{margin-top:14px}' +
    '.rks .frase{font-size:15px;line-height:1.55;background:var(--card2);border:1px solid var(--line);border-radius:12px;padding:10px 14px}' +
    '.rks .frase+.frase{margin-top:8px}' +
    '.rks .barra{margin-top:14px}' +
    '.rks .barra .tit{display:flex;flex-wrap:wrap;justify-content:space-between;gap:4px 12px;font-size:13.5px;color:var(--ink);margin-bottom:4px}' +
    '.rks .barra .tit b{font-size:15px}' +
    // pasos de "mi propio plan"
    '.rks .step{border:1px solid var(--line);border-radius:12px;padding:12px;margin-top:10px}' +
    '.rks .step h4{margin:0 0 10px;font-size:14.5px;display:flex;gap:8px;align-items:flex-start;line-height:1.35}' +
    '.rks .step .num{display:inline-flex;width:22px;height:22px;border-radius:50%;background:var(--card2);border:1px solid var(--line2);align-items:center;justify-content:center;font-size:12px;flex:none}' +
    '.rks .sw{display:inline-flex;align-items:center;gap:10px;min-height:36px;font-size:14px;color:var(--ink);cursor:pointer;position:relative}' +
    '.rks .sw input{position:absolute;opacity:0;width:1px;height:1px}' +
    '.rks .sw .tr{width:44px;height:26px;border-radius:13px;background:var(--line2);position:relative;flex:none;transition:background .15s}' +
    '.rks .sw .tr::after{content:"";position:absolute;top:3px;left:3px;width:20px;height:20px;border-radius:50%;background:#fff;transition:left .15s}' +
    '.rks .sw input:checked+.tr{background:var(--accent)}' +
    '.rks .sw input:checked+.tr::after{left:21px}' +
    '.rks .sw input:focus-visible+.tr{box-shadow:0 0 0 3px var(--accent-bg)}' +
    '.rks .g1{margin-top:10px}' +
    // resultados
    '.rks .head{background:var(--card2);border:1px solid var(--line);border-radius:12px;padding:12px 14px;margin-top:4px}' +
    '.rks .head .l1{font-size:18px;line-height:1.4;font-weight:600}' +
    '.rks .head .l2{font-size:15px;line-height:1.4;margin-top:6px}' +
    '.rks .kpis{display:flex;flex-wrap:wrap;gap:10px;margin-top:10px}' +
    '.rks .kpi{flex:1 1 160px;min-width:0;background:var(--card2);border:1px solid var(--line);border-radius:12px;padding:10px 12px;display:flex;flex-direction:column}' +
    '.rks .kpi .k{font-size:12px;color:var(--muted)}' +
    '.rks .kpi .v{font-size:19px;font-weight:700;margin-top:4px;overflow-wrap:anywhere}' +
    '.rks .kpi .s{font-size:11.5px;color:var(--muted);margin-top:3px}' +
    '.rks .pos{color:var(--accent-ink,var(--accent))}.rks .neg{color:var(--red-ink,#ff8f80)}' +
    '.rks .patron{font-size:13.5px;line-height:1.5;border-left:3px solid var(--amber);background:var(--amber-bg);border-radius:0 10px 10px 0;padding:8px 12px;margin-top:10px}' +
    '.rks .table-wrap{max-width:100%;overflow-x:auto;-webkit-overflow-scrolling:touch;border:1px solid var(--line);border-radius:10px;margin-top:8px}' +
    '.rks table{width:100%;border-collapse:collapse;font-size:13px}' +
    '.rks th,.rks td{padding:6px 8px;border-bottom:1px solid var(--line);text-align:left;vertical-align:top}' +
    '.rks th{background:var(--card2);color:var(--muted);font-weight:500;font-size:12px}' +
    '.rks td.n,.rks th.n{text-align:right;white-space:nowrap}' +
    '.rks tr.tu td{background:var(--accent-bg)}' +
    '.rks tr[data-v]{cursor:pointer}' +
    '.rks details summary{cursor:pointer;color:var(--accent-ink,var(--accent));min-height:28px;padding:4px 0;display:inline-block}' +
    '.rks .tag{font-size:11px;padding:1px 7px;border-radius:8px;background:var(--card2);border:1px solid var(--line2);white-space:nowrap}' +
    '.rks .tag.q{background:var(--red-bg,rgba(255,90,70,.14));border-color:transparent}' +
    '.rks .tag.v{background:var(--blue-bg,rgba(25,201,255,.14));border-color:transparent}' +
    '.rks .tag.ok{background:var(--accent-bg);border-color:transparent}' +
    '.rks .tag.am{background:var(--amber-bg);border-color:transparent}' +
    '.rks ul{margin:4px 0 0 18px;padding:0}.rks li{margin:2px 0}' +
    '.rks .tiempo{font-size:11.5px;color:var(--faint,var(--muted));margin-top:10px}' +
    '@media (max-width:600px){.rks input[type=number],.rks input[type=search],.rks select{font-size:16px}.rks .kpi{flex:1 1 140px}.rks .kpi .v{font-size:17px}' +
    '.rks .rks-f,.rks .rks-f.w2{flex:1 1 100%}.rks .choice button{flex:1 1 100%}.rks .head .l1{font-size:16.5px}}';

  function esc(t) { return String(t === null || t === undefined ? '' : t).replace(/[&<>"]/g, function (c) { return { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]; }); }
  function $m(x) { if (x === null || x === undefined || !isFinite(x)) return '—'; var n = Math.round(x); return (n < 0 ? '−$' : '$') + Math.abs(n).toLocaleString('en-US'); }
  function f1(x) { return (Math.round(x * 10) / 10).toLocaleString('en-US', { minimumFractionDigits: 1, maximumFractionDigits: 1 }); }
  function pts(x) { var v = Math.round(x * 4) / 4; return v.toLocaleString('en-US', { maximumFractionDigits: 2 }); }
  var MESES = ['ene', 'feb', 'mar', 'abr', 'may', 'jun', 'jul', 'ago', 'sep', 'oct', 'nov', 'dic'];
  function mesTxt(ym) { return MESES[+ym.slice(5, 7) - 1] + ' ' + ym.slice(0, 4); }
  function fechaTxt(iso) { return +iso.slice(8, 10) + ' ' + MESES[+iso.slice(5, 7) - 1] + ' ' + iso.slice(2, 4); }

  function nombreCuenta(e) {
    var n = e.n || e.id;
    if (e.firma && n.toLowerCase().indexOf(e.firma.toLowerCase()) !== 0) n = e.firma + ' · ' + n;
    return n;
  }
  function esCfd(e) { return !!e && e.mk === 'cfd'; }
  function nivel(v) { return v === 0 ? 'el saldo inicial' : (v > 0 ? '+' : '') + $m(v); }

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
    if (F.rr < INF / 10) pierde.push('El stop no puede ser más de ' + F.rr + ' veces el objetivo.');
    if (F.fcap < INF / 10) pierde.push('Pérdida máxima por trade: ' + $m(F.fcap) + '.');

    if (F.B) ret.push('Colchón: después de retirar, el saldo tiene que quedar sobre +' + $m(F.B) + ' (solo puedes sacar lo que pase de ahí).');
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
  // stop de un día chico (al arrancar la cuenta; luego se recorta al margen que quede)
  function slChico(F, P) { return Math.max(Math.min(P.sig, F.D, dllAl(F, 0), F.rr * P.tpq, F.fcap), 1e-6); }
  function porQue(F, SL, TP, room) {
    if (F.dllRaw && Math.abs(SL - dllAl(F, 0)) < 0.5) return 'por el límite diario de ' + $m(F.dllRaw) + ' (se usa máximo el ' + Math.round(F.dllf * 100) + '%)';
    if (Math.abs(SL - room) < 0.5) return 'porque es todo lo que hay hasta el límite de pérdida de la cuenta';
    if (F.rr < INF / 10 && Math.abs(SL - F.rr * TP) < 0.5) return 'porque la cuenta no deja un stop de más de ' + F.rr + ' veces el objetivo';
    if (F.fcap < INF / 10 && Math.abs(SL - F.fcap) < 0.5) return 'porque la cuenta limita la pérdida por trade a ' + $m(F.fcap);
    return 'por las reglas de la cuenta';
  }
  function retiroDe(pol, F) { return Math.max(Math.min(pol.A, F.cap[0]), F.minpay); }

  /* el plan del ranking en UNA frase con números concretos (HTML) */
  function rkFrase(pol, F) {
    var P = polDeRanking(pol, F), t = primerTrade(F, P), sc = slChico(F, P);
    var stopTxt = function (sl, todo) {
      return '<b>' + $m(sl) + '</b>' + (todo ? ' (todo lo que hay hasta el límite de pérdida' + (F.dllRaw && Math.abs(sl - dllAl(F, 0)) < 0.5 ? ', recortado por el límite diario' : '') + ')' : '');
    };
    if (P.emb) {
      return 'Primer trade (día grande): buscas <b>+' + $m(t.TP) + '</b> con stop de ' + stopTxt(t.SL, true) + '. Si lo ganas, ' +
        (F.n ? 'haces los ' + F.n + ' días mínimos buscando ' + $m(P.tpq) + ' por día' : 'los días que falten buscas ' + $m(P.tpq) + ' por día') +
        ' con stop de ' + $m(sc) + ' y retiras el máximo apenas puedas.';
    }
    var A = retiroDe(P, F);
    var colchon = F.B && Math.abs(t.TP - (A + F.B)) < 0.5 ? ' = ' + $m(A) + ' + colchón de ' + $m(F.B)
      : (F.new2x && Math.abs(t.TP - A / 2) < 0.5 ? ', la mitad, porque la cuenta deja retirar el doble de lo ganado' : '');
    return 'Cada día buscas lo que te falta para poder retirar <b>' + $m(A) + '</b>' +
      (P.K < INF / 10 ? ', pero nunca más de <b>' + $m(P.K) + '</b> por trade' : '') +
      ' (primer trade: <b>+' + $m(t.TP) + '</b>' + colchon + '), con stop de ' + stopTxt(t.SL, P.slb >= INF / 10) + '. ' +
      (F.n ? 'Después haces los ' + F.n + ' días mínimos de ' + $m(P.tpq) + ' con stop de ' + $m(sc) + '. ' : '') +
      'Cuando puedes, retiras el máximo.';
  }

  function costoCuenta(e) {
    if (e.precio === null || e.precio === undefined) return null;
    var meses = e.mensual && !e.directa ? Math.max(1, Math.ceil(e.dias / 21)) : 1;
    return { meses: meses, porEval: e.precio * meses, activ: e.directa ? 0 : (e.activ || 0) };
  }

  function dinero(e, r) {
    var c = costoCuenta(e), P = e.P;
    var rec = 10 * P * r.media;
    var pag = c ? 10 * c.porEval + 10 * P * c.activ : null;
    return { pasan: 10 * P, pag: pag, rec: rec, gan: pag === null ? null : rec - pag, x: pag ? rec / pag : null,
      cobran: 10 * P * r.p_retiro, quem: 10 - 10 * P * r.p_retiro };
  }

  /* barra: rango para objetivos grandes (día grande) */
  function rangoBarra(F, base) {
    var mx = Math.max(2000, (F.B || 0) + (F.cap[0] < INF / 10 ? F.cap[0] : 0) + F.D, 1.5 * (base || 0));
    return Math.ceil(Math.min(Math.max(mx, (base || 0) + 100), Math.max(4 * F.D + (F.B || 0) + 4000, (base || 0) + 100)) / 100) * 100;
  }

  /* variantes del plan del ranking para buscar el "balanceado":
     embudo -> distintos días grandes; si no -> cuánto retiras cada vez (A) × objetivo máximo por trade (K, null = sin tope) */
  function variantesRk(F, b) {
    var sc = (F.raw.tam || 50000) / 50000, out = [];
    var r50 = function (v) { return Math.max(50, Math.round(v / 50) * 50); };
    if (b.pol.embudo) {
      var b0 = b.pol.big || 0, vis = {};
      [0.25, 0.4, 0.55, 0.7, 0.85, 1, 1.3, 1.6].forEach(function (f) {
        var v = f === 1 ? b0 : Math.max(100, Math.round(f * b0 / 100) * 100);
        if (!vis[v]) { vis[v] = 1; out.push({ A: b.pol.A, v: v }); }
      });
      return out;
    }
    var A0 = b.pol.A, K0 = b.pol.K === null || b.pol.K === undefined ? null : b.pol.K, As = [], va = {};
    [A0, Math.max(F.minpay, 500 * sc), 1000 * sc, 2000 * sc].forEach(function (A, i) {
      if (i) A = r50(A);
      if (A > A0) return;
      var k = Math.round(Math.max(Math.min(A, F.cap[0]), F.minpay));
      if (!va[k]) { va[k] = 1; As.push(A); }
    });
    var base = Math.max(F.minpay, 500 * sc);
    var Ks = [0.5, 1, 2, 3, 5, 8].map(function (f) { return r50(f * base); });
    if (K0 !== null && Ks.indexOf(K0) < 0) Ks.push(K0);
    Ks.push(null);
    As.forEach(function (A) {
      var full = primerTrade(F, polDeRanking(Object.assign({}, b.pol, { A: A, K: null }), F)).TP;
      Ks.forEach(function (K) { if (K === null || K < full || (A === A0 && K === K0)) out.push({ A: A, v: K }); });
    });
    return out;
  }
  function polVar(b, v) { var p = Object.assign({}, b.pol); if (p.embudo) p.big = v.v; else { p.A = v.A; p.K = v.v; } return p; }
  function esOriginal(b, v) { return b.pol.embudo ? v.v === b.pol.big : v.A === b.pol.A && v.v === (b.pol.K === undefined ? null : b.pol.K); }

  window.rkSimulador = function (container, datos, opts) {
    if (!container || !datos) return;
    var uid = 'rks' + Math.random().toString(36).slice(2, 7);
    if (!document.getElementById('rks-css')) {
      var st = document.createElement('style'); st.id = 'rks-css'; st.textContent = CSS; document.head.appendChild(st);
    }
    var dllf = datos.DLL_F || DLL_F;
    var cuentas = datos.cuentas.slice().sort(function (a, b) { return nombreCuenta(a).localeCompare(nombreCuenta(b), 'es', { numeric: true }); });
    var porId = {}; cuentas.forEach(function (e) { porId[e.id] = e; });
    var hayCfd = cuentas.some(esCfd);
    var dias = decodeMercado(datos.mercado);
    var Fcache = {};
    function getF(fid) { return Fcache[fid] || (Fcache[fid] = prepF(datos.fondeadas[fid], dllf)); }
    // la que usa Andrés: Lucid Flex 50K SIN límite diario (su día grande lleva stop de $2,000)
    var pedida = opts && opts.cuenta && porId[opts.cuenta] ? opts.cuenta : null;   // cuenta pedida desde el ranking (botón Simular)
    var def = pedida || ['LF_off40_50', 'LF_off50_50', 'LF_on40_50'].filter(function (k) { return porId[k]; })[0] || cuentas[0].id;
    var id = function (x) { return uid + '-' + x; };
    var campo = function (x, lbl, val, step, extra) {
      return '<div class="rks-f" id="' + id('f' + x) + '"><label for="' + id(x) + '" id="' + id(x + 'l') + '">' + lbl + '</label>' +
        '<input type="number" inputmode="decimal" min="1" step="' + step + '" id="' + id(x) + '" value="' + val + '">' + (extra || '') +
        '<div class="capl" id="' + id(x + 'c') + '"></div></div>';
    };

    container.innerHTML =
      '<div class="rks">' +
      // ---- 1. la cuenta
      '<div class="card"><h3>🎯 Simulador de fondeada</h3>' +
      '<div class="note">Elige la cuenta y cómo la vas a operar. Abajo ves la matemática (A) y cómo le habría ido en el Nasdaq real (B). Todo se recalcula solo.</div>' +
      '<div class="rks-row" style="margin-top:12px">' +
      '<div class="rks-f"><label for="' + id('q') + '">Buscar cuenta</label><input type="search" id="' + id('q') + '" placeholder="Ej.: lucid flex 50" autocomplete="off"></div>' +
      '<div class="rks-f w2"><label for="' + id('cta') + '">Cuenta (evaluación → fondeada)</label><select id="' + id('cta') + '"></select></div>' +
      '</div><div id="' + id('info') + '" class="note" style="margin-top:10px"></div>' +
      '<div class="rules" id="' + id('reglas') + '"></div></div>' +

      // ---- 2. el plan
      '<div class="card"><h3>¿Cómo vas a operar la fondeada?</h3>' +
      '<div class="choice" role="radiogroup" aria-label="Plan">' +
      '<button type="button" role="radio" data-modo="rk"><b>Plan del ranking (recomendado)</b><span>El que deja más dinero en la matemática.</span></button>' +
      '<button type="button" role="radio" data-modo="bal"><b>Plan balanceado</b><span>Un poco menos de dinero, pero retiras más seguido.</span></button>' +
      '<button type="button" role="radio" data-modo="yo"><b>Mi propio plan</b><span>Tú pones el objetivo y el stop, paso a paso.</span></button>' +
      '</div>' +
      // a) plan del ranking / balanceado
      '<div class="rks-panel" id="' + id('pRk') + '">' +
      '<div class="frase" id="' + id('balTxt') + '" hidden></div>' +
      '<div class="frase" id="' + id('rkTxt') + '"></div>' +
      '<div class="barra" id="' + id('aBox') + '"><div class="tit"><span>Cuánto retiras cada vez</span></div>' +
      '<div class="seg" role="radiogroup" aria-label="Cuánto retiras cada vez" id="' + id('aSeg') + '"></div>' +
      '<div class="hint">Menos = retiras más seguido, pero cada retiro es más chico.</div></div>' +
      '<div class="barra"><div class="tit"><label for="' + id('rg') + '" id="' + id('rgl') + '">Objetivo máximo por trade</label><b id="' + id('rgv') + '"></b></div>' +
      '<input type="range" id="' + id('rg') + '" min="100" max="5000" step="50" value="3400" aria-describedby="' + id('rgh') + '">' +
      '<div class="hint" id="' + id('rgh') + '"></div><div class="capl" id="' + id('rgc') + '"></div>' +
      '<button type="button" class="btn2 sm" id="' + id('rgr') + '" style="margin-top:8px" hidden>Volver al plan original del ranking</button></div>' +
      '<div id="' + id('balBox') + '" hidden></div>' +
      '</div>' +
      // b) mi propio plan
      '<div class="rks-panel" id="' + id('pYo') + '" hidden>' +
      '<div class="step"><h4><span class="num">1</span><span>Primer trade (día grande)</span></h4>' +
      '<label class="sw" for="' + id('gr') + '"><input type="checkbox" role="switch" id="' + id('gr') + '" checked><span class="tr"></span><span id="' + id('grt') + '"></span></label>' +
      '<div class="g1" id="' + id('g1') + '"><div class="rks-row">' +
      campo('tpg', 'Objetivo ($)', 3400, 50, '<input type="range" id="' + id('rgg') + '" min="100" max="5000" step="50" value="3400" aria-label="Objetivo del primer trade">') +
      campo('slg', 'Stop ($)', 2000, 50) +
      '</div></div></div>' +
      '<div class="step"><h4><span class="num">2</span><span id="' + id('t2') + '">Los demás días</span></h4><div class="rks-row">' +
      campo('tpc', 'Objetivo por día ($)', 150, 10) + campo('slc', 'Stop por día ($)', 450, 10) +
      '</div><div class="capl" id="' + id('cons2') + '"></div></div>' +
      '<div class="step"><h4><span class="num">3</span><span>Retiro</span></h4>' +
      '<div class="seg" role="radiogroup" aria-label="Retiro">' +
      '<button type="button" role="radio" aria-checked="true" class="on" data-ret="min">Saco lo mínimo apenas pueda</button>' +
      '<button type="button" role="radio" aria-checked="false" data-ret="max">Saco el máximo apenas pueda</button>' +
      '</div><div class="hint" id="' + id('retn') + '"></div></div>' +
      '</div>' +
      '<div class="tiempo" id="' + id('tiempo') + '"></div></div>' +

      // ---- resultados
      '<div class="card" id="' + id('A') + '"></div>' +
      '<div class="card"><h3 id="' + id('Bh') + '">B · Mercado real (Nasdaq)</h3>' +
      '<div class="seg" role="radiogroup" aria-label="Periodo">' +
      '<button type="button" role="radio" data-per="3" aria-checked="true" class="on">Últimos 3 años</button>' +
      '<button type="button" role="radio" data-per="1" aria-checked="false">Último año</button></div>' +
      '<fieldset><legend>Tamaño de la posición</legend>' +
      '<div class="hint" style="margin:0 0 8px">La matemática (A) es en dólares: esto solo cambia el mercado real (cuántos puntos son tu objetivo y tu stop).</div>' +
      '<div class="rks-row">' +
      '<div class="rks-f" id="' + id('fcg') + '"><label for="' + id('cg') + '" id="' + id('cgl') + '">Contratos MNQ</label><input type="number" inputmode="numeric" min="1" step="1" id="' + id('cg') + '" value="10"><span class="pts" id="' + id('cgp') + '"></span></div>' +
      '<div class="rks-f" id="' + id('fcc') + '"><label for="' + id('cc') + '" id="' + id('ccl') + '">Contratos MNQ</label><input type="number" inputmode="numeric" min="1" step="1" id="' + id('cc') + '" value="5"><span class="pts" id="' + id('ccp') + '"></span></div>' +
      '<div class="rks-f"><label for="' + id('nf') + '">Fondeadas nuevas por mes</label><input type="number" inputmode="numeric" min="1" step="1" id="' + id('nf') + '" value="3"><span class="pts" id="' + id('nfeq') + '"></span></div>' +
      '</div><div class="hint" id="' + id('uni') + '"></div></fieldset>' +
      '<div id="' + id('B') + '"></div></div>' +
      '</div>';

    var el = function (x) { return document.getElementById(id(x)); };
    var sel = el('cta'), q = el('q');
    var retiro = 'min', periodo = 3;
    var modo = 'yo';                // 'rk' = plan del ranking · 'bal' = plan balanceado · 'yo' = mi propio plan
    var modoRk = false;             // = modo !== 'yo' (rk y bal usan el plan del ranking con los ajustes de abajo)
    var ajusteRk = null;            // objetivo de la barra sobre el plan del ranking (null = el del plan)
    var ajusteA = null;             // cuánto retiras cada vez (null = el del plan)
    function ponerModo(m) { modo = m; modoRk = m !== 'yo'; }

    function llenar(filtro) {
      var f = (filtro || '').toLowerCase().split(/\s+/).filter(Boolean);
      var cur = sel.value || def, html = '', hay = false, grupos = { fut: '', cfd: '' };
      cuentas.forEach(function (e) {
        var t = (nombreCuenta(e) + ' ' + (e.tam / 1000) + 'k ' + e.id + (esCfd(e) ? ' cfd us100' : '')).toLowerCase();
        if (f.every(function (w) { return t.indexOf(w) >= 0; })) {
          grupos[esCfd(e) ? 'cfd' : 'fut'] += '<option value="' + esc(e.id) + '"' + (e.id === cur ? ' selected' : '') + '>' + esc(nombreCuenta(e)) + (e.directa ? ' (directa)' : '') + (esCfd(e) ? ' · CFD' : '') + '</option>';
          if (e.id === cur) hay = true;
        }
      });
      // sin CFD en los datos: la lista queda igual que antes (sin grupos)
      html = !hayCfd ? grupos.fut : (grupos.fut ? '<optgroup label="Futuros (MNQ)">' + grupos.fut + '</optgroup>' : '') +
        (grupos.cfd ? '<optgroup label="CFD (lotes de US100)">' + grupos.cfd + '</optgroup>' : '');
      sel.innerHTML = html || '<option value="">(nada coincide)</option>';
      if (!hay && html) sel.selectedIndex = 0;
    }

    function leer() {
      var g = function (x) { var v = parseFloat(el(x).value); return isFinite(v) && v > 0 ? v : null; };
      var cfd = esCfd(porId[sel.value]);
      // CFD: lotes de US100 con decimales (paso 0.01); futuros: contratos MNQ enteros (como siempre)
      var lotes = function (v, d) { return Math.max(0.01, Math.round((v || d) * 100) / 100); };
      return { grande: el('gr').checked, tpGrande: g('tpg') || 3400, slGrande: g('slg') || 2000,
        cGrande: cfd ? lotes(g('cg'), 1) : Math.max(1, Math.round(g('cg') || 10)),
        tpChico: g('tpc') || 150, slChico: g('slc') || 450,
        cChico: cfd ? lotes(g('cc'), 1) : Math.max(1, Math.round(g('cc') || 5)), retiro: retiro,
        nf: Math.max(1, Math.round(g('nf') || 3)), ppu: cfd ? 1 : 2 };
    }

    /* tipo de contrato segun la cuenta: futuros = contratos MNQ ($2/punto), CFD = lotes de US100 ($1/punto por lote).
       Al pasar de futuros a CFD (o al revés) se cambian los pasos y se ponen cantidades de arranque. */
    var mkActual = 'fut', guardFut = null;
    function lotesPara(sl) { return Math.max(0.01, Math.round(sl / 100 * 100) / 100); }    // stop de ~100 puntos
    function ponerLotes(F) {
      var gv = function (x, d) { var v = parseFloat(el(x).value); return isFinite(v) && v > 0 ? v : d; };
      var slg = Math.min(gv('slg', 2000), F.D, F.dll, F.fcap), slc = Math.min(gv('slc', 450), F.dll, F.fcap, F.D);
      el('cg').value = lotesPara(slg); el('cc').value = lotesPara(slc);
    }
    function tipoContrato(e, F) {
      var mk = esCfd(e) ? 'cfd' : 'fut';
      if (mk === mkActual) { if (mk === 'cfd') ponerLotes(F); return; }    // otra CFD (otro tamaño): lotes de nuevo para ~100 puntos de stop
      if (mk === 'cfd') {
        guardFut = { cg: el('cg').value, cc: el('cc').value };
        ['cg', 'cc'].forEach(function (x) { var i = el(x); i.step = '0.01'; i.min = '0.01'; i.setAttribute('inputmode', 'decimal'); });
        ponerLotes(F);
      } else {
        ['cg', 'cc'].forEach(function (x) { var i = el(x); i.step = '1'; i.min = '1'; i.setAttribute('inputmode', 'numeric'); });
        el('cg').value = guardFut ? guardFut.cg : 10; el('cc').value = guardFut ? guardFut.cc : 5;
      }
      mkActual = mk;
    }

    function polRk(b) {                        // plan del ranking con los ajustes (barra y cuánto retiras)
      var p = Object.assign({}, b.pol);
      if (ajusteRk !== null) { if (p.embudo) p.big = ajusteRk; else p.K = ajusteRk; }
      if (ajusteA !== null && !p.embudo) p.A = ajusteA;
      return p;
    }
    function planActivo(e, F, u) {
      var b = datos.fondeadas[e.fund].best;
      return modoRk && b ? polDeRanking(polRk(b), F) : polUsuario(u, F);
    }
    function actual() { var e = porId[sel.value]; return e ? { e: e, F: getF(e.fund), b: datos.fondeadas[e.fund].best } : null; }
    function marcar(sel2, on) {
      [].forEach.call(container.querySelectorAll(sel2), function (o) { var si = on(o); o.classList.toggle('on', si); o.setAttribute('aria-checked', si ? 'true' : 'false'); });
    }
    // variante (A, objetivo) que está puesta ahora sobre el plan del ranking
    function varActual(b) {
      var p = polRk(b);
      return { A: p.A, v: p.embudo ? p.big : (p.K === undefined || p.K === null || p.K >= INF / 10 ? null : p.K) };
    }
    function aplicarVar(b, v) {
      if (b.pol.embudo) { ajusteRk = v.v === b.pol.big ? null : v.v; ajusteA = null; return; }
      ajusteA = v.A === b.pol.A ? null : v.A;
      var K0 = b.pol.K === undefined ? null : b.pol.K;
      ajusteRk = v.v === K0 ? null : (v.v === null ? INF : v.v);
    }
    function mismaVar(a, b2) { return a.A === b2.A && a.v === b2.v; }

    /* ---- plan balanceado: rejilla de variantes del plan del ranking (2,000 simulaciones + mercado real de 36 meses) */
    var rejCache = null;
    function statsPol(e, F, pol, u, N) {
      var P = polDeRanking(pol, F), r = runMath(F, P, N, 250, 7), d = dinero(e, r);
      var L = arranques.slice(-36), mc = 0, np = 0, sb = 0;
      L.forEach(function (i0) {
        var m = runMercado(F, P, dias, i0, u.cGrande, u.cChico, false, u.ppu);
        if (m.npay) mc++;
        m.pagos.forEach(function (p) { np++; sb += p.bruto; });
      });
      return { x: d.x, gan: d.gan, media: r.media, p: r.p_retiro, meses: mc, nm: L.length, tip: np ? sb / np : null };
    }
    function rejilla(c, u) {
      var key = c.e.id + '|' + u.cGrande + '|' + u.cChico + '|' + u.ppu;
      if (rejCache && rejCache.key === key) return rejCache;
      var filas = variantesRk(c.F, c.b).map(function (v) { var s = statsPol(c.e, c.F, polVar(c.b, v), u, 2000); s.v = v; return s; });
      var val = function (f) { return f.x === null ? f.media : f.x; };
      var mx = 0, mp = 0, mm = 0;
      filas.forEach(function (f) { mx = Math.max(mx, val(f)); mp = Math.max(mp, f.p); mm = Math.max(mm, f.meses); });
      var orig = 0, bal = -1, seg = 0, best = -1;
      filas.forEach(function (f, i) {
        if (esOriginal(c.b, f.v)) orig = i;
        // el dinero pesa doble (al cuadrado): así no escoge el extremo "más seguido" que gana mucho menos
        f.score = Math.pow(mx > 0 ? val(f) / mx : 0, 2) * (mp > 0 ? f.p / mp : 0) * (mm > 0 ? f.meses / mm : 0);
        var ok = f.gan === null ? f.media > 0 : f.gan > 0;
        if (ok && f.score > best) { best = f.score; bal = i; }
        if (f.meses > filas[seg].meses || (f.meses === filas[seg].meses && val(f) > val(filas[seg]))) seg = i;
      });
      if (bal < 0) bal = orig;                 // nada gana: se queda el plan del ranking
      rejCache = { key: key, filas: filas, orig: orig, bal: bal, seg: seg, val: val };
      return rejCache;
    }
    function aplicarBalanceado(c) {
      var R = rejilla(c, leer());
      aplicarVar(c.b, R.filas[R.bal].v);
    }
    function pintarBal(c, u) {
      var R = rejilla(c, u), F = c.F, emb = !!c.b.pol.embudo, va = varActual(c.b);
      var cur = null;
      R.filas.forEach(function (f) { if (mismaVar(f.v, va)) cur = f; });
      if (!cur) { cur = statsPol(c.e, F, polRk(c.b), u, 2000); cur.v = va; }
      var o = R.filas[R.orig], xs = function (f) { return f.x === null ? $m(f.media) + ' por fondeada' : '$' + f.x.toFixed(2); };
      var queTxt = emb ? 'Buscas un día grande de <b>+' + $m(cur.v.v) + '</b>'
        : (cur.v.v === null ? 'Buscas de una vez todo lo que te falta' : 'Buscas hasta <b>' + $m(cur.v.v) + '</b> por trade') + ' y retiras <b>' + $m(retiroDe({ A: cur.v.A }, F)) + '</b> cada vez';
      var t;
      if (mismaVar(cur.v, o.v)) t = 'Para esta cuenta el plan del ranking ya es el más balanceado: ' + queTxt.charAt(0).toLowerCase() + queTxt.slice(1) + ' y cobras en ' + cur.meses + ' de ' + cur.nm + ' meses.';
      else t = queTxt + ': ' + (R.val(cur) < R.val(o) - 1e-9 ? 'ganas menos por cada $1 (' + xs(cur) + ' en vez de ' + xs(o) + ')' : 'por cada $1 recibes ' + xs(cur) + ' (el del ranking: ' + xs(o) + ')') +
        (cur.meses > o.meses ? ', pero cobras en <b>' + cur.meses + ' de ' + cur.nm + ' meses</b> en vez de ' + o.meses + '.' : ' y cobras en ' + cur.meses + ' de ' + cur.nm + ' meses (el del ranking: ' + o.meses + ').') +
        (cur.tip !== null ? ' Retiro típico: ' + $m(cur.tip) + '.' : '');
      el('balTxt').innerHTML = t;
      // tabla compacta: las variantes que no son peores en las dos cosas (dinero y meses), más las 3 marcadas
      var vis = R.filas.map(function (f, i) {
        var dom = R.filas.some(function (g) { return R.val(g) >= R.val(f) && g.meses >= f.meses && (R.val(g) > R.val(f) || g.meses > f.meses); });
        return { f: f, i: i, ver: !dom || i === R.orig || i === R.bal || i === R.seg || f === cur };
      }).filter(function (z) { return z.ver; }).sort(function (a, b2) { return R.val(b2.f) - R.val(a.f); });
      var tag = function (i) {
        return (i === R.orig ? ' <span class="tag ok">más dinero</span>' : '') + (i === R.bal ? ' <span class="tag am">balanceado</span>' : '') + (i === R.seg ? ' <span class="tag v">más seguido</span>' : '');
      };
      var h = '<h4>Opciones (toca una fila para usarla)</h4><div class="table-wrap"><table><tr>' +
        (emb ? '<th>Día grande</th>' : '<th>Retiras cada vez</th><th>Objetivo máx. por trade</th>') +
        '<th class="n">Por cada $1</th><th class="n">Cobran (de 10)</th><th class="n">Meses con retiro (de ' + cur.nm + ')</th><th class="n">Retiro típico</th></tr>';
      vis.forEach(function (z) {
        var f = z.f;
        h += '<tr data-v="' + z.i + '" tabindex="0"' + (mismaVar(f.v, va) ? ' class="tu"' : '') + '>' +
          (emb ? '<td>+' + $m(f.v.v) + tag(z.i) + '</td>' : '<td>' + $m(retiroDe({ A: f.v.A }, F)) + tag(z.i) + '</td><td>' + (f.v.v === null ? 'sin tope' : $m(f.v.v)) + '</td>') +
          '<td class="n">' + (f.x === null ? '—' : '$' + f.x.toFixed(2)) + '</td><td class="n">' + f1(10 * f.p) + '</td><td class="n">' + f.meses + '</td><td class="n">' + $m(f.tip) + '</td></tr>';
      });
      h += '</table></div><div class="hint">“Meses con retiro”: de los últimos ' + cur.nm + ' meses del Nasdaq real, en cuántos la fondeada que arrancó ese mes llegó a cobrar (con los contratos de la sección B). ' +
        'Rápido: 2,000 simulaciones por opción, por eso puede diferir un poco de la sección A. El “balanceado” es el que mejor junta las tres cosas: dinero por cada $1, cuántas cobran y meses con retiro (y que deje ganancia).</div>';
      el('balBox').innerHTML = h;
      el('balBox')._R = R;
    }

    function infoCuenta(e, F) {
      var c = costoCuenta(e);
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

    /* pone las barras en el valor del plan (al cambiar de cuenta, de modo o de opción) */
    function ponerBarras() {
      var c = actual(); if (!c) return;
      var F = c.F, b = c.b, r = el('rg');
      if (b) {
        var P = polDeRanking(polRk(b), F);
        r.min = 100; r.step = 50;
        if (P.emb) { r.max = rangoBarra(F, P.big); r.value = P.big; }
        else {
          var full = primerTrade(F, polDeRanking(Object.assign({}, polRk(b), { K: null }), F)).TP;
          r.max = Math.max(200, Math.ceil(full / 50) * 50 + 50);
          r.value = P.K >= INF / 10 ? r.max : P.K;
        }
      }
      var g = el('rgg'), v = parseFloat(el('tpg').value) || 3400;
      g.max = rangoBarra(F, v); g.value = v;
    }

    /* llena "mi propio plan" con el plan del ranking (para arrancar desde ahí) */
    function llenarDesdeRanking(c) {
      var F = c.F, b = c.b; if (!b) return;
      var P = polDeRanking(b.pol, F);
      var slMax = Math.min(F.D, F.dll, F.fcap);
      if (P.emb) {
        el('gr').checked = true; el('tpg').value = P.big; el('slg').value = Math.round(slMax);
        el('tpc').value = P.tpq; el('slc').value = Math.round(P.sig >= INF / 10 ? slMax : Math.min(P.sig, slMax));
      } else {
        el('gr').checked = false; el('tpc').value = P.tpq; el('slc').value = Math.round(P.sig >= INF / 10 ? slMax : Math.min(P.sig, slMax));
      }
      if (esCfd(c.e)) ponerLotes(F);           // CFD: lotes para que el stop del plan quede en ~100 puntos
      retiro = 'max';
      marcar('[data-ret]', function (o) { return o.getAttribute('data-ret') === 'max'; });
    }

    /* textos y avisos del plan (rápido: se llama en cada cambio, antes del cálculo) */
    function refrescar() {
      var c = actual(); if (!c) return;
      var e = c.e, F = c.F, b = c.b, u = leer();
      if (!b && modoRk) ponerModo('yo');
      [].forEach.call(container.querySelectorAll('[data-modo]'), function (o) { if (o.getAttribute('data-modo') !== 'yo') o.disabled = !b; });
      marcar('[data-modo]', function (o) { return o.getAttribute('data-modo') === modo; });
      el('pRk').hidden = !modoRk; el('pYo').hidden = modoRk;
      el('balTxt').hidden = el('balBox').hidden = modo !== 'bal';

      if (modoRk) {
        var pol = polRk(b), P = polDeRanking(pol, F), t = primerTrade(F, P);
        el('rkTxt').innerHTML = (modo === 'bal' ? '<b>El plan:</b> ' : '') + rkFrase(pol, F);
        // cuánto retiras cada vez (solo planes que suben hasta un retiro)
        el('aBox').hidden = !!P.emb;
        if (!P.emb) {
          var As = [], vis = {};
          variantesRk(F, b).forEach(function (v) { var k = Math.round(retiroDe({ A: v.A }, F)); if (!vis[k]) { vis[k] = 1; As.push(v.A); } });
          As.sort(function (x, y) { return x - y; });
          var curA = Math.round(retiroDe(pol, F));
          el('aSeg').innerHTML = As.map(function (A) {
            var on = Math.round(retiroDe({ A: A }, F)) === curA;
            return '<button type="button" role="radio" data-a="' + A + '" aria-checked="' + on + '"' + (on ? ' class="on"' : '') + '>' + $m(retiroDe({ A: A }, F)) + (A === b.pol.A ? ' (ranking)' : '') + '</button>';
          }).join('');
        }
        el('rgl').textContent = P.emb ? 'Objetivo del primer trade (día grande)' : 'Objetivo máximo por trade';
        el('rgv').textContent = P.emb ? '+' + $m(P.big) : (P.K >= INF / 10 ? 'sin tope (todo de una vez)' : $m(P.K));
        el('rgh').textContent = P.emb ? '← día grande más chico (más fácil de ganar, deja menos)  ·  más grande (más difícil, deja más) →'
          : '← sube de a poco (más trades pequeños)  ·  todo de una vez →';
        var pedido = P.emb ? P.big : P.K, capl = '';
        if (pedido < INF / 10 && t.TP < pedido - 0.5) capl = 'La cuenta solo deja buscar ' + $m(t.TP) + ' en el primer trade (regla de consistencia).';
        else if (pedido < INF / 10 && t.TP > pedido + 0.5) capl = 'El primer trade se sube a ' + $m(t.TP) + ' para que cuente como día mínimo.';
        if (!P.emb && P.slb < INF / 10 && t.SL < P.slb - 0.5) capl += (capl ? ' ' : '') + 'El stop queda en ' + $m(t.SL) + ' ' + porQue(F, t.SL, t.TP, t.room) + '.';
        el('rgc').textContent = capl;
        el('rgr').hidden = modo !== 'rk' || (ajusteRk === null && ajusteA === null);
      } else {
        var Pu = polUsuario(u, F);
        el('grt').innerHTML = u.grande ? '<b>Sí</b>, hago un primer trade grande' : '<b>No</b> hago un primer trade grande (empiezo directo con los días normales)';
        el('g1').hidden = !u.grande;
        el('tpgc').textContent = ''; el('slgc').textContent = '';
        if (u.grande) {
          var tg = primerTrade(F, Pu);
          if (tg.TP < u.tpGrande - 0.5) el('tpgc').textContent = 'La cuenta solo deja buscar ' + $m(tg.TP) + ' en este trade (regla de consistencia).';
          else if (tg.TP > u.tpGrande + 0.5) el('tpgc').textContent = 'Se sube a ' + $m(tg.TP) + ' para que cuente como día mínimo.';
          if (tg.SL < u.slGrande - 0.5) el('slgc').textContent = 'Se usa ' + $m(tg.SL) + ' ' + porQue(F, tg.SL, tg.TP, tg.room) + '.';
        }
        el('t2').textContent = F.n ? 'Días mínimos que pide la cuenta (' + F.n + ' días de al menos ' + $m(F.q) + ')'
          : (u.grande ? 'Los demás días (hasta poder retirar)' : 'Todos los días (hasta poder retirar)');
        el('tpcc').textContent = F.n && u.tpChico < F.q - 1e-9 ? 'Ojo: con ' + $m(u.tpChico) + ' un día ganado NO cuenta como día mínimo (pide al menos ' + $m(F.q) + ').' : '';
        var sc = slChico(F, Pu);
        el('slcc').textContent = sc < u.slChico - 0.5 ? 'Se usa ' + $m(sc) + ' ' + porQue(F, sc, u.tpChico, F.D) + '.' : '';
        el('cons2').textContent = F.cons ? 'Si un día pesa demasiado para la regla de consistencia, se hacen días chicos de "arreglo" hasta poder retirar.' : '';
        el('retn').textContent = retiro === 'min'
          ? 'Pides el retiro el primer día que se pueda y sacas solo ' + $m(F.minpay) + '; el resto se queda en la cuenta como colchón.'
          : 'Pides el retiro el primer día que se pueda y sacas todo lo que la cuenta deja.';
      }
      tamanos(e, F, u);
    }

    /* tamaño de la posición (sección B): etiquetas según el plan y "= N puntos" */
    function tamanos(e, F, u) {
      var cfd = esCfd(e), uni = cfd ? 'Lotes US100' : 'Contratos MNQ', ppu = u.ppu;
      var P = planActivo(e, F, u), grande = !P.emb || !P.sinGrande, chico = P.emb || F.n > 0 || !!F.cons;
      el('Bh').textContent = 'B · Mercado real (Nasdaq' + (cfd ? ' · CFD US100' : '') + ')';
      el('cgl').textContent = uni + (P.emb ? ' · primer trade (día grande)' : ' · trades para llegar al retiro');
      el('ccl').textContent = uni + (P.emb ? (P.sinGrande ? ' · cada trade' : ' · los demás días') : (F.n ? ' · días mínimos' : ' · días de arreglo'));
      el('fcg').hidden = !grande; el('fcc').hidden = !chico;
      var p2 = function (v, c) { return pts(v / (ppu * c)); };
      if (grande) {
        var t = primerTrade(F, P);
        el('cgp').textContent = (P.emb ? '' : 'Primer trade: ') + 'objetivo ' + $m(t.TP) + ' = ' + p2(t.TP, u.cGrande) + ' puntos · stop ' + $m(t.SL) + ' = ' + p2(t.SL, u.cGrande) + ' puntos';
      }
      if (chico) {
        var sc = slChico(F, P);
        el('ccp').textContent = 'objetivo ' + $m(P.tpq) + ' = ' + p2(P.tpq, u.cChico) + ' puntos · stop ' + $m(sc) + ' = ' + p2(sc, u.cChico) + ' puntos';
      }
      el('uni').textContent = cfd ? '1 lote de US100 = $1 por punto (con decimales, de 0.01 en 0.01).' : '1 contrato MNQ = $2 por punto.';
    }

    function filaComp(lbl, a, b, fmt, nota) {
      return '<tr><td>' + lbl + (nota ? '<div class="note">' + nota + '</div>' : '') + '</td><td class="n"><b>' + fmt(a) + '</b></td><td class="n">' + fmt(b) + '</td></tr>';
    }
    function kpi(k, v, s) { return '<div class="kpi"><div class="k">' + k + '</div><div class="v">' + v + '</div>' + (s ? '<div class="s">' + s + '</div>' : '') + '</div>'; }

    function seccionA(e, F, u, rU, rB, best) {
      var dU = dinero(e, rU), dB = rB ? dinero(e, rB) : null;
      var PA = planActivo(e, F, u), grande = PA.emb && !PA.sinGrande;
      var x = function (v) { return v === null || v === undefined ? '—' : '$' + v.toFixed(2); };
      var gan = function (v) { return v === null || v === undefined ? '—' : '<span class="' + (v >= 0 ? 'pos' : 'neg') + '">' + $m(v) + '</span>'; };
      var pagaTxt = e.directa ? 'en la cuenta' : 'en evaluaciones';
      var head = dU.x === null
        ? '<div class="l1">Esta cuenta no tiene precio verificado: cada fondeada deja en promedio ' + $m(rU.media) + '.</div>'
        : '<div class="l1">Con este plan, por cada $1 que pagas ' + pagaTxt + ' recibes <span class="' + (dU.x >= 1 ? 'pos' : 'neg') + '">' + x(dU.x) + '</span></div>' +
          '<div class="l2">Ganancia neta por cada 10 ' + (e.directa ? 'cuentas' : 'evaluaciones') + ': <b>' + gan(dU.gan) + '</b> <span class="note">(recibes ' + $m(dU.rec) + ' − pagas ' + $m(dU.pag) + ')</span></div>';
      var igual = modoRk && ajusteRk === null && ajusteA === null;
      var nomPlan = modo === 'bal' ? 'Plan balanceado' : (modoRk ? 'Con tu barra' : 'Tu plan');
      var h = '<h3>A · Matemática (moneda justa, 10,000 simulaciones)</h3>' +
        '<div class="head">' + head + '</div>' +
        '<div class="kpis">' +
        kpi('Promedio que deja cada fondeada', $m(rU.media), 'si cobra: ' + $m(rU.si_cobra)) +
        kpi('Cobran (de 10 fondeadas)', f1(10 * rU.p_retiro), grande ? 'ganan el día grande: ' + f1(10 * rU.p_hinch) + ' de 10' : '') +
        kpi('Se queman sin cobrar (de 10 ' + (e.directa ? 'cuentas' : 'evals') + ')', f1(dU.quem), e.directa ? 'se queman antes del 1.er retiro' : 'no pasan o se queman antes del 1.er retiro') +
        kpi('Retiros por fondeada', f1(rU.retiros), 'llegan al máximo de retiros: ' + f1(10 * rU.p_tope) + ' de 10') +
        '</div>' +
        '<div class="hint">Cada trade gana con probabilidad stop ÷ (stop + objetivo), 1 trade por día, hasta 250 días. ' +
        (e.directa ? 'Cuenta directa: no hay evaluación.' : 'Se combina con la evaluación: de 10 evaluaciones pasan ' + f1(dU.pasan) + '.') + '</div>' +
        '<h4>' + (igual ? 'Plan del ranking (recalculado aquí) frente al resultado del ranking' : nomPlan + ' frente al mejor plan del ranking') + '</h4>' +
        '<div class="table-wrap"><table><tr><th>Por cada 10 evaluaciones</th><th class="n">' + (igual ? 'Aquí (plan del ranking)' : nomPlan) + '</th><th class="n">Mejor del ranking</th></tr>' +
        filaComp('Pasan de 10', dU.pasan, dB ? dB.pasan : null, function (v) { return v === null ? '—' : f1(v); }) +
        filaComp('Pagas por 10 evals', dU.pag, dB ? dB.pag : null, $m) +
        filaComp('Recibes por 10 evals', dU.rec, dB ? dB.rec : null, $m) +
        filaComp('Ganancia neta por 10 evals', dU.gan, dB ? dB.gan : null, gan) +
        filaComp('Por cada $1 que pagas', dU.x, dB ? dB.x : null, x) +
        filaComp('Te pagan (de 10 evals)', dU.cobran, dB ? dB.cobran : null, function (v) { return v === null ? '—' : f1(v); }) +
        filaComp('Se queman sin cobrar (de 10)', dU.quem, dB ? dB.quem : null, function (v) { return v === null ? '—' : f1(v); }) +
        '<tr><td colspan="3" class="note"><b>Por cada fondeada</b></td></tr>' +
        filaComp('Promedio que deja', rU.media, rB ? rB.media : null, $m) +
        filaComp('Cobran (de 10 fondeadas)', 10 * rU.p_retiro, rB ? 10 * rB.p_retiro : null, function (v) { return v === null ? '—' : f1(v); }) +
        filaComp('Retiros por fondeada', rU.retiros, rB ? rB.retiros : null, function (v) { return v === null ? '—' : f1(v); }) +
        '</table></div>' +
        (best ? '<div class="hint" style="margin-top:8px">' + (igual ? '' : '<b>Mejor plan del ranking:</b> ' + rkFrase(best.pol, F) + ' ') +
          'El ranking en Python dio ' + $m(best.fin.media) + ' por fondeada (cobran ' + f1(10 * best.fin.p_retiro) + ' de 10); aquí se recalcula con el mismo motor.</div>' : '');
      el('A').innerHTML = h;
    }

    // meses de arranque: el primer dia de trading de cada mes completo de los datos
    var arranques = [];
    (function () {
      var ultimoMes = dias[dias.length - 1].ym, visto = {};
      for (var i = 0; i < dias.length; i++) {
        var ym = dias[i].ym;
        if (!visto[ym] && ym !== ultimoMes) { visto[ym] = 1; arranques.push(i); }
      }
    })();

    function seccionB(e, F, u) {
      var P = planActivo(e, F, u);
      var lista = periodo === 3 ? arranques.slice(-36) : arranques.slice(-12);
      var c = costoCuenta(e);
      var NF = u.nf;
      var evalsMes = e.directa ? NF : NF / e.P;                       // evaluaciones que hay que comprar (promedio) para tener NF fondeadas
      var costoMes = c ? evalsMes * c.porEval + NF * c.activ : null;
      el('nfeq').innerHTML = e.directa
        ? '= ' + NF + ' cuenta' + (NF > 1 ? 's' : '') + ' directa' + (NF > 1 ? 's' : '') + ' al mes' + (costoMes === null ? '' : ' (' + $m(costoMes) + ')')
        : '= unas ' + f1(evalsMes) + ' evaluaciones al mes' + (costoMes === null ? ' (sin precio verificado)' : ' (' + $m(costoMes) + ')');
      var filasB = [];
      var grande = P.emb && !P.sinGrande;
      var filas = [], tot = 0, cob = 0, mejor = null, peor = null, totPagos = 0, quem = 0, vivas = 0, hin = 0;
      lista.forEach(function (i0) {
        var r = runMercado(F, P, dias, i0, u.cGrande, u.cChico, true, u.ppu);
        var rec10 = NF * r.rec;
        tot += rec10; totPagos += r.npay; if (r.npay > 0) cob++; if (r.estado === 'quemada') quem++; if (r.estado === 'sigue viva') vivas++; if (r.hinch) hin++;
        var fila = { ym: dias[i0].ym, r: r, rec10: rec10, neto: costoMes === null ? null : rec10 - costoMes };
        if (!mejor || rec10 > mejor.rec10) mejor = fila;
        if (!peor || rec10 < peor.rec10) peor = fila;
        filas.push(fila);
      });
      var n = lista.length, costoTot = costoMes === null ? null : costoMes * n;
      var netoTot = costoTot === null ? null : tot - costoTot;
      var gan = function (v) { return v === null ? '—' : '<span class="' + (v >= 0 ? 'pos' : 'neg') + '">' + $m(v) + '</span>'; };
      var cfd = esCfd(e);
      // patrón "todo o nada": muchos meses sin cobrar y algunos meses muy buenos
      var ceros = filas.filter(function (f) { return f.rec10 < 1; }).length;
      var grandes = filas.filter(function (f) { return f.rec10 >= (costoMes ? 3 * costoMes : 1); }).length;
      var patron = n && ceros >= n / 2 && grandes >= 1
        ? '<div class="patron"><b>¿Por qué unos meses ganas mucho y otros pierdes ' + (costoMes === null ? 'lo que pagaste' : $m(costoMes)) + '?</b> Este plan es de todo o nada: en ' + ceros + ' de ' + n +
          ' meses las fondeadas se queman sin cobrar y solo pierdes lo que costaron las evaluaciones; en ' + grandes + ' mes' + (grandes > 1 ? 'es' : '') + ' cobran mucho y eso paga los demás.' +
          (modo === 'rk' ? ' Si quieres retirar más seguido, prueba el <b>Plan balanceado</b> (arriba).' : '') + '</div>'
        : '';
      var h = '<div class="note" style="margin-top:12px">Cada mes, el primer día de trading arrancan <b>' + NF + ' fondeada' + (NF > 1 ? 's' : '') + '</b> (las evaluaciones ya están pasadas). Solo compras, 1 trade por día a la apertura de las 9:30 (hora de Nueva York), mismo plan. ' +
        'Las cuentas siguen de un mes a otro hasta quemarse, llegar al máximo de retiros o acabarse los datos (' + fechaTxt(dias[dias.length - 1].f) + ').</div>' +
        patron +
        '<div class="kpis">' +
        kpi('Recibido total (' + n + ' meses × ' + NF + ' fondeada' + (NF > 1 ? 's' : '') + ')', $m(tot), totPagos * NF + ' retiros en total') +
        kpi('Recibido por mes', '<span class="pos">' + $m(tot / n) + '</span>', 'promedio de cada grupo de ' + NF + ' fondeada' + (NF > 1 ? 's' : '')) +
        kpi('Costo de las evaluaciones por mes', costoMes === null ? '—' : '<span class="neg">' + $m(costoMes) + '</span>',
          costoMes === null ? 'sin precio verificado' : (e.directa ? NF + ' cuenta' + (NF > 1 ? 's' : '') + ' directa' + (NF > 1 ? 's' : '') : 'unas ' + f1(evalsMes) + ' evaluaciones') +
          (c && c.activ ? ' + ' + NF + ' activaci' + (NF > 1 ? 'ones' : 'ón') : '') + ' para tener ' + NF + ' fondeada' + (NF > 1 ? 's' : '')) +
        kpi('NETO total', gan(netoTot), costoTot === null ? 'sin precio verificado' : 'recibido − costo de conseguir las fondeadas (' + $m(costoTot) + ')') +
        kpi('NETO por mes', gan(netoTot === null ? null : netoTot / n), costoMes === null ? '' : 'costo por mes: ' + $m(costoMes)) +
        kpi('Mejor mes / peor mes', $m(mejor.rec10) + ' / ' + $m(peor.rec10), mesTxt(mejor.ym) + ' / ' + mesTxt(peor.ym)) +
        kpi('Cuentas que cobraron al menos 1 vez', Math.round(100 * cob / n) + '%', (grande ? 'ganaron el día grande: ' + Math.round(100 * hin / n) + '% · ' : '') + 'quemadas ' + Math.round(100 * quem / n) + '% · siguen vivas ' + Math.round(100 * vivas / n) + '%') +
        '</div>' +
        '<div class="hint" style="margin-top:8px"><b>Costo de conseguir ' + NF + ' fondeada' + (NF > 1 ? 's' : '') + ' en un mes</b> = ' + NF + ' × precio' + (c && c.meses > 1 ? ' × ' + c.meses + ' meses' : '') + ' ÷ ' + (e.directa ? '1 (directa)' : 'probabilidad de pasar (' + f1(100 * e.P) + '%)') +
        (c && c.activ ? ' + ' + NF + ' × activación' : '') + (costoMes === null ? ' (sin precio)' : ' = ' + $m(costoMes)) + '. Equivale a comprar unas ' + f1(evalsMes) + ' evaluaciones al mes (promedio matemático).</div>' +
        '<div class="table-wrap"><table><tr><th>Arranca</th><th>¿Cobraron?</th><th class="n">Retiros</th><th class="n">Recibido (' + NF + ' cuenta' + (NF > 1 ? 's' : '') + ')</th><th class="n">Neto del mes</th><th class="n">Días</th><th>Cómo terminó</th></tr>';
      filas.forEach(function (fi) {
        var r = fi.r;
        var est = r.estado === 'quemada' ? '<span class="tag q">quemada</span>' : (r.estado === 'sigue viva' ? '<span class="tag v">sigue viva</span>' : '<span class="tag ok">terminó (máx. retiros)</span>');
        var det = '<details><summary>ver</summary><div class="note">' +
          (grande ? (r.hinch ? 'Día grande ganado el ' + fechaTxt(r.hinchFecha) + '. ' : 'No ganó el día grande. ') : '') +
          (r.pagos.length ? 'Retiros: ' + r.pagos.map(function (p) { return fechaTxt(p.f) + ' ' + $m(p.bruto) + ' (te quedan ' + $m(p.neto) + ')'; }).join(' · ') : 'Sin retiros.') +
          ' Termina el ' + fechaTxt(r.fin) + ' con saldo ' + (r.saldo >= 0 ? '+' : '') + $m(r.saldo) + ' sobre el inicial. ' + r.trades + ' trades.' +
          '</div><div data-dia="' + filasB.length + '"></div></details>';
        filasB.push(r);
        h += '<tr><td>' + mesTxt(fi.ym) + '</td><td>' + (r.npay ? 'Sí' : 'No') + '</td><td class="n">' + r.npay + '</td><td class="n">' + $m(fi.rec10) + '</td><td class="n">' + gan(fi.neto) +
          '</td><td class="n">' + r.dias + '</td><td>' + est + ' ' + det + '</td></tr>';
      });
      h += '</table></div><details style="margin-top:6px"><summary>Cómo se simula el mercado real</summary><div class="note">' +
        'Sale en el objetivo, en el stop, en el piso del drawdown (en las intradía, con el pico real del trade) o al cierre de las 16:00. ' +
        (NF > 1 ? 'Las ' + NF + ' cuentas de un mes hacen los mismos trades (es el mismo mercado), así que el resultado es <b>' + NF + ' × una cuenta</b>. ' : '') + (cfd
          ? 'Cuenta CFD operada en el US100 (el CFD del Nasdaq 100), simulado con el NQ de 1 minuto porque el US100 sigue al Nasdaq 100 (puede haber pequeñas diferencias de precio, spread y horario frente al futuro); ' +
            '1 lote = $1 por punto (lotes con decimales, de 0.01 en 0.01). Revisa en tu plataforma cuánto vale el lote del US100 en tu firma (el tamaño del contrato cambia entre brokers); entra al precio de apertura de las 9:30 y sale exacto en el objetivo o el stop (sin comisiones, spread, swap ni deslizamiento). '
          : 'NQ de 1 minuto convertido a MNQ ($2 por punto por contrato); entra al precio de apertura de las 9:30 y sale exacto en el objetivo o el stop (sin comisiones ni deslizamiento). ') +
        'Dentro de cada vela de 1 minuto se supone el orden apertura → mínimo → máximo → cierre si la vela sube, y apertura → máximo → mínimo → cierre si baja. ' +
        'El día del retiro no se opera (igual que la matemática).' + (P.emb && !P.sinGrande ? ' Si el día grande cierra a las 16:00 sin tocar objetivo ni stop, al día siguiente se sigue buscando llegar a +' + $m(P.big) + '.' : '') + '</div></details>';
      el('B').innerHTML = h;
      el('B')._filas = filasB; el('B')._gan = gan; el('B')._uni = cfd ? ' lotes US100' : ' MNQ';
    }

    // detalle dia por dia: se dibuja solo al abrir "ver" (para no cargar el telefono)
    el('B').addEventListener('toggle', function (ev) {
      var d = ev.target; if (!d.open) return;
      var box = d.querySelector('[data-dia]'); if (!box || box.childNodes.length) return;
      var r = el('B')._filas[+box.getAttribute('data-dia')], gan = el('B')._gan;
      box.innerHTML = '<div class="table-wrap" style="max-height:60vh;overflow:auto"><table><tr><th>Día</th><th>Qué pasó</th><th class="n">Resultado</th><th class="n">Saldo</th></tr>' +
        r.lineas.map(function (l) {
          var q2 = l.r === 0 ? 'Retiro de ' + $m(l.pago) : (l.r === 1 ? 'Espera (sin operar)' :
            (l.t.build ? 'Día grande' : 'Día chico') + ' ' + l.t.con + (el('B')._uni || ' MNQ') + ' · TP ' + $m(l.t.TP) + ' / SL ' + $m(l.t.SL) + ' → ' +
            (l.t.tipo === 'tp' ? 'objetivo' : (l.t.tipo === 'sl' ? (l.vivo ? 'stop' : 'stop / piso: quemada') : (l.vivo ? 'cierre 16:00' : 'cierre: quemada'))));
          return '<tr><td>' + fechaTxt(l.f) + '</td><td>' + q2 + '</td><td class="n">' + (l.r === 2 ? gan(l.t.pnl) : '') + '</td><td class="n">' + $m(l.p) + '</td></tr>';
        }).join('') + '</table></div>';
    }, true);

    var ultimoA = null;
    function calcular(soloB) {
      var e = porId[sel.value]; if (!e) return;
      var F = getF(e.fund), u = leer();
      var t0 = performance.now();
      var fd = datos.fondeadas[e.fund];
      if (modo === 'bal' && fd.best) pintarBal(actual(), u);
      var key = e.id + '|' + modoRk + '|' + ajusteRk + '|' + ajusteA + '|' + JSON.stringify(u);
      if (!soloB || !ultimoA || ultimoA.key !== key) {
        var rU = runMath(F, planActivo(e, F, u), 10000, 250, 7);
        var rB = fd.best ? runMath(F, polDeRanking(fd.best.pol, F), 10000, 250, 7) : null;
        ultimoA = { key: key };
        seccionA(e, F, u, rU, rB, fd.best);
      }
      seccionB(e, F, u);
      el('tiempo').textContent = 'Calculado en ' + Math.round(performance.now() - t0) + ' ms.';
    }

    var tm = null;
    function pronto() { refrescar(); clearTimeout(tm); tm = setTimeout(function () { calcular(false); }, 350); }
    function cambioCuenta() {
      var c = actual(); if (!c) return;
      tipoContrato(c.e, c.F); ajusteRk = null; ajusteA = null;
      infoCuenta(c.e, c.F);
      if (!c.b) ponerModo('yo');
      if (modoRk) llenarDesdeRanking(c);      // con el plan del ranking: "mi propio plan" arranca desde el plan de esta cuenta
      if (modo === 'bal') aplicarBalanceado(c);
      ponerBarras(); pronto();
    }
    q.addEventListener('input', function () { llenar(q.value); cambioCuenta(); });
    sel.addEventListener('change', cambioCuenta);
    [].forEach.call(container.querySelectorAll('[data-modo]'), function (b) {
      b.addEventListener('click', function () {
        var c = actual(); if (!c) return;
        var m = b.getAttribute('data-modo');
        if (m !== 'yo' && !c.b) return;
        ponerModo(m);
        if (m === 'rk') { ajusteRk = null; ajusteA = null; }
        if (m === 'bal') aplicarBalanceado(c);
        ponerBarras(); pronto();
      });
    });
    ['gr', 'tpg', 'slg', 'cg', 'tpc', 'slc', 'cc', 'nf'].forEach(function (x) { el(x).addEventListener('input', pronto); el(x).addEventListener('change', pronto); });
    el('tpg').addEventListener('input', function () {
      var c = actual(), v = parseFloat(el('tpg').value), g = el('rgg'); if (!c || !(v > 0)) return;
      if (v > +g.max) g.max = rangoBarra(c.F, v);
      g.value = v;
    });
    el('rgg').addEventListener('input', function () { el('tpg').value = el('rgg').value; pronto(); });
    [].forEach.call(container.querySelectorAll('[data-ret]'), function (b) {
      b.addEventListener('click', function () {
        retiro = b.getAttribute('data-ret');
        marcar('[data-ret]', function (o) { return o === b; });
        pronto();
      });
    });
    [].forEach.call(container.querySelectorAll('[data-per]'), function (b) {
      b.addEventListener('click', function () {
        periodo = +b.getAttribute('data-per');
        marcar('[data-per]', function (o) { return o === b; });
        calcular(true);
      });
    });
    el('rg').addEventListener('input', function () {
      var c = actual(); if (!c || !c.b) return;
      var b = c.b, r = el('rg'), v = +r.value;
      var K0 = b.pol.K === undefined ? null : b.pol.K;
      if (b.pol.embudo) ajusteRk = v === b.pol.big ? null : v;
      else if (v >= +r.max) ajusteRk = K0 === null ? null : INF;   // al final de la barra = sin tope
      else ajusteRk = v === K0 ? null : v;
      pronto();
    });
    el('aSeg').addEventListener('click', function (ev) {
      var t = ev.target.closest('[data-a]'), c = actual(); if (!t || !c || !c.b) return;
      var A = +t.getAttribute('data-a');
      ajusteA = A === c.b.pol.A ? null : A;
      ponerBarras(); pronto();
    });
    function usarFila(ev) {
      var tr = ev.target.closest('tr[data-v]'), R = el('balBox')._R, c = actual(); if (!tr || !R || !c || !c.b) return;
      aplicarVar(c.b, R.filas[+tr.getAttribute('data-v')].v);
      ponerBarras(); pronto();
    }
    el('balBox').addEventListener('click', usarFila);
    el('balBox').addEventListener('keydown', function (ev) { if (ev.key === 'Enter' || ev.key === ' ') { ev.preventDefault(); usarFila(ev); } });
    el('rgr').addEventListener('click', function () { ajusteRk = null; ajusteA = null; ponerBarras(); pronto(); });

    // arranque: siempre con el plan del ranking si la cuenta lo tiene
    llenar('');
    sel.value = def;
    var c0 = actual();
    if (c0) {
      ponerModo(c0.b ? 'rk' : 'yo');
      tipoContrato(c0.e, c0.F);
      infoCuenta(c0.e, c0.F);
      if (pedida && c0.b) llenarDesdeRanking(c0);     // abierto con el botón 🧪 de una cuenta: "mi propio plan" arranca desde su plan
      ponerBarras(); refrescar();
      calcular(false);
    }
  };

  // para pruebas (node / consola)
  window.rkSimulador.motor = { dia: dia, tradeMate: tradeMate, nuevaCuenta: nuevaCuenta, prepF: prepF, polDeRanking: polDeRanking, polUsuario: polUsuario, runMath: runMath,
    decodeMercado: decodeMercado, salidaDia: salidaDia, runMercado: runMercado, dinero: dinero, costoCuenta: costoCuenta };
})();
