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
    var k = 2 * con / 4;                         // MNQ: $2 por punto por contrato; datos en cuartos de punto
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

  // una cuenta que arranca el dia i0 y sigue hasta quemarse, terminar o acabar los datos
  function runMercado(F, P, dias, i0, cGrande, cChico, conDetalle) {
    var s = nuevaCuenta({});
    if (P.sinGrande) s.bigdone = true;
    var ctx = { dias: dias, i: i0, cGrande: cGrande, cChico: cChico, out: {} };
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
    '.rks h3{margin:0 0 6px;font-size:17px}.rks h4{margin:12px 0 6px;font-size:14px}' +
    '.rks .note{font-size:13px;color:var(--muted);line-height:1.45}' +
    '.rks .rks-row{display:flex;flex-wrap:wrap;gap:10px;align-items:flex-end}' +
    '.rks .rks-f{display:flex;flex-direction:column;gap:4px;min-width:0;flex:1 1 140px}' +
    '.rks .rks-f.w2{flex:2 1 260px}' +
    '.rks label{font-size:12.5px;color:var(--muted)}' +
    '.rks input[type=number],.rks input[type=search],.rks select{font:inherit;font-size:15px;min-height:38px;padding:7px 10px;border:1px solid var(--line2);border-radius:10px;background:var(--card2);color:var(--ink);width:100%;min-width:0}' +
    '.rks input:focus,.rks select:focus{outline:none;border-color:var(--accent);box-shadow:0 0 0 3px var(--accent-bg)}' +
    '.rks fieldset{border:1px solid var(--line);border-radius:12px;padding:10px 12px;margin:10px 0 0;min-width:0}' +
    '.rks legend{font-weight:600;font-size:14px;padding:0 6px;color:var(--ink)}' +
    '.rks .chk{display:inline-flex;align-items:center;gap:8px;min-height:32px;font-size:14px;color:var(--ink);cursor:pointer}' +
    '.rks .chk input{width:20px;height:20px;accent-color:var(--accent)}' +
    '.rks .pts{font-size:12px;color:var(--faint,var(--muted))}' +
    '.rks .cap{font-size:12.5px;color:var(--amber);background:var(--amber-bg);border-radius:8px;padding:6px 9px;margin-top:8px}' +
    '.rks .seg{display:flex;flex-wrap:wrap;gap:6px}' +
    '.rks .seg button,.rks .btn2{font:inherit;font-size:13.5px;min-height:34px;padding:6px 14px;border-radius:999px;border:1px solid var(--line2);background:var(--card2);color:var(--ink);cursor:pointer}' +
    '.rks .seg button.on{background:var(--accent-bg);border-color:var(--accent);font-weight:700}' +
    '.rks .btn1{font:inherit;font-size:14px;min-height:38px;padding:8px 18px;border-radius:10px;border:1px solid var(--accent);background:var(--accent);color:#04140b;font-weight:700;cursor:pointer}' +
    '.rks .kpis{display:flex;flex-wrap:wrap;gap:10px;margin-top:8px}' +
    '.rks .kpi{flex:1 1 160px;min-width:0;background:var(--card2);border:1px solid var(--line);border-radius:12px;padding:10px 12px;display:flex;flex-direction:column}' +
    '.rks .kpi .k{font-size:12px;color:var(--muted)}' +
    '.rks .kpi .v{font-size:20px;font-weight:700;margin-top:4px;overflow-wrap:anywhere}' +
    '.rks .kpi .s{font-size:11.5px;color:var(--muted);margin-top:3px}' +
    '.rks .pos{color:var(--accent-ink,var(--accent))}.rks .neg{color:var(--red-ink,#ff8f80)}' +
    '.rks .table-wrap{max-width:100%;overflow-x:auto;-webkit-overflow-scrolling:touch;border:1px solid var(--line);border-radius:10px;margin-top:8px}' +
    '.rks table{width:100%;border-collapse:collapse;font-size:13px}' +
    '.rks th,.rks td{padding:6px 8px;border-bottom:1px solid var(--line);text-align:left;vertical-align:top}' +
    '.rks th{background:var(--card2);color:var(--muted);font-weight:500;font-size:12px}' +
    '.rks td.n,.rks th.n{text-align:right;white-space:nowrap}' +
    '.rks tr.tu td{background:var(--accent-bg)}' +
    '.rks details summary{cursor:pointer;color:var(--accent-ink,var(--accent));min-height:28px;padding:4px 0;display:inline-block}' +
    '.rks .tag{font-size:11px;padding:1px 7px;border-radius:8px;background:var(--card2);border:1px solid var(--line2);white-space:nowrap}' +
    '.rks .tag.q{background:var(--red-bg,rgba(255,90,70,.14));border-color:transparent}' +
    '.rks .tag.v{background:var(--blue-bg,rgba(25,201,255,.14));border-color:transparent}' +
    '.rks .tag.ok{background:var(--accent-bg);border-color:transparent}' +
    '.rks ul{margin:4px 0 0 18px;padding:0}.rks li{margin:2px 0}' +
    '@media (max-width:600px){.rks input[type=number],.rks input[type=search],.rks select{font-size:16px}.rks .kpi{flex:1 1 140px}.rks .kpi .v{font-size:18px}}';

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
  function trailTxt(t) { return t === 1 ? 'intradía (sigue el pico del trade)' : (t === 2 ? 'fijo' : 'de fin de día'); }

  function reglasTxt(F) {
    var f = F.raw, out = [];
    var dd = 'Drawdown ' + $m(F.D) + ' ' + trailTxt(F.trail);
    if (F.lt !== null) dd += '; se congela en ' + (F.lf >= 0 ? '+' : '') + $m(F.lf) + ' al llegar a +' + $m(F.lt);
    out.push(dd);
    if (F.dllRaw) out.push('Límite de pérdida diaria ' + $m(F.dllRaw) + ' (el stop nunca pasa de ' + $m(F.dll) + ' = 90%)');
    if (F.n) out.push('Días mínimos: ' + F.n + ' días con ganancia de al menos ' + $m(F.q) + ' antes de cada retiro');
    else out.push('No pide días mínimos');
    if (F.cons) out.push('Consistencia: el mejor día no puede pasar del ' + Math.round(F.cons[0] * 100) + '% de la ganancia del ciclo');
    if (F.cmin[0] > 1) out.push('Ganancia mínima del ciclo para retirar: ' + $m(F.cmin[0]));
    if (F.B) out.push('Colchón: el saldo debe quedar sobre +' + $m(F.B));
    var cap = F.cap[0] >= INF / 10 ? 'sin tope' : 'tope ' + $m(F.cap[0]) + (F.cap[4] !== F.cap[0] ? ' (luego ' + $m(F.cap[4]) + ')' : '');
    out.push('Retiro mínimo ' + $m(F.minpay) + ', ' + cap + (F.pct ? ', máximo ' + Math.round(F.pct * 100) + '% de la ganancia' : ''));
    if (F.freq[0] > 1) out.push('Espera entre retiros: ' + F.freq[0] + ' días');
    out.push('Te quedas con el ' + Math.round(F.neto * 100) + '% · máximo ' + F.maxN + ' retiros' + (F.ttot < INF / 10 ? ' · tope total ' + $m(F.ttot) : ''));
    if (F.reset) out.push('Después de cada retiro el drawdown vuelve a empezar bajo el saldo nuevo');
    return out;
  }

  function planRankingTxt(pol, F) {
    var P = polDeRanking(pol, F);
    var sl = function (v) { return v >= INF / 10 ? 'todo el margen' : $m(v); };
    if (P.emb) return 'Día grande de ' + $m(P.big) + ' con stop ' + sl(INF) + '; después días de ' + $m(P.tpq) + ' con stop ' + sl(P.sig) + '; retiro apenas se pueda (saca el máximo permitido).';
    return 'Sube hasta poder retirar ' + $m(Math.max(Math.min(P.A, F.cap[0]), F.minpay)) + ' (objetivo por día ' + (P.K >= INF / 10 ? 'lo que falte' : 'hasta ' + $m(P.K)) +
      ', stop ' + sl(P.slb) + ')' + (F.n ? '; días mínimos de ' + $m(P.tpq) + ' con stop ' + sl(P.sig) : '') + '; saca el máximo permitido.';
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

  window.rkSimulador = function (container, datos, opts) {
    if (!container || !datos) return;
    var uid = 'rks' + Math.random().toString(36).slice(2, 7);
    if (!document.getElementById('rks-css')) {
      var st = document.createElement('style'); st.id = 'rks-css'; st.textContent = CSS; document.head.appendChild(st);
    }
    var dllf = datos.DLL_F || DLL_F;
    var cuentas = datos.cuentas.slice().sort(function (a, b) { return nombreCuenta(a).localeCompare(nombreCuenta(b), 'es', { numeric: true }); });
    var porId = {}; cuentas.forEach(function (e) { porId[e.id] = e; });
    var dias = decodeMercado(datos.mercado);
    var Fcache = {};
    function getF(fid) { return Fcache[fid] || (Fcache[fid] = prepF(datos.fondeadas[fid], dllf)); }
    // la que usa Andrés: Lucid Flex 50K SIN límite diario (su día grande lleva stop de $2,000)
    var pedida = opts && opts.cuenta && porId[opts.cuenta] ? opts.cuenta : null;   // cuenta pedida desde el ranking (botón Simular)
    var def = pedida || ['LF_off40_50', 'LF_off50_50', 'LF_on40_50'].filter(function (k) { return porId[k]; })[0] || cuentas[0].id;
    var id = function (x) { return uid + '-' + x; };

    container.innerHTML =
      '<div class="rks">' +
      '<div class="card"><h3>🎯 Simulador de fondeada</h3>' +
      '<div class="note">Elige la cuenta, pon tu plan (objetivo y stop del día grande y de los días siguientes) y mira cómo cambia la matemática y cómo le habría ido en el Nasdaq real.</div>' +
      '<div class="rks-row" style="margin-top:10px">' +
      '<div class="rks-f"><label for="' + id('q') + '">Buscar cuenta</label><input type="search" id="' + id('q') + '" placeholder="Ej.: lucid flex 50" autocomplete="off"></div>' +
      '<div class="rks-f w2"><label for="' + id('cta') + '">Cuenta (evaluación → fondeada)</label><select id="' + id('cta') + '"></select></div>' +
      '</div><div id="' + id('info') + '" class="note" style="margin-top:8px"></div></div>' +

      '<div class="card"><h3>Tu plan en la fondeada</h3>' +
      '<fieldset><legend>Día grande</legend>' +
      '<label class="chk" for="' + id('gr') + '"><input type="checkbox" id="' + id('gr') + '" checked> Hacer el día grande (el primer trade de la fondeada)</label>' +
      '<div class="rks-row">' +
      '<div class="rks-f"><label for="' + id('tpg') + '">Take profit ($)</label><input type="number" inputmode="decimal" min="1" step="50" id="' + id('tpg') + '" value="3400"><span class="pts" id="' + id('tpgp') + '"></span></div>' +
      '<div class="rks-f"><label for="' + id('slg') + '">Stop loss ($)</label><input type="number" inputmode="decimal" min="1" step="50" id="' + id('slg') + '" value="2000"><span class="pts" id="' + id('slgp') + '"></span></div>' +
      '<div class="rks-f"><label for="' + id('cg') + '">Contratos MNQ</label><input type="number" inputmode="numeric" min="1" step="1" id="' + id('cg') + '" value="10"></div>' +
      '</div></fieldset>' +
      '<fieldset><legend>Días siguientes / días mínimos</legend><div class="rks-row">' +
      '<div class="rks-f"><label for="' + id('tpc') + '">Take profit ($)</label><input type="number" inputmode="decimal" min="1" step="10" id="' + id('tpc') + '" value="150"><span class="pts" id="' + id('tpcp') + '"></span></div>' +
      '<div class="rks-f"><label for="' + id('slc') + '">Stop loss ($)</label><input type="number" inputmode="decimal" min="1" step="10" id="' + id('slc') + '" value="450"><span class="pts" id="' + id('slcp') + '"></span></div>' +
      '<div class="rks-f"><label for="' + id('cc') + '">Contratos MNQ</label><input type="number" inputmode="numeric" min="1" step="1" id="' + id('cc') + '" value="5"></div>' +
      '</div></fieldset>' +
      '<fieldset><legend>Retiro</legend><div class="seg" role="radiogroup" aria-label="Retiro">' +
      '<button type="button" role="radio" aria-checked="true" class="on" data-ret="min">Lo mínimo apenas se pueda</button>' +
      '<button type="button" role="radio" aria-checked="false" data-ret="max">El máximo permitido apenas se pueda</button>' +
      '</div><div class="note" id="' + id('retn') + '" style="margin-top:6px"></div></fieldset>' +
      '<fieldset><legend>Mercado real</legend><div class="rks-row">' +
      '<div class="rks-f"><label for="' + id('nf') + '">Fondeadas nuevas por mes</label><input type="number" inputmode="numeric" min="1" step="1" id="' + id('nf') + '" value="3"></div>' +
      '<div class="rks-f w2 note" id="' + id('nfeq') + '" style="align-self:end"></div>' +
      '</div></fieldset>' +
      '<div id="' + id('caps') + '"></div>' +
      '<div class="rks-row" style="margin-top:12px"><button type="button" class="btn1" id="' + id('calc') + '">Calcular</button>' +
      '<button type="button" class="btn2" id="' + id('usar') + '">Usar el plan del ranking</button>' +
      '<span class="note" id="' + id('tiempo') + '"></span></div></div>' +

      '<div class="card" id="' + id('A') + '"></div>' +
      '<div class="card" id="' + id('B') + '"></div>' +
      '</div>';

    var el = function (x) { return document.getElementById(id(x)); };
    var sel = el('cta'), q = el('q');
    var retiro = 'min', periodo = 3, modoRk = false;   // modoRk = usar el plan EXACTO del ranking (no el de las casillas)

    function llenar(filtro) {
      var f = (filtro || '').toLowerCase().split(/\s+/).filter(Boolean);
      var cur = sel.value || def, html = '', hay = false;
      cuentas.forEach(function (e) {
        var t = (nombreCuenta(e) + ' ' + (e.tam / 1000) + 'k ' + e.id).toLowerCase();
        if (f.every(function (w) { return t.indexOf(w) >= 0; })) {
          html += '<option value="' + esc(e.id) + '"' + (e.id === cur ? ' selected' : '') + '>' + esc(nombreCuenta(e)) + (e.directa ? ' (directa)' : '') + '</option>';
          if (e.id === cur) hay = true;
        }
      });
      sel.innerHTML = html || '<option value="">(nada coincide)</option>';
      if (!hay && html) sel.selectedIndex = 0;
    }
    llenar('');
    sel.value = def;

    function leer() {
      var g = function (x) { var v = parseFloat(el(x).value); return isFinite(v) && v > 0 ? v : null; };
      return { grande: el('gr').checked, tpGrande: g('tpg') || 3400, slGrande: g('slg') || 2000, cGrande: Math.max(1, Math.round(g('cg') || 10)),
        tpChico: g('tpc') || 150, slChico: g('slc') || 450, cChico: Math.max(1, Math.round(g('cc') || 5)), retiro: retiro,
        nf: Math.max(1, Math.round(g('nf') || 3)) };
    }

    function planActivo(e, F, u) {
      var b = datos.fondeadas[e.fund].best;
      return modoRk && b ? polDeRanking(b.pol, F) : polUsuario(u, F);
    }

    function infoCuenta(e, F) {
      var c = costoCuenta(e);
      var precio = c ? $m(e.precio) + (e.mensual ? '/mes' : '') + (c.activ ? ' + ' + $m(c.activ) + ' activación' : '') : 'sin precio verificado';
      var h = '<b>' + esc(nombreCuenta(e)) + '</b> · ' + (e.tam / 1000) + 'K · precio ' + precio +
        (e.directa ? ' · cuenta directa (sin evaluación)' : ' · la pasan ' + f1(10 * e.P) + ' de 10' + (e.dias ? ' (en ~' + f1(e.dias) + ' días)' : '')) +
        '<br>Fondeada: <b>' + esc(F.raw.nom) + '</b><ul>' + reglasTxt(F).map(function (x) { return '<li>' + esc(x) + '</li>'; }).join('') + '</ul>' +
        (F.raw.nota ? '<details><summary>Nota de la ficha</summary>' + esc(F.raw.nota) + '</details>' : '');
      el('info').innerHTML = h;
    }

    function notasPlan(u, F) {
      var notas = [];
      el('tpgp').textContent = '= ' + pts(u.tpGrande / (2 * u.cGrande)) + ' puntos';
      el('slgp').textContent = '= ' + pts(u.slGrande / (2 * u.cGrande)) + ' puntos';
      el('tpcp').textContent = '= ' + pts(u.tpChico / (2 * u.cChico)) + ' puntos';
      el('slcp').textContent = '= ' + pts(u.slChico / (2 * u.cChico)) + ' puntos';
      // stop del dia grande al arrancar (margen = drawdown completo)
      if (u.grande) {
        var lim = Math.min(F.D, F.dll, F.fcap, F.rr * u.tpGrande);
        if (u.slGrande > lim + 1e-6) {
          var por = lim === F.dll ? 'el límite diario es ' + $m(F.dllRaw) + ' y se usa máximo el 90%' :
            (lim === F.D ? 'el margen hasta el drawdown es ' + $m(F.D) : (lim === F.fcap ? 'la cuenta limita la pérdida por trade' : 'la cuenta exige una relación riesgo/beneficio'));
          notas.push('El stop del día grande queda en <b>' + $m(lim) + '</b> (no ' + $m(u.slGrande) + ') porque ' + por + '. En puntos: ' + pts(lim / (2 * u.cGrande)) + '.');
        }
      }
      var limc = Math.min(F.dll, F.fcap, F.rr * u.tpChico);
      if (u.slChico > limc + 1e-6) notas.push('El stop de los días siguientes queda en <b>' + $m(limc) + '</b> por el límite diario / regla de la cuenta.');
      notas.push('Además, cualquier stop se recorta al margen que quede hasta el drawdown ese día (como en la matemática del ranking).');
      if (F.n && u.tpChico < F.q - 1e-9) notas.push('Ojo: con objetivo de ' + $m(u.tpChico) + ' un día ganado NO cuenta como día mínimo (la cuenta pide al menos ' + $m(F.q) + ').');
      if (!F.n) notas.push('Esta cuenta no pide días mínimos: después del día grande se sigue con días chicos y se pide el retiro el primer día que se pueda.');
      if (F.cons) notas.push('Esta cuenta tiene consistencia: si un día pesa demasiado, se hacen días chicos de "arreglo" hasta poder retirar (como el motor).');
      if (modoRk) {
        var b = datos.fondeadas[porId[sel.value].fund].best;
        notas = ['<b>Usando el plan exacto del ranking:</b> ' + esc(planRankingTxt(b.pol, F)) +
          (polDeRanking(b.pol, F).emb ? '' : ' Cada trade apunta a lo que falta para el retiro (con el tope de consistencia de la cuenta) y el stop es todo el margen, recortado al límite diario.') +
          ' Si cambias el objetivo, el stop o el retiro, pasa a usar tu plan de las casillas.'];
      }
      el('caps').innerHTML = '<div class="cap">' + notas.join('<br>') + '</div>';
      el('retn').textContent = retiro === 'min'
        ? 'Pides el retiro el primer día permitido y sacas el mínimo (' + $m(F.minpay) + '); el resto se queda como colchón.'
        : 'Pides el retiro el primer día permitido y sacas todo lo que la cuenta deja (como el ranking).';
    }

    function filaComp(lbl, a, b, fmt, nota) {
      return '<tr><td>' + lbl + (nota ? '<div class="note">' + nota + '</div>' : '') + '</td><td class="n"><b>' + fmt(a) + '</b></td><td class="n">' + fmt(b) + '</td></tr>';
    }

    function seccionA(e, F, u, rU, rB, best) {
      var dU = dinero(e, rU), dB = rB ? dinero(e, rB) : null;
      u = Object.assign({}, u, { grande: planActivo(e, F, u).emb && !planActivo(e, F, u).sinGrande });
      var x = function (v) { return v === null || v === undefined ? '—' : '$' + v.toFixed(2); };
      var gan = function (v) { return v === null || v === undefined ? '—' : '<span class="' + (v >= 0 ? 'pos' : 'neg') + '">' + $m(v) + '</span>'; };
      var h = '<h3>A · Matemática (moneda justa, 10,000 simulaciones)</h3>' +
        '<div class="note">Cada trade gana con probabilidad stop ÷ (stop + objetivo), 1 trade por día, hasta 250 días. ' +
        (e.directa ? 'Cuenta directa: no hay evaluación.' : 'Se combina con la evaluación: de 10 evaluaciones pasan ' + f1(dU.pasan) + '.') + '</div>' +
        '<div class="kpis">' +
        kpi('Por cada $1 que pagas', dU.x === null ? '—' : x(dU.x), 'recibes ÷ pagas') +
        kpi('Ganancia neta por 10 evals', gan(dU.gan), dU.pag === null ? 'sin precio verificado' : 'recibes ' + $m(dU.rec) + ' − pagas ' + $m(dU.pag)) +
        kpi('Promedio que deja cada fondeada', $m(rU.media), 'si cobra: ' + $m(rU.si_cobra)) +
        kpi('Cobran (de 10 fondeadas)', f1(10 * rU.p_retiro), u.grande ? 'hinchan el día grande: ' + f1(10 * rU.p_hinch) + ' de 10' : '') +
        kpi('Se queman sin cobrar (de 10 evals)', f1(dU.quem), 'no pasan o se queman antes del 1.er retiro') +
        kpi('Retiros por fondeada', f1(rU.retiros), 'llegan al máximo de retiros: ' + f1(10 * rU.p_tope) + ' de 10') +
        '</div>' +
        '<h4>' + (modoRk ? 'Plan del ranking (recalculado aquí) frente al resultado del ranking' : 'Tu plan frente al mejor plan del ranking') + '</h4>' +
        '<div class="table-wrap"><table><tr><th>Por cada 10 evaluaciones</th><th class="n">' + (modoRk ? 'Aquí (plan del ranking)' : 'Tu plan') + '</th><th class="n">Mejor del ranking</th></tr>' +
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
        (best ? '<div class="note" style="margin-top:6px"><b>Mejor plan del ranking:</b> ' + esc(planRankingTxt(best.pol, F)) +
          ' (el ranking en Python dio ' + $m(best.fin.media) + ' por fondeada, cobran ' + f1(10 * best.fin.p_retiro) + ' de 10; aquí se recalcula con el mismo motor).</div>' : '');
      el('A').innerHTML = h;
    }
    function kpi(k, v, s) { return '<div class="kpi"><div class="k">' + k + '</div><div class="v">' + v + '</div>' + (s ? '<div class="s">' + s + '</div>' : '') + '</div>'; }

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
        ? 'Cuenta directa: compras ' + NF + ' cuenta' + (NF > 1 ? 's' : '') + ' al mes' + (costoMes === null ? '.' : ' = <b>' + $m(costoMes) + '</b> al mes.')
        : 'Equivale a comprar unas <b>' + f1(evalsMes) + ' evaluaciones</b> al mes (pasan ' + f1(10 * e.P) + ' de 10)' +
          (costoMes === null ? ' (sin precio verificado).' : ' = <b>' + $m(costoMes) + '</b> al mes.');
      var filasB = [];
      u = Object.assign({}, u, { grande: P.emb && !P.sinGrande });
      var filas = [], tot = 0, cob = 0, mejor = null, peor = null, totPagos = 0, quem = 0, vivas = 0, hin = 0;
      lista.forEach(function (i0) {
        var r = runMercado(F, P, dias, i0, u.cGrande, u.cChico, true);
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
      var h = '<h3>B · Mercado real (Nasdaq)</h3>' +
        '<div class="seg" role="radiogroup" aria-label="Periodo">' +
        '<button type="button" role="radio" data-per="3" aria-checked="' + (periodo === 3) + '"' + (periodo === 3 ? ' class="on"' : '') + '>Últimos 3 años</button>' +
        '<button type="button" role="radio" data-per="1" aria-checked="' + (periodo === 1) + '"' + (periodo === 1 ? ' class="on"' : '') + '>Último año</button></div>' +
        '<div class="note" style="margin-top:8px">Cada mes, el primer día de trading arrancan <b>' + NF + ' fondeada' + (NF > 1 ? 's' : '') + '</b> (las evaluaciones ya están pasadas). Solo compras, 1 trade por día a la apertura de las 9:30 (hora de Nueva York), mismo plan. ' +
        'Sale en el objetivo, en el stop, en el piso del drawdown (en las intradía, con el pico real del trade) o al cierre de las 16:00. ' +
        (NF > 1 ? 'Las ' + NF + ' cuentas de un mes hacen los mismos trades (es el mismo mercado), así que el resultado es <b>' + NF + ' × una cuenta</b>. ' : '') +
        'Las cuentas siguen de un mes a otro hasta quemarse, llegar al máximo de retiros o acabarse los datos (' + fechaTxt(dias[dias.length - 1].f) + ').</div>' +
        '<div class="kpis">' +
        kpi('Recibido total (' + n + ' meses × ' + NF + ' fondeada' + (NF > 1 ? 's' : '') + ')', $m(tot), totPagos * NF + ' retiros en total') +
        kpi('Recibido por mes', '<span class="pos">' + $m(tot / n) + '</span>', 'promedio de cada grupo de ' + NF + ' fondeada' + (NF > 1 ? 's' : '')) +
        kpi('Costo de las evaluaciones por mes', costoMes === null ? '—' : '<span class="neg">' + $m(costoMes) + '</span>',
          costoMes === null ? 'sin precio verificado' : (e.directa ? NF + ' cuenta' + (NF > 1 ? 's' : '') + ' directa' + (NF > 1 ? 's' : '') : 'unas ' + f1(evalsMes) + ' evaluaciones') +
          (c && c.activ ? ' + ' + NF + ' activaci' + (NF > 1 ? 'ones' : 'ón') : '') + ' para tener ' + NF + ' fondeada' + (NF > 1 ? 's' : '')) +
        kpi('NETO total', gan(netoTot), costoTot === null ? 'sin precio verificado' : 'recibido − costo de conseguir las fondeadas (' + $m(costoTot) + ')') +
        kpi('NETO por mes', gan(netoTot === null ? null : netoTot / n), costoMes === null ? '' : 'costo por mes: ' + $m(costoMes)) +
        kpi('Mejor mes / peor mes', $m(mejor.rec10) + ' / ' + $m(peor.rec10), mesTxt(mejor.ym) + ' / ' + mesTxt(peor.ym)) +
        kpi('Cuentas que cobraron al menos 1 vez', Math.round(100 * cob / n) + '%', (u.grande ? 'hincharon el día grande: ' + Math.round(100 * hin / n) + '% · ' : '') + 'quemadas ' + Math.round(100 * quem / n) + '% · siguen vivas ' + Math.round(100 * vivas / n) + '%') +
        '</div>' +
        '<div class="note" style="margin-top:6px"><b>Costo de conseguir ' + NF + ' fondeada' + (NF > 1 ? 's' : '') + ' en un mes</b> = ' + NF + ' × precio' + (c && c.meses > 1 ? ' × ' + c.meses + ' meses' : '') + ' ÷ ' + (e.directa ? '1 (directa)' : 'probabilidad de pasar (' + f1(100 * e.P) + '%)') +
        (c && c.activ ? ' + ' + NF + ' × activación' : '') + (costoMes === null ? ' (sin precio)' : ' = ' + $m(costoMes)) + '. Equivale a comprar unas ' + f1(evalsMes) + ' evaluaciones al mes (promedio matemático).</div>' +
        '<div class="table-wrap"><table><tr><th>Arranca</th><th>¿Cobraron?</th><th class="n">Retiros</th><th class="n">Recibido (' + NF + ' cuenta' + (NF > 1 ? 's' : '') + ')</th><th class="n">Neto del mes</th><th class="n">Días</th><th>Cómo terminó</th></tr>';
      filas.forEach(function (fi) {
        var r = fi.r;
        var est = r.estado === 'quemada' ? '<span class="tag q">quemada</span>' : (r.estado === 'sigue viva' ? '<span class="tag v">sigue viva</span>' : '<span class="tag ok">terminó (máx. retiros)</span>');
        var det = '<details><summary>ver</summary><div class="note">' +
          (u.grande ? (r.hinch ? 'Día grande ganado el ' + fechaTxt(r.hinchFecha) + '. ' : 'No hinchó el día grande. ') : '') +
          (r.pagos.length ? 'Retiros: ' + r.pagos.map(function (p) { return fechaTxt(p.f) + ' ' + $m(p.bruto) + ' (te quedan ' + $m(p.neto) + ')'; }).join(' · ') : 'Sin retiros.') +
          ' Termina el ' + fechaTxt(r.fin) + ' con saldo ' + (r.saldo >= 0 ? '+' : '') + $m(r.saldo) + ' sobre el inicial. ' + r.trades + ' trades.' +
          '</div><div data-dia="' + filasB.length + '"></div></details>';
        filasB.push(r);
        h += '<tr><td>' + mesTxt(fi.ym) + '</td><td>' + (r.npay ? 'Sí' : 'No') + '</td><td class="n">' + r.npay + '</td><td class="n">' + $m(fi.rec10) + '</td><td class="n">' + gan(fi.neto) +
          '</td><td class="n">' + r.dias + '</td><td>' + est + ' ' + det + '</td></tr>';
      });
      h += '</table></div><div class="note" style="margin-top:6px">Supuestos: NQ de 1 minuto convertido a MNQ ($2 por punto por contrato); entra al precio de apertura de las 9:30 y sale exacto en el objetivo o el stop (sin comisiones ni deslizamiento). ' +
        'Dentro de cada vela de 1 minuto se supone el orden apertura → mínimo → máximo → cierre si la vela sube, y apertura → máximo → mínimo → cierre si baja. ' +
        'El día del retiro no se opera (igual que la matemática).' + (P.emb ? ' Si el día grande cierra a las 16:00 sin tocar objetivo ni stop, al día siguiente se sigue buscando llegar a +' + $m(P.big) + '.' : '') + '</div>';
      el('B').innerHTML = h;
      el('B')._filas = filasB; el('B')._gan = gan;
      [].forEach.call(el('B').querySelectorAll('[data-per]'), function (b) {
        b.onclick = function () { periodo = +b.getAttribute('data-per'); calcular(true); };
      });
    }

    // detalle dia por dia: se dibuja solo al abrir "ver" (para no cargar el telefono)
    el('B').addEventListener('toggle', function (ev) {
      var d = ev.target; if (!d.open) return;
      var box = d.querySelector('[data-dia]'); if (!box || box.childNodes.length) return;
      var r = el('B')._filas[+box.getAttribute('data-dia')], gan = el('B')._gan;
      box.innerHTML = '<div class="table-wrap" style="max-height:60vh;overflow:auto"><table><tr><th>Día</th><th>Qué pasó</th><th class="n">Resultado</th><th class="n">Saldo</th></tr>' +
        r.lineas.map(function (l) {
          var q2 = l.r === 0 ? 'Retiro de ' + $m(l.pago) : (l.r === 1 ? 'Espera (sin operar)' :
            (l.t.build ? 'Día grande' : 'Día chico') + ' ' + l.t.con + ' MNQ · TP ' + $m(l.t.TP) + ' / SL ' + $m(l.t.SL) + ' → ' +
            (l.t.tipo === 'tp' ? 'objetivo' : (l.t.tipo === 'sl' ? (l.vivo ? 'stop' : 'stop / piso: quemada') : (l.vivo ? 'cierre 16:00' : 'cierre: quemada'))));
          return '<tr><td>' + fechaTxt(l.f) + '</td><td>' + q2 + '</td><td class="n">' + (l.r === 2 ? gan(l.t.pnl) : '') + '</td><td class="n">' + $m(l.p) + '</td></tr>';
        }).join('') + '</table></div>';
    }, true);

    var ultimoA = null;
    function calcular(soloB) {
      var e = porId[sel.value]; if (!e) return;
      var F = getF(e.fund), u = leer();
      notasPlan(u, F);
      var t0 = performance.now();
      var fd = datos.fondeadas[e.fund];
      var key = e.id + '|' + modoRk + '|' + JSON.stringify(u);
      if (!soloB || !ultimoA || ultimoA.key !== key) {
        var rU = runMath(F, planActivo(e, F, u), 10000, 250, 7);
        var rB = fd.best ? runMath(F, polDeRanking(fd.best.pol, F), 10000, 250, 7) : null;
        ultimoA = { key: key };
        seccionA(e, F, u, rU, rB, fd.best);
      }
      var t1 = performance.now();
      seccionB(e, F, u);
      var t2 = performance.now();
      el('tiempo').textContent = t1 - t0 > 1 ? 'Calculado en ' + Math.round(t2 - t0) + ' ms (matemática ' + Math.round(t1 - t0) + ' ms, mercado ' + Math.round(t2 - t1) + ' ms).'
        : 'Mercado recalculado en ' + Math.round(t2 - t1) + ' ms.';
    }

    var tm = null;
    function pronto() { clearTimeout(tm); tm = setTimeout(function () { calcular(false); }, 350); }
    function cambioCuenta() {
      var e = porId[sel.value]; if (!e) return;
      infoCuenta(e, getF(e.fund)); pronto();
    }
    q.addEventListener('input', function () { llenar(q.value); cambioCuenta(); });
    sel.addEventListener('change', cambioCuenta);
    ['gr', 'tpg', 'slg', 'tpc', 'slc'].forEach(function (x) { el(x).addEventListener('input', function () { modoRk = false; }); });
    ['gr', 'tpg', 'slg', 'cg', 'tpc', 'slc', 'cc', 'nf'].forEach(function (x) { el(x).addEventListener('input', pronto); el(x).addEventListener('change', pronto); });
    [].forEach.call(container.querySelectorAll('[data-ret]'), function (b) {
      b.addEventListener('click', function () {
        retiro = b.getAttribute('data-ret'); modoRk = false;
        [].forEach.call(container.querySelectorAll('[data-ret]'), function (o) { o.classList.toggle('on', o === b); o.setAttribute('aria-checked', o === b ? 'true' : 'false'); });
        pronto();
      });
    });
    el('calc').addEventListener('click', function () { clearTimeout(tm); calcular(false); });
    function usarRanking(sinCalcular) {
      var e = porId[sel.value]; if (!e) return;
      var F = getF(e.fund), b = datos.fondeadas[e.fund].best;
      if (!b) return;
      var P = polDeRanking(b.pol, F);
      var slMax = Math.min(F.D, F.dll, F.fcap);
      if (P.emb) {
        el('gr').checked = true; el('tpg').value = P.big; el('slg').value = Math.round(slMax);
        el('tpc').value = P.tpq; el('slc').value = Math.round(P.sig >= INF / 10 ? slMax : Math.min(P.sig, slMax));
      } else {
        el('gr').checked = false; el('tpc').value = P.tpq; el('slc').value = Math.round(P.sig >= INF / 10 ? slMax : Math.min(P.sig, slMax));
      }
      modoRk = true;
      retiro = 'max';
      [].forEach.call(container.querySelectorAll('[data-ret]'), function (o) { var on = o.getAttribute('data-ret') === 'max'; o.classList.toggle('on', on); o.setAttribute('aria-checked', on ? 'true' : 'false'); });
      el('tiempo').textContent = '';
      if (!sinCalcular) { clearTimeout(tm); calcular(false); }
    }
    el('usar').addEventListener('click', function () { usarRanking(); });
    cambioCuenta();
    if (pedida) usarRanking(true);          // abierto con el botón 🧪 de una cuenta: arranca con su plan recomendado
    clearTimeout(tm); calcular(false);
  };

  // para pruebas (node / consola)
  window.rkSimulador.motor = { dia: dia, tradeMate: tradeMate, nuevaCuenta: nuevaCuenta, prepF: prepF, polDeRanking: polDeRanking, polUsuario: polUsuario, runMath: runMath,
    decodeMercado: decodeMercado, salidaDia: salidaDia, runMercado: runMercado, dinero: dinero, costoCuenta: costoCuenta };
})();
