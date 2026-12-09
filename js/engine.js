// History map engine: draws one frame of a story for any time t. Same look as map-story (salismt/map-story, MIT):
// engraved paper map, one accent paint, felt-marker ink, ransom-note letters, typewriter tags, halftone cut-outs.
// Every frame is a pure function of (t, language): the page can be stepped with the arrow keys, or opened with
// ?t=<seconds> to draw one exact frame for video export.
"use strict";

const W = 1920, H = 1080, FPS = 30;
const SAFE = { x0: 50, y0: 40, x1: W - 50, y1: H - 60 };
const BOARD = "rgb(239,235,227)", INK = "rgb(29,28,32)", INKA = [29, 28, 32];
const YEL = "#EDBD2E", BEIGE = "rgb(241,237,228)", PAPERW = "rgb(246,244,238)";

// ------------------------------------------------------------------ fonts per language
const FONTS = {
  en: { serif: "Caslon", serifb: "Caslon", italic: "CaslonItalic", elite: "Elite", marker: "Marker", anton: "Anton",
        w: { serif: 400, serifb: 700, italic: 400, elite: 400, marker: 400, anton: 400 }, scale: 1 },
  ka: { serif: "KaSerif", serifb: "KaSerif", italic: "KaSerif", elite: "KaSans", marker: "KaSans", anton: "KaSans",
        w: { serif: 400, serifb: 800, italic: 400, elite: 500, marker: 700, anton: 900 }, scale: 0.84 },
};
function fontStr(lang, name, size) {
  const F = FONTS[lang];
  return `${F.w[name]} ${Math.round(size * F.scale)}px ${F[name]}`;
}
function tr(v, lang) { return v == null ? "" : typeof v === "string" ? v : (v[lang] ?? v.en ?? ""); }
function caps(s) { return s.toLocaleUpperCase(); }    // Georgian Mkhedruli -> Mtavruli, like an engraved title

// ------------------------------------------------------------------ seeded randomness (same picture every run)
function hashStr(s) { let h = 2166136261 >>> 0; for (let i = 0; i < s.length; i++) { h ^= s.charCodeAt(i); h = Math.imul(h, 16777619); } return h >>> 0; }
function rng(...key) {
  let a = hashStr(key.join("|"));
  return () => { a |= 0; a = (a + 0x6D2B79F5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
}
function gauss(r) { return Math.sqrt(-2 * Math.log(r() + 1e-9)) * Math.cos(2 * Math.PI * r()); }
const ease = t => { t = Math.min(1, Math.max(0, t)); return t * t * (3 - 2 * t); };
const easeOut = t => { t = Math.min(1, Math.max(0, t)); return 1 - (1 - t) ** 3; };
function slap(fr) { fr = Math.floor(fr / 2) * 2; return fr < 0 ? 0 : fr === 0 ? 1.1 : fr === 2 ? 0.98 : 1; }
function boil(key, B, amp = 1.3) { const r = rng(key, Math.floor(B / 8)); return [(r() * 2 - 1) * amp, (r() * 2 - 1) * amp, (r() * 2 - 1) * amp * 0.25]; }

// ------------------------------------------------------------------ geometry
class Geo {
  constructor(m) { Object.assign(this, m); [this.lon0, this.lon1, this.lat0, this.lat1] = m.window; }
  M(lon, lat) { return [(lon - this.lon0) * this.cos * this.k, (this.lat1 - lat) * this.k]; }
}
function spline(p, n = 24) {     // Catmull-Rom through control points
  if (p.length < 2) return p.slice();
  if (p.length === 2) { const o = []; for (let i = 0; i < n; i++) { const t = i / (n - 1); o.push([p[0][0] + (p[1][0] - p[0][0]) * t, p[0][1] + (p[1][1] - p[0][1]) * t]); } return o; }
  const q = [[2 * p[0][0] - p[1][0], 2 * p[0][1] - p[1][1]], ...p, [2 * p[p.length - 1][0] - p[p.length - 2][0], 2 * p[p.length - 1][1] - p[p.length - 2][1]]];
  const out = [];
  for (let i = 1; i < q.length - 2; i++) {
    const [p0, p1, p2, p3] = [q[i - 1], q[i], q[i + 1], q[i + 2]];
    for (let k = 0; k < n; k++) {
      const t = k / n, t2 = t * t, t3 = t2 * t;
      out.push([0, 1].map(j => 0.5 * (2 * p1[j] + (-p0[j] + p2[j]) * t + (2 * p0[j] - 5 * p1[j] + 4 * p2[j] - p3[j]) * t2 + (-p0[j] + 3 * p1[j] - 3 * p2[j] + p3[j]) * t3)));
    }
  }
  out.push(q[q.length - 2]); return out;
}
function chaikin(p, n = 3) {      // corner cutting: smooth bends that never swing past the waypoints (a spline loops on sharp turns)
  for (let k = 0; k < n; k++) {
    const o = [p[0]];
    for (let i = 0; i < p.length - 1; i++) {
      const a = p[i], b = p[i + 1];
      if (i > 0) o.push([a[0] * 0.75 + b[0] * 0.25, a[1] * 0.75 + b[1] * 0.25]);
      if (i < p.length - 2) o.push([a[0] * 0.25 + b[0] * 0.75, a[1] * 0.25 + b[1] * 0.75]);
    }
    o.push(p[p.length - 1]); p = o;
  }
  return p;
}
function inkPath(pts) { return pts.length < 3 ? spline(pts, 30) : resample(chaikin(pts), 4).pts.concat([chaikin(pts).slice(-1)[0]]); }
function resample(pts, step = 1.6) {
  const L = [0]; for (let i = 1; i < pts.length; i++) L.push(L[i - 1] + Math.hypot(pts[i][0] - pts[i - 1][0], pts[i][1] - pts[i - 1][1]));
  const tot = L[L.length - 1], out = [], s = [];
  if (tot < 1) return { pts: [pts[0]], s: [0], len: 0 };
  let j = 1;
  for (let d = 0; d < tot; d += step) {
    while (L[j] < d) j++;
    const k = (d - L[j - 1]) / Math.max(1e-6, L[j] - L[j - 1]);
    out.push([pts[j - 1][0] + (pts[j][0] - pts[j - 1][0]) * k, pts[j - 1][1] + (pts[j][1] - pts[j - 1][1]) * k]); s.push(d);
  }
  return { pts: out, s, len: tot };
}
function arrowHead(body, head = 28, spread = 0.48) {
  const tip = body[body.length - 1]; let k = body.length - 1;
  while (k > 0 && Math.hypot(body[k][0] - tip[0], body[k][1] - tip[1]) < 22) k--;
  const a = Math.atan2(tip[1] - body[k][1], tip[0] - body[k][0]);
  return [spread, -spread].map(s => [[tip[0] + Math.cos(a + Math.PI + s) * head, tip[1] + Math.sin(a + Math.PI + s) * head], tip]);
}
function ellipsePts(cx, cy, rx, ry, seed = 1) {
  const r = rng("ell", seed), ph = r() * 6, out = [], n = 90, a = -6 * Math.PI / 180;
  for (let i = 0; i < n; i++) {
    const t = i / (n - 1) * 1.12 * 2 * Math.PI - 100 * Math.PI / 180;
    const k = 1 + 0.05 * Math.sin(t * 1.7 + ph) + 0.08 * i / n;
    const x = rx * k * Math.cos(t), y = ry * k * Math.sin(t);
    out.push([cx + x * Math.cos(a) - y * Math.sin(a), cy + x * Math.sin(a) + y * Math.cos(a)]);
  }
  return out;
}

// ------------------------------------------------------------------ paper pieces (sheets, tags, ransom letters)
let NOISE = null;
function noisePattern(ctx) {
  if (NOISE) return NOISE;
  const c = document.createElement("canvas"); c.width = c.height = 256; const g = c.getContext("2d");
  const im = g.createImageData(256, 256), r = rng("noise");
  for (let i = 0; i < im.data.length; i += 4) { const v = 236 + gauss(r) * 7; im.data[i] = im.data[i + 1] = im.data[i + 2] = v; im.data[i + 3] = 255; }
  g.putImageData(im, 0, 0); NOISE = ctx.createPattern(c, "repeat"); return NOISE;
}
function roughRect(g, x, y, w, h, seed, amp = 2.5, n = 20) {
  const r = rng("rough", seed), P = [[x, y], [x + w, y], [x + w, y + h], [x, y + h]];
  g.beginPath(); let first = true;
  for (let i = 0; i < 4; i++) {
    const a = P[i], b = P[(i + 1) % 4], nx = -(b[1] - a[1]), ny = b[0] - a[0], nl = Math.hypot(nx, ny) || 1;
    for (let k = 0; k < n; k++) {
      const t = k / n, j = gauss(r) * amp * 0.5;
      const px = a[0] + (b[0] - a[0]) * t + nx / nl * j, py = a[1] + (b[1] - a[1]) * t + ny / nl * j;
      if (first) { g.moveTo(px, py); first = false; } else g.lineTo(px, py);
    }
  }
  g.closePath();
}
const CACHE = new Map();
function cached(key, make) { if (!CACHE.has(key)) CACHE.set(key, make()); return CACHE.get(key); }
function sheetCanvas(w, h, color, seed, shadow = true, deckle = 2.5) {
  return cached(`sheet|${w}|${h}|${color}|${seed}|${shadow}|${deckle}`, () => {
    const pad = 26, c = document.createElement("canvas"); c.width = w + pad * 2; c.height = h + pad * 2; const g = c.getContext("2d");
    if (shadow) { g.save(); g.shadowColor = "rgba(40,36,30,0.32)"; g.shadowBlur = 14; g.shadowOffsetX = 6; g.shadowOffsetY = 8; }
    roughRect(g, pad, pad, w, h, seed, deckle); g.fillStyle = color; g.fill();
    if (shadow) g.restore();
    g.save(); roughRect(g, pad, pad, w, h, seed, deckle); g.clip(); g.globalCompositeOperation = "multiply"; g.globalAlpha = 0.5;
    g.fillStyle = noisePattern(g); g.fillRect(0, 0, c.width, c.height); g.restore();
    c.pad = pad; return c;
  });
}
function textWidth(g, text, font, sp = 0) { g.font = font; g.letterSpacing = `${sp}px`; return g.measureText(text).width; }
function tagCanvas(text, lang, size = 24) {
  return cached(`tag|${lang}|${text}|${size}`, () => {
    const m = document.createElement("canvas").getContext("2d"), f = fontStr(lang, "elite", size), sp = 3;
    const tw = Math.ceil(textWidth(m, text, f, sp)), th = Math.round(size * 1.15);
    const s = sheetCanvas(tw + 16, th + 4, YEL, text.length * 7 + size, false, 1.2);
    const c = document.createElement("canvas"); c.width = s.width; c.height = s.height; const g = c.getContext("2d");
    g.drawImage(s, 0, 0); g.font = f; g.letterSpacing = `${sp}px`; g.fillStyle = INK; g.textBaseline = "middle";
    g.fillText(text, s.pad + 8, s.pad + (th + 4) / 2 + 1); c.pad = s.pad; return c;
  });
}
function stampCanvas(text, lang, size, seed) {
  return cached(`stamp|${lang}|${text}|${size}|${seed}`, () => {
    const m = document.createElement("canvas").getContext("2d"), f = fontStr(lang, "anton", size), sp = lang === "ka" ? 1 : 4;
    const tw = Math.ceil(textWidth(m, text, f, sp)), w = tw + 56, h = Math.round(size * 1.25 * FONTS[lang].scale) + 34;
    const c = document.createElement("canvas"); c.width = w + 20; c.height = h + 20; const g = c.getContext("2d");
    g.translate(10, 10); g.strokeStyle = STAMP; g.fillStyle = STAMP;
    g.lineWidth = 6; roundRect(g, 3, 3, w - 6, h - 6, 10); g.stroke();
    g.lineWidth = 2; roundRect(g, 12, 12, w - 24, h - 24, 6); g.stroke();
    g.font = f; g.letterSpacing = `${sp}px`; g.textAlign = "center"; g.textBaseline = "middle"; g.fillText(text, w / 2 + sp / 2, h / 2 + 2);
    g.setTransform(1, 0, 0, 1, 0, 0); g.globalCompositeOperation = "destination-out";      // worn rubber: knock out specks
    const r = rng("stamp", seed);
    for (let i = 0; i < (w * h) / 50; i++) { g.globalAlpha = 0.25 + r() * 0.6; g.beginPath(); g.arc(r() * c.width, r() * c.height, 0.6 + r() * 2.2, 0, Math.PI * 2); g.fill(); }
    for (let i = 0; i < 6; i++) { g.globalAlpha = 0.35; g.lineWidth = 1 + r() * 2; g.beginPath(); const y0 = r() * c.height; g.moveTo(0, y0); g.lineTo(c.width, y0 + (r() - 0.5) * 30); g.stroke(); }
    return c;
  });
}
function roundRect(g, x, y, w, h, r) { g.beginPath(); g.moveTo(x + r, y); g.arcTo(x + w, y, x + w, y + h, r); g.arcTo(x + w, y + h, x, y + h, r); g.arcTo(x, y + h, x, y, r); g.arcTo(x, y, x + w, y, r); g.closePath(); }
const STAMP = "rgb(168,38,30)";
const BARE_SKIP = { card: 1, caption: 1, photo: 1 };      // a phone shows the photo under the text instead
// the flag of Europe, from its official geometry: 2:3, twelve gold five-pointed stars, one point up, at the clock hours on a
// circle of radius h/3; each star's points lie on a circle of radius h/18. Reflex Blue #003399, Yellow #FFCC00.
function flagCanvas(w) {
  return cached(`euflag|${w}`, () => {
    const h = Math.round(w * 2 / 3), pad = 10, c = document.createElement("canvas"); c.width = w + pad * 2; c.height = h + pad * 2;
    const g = c.getContext("2d"); g.fillStyle = BEIGE; g.fillRect(0, 0, c.width, c.height);      // the paper border of a cut-out
    g.fillStyle = "#003399"; g.fillRect(pad, pad, w, h); g.fillStyle = "#FFCC00";
    const cx = pad + w / 2, cy = pad + h / 2, R = h / 3, r = h / 18;
    for (let i = 0; i < 12; i++) {
      const a = i / 12 * Math.PI * 2, sx = cx + Math.sin(a) * R, sy = cy - Math.cos(a) * R;
      g.beginPath();
      for (let k = 0; k < 10; k++) { const b = k * Math.PI / 5, rr = k % 2 ? r * 0.382 : r; g.lineTo(sx + Math.sin(b) * rr, sy - Math.cos(b) * rr); }
      g.closePath(); g.fill();
    }
    return c;
  });
}
const RANSOM = [["serifb", INK, BEIGE], ["anton", BEIGE, INK], ["serifb", YEL, INK], ["elite", BEIGE, INK], ["anton", INK, YEL]];
function ransomChar(ch, size, idx, seed, lang) {
  return cached(`ransom|${lang}|${ch}|${size}|${idx}|${seed}`, () => {
    const r = rng("ransom", seed, idx), [fname, fg, bg] = RANSOM[(idx * 3 + seed) % RANSOM.length];
    const s = Math.round(size * (0.88 + r() * 0.24)), f = fontStr(lang, fname, s);
    const m = document.createElement("canvas").getContext("2d"); const tw = Math.ceil(textWidth(m, ch, f));
    const px = Math.round(s * 0.14), w = tw + px * 2, h = Math.round(s * 1.12);
    const sh = sheetCanvas(w, h, bg, seed * 13 + idx, true, 2.0);
    const c = document.createElement("canvas"); c.width = sh.width; c.height = sh.height; const g = c.getContext("2d");
    g.drawImage(sh, 0, 0); g.font = f; g.letterSpacing = "0px"; g.fillStyle = fg; g.textBaseline = "middle"; g.textAlign = "center";
    g.fillText(ch, sh.pad + w / 2, sh.pad + h / 2 + s * 0.04);
    return { c, w, ang: (r() * 2 - 1) * 7, dy: (r() * 2 - 1) * 8 };
  });
}

// ------------------------------------------------------------------ the engine
class Engine {
  constructor(canvas, map, assets, story) {
    this.cv = canvas; this.g = canvas.getContext("2d"); this.geo = new Geo(map); this.map = map; this.assets = assets; this.story = story;
    this.lang = "en"; this.tiles = new Map(); this.images = new Map(); this.onTile = null;
    this.build();
  }
  img(src) {
    if (!this.images.has(src)) { const im = new Image(); im.src = src; im.decode?.().catch(() => {}); this.images.set(src, im); }
    return this.images.get(src);
  }
  tile(L, c, r) {
    const key = `${L}/${c}_${r}`;
    if (!this.tiles.has(key)) { const im = new Image(); im.onload = () => this.onTile && this.onTile(); im.src = `assets/map/L${L}/${c}_${r}.png`; this.tiles.set(key, im); }
    return this.tiles.get(key);
  }
  preload() {
    const ps = [];
    for (const L of [3, 2]) { const lv = this.map.levels[L]; for (let r = 0; r < lv.rows; r++) for (let c = 0; c < lv.cols; c++) ps.push(this.tile(L, c, r).decode().catch(() => {})); }
    for (const f of ["assets/paper/paper.png", "assets/paper/specks1.png", "assets/paper/specks2.png", "assets/paper/specks3.png"]) ps.push(this.img(f).decode().catch(() => {}));
    for (const r of Object.values(this.assets.regions)) ps.push(this.img(r.file).decode().catch(() => {}));
    for (const p of Object.values(this.assets.pieces)) ps.push(this.img(p.file).decode().catch(() => {}));
    for (const e of this.els) if (e.kind === "photo") ps.push(this.img(e.src).decode().catch(() => {}));
    return Promise.all(ps);
  }

  // ---- timeline: steps -> absolute times, camera keys, elements, region ops
  build() {
    const st = this.story.steps; let T = 0; this.starts = [];
    const len = s => s.dur + (this.story.withRead ? s.read || 0 : 0);
    for (const s of st) { this.starts.push(T); T += len(s); }
    this.ends = this.starts.map((s, i) => s + len(st[i])); this.dur = T;
    this.els = []; this.ops = []; this.camKeys = [];
    st.forEach((s, i) => {
      const t0 = this.starts[i];
      for (const [t, shot] of s.camera || []) this.camKeys.push({ t: t0 + t, shot, step: i });
      (s.els || []).forEach((e, j) => {
        const keep = e.keep ?? 0, endStep = Math.min(st.length - 1, i + keep);
        const until = e.until != null ? t0 + e.until : (keep >= 99 ? 1e9 : this.ends[endStep]);
        const el = Object.assign({}, e, { at: t0 + (e.at || 0), until, id: `${s.id}#${j}`, step: i });
        if (e.kind === "paint" || e.kind === "unpaint") this.ops.push(el); else this.els.push(el);
      });
    });
    this.camKeys.sort((a, b) => a.t - b.t);
  }
  stepAt(t) { let k = 0; for (let i = 0; i < this.starts.length; i++) if (this.starts[i] <= t + 1e-6) k = i; return k; }

  // bare: a phone in portrait shows the title and explanation as page text, so the map drops its card and caption and
  // uses the whole frame. Switching it re-runs the layout, because every position depends on the camera.
  setBare(v) { v = !!v; if (v === !!this.bare) return; this.bare = v; this.places = null; this.laid = null; }
  // ---- camera: shots are {ll:[lon,lat], z} or {fit:[lon0,lat0,lon1,lat1]}; z = screen px per map px
  shot(s) {
    if (s.fit) {
      const [lo0, la0, lo1, la1] = s.fit, a = this.geo.M(Math.min(lo0, lo1), Math.max(la0, la1)), b = this.geo.M(Math.max(lo0, lo1), Math.min(la0, la1));
      const A = s.area && !this.bare ? { x0: s.area[0], y0: s.area[1], x1: s.area[2], y1: s.area[3] } : SAFE;
      const pad = s.pad ?? 40, z = Math.min((A.x1 - A.x0 - 2 * pad) / Math.max(1, b[0] - a[0]), (A.y1 - A.y0 - 2 * pad) / Math.max(1, b[1] - a[1]));
      const sx = (A.x0 + A.x1) / 2 - W / 2, sy = (A.y0 + A.y1) / 2 - H / 2;
      return [(a[0] + b[0]) / 2 - sx / z, (a[1] + b[1]) / 2 - sy / z, z * (s.zoom ?? 1)];
    }
    const [x, y] = this.geo.M(s.ll[0], s.ll[1]); return [x, y, s.z];
  }
  clamp([x, y, z]) {
    z = Math.max(z, W / this.map.w, H / this.map.h); const hw = W / 2 / z, hh = H / 2 / z;
    return [Math.min(Math.max(x, hw), this.map.w - hw), Math.min(Math.max(y, hh), this.map.h - hh), z];
  }
  cam(t) {
    const K = this.camKeys; if (!K.length) return this.clamp([this.map.w / 2, this.map.h / 2, 0.2]);
    if (t <= K[0].t) return this.clamp(this.shot(K[0].shot));
    for (let i = 0; i < K.length - 1; i++) {
      const a = K[i], b = K[i + 1];
      if (t >= a.t && t <= b.t) {
        const A = this.shot(a.shot), B = this.shot(b.shot), u = ease((t - a.t) / Math.max(1e-6, b.t - a.t));
        return this.clamp([A[0] + (B[0] - A[0]) * u, A[1] + (B[1] - A[1]) * u, Math.exp(Math.log(A[2]) + (Math.log(B[2]) - Math.log(A[2])) * u)]);
      }
    }
    return this.clamp(this.shot(K[K.length - 1].shot));
  }
  S(lon, lat, c, dx = 0, dy = 0) { const [x, y] = this.geo.M(lon, lat); return [(x - c[0]) * c[2] + W / 2 + dx, (y - c[1]) * c[2] + H / 2 + dy]; }
  anchor(e, c, P) { const dx = P ? P.dx : e.dx || 0, dy = P ? P.dy : e.dy || 0; return e.ll ? this.S(e.ll[0], e.ll[1], c, dx, dy) : [e.x + dx - (e.dx || 0), e.y + dy - (e.dy || 0)]; }

  // ---- the frame
  // t: story time in seconds. B: boil clock in frames (the same as t*FPS when exporting; wall clock when holding on a step).
  draw(t, B = Math.floor(t * FPS)) {
    const g = this.g, lang = this.lang;
    const f = Math.floor(t * FPS), sf = f - (f % 2), ts = sf / FPS;          // animate on twos
    B = B - (B % 2);
    const c = this.cam(ts);
    g.setTransform(1, 0, 0, 1, 0, 0); g.globalCompositeOperation = "source-over"; g.globalAlpha = 1;
    g.fillStyle = BOARD; g.fillRect(0, 0, W, H);
    this.drawMap(c);
    this.drawRegions(ts, c);
    const live = this.els.filter(e => e.at <= ts + 1e-6 && ts < e.until && !(this.bare && BARE_SKIP[e.kind]));
    const order = { label: 0, spread: 1, rays: 1, ink: 1, dot: 1, castle: 2, fire: 2.2, burst: 2.4, army: 2.5, piece: 2, tag: 3, note: 3, stamp: 3.5, flag: 3.4, photo: 3.8, card: 4, caption: 4, ransom: 5, year: 6 };
    live.sort((a, b) => (order[a.kind] ?? 3) - (order[b.kind] ?? 3));
    this.layout(lang);
    const fade = this.frameBoxes(live, ts, c, lang).fade;     // map labels give way to any other text on top of them
    for (const e of live) {
      const fr = Math.round((ts - e.at) * FPS), b = boil(e.id, B, e.boil ?? 1.3);
      if (e.kind === "label" && (fade.get(e) ?? 1) <= 0.01) continue;
      g.save(); this.labelFade = fade.get(e) ?? 1; this["k_" + e.kind](e, fr, c, b, lang, ts); g.restore();
    }
    // paper grain and specks over everything
    g.globalCompositeOperation = "multiply"; g.globalAlpha = 1;
    const paper = this.img("assets/paper/paper.png"); if (paper.complete) g.drawImage(paper, 0, 0);
    const sp = this.img(`assets/paper/specks${1 + Math.floor(B / 8) % 3}.png`); g.globalAlpha = 0.35; if (sp.complete) g.drawImage(sp, 0, 0);
    g.globalAlpha = 1; g.globalCompositeOperation = "source-over";
  }
  drawMap(c) {
    const g = this.g, [cx, cy, z] = c, T = this.map.tile;
    const L = Math.min(3, Math.max(0, Math.floor(Math.log2(1 / z) + 0.15)));
    const draw = (L) => {
      const lv = this.map.levels[L], s = 2 ** L, x0 = cx - W / 2 / z, y0 = cy - H / 2 / z;
      const c0 = Math.max(0, Math.floor(x0 / s / T)), c1 = Math.min(lv.cols - 1, Math.floor((x0 + W / z) / s / T));
      const r0 = Math.max(0, Math.floor(y0 / s / T)), r1 = Math.min(lv.rows - 1, Math.floor((y0 + H / z) / s / T));
      let missing = false;
      for (let r = r0; r <= r1; r++) for (let col = c0; col <= c1; col++) {
        const im = this.tile(L, col, r);
        if (!im.complete || !im.naturalWidth) { missing = true; continue; }
        const X0 = Math.round((col * T * s - x0) * z), Y0 = Math.round((r * T * s - y0) * z);
        const X1 = Math.round(((col * T + im.naturalWidth) * s - x0) * z), Y1 = Math.round(((r * T + im.naturalHeight) * s - y0) * z);
        g.drawImage(im, X0, Y0, X1 - X0, Y1 - Y0);
      }
      return missing;
    };
    g.imageSmoothingEnabled = true; g.imageSmoothingQuality = "high";
    if (L < 3 && this.tilesMissing(L, c)) { draw(3); if (L < 2) draw(2); }   // coarser levels under one still loading
    draw(L);
  }
  tilesMissing(L, c) {
    const [cx, cy, z] = c, T = this.map.tile, lv = this.map.levels[L], s = 2 ** L, x0 = cx - W / 2 / z, y0 = cy - H / 2 / z;
    for (let r = Math.max(0, Math.floor(y0 / s / T)); r <= Math.min(lv.rows - 1, Math.floor((y0 + H / z) / s / T)); r++)
      for (let col = Math.max(0, Math.floor(x0 / s / T)); col <= Math.min(lv.cols - 1, Math.floor((x0 + W / z) / s / T)); col++) {
        const im = this.tile(L, col, r); if (!im.complete || !im.naturalWidth) return true;
      }
    return false;
  }
  needTiles(t) {      // promises for every tile the frame at t needs (export waits on these)
    const c = this.cam(t), [cx, cy, z] = c, T = this.map.tile, L = Math.min(3, Math.max(0, Math.floor(Math.log2(1 / z) + 0.15)));
    const lv = this.map.levels[L], s = 2 ** L, x0 = cx - W / 2 / z, y0 = cy - H / 2 / z, ps = [];
    for (let r = Math.max(0, Math.floor(y0 / s / T)); r <= Math.min(lv.rows - 1, Math.floor((y0 + H / z) / s / T)); r++)
      for (let col = Math.max(0, Math.floor(x0 / s / T)); col <= Math.min(lv.cols - 1, Math.floor((x0 + W / z) / s / T)); col++) ps.push(this.tile(L, col, r).decode().catch(() => {}));
    return Promise.all(ps);
  }

  // ---- painted regions: paint/unpaint ops sweep the accent in or out
  drawRegions(t, c) {
    const state = {};
    for (const o of this.ops) if (o.at <= t) state[o.region] = o;
    for (const [id, o] of Object.entries(state)) {
      const R = this.assets.regions[id]; if (!R) continue;
      const p = Math.min(1, (t - o.at) / (o.dur ?? 0.55)), shown = o.kind === "paint" ? p : 1 - p;
      if (shown <= 0) continue;
      const im = this.img(R.file); if (!im.complete) continue;
      const [cx, cy, z] = c, X = (R.x - cx) * z + W / 2, Y = (R.y - cy) * z + H / 2, Wd = R.w * z, Ht = R.h * z;
      if (X > W || Y > H || X + Wd < 0 || Y + Ht < 0) continue;
      const off = cached("regionbuf", () => { const k = document.createElement("canvas"); k.width = W; k.height = H; return k; });
      const q = off.getContext("2d"); q.globalCompositeOperation = "source-over"; q.clearRect(0, 0, W, H);
      q.imageSmoothingQuality = "high"; q.drawImage(im, X, Y, Wd, Ht);
      if (shown < 1) {     // sweep edge
        const sw = o.sweep || "north", soft = 60;
        let gr;
        if (sw === "north" || sw === "south") {
          const lo = sw === "north" ? Y + Ht : Y, hi = sw === "north" ? Y : Y + Ht, th = lo + (hi - lo) * shown;
          gr = q.createLinearGradient(0, th + (sw === "north" ? soft : -soft), 0, th - (sw === "north" ? soft : -soft));
        } else {
          const lo = sw === "east" ? X : X + Wd, hi = sw === "east" ? X + Wd : X, th = lo + (hi - lo) * shown;
          gr = q.createLinearGradient(th + (sw === "east" ? soft : -soft), 0, th - (sw === "east" ? soft : -soft), 0);
        }
        gr.addColorStop(0, "rgba(0,0,0,0)"); gr.addColorStop(1, "rgba(0,0,0,1)");
        if (o.kind === "unpaint") { gr = null; q.globalCompositeOperation = "destination-in"; q.globalAlpha = 1; q.fillStyle = `rgba(0,0,0,${shown})`; q.fillRect(0, 0, W, H); }
        else { q.globalCompositeOperation = "destination-in"; q.fillStyle = gr; q.fillRect(0, 0, W, H); }
      }
      // occupied land is laid over the paint, not multiplied into it, so it reads red and not orange
      this.g.globalCompositeOperation = R.style === "occupied" ? "source-over" : "multiply"; this.g.drawImage(off, 0, 0); this.g.globalCompositeOperation = "source-over";
    }
  }

  // ---- element kinds: k_<kind>(element, frames since start, camera, boil, language, time)
  k_label(e, fr, c, b, lang) {     // engraved map label: scales with the map, appears like ink soaking in
    const g = this.g, [x, y] = this.S(e.ll[0], e.ll[1], c), z = c[2], text = caps(tr(e.text, lang));
    const size = Math.max(e.min ?? 22, e.size * z);
    g.globalAlpha = Math.min(1, (fr + 1) / 8) * (e.alpha ?? 0.82) * (this.labelFade ?? 1); g.globalCompositeOperation = "multiply";
    g.font = fontStr(lang, e.font || "serif", size); g.letterSpacing = `${(e.sp ?? 0.25) * size}px`;
    g.fillStyle = INK; g.textAlign = "center"; g.textBaseline = "middle";
    g.translate(x, y); if (e.ang) g.rotate(-e.ang * Math.PI / 180);
    const lines = text.split("\n"); lines.forEach((l, i) => g.fillText(l, 0, (i - (lines.length - 1) / 2) * size * 1.15));
  }
  k_dot(e, fr, c, b) {
    const g = this.g, [x, y] = this.anchor(e, c), s = slap(fr);
    g.fillStyle = INK; g.beginPath(); g.arc(x, y, (e.r ?? 7) * s, 0, Math.PI * 2); g.fill();
  }
  k_tag(e, fr, c, b, lang) {
    const P = this.placed(e, lang), g = this.g, [x, y] = this.anchor(e, c, P), im = tagCanvas(caps(tr(e.text, lang)), lang, e.size || 24), s = slap(fr);
    g.translate(x + b[0], y + b[1]); g.rotate(((e.ang || 0) + b[2]) * Math.PI / 180); g.scale(s, s);
    const ax = P.align === "right" ? -im.width + im.pad : P.align === "center" ? -im.width / 2 : -im.pad;
    g.drawImage(im, ax, -im.height / 2);
  }
  k_piece(e, fr, c, b, lang) {
    const P = this.assets.pieces[e.name], im = this.img(P.file); if (!im.complete) return;
    const g = this.g, [x, y] = this.anchor(e, c, this.placed(e, lang)), s = e.slap === false || e.drop ? 1 : slap(fr), sc = e.scale ?? 1;
    let oy = 0, rot = 0, al = 1;
    if (e.drop) oy = -260 * (1 - easeOut((fr + 1) / 8));                 // falls onto the map from above
    if (e.topple != null && fr > e.topple * FPS) {                      // knocked over: tips, slides down, fades
      const u = (fr - e.topple * FPS) / (0.9 * FPS); rot = 75 * easeOut(Math.min(1, u)); oy += 140 * u * u; al = Math.max(0, 1 - u * 0.9);
      if (al <= 0) return;
    }
    g.save(); g.globalAlpha = al; g.translate(x + b[0], y + b[1] + oy); g.rotate(((e.ang || 0) + rot + b[2]) * Math.PI / 180); g.scale(s * sc * (e.flip ? -1 : 1), s * sc);
    g.drawImage(im, -P.w / 2, -P.h / 2); g.restore();
    if (e.topple != null && fr > e.topple * FPS) return;
    if (e.label && fr >= 8) {     // the name, typed on a tag under the figure
      const tg = tagCanvas(caps(tr(e.label, lang)), lang, 24), s2 = slap(fr - 8);
      // the name sits under a group, or on a bust's chest
      g.translate(x + b[0] * 0.6, y + P.h * sc * (P.w > P.h ? 0.54 : 0.42) + b[1] * 0.6); g.scale(s2, s2); g.drawImage(tg, -tg.width / 2, -tg.height / 2);
    }
  }
  k_ink(e, fr, c, b, lang, ts) {
    const frac = Math.min(1, (fr + 1) / ((e.dur ?? 0.4) * FPS));
    let strokes;
    if (e.path) { const pts = inkPath(e.path.map(p => this.S(p[0], p[1], c))); strokes = [pts]; if (e.arrow) strokes.push(...arrowHead(pts, e.head ?? 26)); }
    else if (e.cross) { const [x, y] = this.S(e.cross[0], e.cross[1], c), r = e.r ?? 22; strokes = [[[x - r, y - r], [x + r, y + r]], [[x + r, y - r], [x - r, y + r]]]; }
    else if (e.circle) { const [x, y] = this.S(e.circle[0], e.circle[1], c, e.dx || 0, e.dy || 0); strokes = [ellipsePts(x, y, e.r[0], e.r[1], e.seed || 1)]; }
    else if (e.pts) strokes = [spline(e.pts, 20)];
    this.ink(strokes, frac, Math.floor(ts * FPS), e, lang);
    if (e.label && frac >= 1) {     // a small typed note riding the middle of a path
      const P = this.placed(e, lang), pts = strokes[0], m = pts[Math.floor(pts.length * P.labelAt)], g = this.g;
      g.font = fontStr(lang, "elite", e.labelSize || 22); g.letterSpacing = "2px"; g.fillStyle = INK; g.globalAlpha = 0.9;
      const dx = P.labelDx; g.textAlign = dx < 0 ? "right" : "left"; g.textBaseline = "middle"; g.fillText(tr(e.label, lang), m[0] + dx, m[1] + (e.labelDy ?? 0));
    }
  }
  ink(strokes, frac, f, e) {     // marker strokes go into a buffer first, so overlapping dots never stack darker
    const weight = e.w ?? 5, seed = Math.floor(f / 8) % 3, style = e.style || "marker";
    const res = strokes.map(s => resample(s)); let budget = frac * res.reduce((a, r) => a + r.len, 0);
    const buf = cached("inkbuf", () => { const k = document.createElement("canvas"); k.width = W; k.height = H; return k; });
    const g = buf.getContext("2d"); g.setTransform(1, 0, 0, 1, 0, 0); g.globalCompositeOperation = "source-over"; g.globalAlpha = 1;
    let bx0 = W, by0 = H, bx1 = 0, by1 = 0;
    for (const r of res) for (const p of r.pts) { bx0 = Math.min(bx0, p[0]); by0 = Math.min(by0, p[1]); bx1 = Math.max(bx1, p[0]); by1 = Math.max(by1, p[1]); }
    const m = weight * 2 + 10; bx0 = Math.max(0, Math.floor(bx0 - m)); by0 = Math.max(0, Math.floor(by0 - m)); bx1 = Math.min(W, Math.ceil(bx1 + m)); by1 = Math.min(H, Math.ceil(by1 + m));
    if (bx1 <= bx0 || by1 <= by0) return;
    g.clearRect(bx0, by0, bx1 - bx0, by1 - by0); g.fillStyle = e.color || INK;
    res.forEach((r, si) => {
      if (budget <= 0) return;
      let n = r.s.findIndex(d => d > budget); if (n < 0) n = r.pts.length; budget -= r.len;
      if (n < 2) return;
      const R = rng(e.id, si, seed), ph = [R() * 6, R() * 6, R() * 6], N = r.pts.length;
      for (let k = 0; k < n; k++) {
        if (e.dashed && (r.s[k] % 46) >= 27) continue;
        const tt = k / 40, jx = 1.3 * Math.sin(tt * 1.3 + ph[0]) + 0.6 * Math.sin(tt * 3.1 + ph[1]), jy = 1.3 * Math.sin(tt * 1.1 + ph[2]) + 0.6 * Math.cos(tt * 2.7 + ph[0]);
        let wv = weight * (0.85 + 0.15 * Math.sin(tt * 0.9 + ph[1]) + 0.08 * Math.sin(tt * 4 + ph[2]));
        wv *= 0.55 + 0.45 * Math.min(1, Math.min(k + 3, N - k + 3) / 10);
        g.beginPath(); g.arc(r.pts[k][0] + jx, r.pts[k][1] + jy, Math.max(0.8, wv / 2), 0, Math.PI * 2); g.fill();
        if (k % 2 === 0 && R() > 0.35) { g.beginPath(); g.arc(r.pts[k][0] - jx * 1.6 + 1, r.pts[k][1] - jy * 1.6, Math.max(0.6, wv * 0.32), 0, Math.PI * 2); g.fill(); }
      }
    });
    if (style !== "marker") {     // sweep: a broad soft band with paper showing through, for a direction without a known road
      g.globalCompositeOperation = "destination-out"; g.globalAlpha = 0.55; g.fillStyle = noisePattern(g);
      g.fillRect(bx0, by0, bx1 - bx0, by1 - by0); g.globalCompositeOperation = "source-over"; g.globalAlpha = 1;
    }
    const G = this.g; G.save();
    G.globalAlpha = e.opacity ?? (style === "marker" ? 1 : 0.5); G.globalCompositeOperation = style === "marker" ? "source-over" : "multiply";
    G.drawImage(buf, bx0, by0, bx1 - bx0, by1 - by0, bx0, by0, bx1 - bx0, by1 - by0); G.restore();
  }
  k_note(e, fr, c, b, lang) {     // felt-marker note, written letter by letter
    const g = this.g, [x, y] = this.anchor(e, c, this.placed(e, lang)), text = tr(e.text, lang), size = e.size || 60;
    let n = Math.floor(fr * 1.3) + 1;
    g.translate(x + b[0] * 0.5, y + b[1] * 0.5); g.rotate(-(e.ang || 0) * Math.PI / 180);
    g.font = fontStr(lang, "marker", size); g.letterSpacing = "0px"; g.fillStyle = e.color === "red" ? STAMP : INK; g.textBaseline = "top";
    if (lang === "ka") g.transform(1, 0, -0.12, 1, 0, 0);
    text.split("\n").forEach((l, i) => { if (n <= 0) return; g.fillText(l.slice(0, n), 0, i * size * FONTS[lang].scale * 1.1); n -= l.length; });
  }
  k_card(e, fr, c, b, lang, ts) {     // title card: beige sheet, FIG. tag, typed serif lines
    const g = this.g, lines = tr(e.lines, lang).split("\n"), size = 64, lh = 74;
    const tw = Math.max(...lines.map(l => textWidth(g, l, fontStr(lang, "serif", size))));
    const w = Math.max(e.w || 380, Math.ceil(tw / 10) * 10 + 64), h = e.h || (78 + lines.length * lh);
    const sh = sheetCanvas(w, h, BEIGE, 80 + e.step, true, 2.5), s = slap(fr);
    g.save(); g.translate(SAFE.x0 + w / 2 + b[0] * 0.3, SAFE.y0 + h / 2 + b[1] * 0.3); g.rotate(-1.2 * Math.PI / 180); g.scale(s, s);
    g.drawImage(sh, -w / 2 - sh.pad, -h / 2 - sh.pad); g.restore();
    if (fr >= 2) { const tg = tagCanvas(tr(e.fig, lang), lang, 22); g.save(); g.translate(SAFE.x0 + 64, SAFE.y0 + 30); g.scale(slap(fr - 2), slap(fr - 2)); g.drawImage(tg, -tg.width / 2, -tg.height / 2); g.restore(); }
    let n = Math.max(0, Math.floor((fr - 4) * (e.cps ?? 1.2)));
    g.font = fontStr(lang, "serif", size); g.letterSpacing = "0px"; g.fillStyle = INK; g.textBaseline = "top";
    lines.forEach((l, i) => { if (n <= 0) return; g.fillText(l.slice(0, n), SAFE.x0 + 30, SAFE.y0 + 58 + i * lh); n -= l.length; });
  }
  k_ransom(e, fr, c, b, lang) {
    const [x, y] = this.anchor(e, c); this.ransom(tr(e.text, lang), x, y, e.size || 120, fr, e.seed ?? 3, e.every ?? 3, lang, 1);
  }
  ransom(text, x, y, size, fr, seed, every, lang, scale) {
    const g = this.g, chars = [...text], pcs = chars.map((ch, i) => ch === " " ? null : ransomChar(ch, size, i, seed, lang));
    const widths = pcs.map(p => p ? p.w : size * 0.35), total = widths.reduce((a, v) => a + v, 0) + 4 * (chars.length - 1);
    let cx = x - total * scale / 2;
    pcs.forEach((p, i) => {
      const at = i * every;
      if (p && fr >= at) {
        g.save(); g.translate(cx + widths[i] * scale / 2, y + p.dy * scale); g.rotate(p.ang * Math.PI / 180); const s = slap(fr - at) * scale; g.scale(s, s);
        g.drawImage(p.c, -p.c.width / 2, -p.c.height / 2); g.restore();
      }
      cx += (widths[i] + 4) * scale;
    });
  }
  // the year: slams down big in the middle, then settles into the top-right corner and stays for the step
  yearGeom(e, fr, lang) {
    const text = tr(e.text, lang), big = e.size || 190, small = 0.42, hold = (e.hold ?? 1.1) * FPS, move = 0.45 * FPS;
    const u = easeOut((fr - hold) / move);
    const [x0, y0] = e.center || [W / 2, H / 2], x1 = SAFE.x1 - 40 - [...text].length * big * small * 0.36, y1 = SAFE.y0 + 62;
    return { text, big, small, u, x: x0 + (x1 - x0) * u, y: y0 + (y1 - y0) * u, sc: 1 + (small - 1) * u };
  }
  k_year(e, fr, c, b, lang, ts) {
    const { text, big, small, u, x, y, sc } = this.yearGeom(e, fr, lang);
    this.ransom(text, x + b[0] * 0.3, y + b[1] * 0.3, big, u > 0 ? 99 : fr, e.seed ?? 5, 4, lang, sc);
    const pre = tr(e.prefix, lang);
    if (pre && (u > 0 || fr >= 4)) {       // era written small beside the number (KA: "ახ. წ.")
      const tg = tagCanvas(pre, lang, Math.round(34 * sc / small * 0.75)), g = this.g, half = [...text].length * big * sc * 0.36;
      g.save(); g.translate(x - half - 14 * sc / small, y); g.rotate(-0.06); g.drawImage(tg, -tg.width + tg.pad, -tg.height / 2); g.restore();
    }
  }

  // ---- layout: the box of every piece of text on screen, so nothing is written on top of other text.
  // Tags and notes move to the first nearby spot that is free (decided once per language, at the moment of the step
  // when the most is on screen); engraved map labels fade out wherever other text has to sit on them.
  // ---- effects
  // an army cut-out riding the tip of its route line (same path, same timing as the ink), dust behind it;
  // it faces the way it marches and fades out half a second after it arrives
  k_army(e, fr, c, b) {
    const P = this.assets.pieces[e.name], im = this.img(P.file); if (!im.complete) return;
    const R = resample(inkPath(e.path.map(p => this.S(p[0], p[1], c))), 3);
    if (R.pts.length < 2) return;
    const dur = (e.dur ?? 1) * FPS, head = e.arrow === false ? 0 : 2 * (e.head ?? 26);
    const frac = Math.min(1, (fr + 1) / dur * (R.len + head) / Math.max(1, R.len)), d = frac * R.len;
    let i = R.s.findIndex(v => v >= d); if (i < 0) i = R.pts.length - 1;
    const [x, y] = R.pts[i], j = Math.max(0, i - 8), dir = R.pts[i][0] - R.pts[j][0];
    const after = (fr - dur - 6) / FPS, al = after > 0 ? Math.max(0, 1 - after / 0.5) : 1;
    if (al <= 0) return;
    const g = this.g, sc = (e.scale ?? 0.4) * slap(fr), face = (dir < -2 ? -1 : 1) * (e.flip ? -1 : 1);
    if (frac < 1) for (let k = 1; k <= 7; k++) {          // dust kicked up along the path behind
      const q = R.pts[Math.max(0, i - k * 6)], r = rng(e.id, k, Math.floor(fr / 2));
      g.globalAlpha = al * 0.24 * (1 - k / 8); g.fillStyle = "rgb(96,88,78)";
      g.beginPath(); g.arc(q[0] + (r() - 0.5) * 14, q[1] - 4 + (r() - 0.5) * 10, 8 + k * 3, 0, Math.PI * 2); g.fill();
    }
    g.globalAlpha = al;
    const step = Math.floor(fr / 2), bob = frac < 1 ? -Math.abs(Math.sin(step * 1.3)) * 7 : 0;
    g.translate(x + b[0] * 0.4, y - P.h * sc * 0.45 + bob); g.rotate((frac < 1 ? Math.sin(step * 0.9) * 2.5 : 0) * Math.PI / 180);
    g.scale(face * sc, sc); g.drawImage(im, -P.w / 2, -P.h / 2);
  }
  // fire: yellow flames with an ink core, smoke rising and sparks, flickering on twos
  k_fire(e, fr, c) {
    const g = this.g, [x, y] = this.anchor(e, c), size = (e.size ?? 54) * Math.min(1, (fr + 1) / 10), t = Math.floor(fr / 2) * 2 / FPS;
    if (size <= 0) return;
    g.translate(x, y);
    for (let k = 0; k < 7; k++) {            // smoke
      const a = (t * 0.42 + k / 7) % 1, r = rng(e.id, "smoke", k);
      g.globalAlpha = 0.32 * (1 - a) * Math.min(1, a * 5); g.fillStyle = "rgb(52,48,44)";
      g.beginPath(); g.arc((r() - 0.3) * size * 0.4 + a * size * 0.8, -size * 0.9 - a * size * 2.4, size * (0.26 + a * 0.55), 0, Math.PI * 2); g.fill();
    }
    g.globalAlpha = 1;
    const tongues = e.n ?? 7;
    for (const layer of [0, 1]) for (let k = 0; k < tongues; k++) {
      const r = rng(e.id, k), bx = (k / (tongues - 1) - 0.5) * size * 0.95, ph = r() * 6;
      const hh = size * (0.65 + r() * 0.55) * (0.82 + 0.2 * Math.sin(t * 11 + ph) + 0.08 * Math.sin(t * 23 + ph * 2)) * (layer ? 0.5 : 1);
      const ww = size * 0.3 * (layer ? 0.55 : 1), sway = Math.sin(t * 7 + ph) * size * 0.12;
      g.beginPath(); g.moveTo(bx - ww, 0);
      g.quadraticCurveTo(bx - ww * 0.9, -hh * 0.55, bx + sway, -hh);
      g.quadraticCurveTo(bx + ww * 0.9, -hh * 0.55, bx + ww, 0); g.closePath();
      if (layer) { g.fillStyle = INK; g.globalAlpha = 0.85; g.fill(); g.globalAlpha = 1; }
      else { g.fillStyle = YEL; g.fill(); g.lineWidth = 2.5; g.strokeStyle = INK; g.stroke(); }
    }
    g.fillStyle = INK;
    for (let k = 0; k < 6; k++) {          // sparks
      const a = (t * 0.9 + k / 6) % 1, r = rng(e.id, "spark", k);
      g.fillRect((r() - 0.5) * size * 1.3 + Math.sin(a * 9) * 6, -size * 0.6 - a * size * 1.6, 4, 4);
    }
  }
  // a battle: a yellow starburst slams in with crossed swords on top
  k_burst(e, fr, c, b) {
    const g = this.g, [x, y] = this.anchor(e, c), R = e.r ?? 62, r = rng(e.id);
    const s = (fr < 0 ? 0 : fr < 2 ? 1.35 : fr < 4 ? 0.95 : 1) * (1 + 0.04 * Math.sin(Math.floor(fr / 2) * 1.7));
    g.translate(x + b[0] * 0.5, y + b[1] * 0.5); g.rotate((b[2] * 2 + (r() - 0.5) * 20) * Math.PI / 180); g.scale(s, s);
    g.beginPath();
    for (let i = 0; i < 28; i++) { const a = i / 28 * Math.PI * 2, rr = i % 2 ? R * (0.5 + r() * 0.12) : R * (0.86 + r() * 0.3); g.lineTo(Math.cos(a) * rr, Math.sin(a) * rr); }
    g.closePath(); g.fillStyle = YEL; g.fill(); g.lineWidth = 4; g.strokeStyle = INK; g.lineJoin = "round"; g.stroke();
    g.lineCap = "round"; const k = R / 62;
    for (const sgn of [1, -1]) {
      g.save(); g.scale(sgn * k, k);
      g.strokeStyle = INK; g.lineWidth = 9; g.beginPath(); g.moveTo(-30, 30); g.lineTo(32, -32); g.stroke();      // blade
      g.strokeStyle = BEIGE; g.lineWidth = 3; g.beginPath(); g.moveTo(-22, 22); g.lineTo(28, -28); g.stroke();
      g.strokeStyle = INK; g.lineWidth = 8; g.beginPath(); g.moveTo(-42, 20); g.lineTo(-20, 42); g.stroke();     // guard
      g.lineWidth = 9; g.beginPath(); g.moveTo(-33, 33); g.lineTo(-45, 45); g.stroke();                           // grip
      g.fillStyle = INK; g.beginPath(); g.arc(-48, 48, 6, 0, Math.PI * 2); g.fill();
      g.restore();
    }
  }
  // a fortress on the place. mode "ruin": shakes, then crumbles with stones and dust; "take": shakes,
  // then a plain pennant runs up (a city taken, not destroyed); "hold": just stands
  k_castle(e, fr, c, b) {
    const g = this.g, [x, y] = this.anchor(e, c), sc = e.scale ?? 0.36, tf = (e.fall ?? 1) * FPS, mode = e.mode || "ruin";
    const shaking = mode !== "hold" && fr >= tf && fr < tf + 12, broke = mode === "ruin" && fr >= tf + 10;
    const P = this.assets.pieces[broke ? "ruin" : "castle"], Pc = this.assets.pieces.castle, im = this.img(P.file); if (!im.complete) return;
    const r = rng(e.id, Math.floor(fr / 2)), sx = shaking ? (r() - 0.5) * 16 : 0, s = slap(fr);
    const cy = y - Pc.h * sc * 0.5 + 6, base = y + 6;
    g.save(); g.translate(x + sx + b[0] * 0.3, base - P.h * sc * 0.5 * s); g.scale(s * sc, s * sc); g.drawImage(im, -P.w / 2, -P.h / 2); g.restore();
    const u = (fr - tf) / FPS;
    if (u > 0 && u < 1.6 && mode !== "hold") {            // dust cloud
      for (let k = 0; k < 10; k++) {
        const q = rng(e.id, "dust", k), a = Math.min(1, u / 1.2);
        g.globalAlpha = 0.3 * (1 - u / 1.6); g.fillStyle = "rgb(120,112,100)";
        g.beginPath(); g.arc(x + (q() - 0.5) * Pc.w * sc * (0.6 + a), base - 10 - q() * Pc.h * sc * 0.7 * a, 14 + a * 26 * q(), 0, Math.PI * 2); g.fill();
      }
      g.globalAlpha = 1;
    }
    if (broke && u < 1.2) for (let k = 0; k < 12; k++) {   // stones flying off
      const q = rng(e.id, "stone", k), vx = (q() - 0.5) * 280, vy = -140 - q() * 170;
      g.fillStyle = INK; g.save(); g.translate(x + vx * u, cy - Pc.h * sc * 0.2 + vy * u + 460 * u * u); g.rotate(u * 8 * q());
      g.fillRect(-5, -4, 10 + q() * 6, 8); g.restore();
    }
    if (mode === "take" && fr >= tf + 10) {                 // a plain pennant runs up over the gate
      const k = easeOut((fr - tf - 10) / 14), px = x, py0 = base - Pc.h * sc + 4, ph = 66;
      g.strokeStyle = INK; g.lineWidth = 4; g.lineCap = "round"; g.beginPath(); g.moveTo(px, py0); g.lineTo(px, py0 - ph); g.stroke();
      const fy = py0 - ph * k, wave = Math.sin(Math.floor(fr / 2) * 0.8) * 5;
      g.beginPath(); g.moveTo(px, fy); g.quadraticCurveTo(px + 30, fy + 4 + wave, px + 58, fy + 12 + wave); g.quadraticCurveTo(px + 30, fy + 22 + wave, px, fy + 26); g.closePath();
      g.fillStyle = YEL; g.fill(); g.lineWidth = 2.5; g.stroke();
    }
  }
  // a rubber stamp slammed onto the map (worn ink, multiplied into the paper)
  k_stamp(e, fr, c, b, lang) {
    const g = this.g, [x, y] = this.anchor(e, c, this.placed(e, lang)), im = stampCanvas(caps(tr(e.text, lang)), lang, e.size ?? 44, e.id);
    const s = fr < 0 ? 0 : fr < 2 ? 1.7 : fr < 4 ? 1.1 : 1;
    g.globalAlpha = fr < 2 ? 0.45 : 0.92; g.globalCompositeOperation = "multiply";
    g.translate(x, y); g.rotate(-((e.ang ?? -8) + b[2] * 0.3) * Math.PI / 180); g.scale(s, s);
    g.drawImage(im, -im.width / 2, -im.height / 2);
  }
  // the EU flag as a paper cut-out that drops onto the map
  k_flag(e, fr, c, b, lang) {
    const g = this.g, [x, y] = this.anchor(e, c, this.placed(e, lang)), im = flagCanvas(e.w ?? 150);
    const k = easeOut((fr + 1) / 9), drop = (1 - k) * -60;
    g.globalAlpha = Math.min(1, (fr + 1) / 4);
    g.translate(x, y + drop); g.rotate(-((e.ang ?? -4) + b[2] * 0.3) * Math.PI / 180);
    g.shadowColor = "rgba(0,0,0,0.35)"; g.shadowBlur = 10; g.shadowOffsetX = 4; g.shadowOffsetY = 6;
    g.drawImage(im, -im.width / 2, -im.height / 2);
  }
  // a press photograph pinned to the board: a white print with a typed caption and credit, taped at the top
  photoGeom(e, lang) {
    const im = this.img(e.src), w = e.w ?? 440, h = Math.round(w * (im.naturalHeight || 3) / (im.naturalWidth || 4)), pad = 14;
    const cs = lang === "ka" ? 17 : 19, ks = lang === "ka" ? 12.5 : 13.5, capH = Math.round(cs * 1.3 + ks * 1.3 + 22);
    return { im, w, h, pad, cs, ks, capH, PW: w + pad * 2, PH: h + pad + capH };
  }
  k_photo(e, fr, c, b, lang) {
    const g = this.g, G = this.photoGeom(e, lang); if (!G.im.complete || !G.im.naturalWidth) return;
    const sh = sheetCanvas(G.PW, G.PH, PAPERW, 300 + (e.step || 0), true, 1.6), k = easeOut((fr + 1) / 8), s = slap(fr);
    g.globalAlpha = Math.min(1, (fr + 1) / 3);
    g.translate(e.x + b[0] * 0.2, e.y + b[1] * 0.2 + (1 - k) * 40); g.rotate(-((e.ang ?? 2) + b[2] * 0.2) * Math.PI / 180); g.scale(s, s);
    const x0 = -G.PW / 2, y0 = -G.PH / 2;
    g.drawImage(sh, x0 - sh.pad, y0 - sh.pad);
    g.filter = "sepia(0.18) contrast(1.04)"; g.drawImage(G.im, x0 + G.pad, y0 + G.pad, G.w, G.h); g.filter = "none";
    g.strokeStyle = "rgba(29,28,32,0.35)"; g.lineWidth = 1; g.strokeRect(x0 + G.pad, y0 + G.pad, G.w, G.h);
    const fit = (txt, size, font) => { let f = fontStr(lang, font, size); while (textWidth(g, txt, f) > G.w && size > 9) f = fontStr(lang, font, size -= 0.5); return f; };
    const cap = tr(e.caption, lang), cred = tr(e.credit, lang), ty = y0 + G.pad + G.h + 12;
    g.textBaseline = "top"; g.letterSpacing = "0px"; g.fillStyle = INK; g.font = fit(cap, G.cs, "elite"); g.fillText(cap, x0 + G.pad, ty);
    g.fillStyle = "rgb(96,92,84)"; g.font = fit(cred, G.ks, "elite"); g.fillText(cred, x0 + G.pad, ty + G.cs * 1.3 + 4);
    g.save(); g.translate(0, y0 + 2); g.rotate((e.tape ?? -3) * Math.PI / 180);     // a strip of tape holding it up
    g.globalAlpha = 0.72; g.fillStyle = "rgb(236,226,196)"; g.globalCompositeOperation = "multiply"; roughRect(g, -62, -16, 124, 32, e.step || 1, 1.2, 12); g.fill(); g.restore();
  }
  // rays around a point (a church founded, a declaration): ink strokes turning slowly
  k_rays(e, fr, c) {
    const g = this.g, [x, y] = this.anchor(e, c), n = e.n ?? 20, r0 = e.r0 ?? 64, r1 = r0 + ((e.r1 ?? 130) - r0) * easeOut((fr + 1) / 10), t = Math.floor(fr / 2) * 2 / FPS;
    g.translate(x, y); g.strokeStyle = INK; g.lineCap = "round"; g.globalAlpha = 0.7;
    for (let i = 0; i < n; i++) {
      const a = i / n * Math.PI * 2 + t * 0.15, l = i % 2 ? r1 : r0 + (r1 - r0) * 0.7;
      g.lineWidth = i % 2 ? 4 : 2.5; g.beginPath(); g.moveTo(Math.cos(a) * r0, Math.sin(a) * r0); g.lineTo(Math.cos(a) * l, Math.sin(a) * l); g.stroke();
    }
  }
  // plague or a wave of people: ink specks spreading out from a point
  k_spread(e, fr, c) {
    const g = this.g, [x, y] = this.anchor(e, c), Rm = e.r ?? 220, R = Rm * easeOut((fr + 1) / ((e.dur ?? 2) * FPS)), r = rng(e.id);
    g.fillStyle = INK;
    for (let i = 0; i < 260; i++) {
      const a = r() * Math.PI * 2, d = Math.sqrt(r()) * Rm, sz = 2 + r() * 4;
      if (d > R) continue;
      g.globalAlpha = 0.6 * (1 - d / Rm * 0.6); g.beginPath(); g.arc(x + Math.cos(a) * d, y + Math.sin(a) * d * 0.7, sz, 0, Math.PI * 2); g.fill();
    }
  }
  // the explanation: a typed paragraph on a paper sheet under the title card
  captionGeom(e, lang) {
    return cached(`cap|${lang}|${e.id}`, () => {
      const g = document.createElement("canvas").getContext("2d"), size = e.size ?? (lang === "ka" ? 27 : 28), f = fontStr(lang, "serif", size), w = e.w ?? 640, maxw = w - 52;
      const words = tr(e.text, lang).split(/\s+/), lines = []; let cur = "";
      for (const wd of words) { const t = cur ? cur + " " + wd : wd; if (textWidth(g, t, f) > maxw && cur) { lines.push(cur); cur = wd; } else cur = t; }
      if (cur) lines.push(cur);
      const lh = Math.round(size * FONTS[lang].scale * 1.38), card = this.els.find(o => o.step === e.step && o.kind === "card");
      const cb = card ? this.box(card, 99, [0, 0, 1], lang) : { y1: SAFE.y0 - 16 };
      return { lines, lh, f, x: SAFE.x0, y: cb.y1 + 18, w, h: lines.length * lh + 36, n: words.join(" ").length };
    });
  }
  k_caption(e, fr, c, b, lang) {
    const g = this.g, G = this.captionGeom(e, lang), sh = sheetCanvas(G.w, G.h, PAPERW, 120 + (e.step || 0), true, 2.2), s = slap(fr);
    g.save(); g.translate(G.x + G.w / 2 + b[0] * 0.2, G.y + G.h / 2 + b[1] * 0.2); g.rotate(0.4 * Math.PI / 180); g.scale(s, s);
    g.drawImage(sh, -G.w / 2 - sh.pad, -G.h / 2 - sh.pad); g.restore();
    let n = Math.max(0, Math.floor((fr - 3) * Math.max(2.6, G.n / ((e.type ?? 1.6) * FPS))));
    g.font = G.f; g.letterSpacing = "0px"; g.fillStyle = INK; g.textBaseline = "top";
    G.lines.forEach((l, i) => { if (n <= 0) return; g.fillText(l.slice(0, n), G.x + 26, G.y + 18 + i * G.lh); n -= l.length + 1; });
  }
  box(e, fr, c, lang, P) {
    const g = this.g, sp = (x0, y0, x1, y1) => ({ x0, y0, x1, y1 });
    const turned = (x, y, w, h, ox, oy, deg) => {       // bounding box of a rect at (x+ox, y+oy) turned by -deg about (x, y)
      const a = -(deg || 0) * Math.PI / 180, C = Math.cos(a), S = Math.sin(a);
      const P4 = [[ox, oy], [ox + w, oy], [ox + w, oy + h], [ox, oy + h]].map(([u, v]) => [x + u * C - v * S, y + u * S + v * C]);
      return sp(Math.min(...P4.map(p => p[0])), Math.min(...P4.map(p => p[1])), Math.max(...P4.map(p => p[0])), Math.max(...P4.map(p => p[1])));
    };
    switch (e.kind) {
      case "label": {
        const [x, y] = this.S(e.ll[0], e.ll[1], c), size = Math.max(e.min ?? 22, e.size * c[2]), f = fontStr(lang, e.font || "serif", size);
        const lines = caps(tr(e.text, lang)).split("\n"), sp2 = (e.sp ?? 0.25) * size;
        const w = Math.max(...lines.map(l => textWidth(g, l, f, sp2))) - sp2, h = lines.length * size * 1.15 * FONTS[lang].scale;
        return turned(x, y, w, h * 0.92, -w / 2, -h * 0.46, e.ang);
      }
      case "tag": {
        P = P || this.placed(e, lang);
        const [x, y] = this.anchor(e, c, P), im = tagCanvas(caps(tr(e.text, lang)), lang, e.size || 24);
        const ax = P.align === "right" ? -im.width + im.pad : P.align === "center" ? -im.width / 2 : -im.pad;
        return sp(x + ax + im.pad - 2, y - im.height / 2 + im.pad - 2, x + ax + im.width - im.pad + 2, y + im.height / 2 - im.pad + 2);
      }
      case "note": {
        P = P || this.placed(e, lang);
        const [x, y] = this.anchor(e, c, P), size = e.size || 60, f = fontStr(lang, "marker", size), lines = tr(e.text, lang).split("\n");
        const w = Math.max(...lines.map(l => textWidth(g, l, f))), lh = size * FONTS[lang].scale * 1.1;
        return turned(x, y, w + 8, lines.length * lh, -4, size * 0.08, e.ang);
      }
      case "card": {
        const lines = tr(e.lines, lang).split("\n"), tw = Math.max(...lines.map(l => textWidth(g, l, fontStr(lang, "serif", 64))));
        const w = Math.max(e.w || 380, Math.ceil(tw / 10) * 10 + 64), h = e.h || (78 + lines.length * 74);
        return sp(SAFE.x0 - 6, SAFE.y0 - 6, SAFE.x0 + w + 8, SAFE.y0 + h + 10);
      }
      case "year": {
        const Y = this.yearGeom(e, fr, lang), n = [...Y.text].length, half = n * Y.big * Y.sc * 0.36 + 6, hh = Y.big * Y.sc * 0.62;
        let x0 = Y.x - half;
        if (tr(e.prefix, lang)) { const tg = tagCanvas(tr(e.prefix, lang), lang, Math.round(34 * Y.sc / Y.small * 0.75)); x0 -= tg.width - 2 * tg.pad + 14 * Y.sc / Y.small; }
        return sp(x0, Y.y - hh, Y.x + half, Y.y + hh);
      }
      case "piece": {
        if (e.topple != null && fr > (e.topple + 1.1) * FPS) return null;     // knocked over and gone
        P = P || this.placed(e, lang);
        const Pc = this.assets.pieces[e.name], [x, y] = this.anchor(e, c, P), sc = (e.scale ?? 1) * 0.86;
        let y1 = y + Pc.h * sc / 2, hw = Pc.w * sc / 2;
        if (e.label) { const tg = tagCanvas(caps(tr(e.label, lang)), lang, 24); y1 = y + Pc.h * (e.scale ?? 1) * (Pc.w > Pc.h ? 0.54 : 0.42) + tg.height / 2 - tg.pad; hw = Math.max(hw, tg.width / 2 - tg.pad); }
        return sp(x - hw, y - Pc.h * sc / 2, x + hw, y1);
      }
      case "dot": { const [x, y] = this.anchor(e, c), r = (e.r ?? 7) + 3; return sp(x - r, y - r, x + r, y + r); }
      case "caption": { const G = this.captionGeom(e, lang); return sp(G.x - 6, G.y - 6, G.x + G.w + 8, G.y + G.h + 8); }
      case "stamp": {
        P = P || this.placed(e, lang);
        const [x, y] = this.anchor(e, c, P), im = stampCanvas(caps(tr(e.text, lang)), lang, e.size ?? 44, e.id);
        return turned(x, y, im.width - 20, im.height - 20, -(im.width - 20) / 2, -(im.height - 20) / 2, e.ang ?? -8);
      }
      case "flag": {
        P = P || this.placed(e, lang);
        const [x, y] = this.anchor(e, c, P), im = flagCanvas(e.w ?? 150);
        return turned(x, y, im.width, im.height, -im.width / 2, -im.height / 2, e.ang ?? -4);
      }
      case "burst": { const [x, y] = this.anchor(e, c), r = (e.r ?? 62) * 1.05; return sp(x - r, y - r, x + r, y + r); }
      case "photo": { const G = this.photoGeom(e, lang); return turned(e.x, e.y - 18, G.PW + 6, G.PH + 24, -(G.PW + 6) / 2, -(G.PH + 6) / 2, e.ang ?? 2); }
      case "fire": { const [x, y] = this.anchor(e, c), s2 = e.size ?? 54; return sp(x - s2 * 0.7, y - s2 * 1.25, x + s2 * 0.7, y + 4); }
      case "castle": {
        const [x, y] = this.anchor(e, c), Pc = this.assets.pieces.castle, sc = (e.scale ?? 0.36) * 0.9;
        return sp(x - Pc.w * sc / 2, y - Pc.h * sc - (e.mode === "take" ? 70 : 0), x + Pc.w * sc / 2, y + 6);
      }
      case "ink": {
        if (!e.label || !e.path) return null;
        P = P || this.placed(e, lang);
        const pts = inkPath(e.path.map(p => this.S(p[0], p[1], c))), m = pts[Math.floor(pts.length * P.labelAt)];
        const size = e.labelSize || 22, w = textWidth(g, tr(e.label, lang), fontStr(lang, "elite", size), 2), dx = P.labelDx, y = m[1] + (e.labelDy ?? 0);
        return dx < 0 ? sp(m[0] + dx - w, y - size * 0.6, m[0] + dx, y + size * 0.6) : sp(m[0] + dx, y - size * 0.6, m[0] + dx + w, y + size * 0.6);
      }
    }
    return null;
  }
  // where a tag or note sits: its own dx/dy if that spot is free, else the nearest free one
  movable(e) { return e.kind === "tag" || e.kind === "note" || e.kind === "stamp" || e.kind === "flag" || (e.kind === "piece" && !e.drop) || (e.kind === "ink" && e.label && e.path); }
  base(e) { return e.kind === "ink" ? { labelAt: e.labelAt ?? 0.5, labelDx: e.labelDx ?? 18 } : { dx: e.dx || 0, dy: e.dy || 0, align: e.align }; }
  placed(e, lang) {
    if (!this.movable(e)) return this.base(e);
    return (this.places && this.places.get(lang + "|" + e.id)) || this.base(e);
  }
  candidates(e) {
    const dx = e.dx || 0, dy = e.dy || 0, out = [this.base(e)];
    if (e.auto === false) return out;
    if (e.kind === "ink") {
      const d = Math.abs(out[0].labelDx) || 30;
      for (const a of [0.45, 0.3, 0.6, 0.2, 0.72, 0.38, 0.52]) for (const s of [1, -1]) out.push({ labelAt: a, labelDx: d * s });
      return out;
    }
    if (e.kind === "piece" && e.near) {      // a person tied to a place: moves around it, never across the map
      for (const oy of [0, -130, 250, -250, 130]) for (const ox of [0, -150, 150, -280, 280]) if (ox || oy) out.push({ dx: dx + ox, dy: dy + oy });
      return out;
    }
    if (e.kind === "piece") {
      for (const ox of [300, -300, 420, -420, 220, -220]) for (const oy of [0, -130, 130, -240, 240]) out.push({ dx: ox, dy: oy });
      return out;
    }
    if (e.kind === "tag" && !e.x) {
      for (const k of [1, 2.4, 3.8]) for (const [x, y, al] of [[16, 26, "left"], [16, -26, "left"], [-16, 26, "right"], [-16, -26, "right"], [24, 0, "left"], [-24, 0, "right"], [0, 40, "center"], [0, -40, "center"]])
        out.push({ dx: x * (al === "center" ? 1 : 1 + (k - 1) * 0.35), dy: y * k, align: al });
    } else {
      const ring = [];
      for (const ox of [0, -160, 160, -320, 320, -480, 480]) for (const oy of [0, -80, 80, -160, 160, -240, 240]) if (ox || oy) ring.push([ox, oy]);
      ring.sort((a, b) => Math.hypot(a[0], a[1] * 1.6) - Math.hypot(b[0], b[1] * 1.6));
      for (const [ox, oy] of ring) out.push({ dx: dx + ox, dy: dy + oy, align: e.align });
    }
    return out;
  }
  evalTime(e) { return Math.max(e.at + 0.01, Math.min(e.until - 0.05, this.ends[e.step] - 0.02)); }
  layout(lang) {
    this.places = this.places || new Map(); this.laid = this.laid || new Set();
    if (this.laid.has(lang)) return; this.laid.add(lang);
    const movable = this.els.filter(e => this.movable(e)).sort((a, b) => a.at - b.at);
    const done = new Set();
    for (const e of movable) {
      // judged at a few moments of its life (the camera may still be moving), most weight on the held frame
      const tEnd = this.evalTime(e), life = tEnd - e.at, moments = [[tEnd, 1]];
      if (life > 0.5) { moments.push([e.at + 0.25, 0.7]); for (let u = 0.4; u < life - 0.2; u += 0.4) moments.push([e.at + u, 0.5]); }
      const scenes = moments.map(([te, wgt]) => {
        const c = this.cam(te), hard = [], soft = [];
        for (const o of this.els) {
          if (o === e || !(o.at <= te + 1e-6 && te < o.until) || (this.movable(o) && !done.has(o)) || (this.bare && BARE_SKIP[o.kind])) continue;
          const bx = this.box(o, Math.round((te - o.at) * FPS), c, lang); if (!bx) continue;
          if (o.kind === "year" && this.yearGeom(o, Math.round((te - o.at) * FPS), lang).u < 1) continue;
          (o.kind === "label" ? soft : hard).push(bx);
        }
        return { c, fr: Math.round((te - e.at) * FPS), hard, soft, wgt, held: te === moments[moments.length > 1 ? 1 : 0][0] };
      });
      let best = null, bestCost = 1e18;
      this.candidates(e).forEach((P, i) => {
        if (bestCost === 0) return;
        let cost = 0;
        for (const S of scenes) {
          const bx = this.box(e, S.fr, S.c, lang, P); if (!bx) continue;
          const R = grow(bx, 8);
          for (const o of S.hard) cost += 10 * S.wgt * overlap(R, o);
          for (const o of S.soft) cost += 0.6 * S.wgt * overlap(R, o);
          if (S.held) cost += 30 * outside(bx, SAFE);
        }
        if (i === 0 && cost < 1) cost = 0;
        if (cost === 0) { best = P; bestCost = 0; return; }
        cost += 400 + i * 60;
        if (cost < bestCost) { bestCost = cost; best = P; }
      });
      this.places.set(lang + "|" + e.id, best || this.candidates(e)[0]); done.add(e);
    }
  }
  // every text box in one frame; labels get a fade factor where other text covers them
  frameBoxes(live, ts, c, lang) {
    const items = [];
    for (const e of live) {
      const fr = Math.round((ts - e.at) * FPS);
      if (e.kind === "ink" && (!e.label || (fr + 1) / ((e.dur ?? 0.4) * FPS) < 1)) continue;
      const bx = this.box(e, fr, c, lang); if (!bx) continue;
      items.push({ e, fr, bx, on: Math.min(1, (fr + 1) / 6) });
    }
    const fade = new Map(), labels = items.filter(i => i.e.kind === "label").sort((a, b) => (b.e.prio ?? 0) - (a.e.prio ?? 0) || a.e.at - b.e.at);
    const fg = items.filter(i => i.e.kind !== "label");
    const kept = [];
    const frame = { x0: 0, y0: 0, x1: W, y1: H };
    for (const L of labels) {
      const A = (L.bx.x1 - L.bx.x0) * (L.bx.y1 - L.bx.y0), cut = A > 0 ? outside(L.bx, frame) / A : 0;
      let k = Math.min(1, Math.max(0, 1 - (cut - 0.04) / 0.1));     // a name cut by the frame edge fades out
      if (L.e.edge === false) k = 1;
      for (const o of fg) if (overlap(grow(L.bx, 6), o.bx) > 0) k = Math.min(k, 1 - o.on);
      for (const o of kept) if (overlap(grow(L.bx, 4), o.bx) > 0) k = Math.min(k, 1 - o.on * o.k);
      fade.set(L.e, k); L.k = k; if (k > 0.5) kept.push(L);
    }
    const grp = {};      // labels in one group (a name and its second line) fade together
    for (const L of labels) if (L.e.group) grp[L.e.group] = Math.min(grp[L.e.group] ?? 1, fade.get(L.e));
    for (const L of labels) if (L.e.group) fade.set(L.e, grp[L.e.group]);
    return { items, fade };
  }
  // for build/capture.py --check: pairs of visible text boxes that overlap in the frame at time t
  check(t, lang) {
    lang = lang || this.lang; this.layout(lang);
    const f = Math.floor(t * FPS), ts = (f - (f % 2)) / FPS, c = this.cam(ts);
    const live = this.els.filter(e => e.at <= ts + 1e-6 && ts < e.until), { items, fade } = this.frameBoxes(live, ts, c, lang);
    const vis = items.filter(i => (i.e.kind !== "label" || (fade.get(i.e) ?? 1) > 0.5) && !(i.e.kind === "year" && this.yearGeom(i.e, i.fr, lang).u < 1) && i.fr >= 0);
    const out = [], name = i => `${i.e.kind}:${tr(i.e.text || i.e.lines || i.e.label || i.e.name, lang).split("\n")[0].slice(0, 24)}`;
    for (let a = 0; a < vis.length; a++) for (let b = a + 1; b < vis.length; b++) {
      const A = vis[a], B = vis[b];
      const TEXT = { label: 1, tag: 1, note: 1, card: 1, caption: 1, stamp: 1, flag: 1, year: 1, ink: 1, piece: 1, photo: 1 };
      if (!TEXT[A.e.kind] || !TEXT[B.e.kind]) { if (!(TEXT[A.e.kind] && A.e.kind !== "label") && !(TEXT[B.e.kind] && B.e.kind !== "label")) continue; }
      if ((A.e.kind === "label" && B.on < 1) || (B.e.kind === "label" && A.on < 1)) continue;
      const o = overlap(A.bx, B.bx); if (o > 4) out.push({ t: +t.toFixed(2), step: this.stepAt(t), a: name(A), b: name(B), px: Math.round(o) });
    }
    const c2 = this.cam(ts + 0.15), still = Math.abs(c2[2] / c[2] - 1) < 0.004 && Math.hypot(c2[0] - c[0], c2[1] - c[1]) * c[2] < 2;
    if (still) for (const i of vis) if ((i.e.kind === "tag" || i.e.kind === "note" || i.e.kind === "ink") && outside(i.bx, { x0: 0, y0: 0, x1: W, y1: H }) > 20)
      out.push({ t: +t.toFixed(2), step: this.stepAt(t), a: name(i), b: "edge of frame", px: Math.round(outside(i.bx, { x0: 0, y0: 0, x1: W, y1: H })) });
    return out;
  }
}
function overlap(a, b) { const w = Math.min(a.x1, b.x1) - Math.max(a.x0, b.x0), h = Math.min(a.y1, b.y1) - Math.max(a.y0, b.y0); return w > 0 && h > 0 ? w * h : 0; }
function outside(a, S) { const area = (a.x1 - a.x0) * (a.y1 - a.y0), w = Math.max(0, Math.min(a.x1, S.x1) - Math.max(a.x0, S.x0)), h = Math.max(0, Math.min(a.y1, S.y1) - Math.max(a.y0, S.y0)); return area - w * h; }
function grow(a, m) { return { x0: a.x0 - m, y0: a.y0 - m, x1: a.x1 + m, y1: a.y1 + m }; }
window.HistoryMap = { Engine, W, H, FPS, tr };
