// 木・茂み・岩。形はその場で作り、置き場所は種つき乱数で毎回同じになる
import * as THREE from 'three';
import { U, uniforms } from './env.js';
import { COMMON, COMMON_V, SURF, defs } from './glsl.js';
import { rng, hash2, lerp, clamp, TAU } from '../core/util.js';

// ---------- 葉の絵(アトラス 4×2) ----------
function leafAtlas() {
  const C = 256, cv = document.createElement('canvas'); cv.width = C * 4; cv.height = C * 2; const g = cv.getContext('2d', { willReadFrequently: true });
  const cell = (n, f) => { g.save(); g.translate((n % 4) * C, (n >> 2) * C); g.beginPath(); g.rect(3, 3, C - 6, C - 6); g.clip(); f(rng(50 + n)); g.restore(); };
  const leaf = (x, y, a, l, w, s) => { g.save(); g.translate(x, y); g.rotate(a); g.fillStyle = `rgb(${s},${s},${s})`; g.beginPath(); g.moveTo(0, 0); g.quadraticCurveTo(w, -l * .45, 0, -l); g.quadraticCurveTo(-w, -l * .45, 0, 0); g.fill(); g.restore(); };
  const clump = (r, n, l, w, R, lo = 120, hi = 250) => { for (let i = 0; i < n; i++) { const t = i / n, d = (1 - t * .85) * R * Math.sqrt(r() * .55 + .45 * (1 - t)), a = r() * TAU; leaf(C / 2 + Math.cos(a) * d, C / 2 + Math.sin(a) * d, a + Math.PI / 2 + (r() - .5) * 1.4, l * (.7 + r() * .6), w * (.7 + r() * .5), lerp(lo, hi, t * .75 + r() * .25) | 0); } };
  cell(0, r => clump(r, 150, 40, 15, 92));                       // 広葉
  cell(1, r => clump(r, 210, 27, 8, 94));                        // 小葉(白樺・低木)
  cell(2, r => {                                                 // 針葉の枝
    for (let k = 0; k < 9; k++) { const y0 = C * (.16 + k * .085), sp = C * .46 * (1 - Math.abs(k - 4) * .07); for (const s of [-1, 1]) for (let i = 0; i < 34; i++) { const t = i / 34, x = C / 2 + s * t * sp, y = y0 + t * 26 + (r() - .5) * 8; for (let q = 0; q < 3; q++) leaf(x, y, s * (1.2 + r() * 1.5), 15 + r() * 12, 2.6, 110 + r() * 110 + (1 - t) * 20 | 0); } }
  });
  cell(3, r => {                                                 // リラの花房
    for (let k = 0; k < 7; k++) { const cx = C * (.24 + r() * .52), cy = C * (.30 + r() * .34), a = (r() - .5) * 1.1, L = 78 + r() * 34; for (let i = 0; i < 170; i++) { const t = Math.pow(r(), .8), w = (1 - t) * 25 + 3, x = (r() - .5) * 2 * w, y = -t * L + L * .4, X = cx + x * Math.cos(a) - y * Math.sin(a), Y = cy + x * Math.sin(a) + y * Math.cos(a), s = 150 + r() * 105 | 0; g.fillStyle = `rgb(${s},${s},${s})`; for (let q = 0; q < 4; q++) { g.beginPath(); g.arc(X + Math.cos(q * 1.57 + i) * 3.1, Y + Math.sin(q * 1.57 + i) * 3.1, 2.7, 0, TAU); g.fill(); } } }
  });
  cell(4, r => {                                                 // 枯れ枝
    const br = (x, y, a, l, w) => { if (l < 9) return; const X = x + Math.cos(a) * l, Y = y + Math.sin(a) * l; g.strokeStyle = `rgb(${150 + r() * 60 | 0},150,150)`; g.lineWidth = w; g.beginPath(); g.moveTo(x, y); g.lineTo(X, Y); g.stroke(); for (let i = 0; i < 3; i++) br(lerp(x, X, .5 + r() * .5), lerp(y, Y, .5 + r() * .5), a + (r() - .5) * 1.7, l * .66, w * .66); };
    for (let i = 0; i < 6; i++) br(C / 2, C * .94, -Math.PI / 2 + (i - 2.5) * .33, 70, 5);
  });
  cell(5, r => { for (let k = 0; k < 11; k++) { const a = (k - 5) * .27 + (r() - .5) * .12, L = 100 + r() * 22; let x = C / 2, y = C * .95, an = a; for (let i = 0; i < 26; i++) { const t = i / 26; x += Math.sin(an) * L / 26; y -= Math.cos(an) * L / 26; an += a * .035; const w = Math.sin(Math.min(1, t * 1.25 + .1) * Math.PI) * 19 * (1 - t * .4); for (const s of [-1, 1]) leaf(x, y, an + s * 1.25, w, 3.2, 130 + t * 100 + r() * 20 | 0); } } }); // シダ
  cell(6, r => clump(r, 46, 54, 13, 86, 100, 240));              // 魔の森の葉
  cell(7, r => { for (let i = 0; i < 150; i++) { const x = C * (.1 + r() * .8), h = C * (.35 + r() * .5); leaf(x, C * .98, (r() - .5) * .75, h, 5, 120 + r() * 120 | 0); } }); // 草むら
  const im = g.getImageData(0, 0, cv.width, cv.height), d = im.data; for (let i = 0; i < d.length; i += 4) if (d[i + 3] < 12) d[i] = d[i + 1] = d[i + 2] = 185;
  const t = new THREE.DataTexture(new Uint8Array(d.buffer), cv.width, cv.height); t.generateMipmaps = true; t.minFilter = THREE.LinearMipmapLinearFilter; t.magFilter = THREE.LinearFilter; t.anisotropy = 4; t.needsUpdate = true; return t;
}

// ---------- 形 ----------
class Geo {
  constructor() { this.p = []; this.n = []; this.k = []; this.u = []; this.i = []; }   // k: 角x, 角y, 種別(0幹 1葉), 遮蔽   u: uv, 揺れ, 色ゆらぎ
  v(p, n, k, u) { this.p.push(...p); this.n.push(...n); this.k.push(...k); this.u.push(...u); return this.p.length / 3 - 1; }
  tube(path, rad, seg, ao = (() => 1), sway = (p => p[1])) {   // 太さの変わる管
    let prev = null, ref = [1, 0, 0]; const m = path.length;
    for (let i = 0; i < m; i++) {
      const a = path[Math.max(0, i - 1)], b = path[Math.min(m - 1, i + 1)], d = nrm(sub(b, a)); let x = nrm(crs(d, Math.abs(d[1]) > .95 ? [1, 0, 0] : [0, 1, 0])); if (dot(x, ref) < 0) x = x.map(v => -v); ref = x; const y = crs(d, x), row = [];
      for (let s = 0; s < seg; s++) { const t = s / seg * TAU, c = Math.cos(t), q = Math.sin(t), n = [x[0] * c + y[0] * q, x[1] * c + y[1] * q, x[2] * c + y[2] * q], r = typeof rad === 'function' ? rad(i / (m - 1), t) : rad[i], p = [path[i][0] + n[0] * r, path[i][1] + n[1] * r, path[i][2] + n[2] * r]; row.push(this.v(p, n, [0, 0, 0, ao(p)], [s / seg, i / m, sway(p), .5])); }
      if (prev) for (let s = 0; s < seg; s++) { const q = (s + 1) % seg; this.i.push(prev[s], prev[q], row[s], prev[q], row[q], row[s]); }
      prev = row;
    }
  }
  card(c, n, size, cell, ao, hue, rot, aspect = 1) {           // カメラを向く葉の面。c=中心
    const u0 = (cell % 4) / 4, v0 = (cell >> 2) / 2, cs = Math.cos(rot), sn = Math.sin(rot), a = [];
    for (const [x, y] of [[-1, -1], [1, -1], [1, 1], [-1, 1]]) { const X = x * size * aspect, Y = y * size; a.push(this.v(c, n, [X * cs - Y * sn, X * sn + Y * cs, 1, ao], [u0 + (x * .49 + .5) / 4, v0 + (.5 - y * .49) / 2, c[1], hue])); }
    this.i.push(a[0], a[1], a[2], a[0], a[2], a[3]);
  }
  fixed(c, n, right, up, w, h, cell, ao, hue) {                // 向きの決まった面(シダ・草むら)。下端は動かない
    const u0 = (cell % 4) / 4, v0 = (cell >> 2) / 2, a = [];
    for (const [x, y] of [[-1, 0], [1, 0], [1, 1], [-1, 1]]) a.push(this.v([c[0] + right[0] * x * w + up[0] * y * h, c[1] + right[1] * x * w + up[1] * y * h, c[2] + right[2] * x * w + up[2] * y * h], n, [0, 0, 2, ao * (.6 + y * .4)], [u0 + (x * .49 + .5) / 4, v0 + (.985 - y * .97) / 2, y * h * 1.5, hue]));
    this.i.push(a[0], a[1], a[2], a[0], a[2], a[3]);
  }
  done() { const g = new THREE.InstancedBufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(this.p, 3)); g.setAttribute('aN', new THREE.Float32BufferAttribute(this.n, 3)); g.setAttribute('aK', new THREE.Float32BufferAttribute(this.k, 4)); g.setAttribute('aU', new THREE.Float32BufferAttribute(this.u, 4)); g.setIndex(this.i); return g; }
}
const sub = (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]], add = (a, b, k = 1) => [a[0] + b[0] * k, a[1] + b[1] * k, a[2] + b[2] * k], dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2], crs = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]], nrm = a => { const l = Math.hypot(...a) || 1; return a.map(v => v / l); };

// 樹冠: 葉の球のあつまりに面を貼る
function crown(clumps, dens, size, cell, seed, lod) {
  const r = rng(seed), all = [], cen = clumps.reduce((a, c) => add(a, c[0], 1 / clumps.length), [0, 0, 0]); let lo = 1e9, hi = -1e9; for (const [c, R] of clumps) { lo = Math.min(lo, c[1] - R); hi = Math.max(hi, c[1] + R); }
  for (const [c, R, sq = .8] of clumps) for (let i = 0, m = Math.round(dens * R * R); i < m; i++) {
    const y = 1 - 2 * (i + .5) / m, a = i * 2.39996 + r(), q = Math.sqrt(1 - y * y), d = [Math.cos(a) * q, y, Math.sin(a) * q], k = .80 + r() * .25, p = [c[0] + d[0] * R * k, c[1] + d[1] * R * sq * k, c[2] + d[2] * R * k];
    let bury = 0; for (const [c2, R2, s2 = .8] of clumps) if (c2 !== c) { const e = sub(p, c2); e[1] /= s2; bury = Math.max(bury, 1 - Math.hypot(...e) / R2); } if (bury > .22) continue;
    const n = nrm(add(nrm(sub(p, c)), nrm(sub(p, cen)), .75)), ao = clamp((.42 + .58 * (p[1] - lo) / (hi - lo)) * (1 - bury * 1.6) * (.72 + .28 * (d[1] * .5 + .5) * 2), .22, 1); all.push([p, n, ao, r(), r() * TAU, .8 + r() * .5]);
  }
  for (let i = all.length - 1; i > 0; i--) { const j = r() * (i + 1) | 0;[all[i], all[j]] = [all[j], all[i]]; }
  const [keep, sc] = [[1, 1], [.30, 1.72], [.06, 3.4]][lod], n = Math.max(lod === 2 ? Math.min(all.length, 14) : 0, Math.round(all.length * keep)), scale = lod === 2 ? Math.min(sc, 1 / Math.sqrt(n / all.length) * .86) : sc;
  return g => { for (const [p, nn, ao, h, rot, s] of all.slice(0, n)) g.card(p, nn, size * s * scale, cell, ao, h, rot); };
}
// なめらかに曲がる道筋(2つの波を重ねる)
const bend = (a, b, n, k, r) => { const o = [], q = [r() * TAU, r() * TAU, r() * TAU, r() * TAU], f = 1.2 + r() * 1.3; for (let i = 0; i <= n; i++) { const t = i / n, w = Math.sin(t * Math.PI) * k * .62, W = (e, h) => Math.sin(t * f * 2.4 + e) * .75 + Math.sin(t * f * 5.1 + h) * .25; o.push([lerp(a[0], b[0], t) + W(q[0], q[1]) * w, lerp(a[1], b[1], t), lerp(a[2], b[2], t) + W(q[2], q[3]) * w]); } return o; };

const SP = {
  // 広葉樹
  oak(lod, v) {
    const g = new Geo(), r = rng(10 + v), H = 3.1 + v * .5, cl = [[[0, H + 2.5, 0], 2.15]], n = 6; for (let i = 0; i < n; i++) { const a = i / n * TAU + r() * .5, d = 1.75 + r() * .5; cl.push([[Math.cos(a) * d, H + 1.1 + r() * 1.5, Math.sin(a) * d], 1.35 + r() * .5]); }
    const top = [r() * .4 - .2, H + 1.2, r() * .4 - .2], seg = [8, 5, 3][lod]; g.tube(bend([0, -.4, 0], top, [6, 3, 1][lod], .35, r), (t, a) => .42 * (1 - t * .55) * (1 + .75 * Math.exp(-t * 9) * (1 + .4 * Math.sin(a * 4 + v))), seg, p => clamp(.95 - Math.max(0, p[1] - H + 1) * .3, .35, 1));
    if (lod < 2) for (const [c, R] of cl.slice(1)) g.tube(bend([top[0] * .7, H - .5 + r() * .8, top[2] * .7], add(c, [0, -R * .3, 0]), 3, .3, r), t => .17 * (1 - t * .7), lod ? 3 : 5, () => .5);
    crown(cl, 26, .52, 0, 30 + v, lod)(g); return g;
  },
  // 白樺: 細く高い
  birch(lod, v) {
    const g = new Geo(), r = rng(40 + v), H = 5.6 + v; const top = [r() - .5, H + 2, r() - .5]; g.tube(bend([0, -.4, 0], top, [7, 3, 1][lod], .5, r), t => .19 * (1 - t * .75) + .10 * Math.exp(-t * 14), [7, 4, 3][lod], () => .95);
    const cl = [[[top[0], H + 1.9, top[2]], 1.05, 1.25]]; for (let i = 0; i < 6; i++) { const a = i * 2.4 + r(), y = H - 1.9 + i * .55; cl.push([[Math.cos(a) * .95, y, Math.sin(a) * .95], .80 + r() * .3, .95]); } if (lod < 2) for (const [c] of cl.slice(1)) g.tube([[top[0] * .6, c[1] - .7, top[2] * .6], c], t => .05 * (1 - t * .6), 3, () => .6);
    crown(cl, 38, .40, 1, 60 + v, lod)(g); return g;
  },
  // 針葉樹: 裾の広がった段を重ねる。段の間は段の大きさに比例させ、どの遠さで見ても、先の先までつながるように
  pine(lod, v) {
    const g = new Geo(), r = rng(80 + v), H = 9.5 + v * 2; g.tube([[0, -.5, 0], [0, H * .5, 0], [0, H, 0]], t => .34 * (1 - t * .93) + .14 * Math.exp(-t * 16), [7, 4, 3][lod], p => .85);
    const n = [15, 12, 9][lod], per = [9, 6, 4][lod], R0 = 2.6, R1 = .09, q = (R1 / R0) ** (1 / (n - 1)), ring = (R, y, d, size, ao, a0, m) => { for (let k = 0; k < m; k++) { const a = a0 + (k + r() * .3) / m * TAU; g.card([Math.cos(a) * d * R, y + (r() - .5) * .12 * R, Math.sin(a) * d * R], nrm([Math.cos(a), .8, Math.sin(a)]), size * R, 2, clamp(ao, 0, 1), r(), (r() - .5) * .35, 1.12); } };
    for (let i = 0; i < n; i++) { const R = R0 * q ** i, t = (R0 - R) / (R0 - R1), y = lerp(1.35, H, t), w = R * (1 + (r() - .5) * .18), m = Math.max(3, Math.round(per * (1 - t * .5))), a0 = r() * TAU; if (R < .42) { g.card([0, y - R * .3, 0], [0, 1, 0], R * [1, 1.1, 1.25][lod], 2, 1, r(), (r() - .5) * .3, .95); continue; } ring(w, y, [.62, .50, .42][lod], [.50, .74, .98][lod], .42 + t * .42, a0, m); if (!lod) ring(w, y + R * .42, .34, .46, .74 + t * .26, a0 + .5, Math.max(3, m - 3)); }
    return g;
  },
  // 迷いの森の大木
  giant(lod, v) {
    const g = new Geo(), r = rng(120 + v), H = 15 + v * 3, top = [r() * 2 - 1, H, r() * 2 - 1]; g.tube(bend([0, -1, 0], top, [9, 4, 2][lod], 1.2, r), (t, a) => 1.05 * (1 - t * .55) * (1 + 1.15 * Math.exp(-t * 11) * (.65 + .5 * Math.sin(a * 5 + v * 2))) * (1 + .07 * Math.sin(a * 9 + t * 14)), [14, 7, 4][lod], p => clamp(.50 + p[1] * .05, .45, .9));
    const cl = [[[top[0], H + 2.6, top[2]], 4.2, .7]]; for (let i = 0; i < 7; i++) { const a = i / 7 * TAU + r() * .5, d = 4.0 + r() * 1.7; cl.push([[Math.cos(a) * d, H - 1.4 + r() * 3.4, Math.sin(a) * d], 2.7 + r() * .9, .66]); }
    if (lod < 2) for (const [c, R] of cl.slice(1)) g.tube(bend([top[0] * .7, H - 4.6 + r() * 2.4, top[2] * .7], add(c, [0, -R * .35, 0]), 4, .9, r), t => .40 * (1 - t * .75), lod ? 3 : 6, () => .5);
    if (lod === 0) for (let i = 0; i < 9; i++) { const c = cl[1 + i % 7][0], x = c[0] * (.5 + r() * .5), z = c[2] * (.5 + r() * .5), L = 2 + r() * 4, y = c[1] - 1; g.tube([[x, y, z], [x + .15, y - L * .5, z], [x, y - L, z + .1]], () => .028, 3, () => .55); }
    crown(cl, 8.5, 1.02, 0, 150 + v, lod)(g); return g;
  },
  // 枯れ木
  dead(lod, v) {
    const g = new Geo(), r = rng(200 + v), grow = (a, d, l, w, n) => { const b = add(a, d, l), path = bend(a, b, lod ? 2 : 4, l * .22, r); g.tube(path, t => w * (1 - t * .5), [6, 4, 3][lod], () => .85); if (n <= 0) return; const m = n > 1 ? 3 : 2; for (let i = 0; i < m; i++) { const q = nrm([d[0] + (r() - .5) * 1.7, d[1] * .55 + r() * .55, d[2] + (r() - .5) * 1.7]); grow(path.at(i ? -1 : -2), q, l * (.55 + r() * .25), w * .52, n - 1); } };
    grow([0, -.4, 0], nrm([(r() - .5) * .35, 1, (r() - .5) * .35]), 2.9 + v * .5, .30, [3, 2, 1][lod]); return g;
  },
  // 魔の森のねじれた木
  twist(lod, v) {
    const g = new Geo(), r = rng(240 + v), H = 7.5 + v * 1.6, path = []; for (let i = 0, n = [12, 6, 3][lod]; i <= n; i++) { const t = i / n, a = t * 4.6 + v; path.push([Math.cos(a) * t * 1.5, t * H - .4, Math.sin(a) * t * 1.5]); }
    g.tube(path, (t, a) => .62 * (1 - t * .68) * (1 + .9 * Math.exp(-t * 9) * (.7 + .5 * Math.sin(a * 4))) * (1 + .13 * Math.sin(a * 3 + t * 17)), [10, 6, 4][lod], () => .8); const cl = [], e = path.at(-1);
    for (let i = 0; i < 6; i++) { const a = i / 6 * TAU + r(), d = 2.0 + r() * 1.5, c = [e[0] + Math.cos(a) * d, H - .6 + r() * 1.9, e[2] + Math.sin(a) * d]; if (lod < 2) g.tube(bend(add(e, [0, -1.2 * r() - .3, 0]), c, 4, .9, r), t => .19 * (1 - t * .75), lod ? 3 : 5, () => .7); cl.push([c, 1.35 + r() * .5, .5]); }
    crown(cl, 12, .60, 6, 260 + v, lod)(g); return g;
  },
  bush(lod, v) { const g = new Geo(), r = rng(300 + v), cl = [[[0, .55, 0], .85, .75]]; for (let i = 0; i < 3; i++) { const a = i * 2.1 + r(); cl.push([[Math.cos(a) * .65, .38, Math.sin(a) * .65], .58 + r() * .2, .75]); } crown(cl, 42, .34, 1, 310 + v, lod)(g); return g; },
  shrub(lod, v) { const g = new Geo(), r = rng(330 + v); for (let i = 0, n = [5, 3, 2][lod]; i < n; i++) { const a = i / n * Math.PI, d = [Math.cos(a), 0, Math.sin(a)]; g.fixed([(r() - .5) * .2, -.05, (r() - .5) * .2], nrm([d[2], 1.2, -d[0]]), d, [0, 1, 0], .75, 1.15 + r() * .3, 4, 1, r()); } return g; },
  fern(lod, v) { const g = new Geo(), r = rng(360 + v); for (let i = 0, n = [5, 3, 2][lod]; i < n; i++) { const a = i / n * Math.PI + v, d = [Math.cos(a), 0, Math.sin(a)], u = nrm([(r() - .5) * .5, 1, (r() - .5) * .5]); g.fixed([0, -.06, 0], nrm([d[2] * .5, 1, -d[0] * .5]), d, u, .85, 1.0, 5, 1, r()); } return g; },
  tuft(lod, v) { const g = new Geo(), r = rng(380 + v); for (let i = 0, n = [4, 2, 1][lod]; i < n; i++) { const a = i / n * Math.PI + v, d = [Math.cos(a), 0, Math.sin(a)]; g.fixed([(r() - .5) * .3, -.05, (r() - .5) * .3], [0, 1, 0], d, [0, 1, 0], .55, .85, 7, 1, r()); } return g; },
  // 光るきのこ
  mush(lod, v) {
    const g = new Geo(), r = rng(400 + v); for (let i = 0, n = [4, 3, 2][lod]; i < n; i++) { const a = i * 2.2, d = i ? .5 + r() * .5 : 0, h = (i ? .5 + r() * .7 : 1.5 + v * .5), x = Math.cos(a) * d, z = Math.sin(a) * d, R = h * .52; g.tube([[x, -.1, z], [x + .05, h * .6, z], [x + .02, h, z]], t => h * .085 * (1.4 - t * .6), lod ? 4 : 7, () => .8);
      const s = lod ? 7 : 14, rows = []; for (const [rr, yy, ny, k] of [[.02, h * 1.22, 1, 3], [R * .62, h * 1.12, .8, 3], [R, h * .92, .15, 3], [R * .93, h * .88, -.9, 4], [h * .06, h * .96, -1, 4]]) { const row = []; for (let q = 0; q < s; q++) { const t = q / s * TAU, c = Math.cos(t), e = Math.sin(t); row.push(g.v([x + c * rr, yy, z + e * rr], nrm([c * (1 - Math.abs(ny)) + 1e-3, ny, e * (1 - Math.abs(ny))]), [0, 0, k, 1], [q / s, rr, yy, i * .3])); } if (rows.length) { const p = rows.at(-1); for (let q = 0; q < s; q++) { const w = (q + 1) % s; g.i.push(p[q], p[w], row[q], p[w], row[w], row[q]); } } rows.push(row); } }
    return g;
  },
  // 岩
  rock(lod, v) {
    const g = new Geo(), r = rng(500 + v), ico = new THREE.IcosahedronGeometry(1, [3, 2, 1][lod]), P = ico.attributes.position, pl = []; for (let i = 0; i < 9; i++) pl.push([nrm([r() - .5, r() * .9 - .25, r() - .5]), .52 + r() * .32]);
    const key = new Map(), sx = 1 + r() * .5, sy = .62 + r() * .45; const f = d => { let m = 1; for (const [n, k] of pl) { const c = dot(n, d); if (c > .05) m = Math.min(m, k / c); } return m; };
    const map = []; for (let i = 0; i < P.count; i++) { const d = nrm([P.getX(i), P.getY(i), P.getZ(i)]), k = d.map(q => q.toFixed(3)).join(); if (!key.has(k)) { const q = f(d); key.set(k, g.v([d[0] * q * sx, d[1] * q * sy, d[2] * q], d, [0, 0, 5, clamp(.55 + d[1] * .7, .35, 1)], [d[0], d[2], 0, .5])); } map.push(key.get(k)); }
    for (let i = 0; i < map.length; i += 3) g.i.push(map[i], map[i + 1], map[i + 2]);
    const n = new Float32Array(g.p.length); for (let i = 0; i < g.i.length; i += 3) { const [a, b, c] = [g.i[i], g.i[i + 1], g.i[i + 2]].map(q => q * 3), A = g.p.slice(a, a + 3), m = crs(sub(g.p.slice(b, b + 3), A), sub(g.p.slice(c, c + 3), A)); for (const q of [a, b, c]) for (let e = 0; e < 3; e++) n[q + e] += m[e]; } for (let i = 0; i < n.length; i += 3) { const q = nrm([n[i], n[i + 1], n[i + 2]]); g.n[i] = q[0]; g.n[i + 1] = q[1]; g.n[i + 2] = q[2]; } return g;
  },
  // リラの木(丘に一本だけ)
  lilac(lod, v) {
    const g = new Geo(), r = rng(700 + v), cl = [], st = [[-.4, 0, .1], [.35, 0, -.2], [.1, 0, .4]]; cl.push([[.2, 6.3, 0], 2.2, .8]); for (let i = 0; i < 10; i++) { const a = i / 10 * TAU + .2, d = 2.5 + r() * .9; cl.push([[Math.cos(a) * d, 4.3 + r() * 1.7, Math.sin(a) * d], 1.4 + r() * .5, .85]); }
    st.forEach((s, i) => { const e = [Math.cos(i * 2.1) * 1.1, 3.9, Math.sin(i * 2.1) * 1.1]; g.tube(bend([s[0], -.4, s[2]], e, 7, .55, r), t => .27 * (1 - t * .5) + .20 * Math.exp(-t * 12), 8, () => .85); for (let k = 0; k < 4; k++) { const c = cl[1 + (i * 3 + k) % 10][0]; g.tube(bend(e, add(c, [0, -.4, 0]), 4, .4, r), t => .10 * (1 - t * .7), 5, () => .6); } });
    crown(cl, 24, .46, 1, 720, lod)(g); const c2 = cl.map(([c, R, s]) => [add(c, [0, .10, 0]), R * 1.12, s]); crown(c2, 44, .46, 3, 740, lod)(g); return g;
  },
};
const VAR = { oak: 3, birch: 2, pine: 3, giant: 2, dead: 3, twist: 2, bush: 2, shrub: 2, fern: 2, tuft: 2, mush: 2, rock: 5, lilac: 1 };
// 見える距離の倍率と、幹の当たり判定
const REACH = { oak: 1, birch: 1, pine: 1.1, giant: 1.6, dead: .8, twist: 1.2, bush: .42, shrub: .40, fern: .26, tuft: .24, mush: .45, rock: .8, lilac: 2.2 };
const TRUNK = { oak: .45, birch: .25, pine: .38, giant: 1.35, dead: .32, twist: .7, lilac: .75 };

function material(atlas, tint, kind) {
  return new THREE.ShaderMaterial({ defines: defs(),
    side: THREE.DoubleSide, uniforms: uniforms({ uLeaf: atlas, uTint: tint, uKind: { value: kind } }),
    vertexShader: `${COMMON_V} attribute vec3 aN; attribute vec4 aK,aU,iA,iB; varying vec3 vW,vN,vO; varying vec4 vU; varying vec3 vK; varying vec3 vI; varying float vD;
      void main(){ float c=cos(iB.x),s=sin(iB.x); mat3 R=mat3(c,0.,-s,0.,1.,0.,s,0.,c); float S=iA.w; vec3 p=R*(position*S); vec3 b=iA.xyz; float hh=max(0.,position.y); vO=position*S; float d=length(b-uCam);
        float ph=iB.z*40.; float g=texture(uNoise,b.xz*.008-uWind.xy*uTime*.045).r; float sw=uWind.z*(.35+g); float am=hh*hh*.0016*S; if(aK.z>.5&&aK.z<2.5) am+=.012*S*aU.z; if(aK.z>4.5) am=0.; vec2 w=uWind.xy*(sw*am*(1.+.35*sin(uTime*1.1+ph)))+vec2(sin(uTime*1.7+ph+hh),cos(uTime*1.3+ph))*am*.28; p.xz+=w;
        vN=normalize(R*aN); 
        if(aK.z>.5&&aK.z<1.5){ float fl=sin(uTime*2.3+p.x*1.7+p.z*1.3+ph)*.07*uWind.z; float cc=cos(fl),ss=sin(fl); vec2 k=mat2(cc,ss,-ss,cc)*aK.xy*S; vec3 rt=vec3(viewMatrix[0][0],viewMatrix[1][0],viewMatrix[2][0]),up=vec3(viewMatrix[0][1],viewMatrix[1][1],viewMatrix[2][1]),fw=vec3(viewMatrix[0][2],viewMatrix[1][2],viewMatrix[2][2]); p+=rt*k.x+up*k.y+fw*(length(k)*.18); }
        vec3 wp=b+p; vW=wp; vU=aU; vK=vec3(aK.z,aK.w,d); vI=vec3(iB.y,iB.w,iB.z); vD=d; gl_Position=projectionMatrix*viewMatrix*vec4(wp,1.); }`,
    fragmentShader: `${COMMON}${SURF} uniform sampler2D uLeaf; uniform vec3 uTint[4]; uniform float uKind; varying vec3 vW,vN,vO; varying vec4 vU; varying vec3 vK; varying vec3 vI; varying float vD;
      void main(){ float t=vK.x; vec3 n=normalize(vN),v=normalize(uCam-vW); vec3 c; float ao=vK.y; float wrap=.0,trans=0.; float em=0.;
        if(t>.5&&t<2.5){ vec4 x=texture(uLeaf,vU.xy); float a=x.a; float md=max(fwidth(vU.x*4.),fwidth(vU.y*2.))*256.; a*=1.+log2(max(md,1.))*.16; if(a<.46) discard; if(uPass>.5) return;
          float h=vU.w; float seas=fract(vI.x*7.3+vI.z); vec3 A=uTint[0],B=uTint[1]; bool fl=(vU.x>.75&&vU.y<.5); if(fl){ A=vec3(.44,.27,.66); B=vec3(.70,.54,.90); } c=mix(A,B,sat(h*.65+(x.r-.5)*.55+ao*.25)); if(!fl) c=mix(c,uTint[2],smoothstep(.72,1.,seas)*.75*step(.5,uTint[3].x)); c*=.62+.62*x.r; c=lin(c); wrap=.42; trans=.8; if(uKind>5.5&&uKind<6.5){ em=.35*smoothstep(.55,1.,h); } }
        else { if(uPass>.5) return; if(t>4.5){ vec4 s=surfTri(vO*.9+vI.z*3.,n,8.,.33); vec3 rk=mix(mix(vec3(.50,.48,.46),vec3(.40,.40,.42),vI.x),vec3(.70,.47,.33),step(1.5,vI.y)*step(vI.y,2.5)); rk=mix(rk,vec3(.27,.23,.35),step(2.5,vI.y)); c=lin(rk)*s.b*2.1; n=surfBump(vO*.9+vI.z*3.,n,8.,.33,.9); float moss=smoothstep(.45,.8,n.y+(texture(uNoise,vW.xz*.21).r-.5)*.8)*step(vI.y,1.5); c=mix(c,lin(vec3(.33,.42,.18)),moss*.7); ao*=smoothstep(-.4,.5,vO.y)*.4+.6; }
          else if(t>2.5){ c=lin(t>3.5?vec3(.55,.95,.85):mix(vec3(.45,.25,.62),vec3(.26,.40,.66),vU.w*2.)); em=t>3.5?1.3:.18; wrap=.4; float sp=smoothstep(.62,.7,texture(uNoise,vO.xz*.55+vU.w).g); c=mix(c,vec3(.75,.9,.95),sp*step(t,3.5)*.6); }
          else { vec4 s=texture(uSurf,vec3(vU.x*2.,vO.y*.22,9.)); vec3 bk=mix(vec3(.38,.29,.22),vec3(.30,.24,.21),vI.x); if(uKind>.5&&uKind<1.5){ bk=vec3(.86,.84,.78); float st=smoothstep(.60,.66,texture(uNoise,vec2(vU.x*.7,vO.y*1.4+vI.z)).r); bk=mix(bk,vec3(.18,.16,.17),st); } if(uKind>4.5&&uKind<5.5) bk=vec3(.52,.47,.43); if(uKind>5.5&&uKind<6.5) bk=vec3(.20,.16,.24); if(uKind>2.5&&uKind<3.5) bk=mix(bk,vec3(.24,.31,.16),smoothstep(.45,.65,texture(uNoise,vO.xz*.2+vO.y*.11).r)*.8*smoothstep(9.,1.,vO.y)+.1); if(uKind>8.5&&uKind<9.5) bk=vec3(.44,.38,.36);
            c=lin(bk)*mix(1.,s.b*2.1,smoothstep(70.,20.,vD)); n=normalize(n+(vec3(s.r-.5,0.,s.g-.5))*1.1); } }
        vec3 sp2=vW+n*(t>.5&&t<1.5?.75:0.); float sh=shadowAt(sp2,n)*cloudShade(vW); float nl=sat((dot(n,uSunDir)+wrap)/(1.+wrap)); float bk2=pow(sat(dot(-v,uSunDir)*.5+.5),3.)*trans*.55;
        vec3 l=uSunCol*sh*(nl*mix(1.,ao*.55+.5,trans)+bk2*ao); l+=mix(uAmbGnd,uAmbSky,n.y*.5+.5)*ao*1.06+pointLights(vW,n,wrap); vec3 col=c*l+c*em*(1.+.3*sin(uTime*1.3+vI.z*30.))*vec3(1.,1.05,1.1);
        cutaway(vW,n); gl_FragColor=vec4(finish(col,vW,n,v),1.); }`,
  });
}
const T = (a, b, c, k) => ({ value: [a, b, c].map(h => { const q = parseInt(h.slice(1), 16); return new THREE.Vector3((q >> 16) / 255, (q >> 8 & 255) / 255, (q & 255) / 255); }).concat(new THREE.Vector3(k, 0, 0)) });
const TINT = { oak: T('#3f6b2a', '#8fae45', '#c89a3c', 1), birch: T('#5d8a38', '#b4c552', '#dcb544', 1), pine: T('#254a37', '#55784a', '#6f7f4a', 1), giant: T('#234a2c', '#5f8a3e', '#7e9142', 1), dead: T('#555555', '#888888', '#777777', 0), twist: T('#4a2a66', '#a24fb0', '#d0608a', 1), bush: T('#44702e', '#86a544', '#a98f3e', 1), shrub: T('#7a5a3a', '#b59460', '#8f7a50', 0), fern: T('#2f5e33', '#6f9a45', '#6f9a45', 0), tuft: T('#7d7434', '#c2b060', '#9da050', 1), mush: T('#555555', '#888888', '#777777', 0), rock: T('#555555', '#888888', '#777777', 0), lilac: T('#4a7434', '#8bab4c', '#8bab4c', 0) };
const KIND = Object.keys(SP);

export class Flora {
  constructor(terrain, q) {
    this.t = terrain; this.q = q; this.group = new THREE.Group(); this.group.matrixAutoUpdate = false; this.sets = {}; this.chunks = new Map(); this.col = new Map(); this.last = new THREE.Vector3(1e9, 0, 0); this.count = 0;
    const atlas = { value: leafAtlas() };
    for (const k of KIND) {
      const m = material(atlas, TINT[k], { oak: 0, birch: 1, pine: 2, giant: 3, dead: 5, twist: 6, lilac: 9 }[k] ?? 0);
      this.sets[k] = Array.from({ length: VAR[k] }, (_, v) => [0, 1, 2].map(lod => {
        const g = SP[k](lod, v).done(), max = k === 'lilac' ? 4 : [90, 420, 1600][lod], a = new THREE.InstancedBufferAttribute(new Float32Array(max * 4), 4), b = new THREE.InstancedBufferAttribute(new Float32Array(max * 4), 4); a.setUsage(THREE.DynamicDrawUsage); b.setUsage(THREE.DynamicDrawUsage); g.setAttribute('iA', a); g.setAttribute('iB', b); g.instanceCount = 0;
        const mesh = new THREE.Mesh(g, m); mesh.frustumCulled = false; mesh.matrixAutoUpdate = false; mesh.renderOrder = 6; if (lod < 2 || k === 'giant' || k === 'oak' || k === 'pine') mesh.layers.enable(1); this.group.add(mesh); return { g, a, b, max, mesh, n: 0 };
      }));
    }
  }
  // 1本置く。tint: 0=緑の岩 2=荒野の岩 3=魔の森の岩
  add(kind, x, z, scale, seed, tint = 0, solid = true, y) {
    const v = Math.floor(seed * 997) % VAR[kind], cy = y ?? this.t.height(x, z), key = ((x + 1024) >> 6) * 64 + ((z + 1024) >> 6); (this.chunks.get(key) || this.chunks.set(key, []).get(key)).push([kind, v, x, cy, z, scale, seed * TAU * 3 % TAU, seed, hash2(x * 10, z * 10, 3), tint]); this.count++;
    const r = kind === 'rock' ? scale * .82 : (TRUNK[kind] || 0) * scale; if (solid && r > .1 && !(kind === 'rock' && scale < .55)) { const c = { x, z, r, y: cy, h: kind === 'rock' ? scale * .8 : 20 }; const k2 = ((x + 1024) >> 3) * 256 + ((z + 1024) >> 3); (this.col.get(k2) || this.col.set(k2, []).get(k2)).push(c); }
  }
  // 円との当たり
  collide(x, z, r, y, cb) { const cx = (x + 1024) >> 3, cz = (z + 1024) >> 3; for (let a = -1; a <= 1; a++) for (let b = -1; b <= 1; b++) for (const c of this.col.get((cx + a) * 256 + cz + b) || []) { const d = Math.hypot(x - c.x, z - c.z); if (d < r + c.r && y < c.y + c.h) cb(c, d); } }
  // 密度の地図から森を植える。avoid(x,z) が true の所には置かない
  scatter(avoid) {
    const t = this.t, st = 5; let n = 0;
    for (let j = 0; j < 1536 / st; j++) for (let i = 0; i < 1536 / st; i++) {
      const r = hash2(i, j, 1), x = -768 + (i + hash2(i, j, 2)) * st, z = -768 + (j + hash2(i, j, 4)) * st, h = t.height(x, z); if (h < 1.7) continue; const road = t.ctrl(0, x, z); if (road > .16 || avoid(x, z)) continue;
      const d = t.ctrl(1, x, z), b = t.biome(x, z), sl = t.slope(x, z), s = hash2(i, j, 5), w = hash2(i, j, 6), max = Math.max(b.grass, b.forest, b.waste, b.demon, b.mount);
      if (sl < .75 && r < d * .72) {
        if (b.demon === max) this.add(s < .55 ? 'twist' : s < .72 ? 'dead' : 'mush', x, z, .8 + w * .6, hash2(i, j, 7), 3);
        else if (b.forest === max) this.add(s < .34 ? 'giant' : s < .52 ? 'oak' : s < .66 ? 'birch' : s < .84 ? 'fern' : 'bush', x, z, s < .34 ? .78 + w * .5 : .8 + w * .5, hash2(i, j, 7));
        else if (b.waste === max) this.add(s < .28 ? 'dead' : 'shrub', x, z, .75 + w * .6, hash2(i, j, 7), 2);
        else if (b.mount === max) { if (h < 170) this.add(s < .72 ? 'pine' : s < .84 ? 'oak' : 'bush', x, z, .75 + w * .5, hash2(i, j, 7)); }
        else this.add(s < .46 ? 'oak' : s < .70 ? 'birch' : s < .76 ? 'pine' : 'bush', x, z, .8 + w * .45, hash2(i, j, 7));
        n++;
      } else {
        const q = hash2(i, j, 8); const pr = b.mount * .030 + b.waste * .030 + b.demon * .018 + b.forest * .012 + b.grass * .006 + (sl > .35 ? .02 : 0); if (q < pr && sl < 1.1) this.add('rock', x, z, .35 + Math.pow(w, 3) * 2.4, hash2(i, j, 9), b.demon === max ? 3 : b.waste === max ? 2 : 0);
        else if (q > .985 - b.forest * .12 && sl < .5) this.add(b.forest === max ? 'fern' : b.demon === max ? 'mush' : b.waste === max ? 'shrub' : b.mount === max ? 'tuft' : 'tuft', x, z, .6 + w * .6, hash2(i, j, 10), 0, false);
      }
    }
    return n;
  }
  update(cam, force) {
    if (!force && cam.position.distanceToSquared(this.last) < 9) return; this.last.copy(cam.position); const cx = cam.position.x, cy = cam.position.y, cz = cam.position.z, D = this.q.tree, all = []; for (const k in this.sets) for (const v of this.sets[k]) for (const l of v) l.n = 0;
    const far = D[2] * 1.6; for (const [key, list] of this.chunks) {
      const kx = (key >> 6) * 64 - 1024 + 32, kz = (key & 63) * 64 - 1024 + 32, dc = Math.hypot(kx - cx, kz - cz); if (dc > far + 46) continue;
      for (const o of list) { const re = REACH[o[0]], d = Math.hypot(o[2] - cx, o[3] - cy, o[4] - cz) / (.55 + o[5] * .45), lod = d < D[0] * (re > 1 ? re : 1) ? 0 : d < D[1] * re ? 1 : d < D[2] * re ? 2 : 3; if (lod > 2) continue; const L = this.sets[o[0]][o[1]][lod]; if (L.n >= L.max) continue; const q = L.n++ * 4; L.a.array[q] = o[2]; L.a.array[q + 1] = o[3]; L.a.array[q + 2] = o[4]; L.a.array[q + 3] = o[5]; L.b.array[q] = o[6]; L.b.array[q + 1] = o[7]; L.b.array[q + 2] = o[8]; L.b.array[q + 3] = o[9]; }
    }
    for (const k in this.sets) for (const v of this.sets[k]) for (const l of v) { l.g.instanceCount = l.n; l.mesh.visible = l.n > 0; if (l.n) { l.a.clearUpdateRanges(); l.a.addUpdateRange(0, l.n * 4); l.b.clearUpdateRanges(); l.b.addUpdateRange(0, l.n * 4); l.a.needsUpdate = l.b.needsUpdate = true; } }
  }
}
