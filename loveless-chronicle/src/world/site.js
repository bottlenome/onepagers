// 町(屋外)と内部(ダンジョン・玉座の間)の読み込み、配置、遠近の切替、当たり判定
import * as THREE from 'three';
import { U } from '../gfx/env.js';
import { ARCH, archMaterial, leafMaterial, shaftMaterial, lakeMaterial, mirrorMaterial, makeSmoke } from '../gfx/arch.js';
import { fetchGz, sat, sstep, lerp, clamp } from '../core/util.js';

export const SITE_BASE = 'assets/world/sites/';
const CELL = 24, LOAD = 230, DROP = 420, STEP = .45, BODY = 1.6;
const rgb = h => { const n = parseInt(h.slice(1), 16); return [(n >> 16) / 255, (n >> 8 & 255) / 255, (n & 255) / 255]; }, lin = c => c * (c * (c * .305306011 + .682171111) + .012522878);

// ---------- 形の読み込み ----------
// models.js の loadBin と同じ見出しに、uv・lit と、縮みやすい置き方(enc=2)を足したもの。
// 位置は min からの格子(st m きざみ)、uv は uq きざみ。pos・uv・idx は一つ前との差を 0,-1,1,-2… の順の番号にし、同じ桁どうしを集めてある(tools/bake/arch.py の write)
export function parseBin(buf) {
  const hl = new DataView(buf).getUint32(0, true), head = JSON.parse(new TextDecoder().decode(new Uint8Array(buf, 4, hl))), o = 4 + hl, B = new Uint8Array(buf);
  const bytes = (off, n, c) => { const r = new Uint8Array(n * c); for (let k = 0; k < c; k++) for (let i = 0, p = o + off + k * n; i < n; i++) r[i * c + k] = B[p + i]; return r; };
  const words = (off, n, c, r) => { for (let k = 0; k < c; k++) { let a = 0; const l = o + off + k * 2 * n, h = l + n; for (let i = 0; i < n; i++) { const v = B[l + i] | B[h + i] << 8; a += (v >>> 1) ^ -(v & 1); r[i * c + k] = a; } } return r; };
  if (head.enc !== 2) throw new Error('形のファイルの置き方が古い(tools/bake を実行しなおす)');
  for (const k in head.meshes) {
    const m = head.meshes[k], a = m.attr, n = m.v, q = words(a.pos, n, 3, new Uint16Array(n * 3)), p = new Float32Array(n * 3), uv = words(a.uv, n, 2, new Int16Array(n * 2));
    for (let i = 0; i < n * 3; i++) p[i] = q[i] * m.st + m.min[i % 3];
    if (head.uq > 1) for (let i = 0; i < n * 2; i++) uv[i] *= head.uq;
    m.pos = p; m.nrm = new Int8Array(bytes(a.nrm, n, 4).buffer); m.col = bytes(a.col, n, 4); m.mat = new Uint8Array(buf, o + a.mat, n * 4); m.uv = uv; if (a.lit !== undefined) m.lit = bytes(a.lit, n, 4);
    if (!m.i32) m.index = words(m.idx, m.i, 1, new Uint16Array(m.i)); else { const I = m.index = new Uint32Array(m.i), l = o + m.idx, N = m.i; for (let i = 0, x = 0; i < N; i++) { const v = (B[l + i] | B[l + N + i] << 8 | B[l + 2 * N + i] << 16 | B[l + 3 * N + i] << 24) >>> 0; x += (v >>> 1) ^ -(v & 1); I[i] = x; } }
    m.name = k;
  }
  return head;
}
export const loadShapes = async url => parseBin(await fetchGz(url));
function geometry(n, P, N, C, M, T, I, L) {
  const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.BufferAttribute(P, 3)); g.setAttribute('aNrm', new THREE.BufferAttribute(N, 4, true)); g.setAttribute('aCol', new THREE.BufferAttribute(C, 4, true)); g.setAttribute('aMat', new THREE.BufferAttribute(M, 4, true)); g.setAttribute('aUV', new THREE.BufferAttribute(T, 2)); if (L) g.setAttribute('aLit', new THREE.BufferAttribute(L, 4, true)); g.setIndex(new THREE.BufferAttribute(I, 1)); g.computeBoundingSphere(); return g;
}
const asGeo = m => geometry(m.v, m.pos, m.nrm, m.col, m.mat, m.uv, m.index, m.lit);
// 配置をまとめて一つの形へ。途中で止められるよう、少しずつ進む
function* merging(parts, ox, oy, oz) {
  let n = 0, t = 0; for (const { m } of parts) { n += m.v; t += m.i; } if (!n) return null;
  const P = new Float32Array(n * 3), N = new Int8Array(n * 4), C = new Uint8Array(n * 4), M = new Uint8Array(n * 4), T = new Int16Array(n * 2), I = n > 65535 ? new Uint32Array(t) : new Uint16Array(t); let v = 0, q = 0;
  for (const { m, p, c, s, S, pal } of parts) {
    const a = m.pos, b = m.nrm, x0 = p[0] - ox, y0 = p[1] - oy, z0 = p[2] - oz; C.set(m.col, v * 4); M.set(m.mat, v * 4); T.set(m.uv, v * 2);
    for (let i = 0; i < m.v; i++) {
      const j = (v + i) * 3, k = (v + i) * 4, x = a[i * 3] * S, y = a[i * 3 + 1] * S, z = a[i * 3 + 2] * S, nx = b[i * 4], nz = b[i * 4 + 2]; P[j] = x * c + z * s + x0; P[j + 1] = y + y0; P[j + 2] = z * c - x * s + z0; N[k] = nx * c + nz * s; N[k + 1] = b[i * 4 + 1]; N[k + 2] = nz * c - nx * s; N[k + 3] = b[i * 4 + 3];
      const w = M[k + 3]; if (w > 0 && w < 5 && M[k] < 32) { const u = pal[w]; C[k] = Math.min(255, C[k] * 2 * u[0]); C[k + 1] = Math.min(255, C[k + 1] * 2 * u[1]); C[k + 2] = Math.min(255, C[k + 2] * 2 * u[2]); M[k + 3] = w === 4 && M[k + 1] > 0 ? 11 : 0; }
    }
    for (let i = 0; i < m.i; i++) I[q + i] = m.index[i] + v; v += m.v; q += m.i; yield 0;
  }
  return geometry(n, P, N, C, M, T, I);
}

// ---------- 当たり判定(建物の壁・柱・歩ける台)。描画に頼らないので node でも動く ----------
export class Solid {
  constructor(cell = 8) { this.c = cell; this.W = new Map(); this.P = new Map(); this.F = new Map(); this.stamp = 0; }
  key(i, j) { return (i + 512) * 1024 + j + 512; }
  put(map, o, x, z, hx, hz, a) { const c = Math.abs(Math.cos(a)), s = Math.abs(Math.sin(a)), ex = hx * c + hz * s, ez = hx * s + hz * c, k = this.c; o.st = 0; for (let i = Math.floor((x - ex - .6) / k); i <= Math.floor((x + ex + .6) / k); i++) for (let j = Math.floor((z - ez - .6) / k); j <= Math.floor((z + ez + .6) / k); j++) { const q = this.key(i, j); let l = map.get(q); if (!l) map.set(q, l = []); l.push(o); } }
  wall([x, z, hx, hz, a, y0, y1]) { this.put(this.W, { x, z, hx, hz, c: Math.cos(a), s: Math.sin(a), y0, y1 }, x, z, hx, hz, a); }
  post([x, z, r, y0, y1]) { const o = { x, z, r, y0, y1 }; this.put(this.P, o, x, z, r, r, 0); return o; }
  floorAt([x, z, hx, hz, a, y, y2]) { this.put(this.F, { x, z, hx, hz, c: Math.cos(a), s: Math.sin(a), y, y2: y2 ?? y }, x, z, hx, hz, a); }
  at(map, x, z) { return map.get(this.key(Math.floor(x / this.c), Math.floor(z / this.c))) || []; }
  collide(p, r) {
    let hit = false;
    for (let it = 0; it < 3; it++) {
      let moved = false;
      for (const w of this.at(this.W, p.x, p.z)) {
        if (p.y + BODY < w.y0 || p.y + STEP > w.y1) continue; const dx = p.x - w.x, dz = p.z - w.z, lx = dx * w.c - dz * w.s, lz = dx * w.s + dz * w.c, qx = Math.max(-w.hx, Math.min(w.hx, lx)), qz = Math.max(-w.hz, Math.min(w.hz, lz)); let ex = lx - qx, ez = lz - qz, d = Math.hypot(ex, ez); if (d >= r) continue;
        if (d > 1e-6) { const k = (r - d) / d; ex *= k; ez *= k; } else { const ax = w.hx - Math.abs(lx) + r, az = w.hz - Math.abs(lz) + r; if (ax < az) { ex = ax * (lx < 0 ? -1 : 1); ez = 0; } else { ez = az * (lz < 0 ? -1 : 1); ex = 0; } }
        p.x += ex * w.c + ez * w.s; p.z += ez * w.c - ex * w.s; hit = moved = true;
      }
      for (const o of this.at(this.P, p.x, p.z)) { if (p.y + BODY < o.y0 || p.y + STEP > o.y1) continue; const dx = p.x - o.x, dz = p.z - o.z, d = Math.hypot(dx, dz), R = r + o.r; if (d >= R) continue; const k = d > 1e-5 ? (R - d) / d : 0; if (k) { p.x += dx * k; p.z += dz * k; } else p.x += R; hit = moved = true; }
      if (!moved) break;
    }
    return hit;
  }
  floor(x, z, y = 1e9) { let best = -Infinity; for (const f of this.at(this.F, x, z)) { const dx = x - f.x, dz = z - f.z, lx = dx * f.c - dz * f.s, lz = dx * f.s + dz * f.c; if (Math.abs(lx) > f.hx || Math.abs(lz) > f.hz) continue; const h = f.y + (f.y2 - f.y) * (lz + f.hz) / (2 * f.hz); if (h <= y + .5 && h > best) best = h; } return best; }
  ray(a, b, r = .15) {
    const dx = b.x - a.x, dy = b.y - a.y, dz = b.z - a.z, L = Math.hypot(dx, dz), n = Math.max(1, Math.ceil(L / (this.c * .45))), st = ++this.stamp; let t = 1;
    for (let i = 0; i <= n; i++) {
      const x = a.x + dx * i / n, z = a.z + dz * i / n;
      for (const w of this.at(this.W, x, z)) {
        if (w.st === st) continue; w.st = st; const ox = a.x - w.x, oz = a.z - w.z, o = [ox * w.c - oz * w.s, a.y - (w.y0 + w.y1) / 2, ox * w.s + oz * w.c], d = [dx * w.c - dz * w.s, dy, dx * w.s + dz * w.c], h = [w.hx + r, (w.y1 - w.y0) / 2 + r, w.hz + r]; let t0 = 0, t1 = 1, ok = true;
        for (let k = 0; k < 3 && ok; k++) { if (Math.abs(d[k]) < 1e-9) { if (Math.abs(o[k]) > h[k]) ok = false; } else { let q0 = (-h[k] - o[k]) / d[k], q1 = (h[k] - o[k]) / d[k]; if (q0 > q1) [q0, q1] = [q1, q0]; t0 = Math.max(t0, q0); t1 = Math.min(t1, q1); if (t0 > t1) ok = false; } }
        if (ok && t0 < t) t = t0;
      }
      for (const o of this.at(this.P, x, z)) { if (o.st === st) continue; o.st = st; const ex = a.x - o.x, ez = a.z - o.z, R = o.r + r, A = dx * dx + dz * dz, B = ex * dx + ez * dz, C = ex * ex + ez * ez - R * R; if (A < 1e-9) continue; const D = B * B - A * C; if (D < 0) continue; const q = Math.max(0, (-B - Math.sqrt(D)) / A), y = a.y + dy * q; if (q < t && (-B + Math.sqrt(D)) / A > 0 && y > o.y0 - r && y < o.y1 + r) t = q; }
    }
    return t;
  }
}
// 灯りの一覧。近い順に取り出す
class Lights {
  constructor() { this.L = []; } add([x, y, z, col, k = 1, range = 8, fl = 0, night = 0]) { const c = rgb(col).map(lin), m = Math.max(...c, .05); this.L.push({ x, y, z, c: c.map(v => v / m * k), range, fl, night, ph: (x * 3.1 + z * 1.7) % 6.283 }); }
  near(p, n, night) { const o = []; for (const l of this.L) { const w = l.night ? night : .3 + .7 * night; if (w < .02) continue; const d = Math.hypot(l.x - p.x, l.y - p.y, l.z - p.z); if (d > l.range + 34) continue; o.push([d - l.range * .5, l, w]); } o.sort((a, b) => a[0] - b[0]); const t = U.uTime.value; return o.slice(0, n).map(([d, l, w], i) => { const e = i >= n - 2 && o.length > n ? sat((o[n][0] - d) / 3) : 1, f = w * e * (l.fl ? .86 + .10 * Math.sin(t * 9.1 + l.ph) + .06 * Math.sin(t * 17.3 + l.ph * 2) : 1); return { x: l.x, y: l.y, z: l.z, r: l.c[0] * f, g: l.c[1] * f, b: l.c[2] * f, range: l.range }; }); }
}
const GREY = [.5, .5, .5], place = (q, m, meta) => { const S = q.s ?? 1, a = q.r || 0, dp = meta?.pal || {}, pal = [0, 1, 2, 3, 4].map(i => { const h = q.pal?.[i] || dp[i]; return h ? rgb(h) : GREY; }); return { m, p: q.p, c: Math.cos(a), s: Math.sin(a), S, pal }; };
const turn = (q, x, z) => { const S = q.s ?? 1, a = q.r || 0, c = Math.cos(a), s = Math.sin(a); return [q.p[0] + (x * c + z * s) * S, q.p[2] + (z * c - x * s) * S]; };

export class Sites {
  static async load(base = SITE_BASE) { const [j, far] = await Promise.all([fetch(base + 'sites.json').then(r => { if (!r.ok) throw new Error('sites.json ' + r.status); return r.json(); }), loadShapes(base + 'far.bin').catch(() => ({ meshes: {} }))]); const s = new Sites(j, base); await s.initFar(far); return s; }
  constructor(json, base = SITE_BASE) {
    this.json = json; this.base = base; this.mesh = json.mesh; this.sites = json.sites; this.solid = new Solid(); this.lamp = new Lights(); this.flora = []; this.night = null; this.near = 26; this.group = null; this.queue = []; this.time = 0; this.S = {}; this.grown = {};
    for (const id in this.sites) {
      const s = this.sites[id]; if (s.flora) this.flora.push(...s.flora);
      for (const q of s.place) { const m = this.mesh[q.m]; if (!m) continue; const k = q.s ?? 1, a = q.r || 0, y = q.p[1]; if (!q.ghost) { for (const w of m.walls || []) { const [x, z] = turn(q, w[0], w[1]); this.solid.wall([x, z, w[2] * k, w[3] * k, w[4] + a, y + w[5] * k, y + w[6] * k]); } for (const w of m.posts || []) { const [x, z] = turn(q, w[0], w[1]); this.solid.post([x, z, w[2] * k, y + w[3] * k, y + w[4] * k]); } for (const f of m.floors || []) { const [x, z] = turn(q, f[0], f[1]); this.solid.floorAt([x, z, f[2] * k, f[3] * k, f[4] + a, y + f[5] * k, f[6] === undefined ? undefined : y + f[6] * k]); } } for (const l of m.lights || []) { const [x, z] = turn(q, l[0], l[2]); this.lamp.add([x, y + l[1] * k, z, l[3], l[4], l[5] * k, l[6], l[7]]); } }
      for (const q of s.grow || []) { const k = q.s ?? 1; this.grown[id + '/' + q.n] = { m: q, id, k: 0, g: null, lo: [], near: null, grow: 1, r: new THREE.Quaternion().setFromAxisAngle(new THREE.Vector3(0, 1, 0), q.r || 0), p: new THREE.Vector3(...q.p), hit: (this.mesh[q.m]?.posts || []).map(w => { const [x, z] = turn(q, w[0], w[1]); return { o: this.solid.post([x, z, w[2] * k, q.p[1] + w[3] * k, -1e9]), y1: q.p[1] + w[4] * k }; }) }; }
    }
  }
  // ---- 物語の中で育つ物(json.grow) ---- k: 0=見えない 〜 1=育ちきり。いつ呼んでもよく、町を読みなおしても保つ。幹の当たりは k>.5 から
  grow(id, name, k = 1) { const o = this.grown[id + '/' + name]; if (!o) return false; o.k = clamp(k, 0, 1); for (const w of o.hit) w.o.y1 = o.k > .5 ? w.y1 : -1e9; this.dress(o); return true; }
  dress(o) { if (!o.g) return; o.g.visible = o.k > 0; o.g.matrix.compose(o.p, o.r, TS.setScalar((.05 + .95 * o.k) * (o.m.s ?? 1))); o.g.matrixWorldNeedsUpdate = true; }
  // ---- 問い合わせ ----
  spot(id, name) { const s = this.sites[id]?.spots?.[name]; return s ? { x: s[0], y: s[1], z: s[2], yaw: s[3] || 0 } : null; }
  collide(p, r) { return this.solid.collide(p, r); }
  floor(x, z, y) { return this.solid.floor(x, z, y); }
  ray(a, b, r) { return this.solid.ray(a, b, r); }
  lights(pos, n = 8, night = ARCH.uNight.value) { return this.lamp.near(pos, n, night); }
  // 木を植えてはいけない所(町の中・橋・道ばたの建物)
  inside(x, z) { for (const id in this.sites) { const s = this.sites[id]; if (Math.hypot(x - s.c[0], z - s.c[1]) < s.r * .96) return true; if (s.keep) for (const [a, b, r] of s.keep) if (Math.hypot(x - a, z - b) < r) return true; } return false; }
  // 町の小道や広場を地形の「道」の地図に描く(草が生えなくなる)。地形を読んだ直後に一度だけ呼ぶ
  paint(terrain) {
    const A = terrain.A[0], R = Math.round(Math.sqrt(A.length)), S = 1536, ST = S / R, tex = U.uCtrlA.value, D = tex?.image?.data; const dab = (x, z, r, k) => { const e = 1.1, i0 = Math.max(0, Math.floor((x - r - e + S / 2) / ST)), i1 = Math.min(R - 1, Math.ceil((x + r + e + S / 2) / ST)), j0 = Math.max(0, Math.floor((z - r - e + S / 2) / ST)), j1 = Math.min(R - 1, Math.ceil((z + r + e + S / 2) / ST)); for (let j = j0; j <= j1; j++) for (let i = i0; i <= i1; i++) { const d = Math.hypot(-S / 2 + (i + .5) * ST - x, -S / 2 + (j + .5) * ST - z), v = Math.round(255 * k * (1 - sstep(r - e, r + e, d))), q = j * R + i; if (v > A[q]) { A[q] = v; if (D) D[q * 4] = v; } } };
    for (const id in this.sites) for (const l of this.sites[id].paint || []) { const k = l.k ?? 1, P = l.p; if (P.length === 1) dab(P[0][0], P[0][1], P[0][2], k); for (let i = 0; i + 1 < P.length; i++) { const [x0, z0, r0] = P[i], [x1, z1, r1] = P[i + 1], n = Math.max(1, Math.ceil(Math.hypot(x1 - x0, z1 - z0) / 1.1)); for (let q = 0; q <= n; q++) { const t = q / n; dab(lerp(x0, x1, t), lerp(z0, z1, t), lerp(r0, r1, t), k); } } }
    if (tex) tex.needsUpdate = true;
  }
  // ---- 描画 ----
  async initFar(far) {
    this.group = new THREE.Group(); this.group.matrixAutoUpdate = false; this.farM = far.meshes; let t = performance.now();
    for (const id in this.sites) {
      const s = this.sites[id], st = this.S[id] = { id, s, chunks: new Map(), state: 0, bin: null, moves: [], wait: null, pin: 0 };
      s.place.forEach((q, i) => { const mt = this.mesh[q.m] || {}, lm = mt.lm; const k = lm ? 'L' + i : Math.floor(q.p[0] / CELL) + ',' + Math.floor(q.p[2] / CELL); let c = st.chunks.get(k); if (!c) st.chunks.set(k, c = { items: [], near: null, mid: null, far: null, lv: -1, built: 0, box: new THREE.Box3(), lm: lm || 0, o: lm ? q.p.slice() : [(Math.floor(q.p[0] / CELL) + .5) * CELL, 0, (Math.floor(q.p[2] / CELL) + .5) * CELL] }); c.items.push(q); const e = (mt.rad || 4) * (q.s ?? 1); c.box.expandByPoint(new THREE.Vector3(q.p[0] - e, q.p[1] - 1, q.p[2] - e)); c.box.expandByPoint(new THREE.Vector3(q.p[0] + e, q.p[1] + (mt.top || 4) * (q.s ?? 1), q.p[2] + e)); });
      for (const c of st.chunks.values()) { for (const _ of this.build(c, far.meshes, '__far', 'far')); if (performance.now() - t > 12) { await new Promise(r => setTimeout(r)); t = performance.now(); } }
      for (const m of s.move || []) { const g = new THREE.Group(); g.matrixAutoUpdate = false; const o = { m, g, a: Math.random() * 6, lo: null, near: null, ax: new THREE.Vector3(...(m.axis || [0, 1, 0])).normalize(), r: new THREE.Quaternion().setFromAxisAngle(new THREE.Vector3(0, 1, 0), m.r || 0), p: new THREE.Vector3(...m.p), s: new THREE.Vector3().setScalar(m.s ?? 1) }; o.lo = this.single(far.meshes, m, '__far', g); st.moves.push(o); this.group.add(g); }
      for (const q of s.grow || []) { const o = this.grown[id + '/' + q.n]; o.g = new THREE.Group(); o.g.matrixAutoUpdate = false; o.lo = this.single(far.meshes, q, '__far', o.g); st.moves.push(o); this.group.add(o.g); this.dress(o); }
    }
    this.smoke = []; for (const id in this.sites) if (this.sites[id].smoke?.length) { const m = makeSmoke(this.sites[id].smoke); m.userData.c = this.sites[id].c; this.group.add(m); this.smoke.push(m); }
    this.group.updateMatrixWorld(true);
  }
  mesh1(geo, mat, o, near, k) { const m = new THREE.Mesh(geo, mat); m.position.set(...o); m.matrixAutoUpdate = false; m.updateMatrix(); m.updateMatrixWorld(true); m.renderOrder = k ? 4 : 3; if (near) m.layers.enable(1); this.group.add(m); return m; }
  *build(c, M, suf, slot) {
    const kind = c.lm ? 'far' : 'out', near = slot === 'near', out = []; // 影は近景だけが落とす
    for (const lf of [0, 1]) { const parts = []; for (const q of c.items) { const fl = suf === '__lo' && !lf && this.mesh[q.m]?.flat, m = fl ? fl === 1 ? M[q.m] : this.farM[q.m + '__far'] : M[q.m + suf + (lf ? '_leaf' : '')]; if (m) parts.push(place(q, m, this.mesh[q.m])); } if (!parts.length) continue; const g = yield* merging(parts, ...c.o); if (g) out.push(this.mesh1(g, lf ? leafMaterial(kind) : archMaterial(kind), c.o, near, lf)); }
    for (const m of out) m.visible = slot === 'far'; c[slot] = out; c.lv = -1; return out;
  }
  *raise(c, M) { if (!c.lm) yield* this.build(c, M, '__lo', 'mid'); yield* this.build(c, M, '', 'near'); }
  single(M, q, suf, parent) {
    const o = [], sh = q.m.startsWith('shaft');
    for (const lf of [0, 1]) {
      const m = M[q.m + suf + (lf ? '_leaf' : '')]; if (!m) continue; const it = merging([place({ ...q, p: [0, 0, 0], r: 0, s: 1 }, m, this.mesh[q.m])], 0, 0, 0); let r; do r = it.next(); while (!r.done);
      const kind = this.mesh[q.m]?.lm ? 'far' : 'out', me = new THREE.Mesh(r.value, sh ? shaftMaterial('out') : lf ? leafMaterial(kind) : archMaterial(kind)); me.matrixAutoUpdate = false; if (sh) me.renderOrder = 65; else if (!suf) me.layers.enable(1); parent.add(me); o.push(me);
    }
    return o;
  }
  // 近景を読む。すべて組み上がったら解決する
  ready(id) { const st = this.S[id]; if (!st) return Promise.resolve(); st.pin = 20; this.fetch(st); return st.wait; }
  fetch(st) {
    if (st.state) return; st.state = 1; st.wait = new Promise(res => { st.done = res; });
    loadShapes(this.base + st.id + '.bin').then(b => { if (st.state !== 1) return; st.bin = b.meshes; st.state = 2; for (const m of st.moves) { m.near = this.single(b.meshes, m.m, '', m.g); if (m.near.length) for (const l of m.lo) l.visible = false; } st.left = st.chunks.size; for (const c of st.chunks.values()) this.queue.push({ st, c, it: null }); }).catch(e => { console.warn('site', st.id, e.message); st.state = 3; st.done(); });
  }
  drop(st) { this.queue = this.queue.filter(q => q.st !== st); for (const c of st.chunks.values()) { for (const k of ['near', 'mid']) { for (const m of c[k] || []) { m.removeFromParent(); m.geometry.dispose(); } c[k] = null; } for (const m of c.far || []) m.visible = true; c.lv = 0; } for (const m of st.moves) { for (const q of m.near || []) { q.removeFromParent(); q.geometry.dispose(); } m.near = null; for (const l of m.lo) l.visible = true; } st.bin = null; st.state = 0; }
  update(cam, dt = .016, budget = 4) {
    this.time += dt; const day = U.uAmbSky.value, l = day.x * .2126 + day.y * .7152 + day.z * .0722 + (U.uSunDir.value.y > 0 ? (U.uSunCol.value.x * .2126 + U.uSunCol.value.y * .7152) * .16 : 0), nt = this.night ?? 1 - sstep(.13, .33, l); ARCH.uNight.value = nt;
    for (const id in this.S) { const st = this.S[id], s = st.s, d = Math.hypot(cam.x - s.c[0], cam.z - s.c[1]) - s.r * .5; if (st.pin > 0) st.pin -= dt; if (d < LOAD && !st.state) this.fetch(st); else if (d > DROP && st.state === 2 && st.pin <= 0) this.drop(st); }
    // 近い塊から少しずつ組み立てる
    if (this.queue.length) {
      const t0 = performance.now(), D = q => q.c.box.distanceToPoint(cam); if (!this.cur) { this.queue.sort((a, b) => D(a) - D(b)); this.cur = this.queue[0]; }
      while (this.cur && performance.now() - t0 < budget) { const q = this.cur; if (q.st.state !== 2) { this.queue = this.queue.filter(o => o !== q); this.cur = this.queue[0]; continue; } q.it ||= this.raise(q.c, q.st.bin); if (q.it.next().done) { this.queue = this.queue.filter(o => o !== q); if (--q.st.left === 0) q.st.done(); this.cur = this.queue[0]; } }
      if (!this.queue.length) this.cur = null;
    }
    for (const id in this.S) {
      const st = this.S[id]; for (const c of st.chunks.values()) {     // 0=遠景 1=中景 2=近景。まだ無い段は一つ下で代わる
        const d = c.box.distanceToPoint(cam), lim = c.lm > 1 ? c.lm : this.near * (st.s.near || 1), lv = c.near && d < lim + (c.lv === 2 ? 6 : 0) ? 2 : c.mid?.length ? 1 : 0;
        if (c.lv === lv) continue; c.lv = lv; for (const m of c.near || []) m.visible = lv === 2; for (const m of c.mid || []) m.visible = lv === 1; for (const m of c.far || []) m.visible = lv === 0;
      }
      for (const m of st.moves) { if (m.grow) continue; const q = m.m; m.a += dt * (q.speed || 0); const a = q.sway ? Math.sin(m.a) * q.sway : m.a; TQ.setFromAxisAngle(m.ax, a); TR.copy(m.r).multiply(TQ); m.g.matrix.compose(m.p, TR, m.s); m.g.matrixWorldNeedsUpdate = true; }
    }
    for (const m of this.smoke) m.visible = Math.hypot(cam.x - m.userData.c[0], cam.z - m.userData.c[1]) < 520;
  }
  dispose() { for (const id in this.S) if (this.S[id].state) this.drop(this.S[id]); this.group?.traverse(o => o.geometry?.dispose()); this.group?.removeFromParent(); }
}
const TQ = new THREE.Quaternion(), TR = new THREE.Quaternion(), TS = new THREE.Vector3();

// ---------- 内部 ----------
export class Interior {
  static async load(id, base = SITE_BASE) { const [j, nav, bin] = await Promise.all([fetch(base + id + '.json').then(r => { if (!r.ok) throw new Error(id + '.json ' + r.status); return r.json(); }), fetchGz(base + id + '.nav'), loadShapes(base + id + '.bin')]); const s = new Interior(id, j, nav); s.build(bin.meshes); return s; }
  constructor(id, json, nav) {
    this.id = id; Object.assign(this, { json, spots: json.spots, rooms: json.rooms || [], chests: json.chests || [], ores: json.ores || [], flowers: json.flowers || [], air: json.air || {}, open: !!json.open });
    const hl = new DataView(nav).getUint32(0, true), h = this.nav = JSON.parse(new TextDecoder().decode(new Uint8Array(nav, 4, hl))), n = h.w * h.h, b = nav.slice(4 + hl); this.D = new Uint8Array(b, 0, n); this.F = new Int16Array(b.slice(n, n * 3)); this.C = new Int16Array(b.slice(n * 3, n * 5)); this.lamp = new Lights(); for (const l of json.lights || []) this.lamp.add(l); this.group = null;
  }
  build(M) {
    this.group = new THREE.Group(); this.group.matrixAutoUpdate = false; this.chunks = [];
    const pv = this.json.pvs; for (const k in M) { const m = M[k], t = k.startsWith('shaft') ? 2 : k.startsWith('lake') ? 3 : k.endsWith('_leaf') ? 1 : 0, me = new THREE.Mesh(asGeo(m), t === 2 ? shaftMaterial() : t === 3 ? lakeMaterial() : t ? leafMaterial('in') : archMaterial('in')); me.matrixAutoUpdate = false; me.renderOrder = t > 1 ? 63 + t : 3 + t; const st = k.startsWith('on_') ? 1 : k.startsWith('off_') ? -1 : 0; me.userData.st = st; me.userData.nm = k; if (st) (this.states ??= []).push(me); me.userData.pv = pv && t !== 2 && !st ? pv.n.indexOf(/^(m\d|m-|lake)/.test(k) ? 'lake' : k.split('_')[0]) : -1; this.group.add(me); this.chunks.push(me); }
    // 湖: まわりの景色を上下に返した写しを、水面の下に置く(形は共有)
    const L = this.json.lake; if (L) { const mm = mirrorMaterial(L.y, L.tint), q = new THREE.Vector3(); for (const m of [...this.chunks]) { if (m.material !== archMaterial('in')) continue; m.geometry.boundingSphere || m.geometry.computeBoundingSphere(); const s = m.geometry.boundingSphere, [x0, z0, x1, z1] = L.box; q.set(clamp(s.center.x, x0, x1), s.center.y, clamp(s.center.z, z0, z1)); if (q.distanceTo(s.center) > s.radius * .6) continue; const me = new THREE.Mesh(m.geometry, mm); me.matrixAutoUpdate = false; me.matrix.makeScale(1, -1, 1).setPosition(0, 2 * L.y, 0); me.renderOrder = 5; me.userData.pv = pv ? pv.n.indexOf('lake') : -1; this.group.add(me); this.chunks.push(me); } }
    this.group.updateMatrixWorld(true);
  }
  // 肖像の顔: 1 で「余白」が縮んで消え、下の顔が見える。0 でもとの白に戻る。now: 動きなしで切り替える
  // 古城では隠し階段をふさぐ石の扉(json.slide)が、同じ合図で床へ沈む
  portrait(on = 1, now = false) { this.faceTo = on ? 1 : 0; if (now) this.faceK = this.faceTo; }
  // 内部の空気と光を共有の uniform に入れる。Env.indoor に渡して使う: env.indoor = u => inn.lightEnv(u)
  lightEnv(u = U) {
    const a = this.now || this.air, L = (h, k = 1) => rgb(h || '#808080').map(v => lin(v) * k), up = L(a.up, a.amb ?? 1), dn = L(a.dn || a.up, (a.amb ?? 1) * .6), fog = L(a.fog || '#101018'), set = (q, c) => q.value.set(c[0], c[1], c[2]);
    set(u.uAmbSky, up.map(v => v * (a.body ?? 1.5))); set(u.uAmbGnd, dn.map(v => v * (a.body ?? 1.5))); set(ARCH.uAirUp, up); set(ARCH.uAirDn, dn); set(u.uSunCol, L(a.key || '#ffffff', a.keyk ?? .5)); u.uSunDir.value.set(...(a.keyd || [.28, .93, .22])).normalize(); u.uShadowP.value.y = a.shadow ?? .8;
    set(u.uZenith, L(a.sky || a.fog || '#101018')); set(u.uHorizon, fog); set(u.uSunGlow, a.glow ? L(a.glow, a.glowk ?? 1) : [0, 0, 0]); if (a.cloud) { set(u.uCloudLit, L(a.cloud)); set(u.uCloudDark, L(a.cloud2 || a.sky)); } u.uFogTint.value.set(1, 1, 1); u.uFog.value.set(a.d ?? .012, 0, 0, a.max ?? .9); u.uWet.value = 0; u.uStars.value = a.stars ?? 0; ARCH.uNight.value = 1;
  }
  spot(a, b) { const s = this.spots[b ?? a]; return s ? { x: s[0], y: s[1], z: s[2], yaw: s[3] || 0 } : null; }
  bil(A, x, z, out) { const h = this.nav, u = (x - h.x0) / h.cell - .5, v = (z - h.z0) / h.cell - .5; if (u < 0 || v < 0 || u >= h.w - 1 || v >= h.h - 1) return out; const i = u | 0, j = v | 0, fx = u - i, fz = v - j, q = j * h.w + i; return (A[q] * (1 - fx) + A[q + 1] * fx) * (1 - fz) + (A[q + h.w] * (1 - fx) + A[q + h.w + 1] * fx) * fz; }
  dist(x, z) { return this.bil(this.D, x, z, 0) * .05; }
  floor(x, z) { const h = this.nav, i = Math.floor((x - h.x0) / h.cell), j = Math.floor((z - h.z0) / h.cell); if (i < 0 || j < 0 || i >= h.w || j >= h.h) return -Infinity; return this.bil(this.F, x, z, 0) / 100; }
  ceil(x, z) { const h = this.nav, i = Math.floor((x - h.x0) / h.cell), j = Math.floor((z - h.z0) / h.cell); if (i < 0 || j < 0 || i >= h.w || j >= h.h) return Infinity; const c = this.C[j * h.w + i]; return c >= 32767 ? Infinity : c / 100; }
  collide(p, r) {
    let hit = false; for (let k = 0; k < 4; k++) { const d = this.dist(p.x, p.z); if (d >= r) break; const e = this.nav.cell * 1.2; let gx = this.dist(p.x + e, p.z) - this.dist(p.x - e, p.z), gz = this.dist(p.x, p.z + e) - this.dist(p.x, p.z - e); const l = Math.hypot(gx, gz); if (l < 1e-4) { const c = this.escape(p.x, p.z); if (!c) return true; gx = c[0] - p.x; gz = c[1] - p.z; const m = Math.hypot(gx, gz) || 1; p.x += gx / m * Math.min(m, .5); p.z += gz / m * Math.min(m, .5); hit = true; continue; } p.x += gx / l * (r - d + .005); p.z += gz / l * (r - d + .005); hit = true; } return hit;
  }
  escape(x, z) { for (let r = .5; r < 12; r += .5) for (let a = 0; a < 16; a++) { const X = x + Math.cos(a * .3927) * r, Z = z + Math.sin(a * .3927) * r; if (this.dist(X, Z) > .3) return [X, Z]; } return null; }
  // 宙に浮いた床(json.void)の縁の外は空。壁だけがさえぎる。0=床の上 1=空 2=壁ぎわ
  side(x, z, r) { const h = this.nav, i = Math.floor((x - h.x0) / h.cell), j = Math.floor((z - h.z0) / h.cell); if (i < 0 || j < 0 || i >= h.w || j >= h.h || this.C[j * h.w + i] === -32768) return 1; if (this.dist(x, z) >= r) return 0; const k = Math.ceil(r / h.cell); for (let v = Math.max(0, j - k); v <= Math.min(h.h - 1, j + k); v++) for (let u = Math.max(0, i - k); u <= Math.min(h.w - 1, i + k); u++) { const q = v * h.w + u; if (!this.D[q] && this.C[q] !== -32768) return 2; } return 0; }
  ray(a, b, r = .15) { const L = Math.hypot(b.x - a.x, b.y - a.y, b.z - a.z), n = Math.max(2, Math.ceil(L / .18)), V = this.json.void; for (let i = 1; i <= n; i++) { const t = i / n, x = a.x + (b.x - a.x) * t, y = a.y + (b.y - a.y) * t, z = a.z + (b.z - a.z) * t; if (V) { const q = this.side(x, z, r); if (q === 1) continue; if (q === 2) return Math.max(0, (i - 1) / n); } if ((!V && this.dist(x, z) < r) || y < this.floor(x, z) + r || y > this.ceil(x, z) - r) return Math.max(0, (i - 1) / n); } return 1; }
  lights(pos, n = 8) { return this.lamp.near(pos, n, 1); }
  // 見える区画だけを出し(json.pvs は前もって調べた表)、場所ごとの空気(json.zones)をなめらかに混ぜる
  update(cam, dt = .016) {
    const R = this.air.far || 140, p = this.json.pvs; let set = null; if (p) { const i = Math.floor((cam.x - p.x0) / p.c), j = Math.floor((cam.z - p.z0) / p.c); if (i >= 0 && j >= 0 && i < p.w && j < p.h) set = (p.sets ??= p.m.map(m => new Set(m)))[p.i[j * p.w + i]]; }
    for (const m of this.chunks || []) { const s = m.geometry.boundingSphere, q = m.userData.pv; m.visible = Math.hypot(s.center.x - cam.x, s.center.z - cam.z) - s.radius < R && (!set || q < 0 || set.has(q)); }
    if (this.states) { const k = this.faceK ??= 0, to = this.faceTo ?? 0; this.faceK = k < to ? Math.min(to, k + dt / 1.6) : Math.max(to, k - dt / 1.6); const e = 1 - this.faceK * this.faceK * (3 - 2 * this.faceK); for (const m of this.states) if (m.userData.st > 0) m.visible &&= this.faceK > .01; else { m.visible &&= e > .01; const c = m.geometry.boundingSphere.center; const v = this.json.slide?.[m.userData.nm]; if (v) m.matrix.makeTranslation(v[0] * (1 - e), v[1] * (1 - e), v[2] * (1 - e)); else m.matrix.makeScale(e || .001, e || .001, e || .001).setPosition(c.x * (1 - e), c.y * (1 - e), c.z * (1 - e)); m.matrixWorldNeedsUpdate = true; } }
    const Z = this.json.zones; if (Z) { let w0 = 1; const W = []; for (const z of Z) { const k = clamp(1 - (Math.hypot(cam.x - z.x, cam.z - z.z) - z.r) / (z.f || 8), 0, 1), w = k * k * (3 - 2 * k); if (w > 0) { W.push([w, z.air]); w0 *= 1 - w; } } if (!W.length) this.now = this.air; else { const t = W.reduce((a, w) => a + w[0], 0), a = this.now = { ...this.air }, hex = c => [1, 3, 5].map(i => parseInt(c.slice(i, i + 2), 16)); for (const k in a) { const v = this.air[k]; let s = null; const add = (x, w) => { x = typeof x === 'string' ? hex(x) : Array.isArray(x) ? x : [x]; s = s ? s.map((q, i) => q + x[i] * w) : x.map(q => q * w); }; add(v, w0); for (const [w, z] of W) add(z[k] ?? v, w / t * (1 - w0)); a[k] = typeof v === 'string' ? '#' + s.map(q => Math.round(clamp(q, 0, 255)).toString(16).padStart(2, '0')).join('') : Array.isArray(v) ? s : s[0]; } } }
  }
  dispose() { this.group?.traverse(o => o.geometry?.dispose()); this.group?.removeFromParent(); }
}
