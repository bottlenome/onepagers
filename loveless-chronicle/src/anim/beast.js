// 魔物・動物の動き。骨の名前から体の作りを読みとり、歩き・姿勢・揺れものを計算で動かす。
// Person(person.js)と同じ使い方をする: new Beast({ beast:'canine', pal, scale, opts }) → group / act / update / hit / point …
// 骨の名前: root 腰 / s* 背 / chest 胸 / n* 首 / head jaw ear eye lid / t* 尾 / fa..fd 前脚 ha..hd 後脚 / p1a.. 虫の脚 / wa.. 翼 / ka.. 腕
import * as THREE from 'three';
import { loadBin, merge, makeBones } from '../gfx/models.js';
import { Look } from '../gfx/materials.js';
import { lend, giveBack } from '../gfx/lod.js';
import { TAU, clamp, sat, lerp, damp, wrapPi, hyp, sstep } from '../core/util.js';
import { BODY } from './acts-mon.js';
import { lib, Person, partsOf } from './person.js';

const D = Math.PI / 180, V = (x = 0, y = 0, z = 0) => new THREE.Vector3(x, y, z), Q = () => new THREE.Quaternion(), smooth = x => { x = sat(x); return x * x * x * (x * (x * 6 - 15) + 10); };
// ---- 部品棚 ----
export const spawn = async make => { await beasts.need(make); return make.person ? new Person(make.person) : new Beast(make); };     // 種の make からそのまま体を作る
export const beasts = {
  base: 'assets/models/', info: null, bin: new Map(), wait: new Map(), geo: new Map(),
  async init(base) { if (base) this.base = base; this.info = await fetch(this.base + 'beasts/beasts.json').then(r => r.json()).catch(() => ({})); },
  has(k) { return this.bin.has(BODY[k]?.bin || k); },
  // 体の名前、または { beast, opts } / { person } の列
  need(list) { return Promise.all([].concat(list).map(q => { const o = typeof q === 'string' ? { beast: q } : q, cf = BODY[o.beast]; if (o.person) return lib.need(partsOf(o.person)); if (cf?.person) return lib.need(partsOf(cf.person(o))); const b = cf?.bin || o.beast; return this.bin.has(b) ? 0 : this.wait.get(b) || this.wait.set(b, loadBin(this.base + 'beasts/' + b + '.bin').then(h => { this.bin.set(b, h); this.wait.delete(b); }).catch(e => { this.wait.delete(b); console.warn('魔物の形がない:', b, e); })).get(b); })); },
};

// ---- 姿勢の数字の並び ----  h: 腰の高さを1とした長さ / d: 度 / 空白: そのまま
export const C = {}; let n = 0; const def = (k, u) => { C[k] = { i: n, c: u.length, u }; n += u.length; };
def('p', 'hhh'); def('r', 'ddd'); def('s', 'ddd'); for (const s of ['', '2', '3']) { def('n' + s, 'ddd'); def('m' + s, 'ddd'); def('d' + s, 'ddd'); def('j' + s, 'd'); }   // 腰の位置・体の傾き・背・首(もと,先)・頭・あご
def('e', ' '); def('b', 'd'); def('t', 'dddd'); def('wl', ' ddd'); def('wr', ' ddd'); def('fw', ' '); def('air', ' '); def('look', ' '); def('q', '   '); def('g', '      ');            // まぶた・耳・尾[上下 左右 巻き 横巻き]・翼[開き 上げ 前後 ひねり]・羽ばたき・足を体につける・視線・つぶれ・体ごとの値
for (let i = 0; i < 8; i++) def('f' + i, 'hhhd '); def('al', 'hhhd'); def('ar', 'hhhd');                                                                             // 足[外 上 前 つま先下げ 効き]・腕[外 上 前 開き]
export const N = n; const ALIAS = { w: ['wl', 'wr'], a: ['al', 'ar'], f: ['f0', 'f1'], h: ['f2', 'f3'], fl: ['f0'], fr: ['f1'], hl: ['f2'], hr: ['f3'], l1: ['f0'], r1: ['f1'], l2: ['f2'], r2: ['f3'], l3: ['f4'], r3: ['f5'], l4: ['f6'], r4: ['f7'], all: [0, 1, 2, 3, 4, 5, 6, 7].map(i => 'f' + i) };
export function pose(base, o = {}) {
  const p = base ? base.slice() : new Float32Array(N); if (!base) p[C.look.i] = 1;
  for (const k in o) for (const q of ALIAS[k] || [k]) {
    const c = C[q]; if (!c) { console.warn('知らない姿勢の名:', k); continue; } let v = o[k]; const leg = q[0] === 'f' && q.length === 2 && q !== 'fw'; if (leg && !Array.isArray(v)) v = [0, 0, 0, 0, 0]; if (typeof v === 'number') v = [v];
    for (let j = 0; j < v.length; j++) if (v[j] !== null && v[j] !== undefined) p[c.i + j] = c.u[j] === 'd' ? v[j] * D : v[j]; if (leg && v.length === 4) p[c.i + 4] = 1;
  }
  return p;
}
const BACK = 'END', clips = new Map();
export function clip(body, name, st) {
  const key = body + '|' + name + '|' + st; let c = clips.get(key); if (c) return c; const B = BODY[body], a = (B.acts || B.x || {})[name] || FX[name], b = stance(body, st), T = [], K = []; let p = b.slice(); if (!a.k.length || a.k[0][0] > 0) { T.push(0); K.push(p); }
  for (const [t, o] of a.k) { p = o === BACK ? b.slice() : pose(p, o); T.push(t); K.push(p); }
  const m = T.length, M = K.map((k, i) => { const r = new Float32Array(N), at = (x, y) => (y - x); if (i > 0 && i < m - 1) for (let j = 0; j < N; j++) { const d0 = (k[j] - K[i - 1][j]) / Math.max(T[i] - T[i - 1], 1e-3), d1 = (K[i + 1][j] - k[j]) / Math.max(T[i + 1] - T[i], 1e-3); r[j] = d0 * d1 <= 0 ? 0 : Math.sign(d0) * Math.min(Math.abs(d0) * 2, Math.abs(d1) * 2, Math.abs(d0 + d1) / 2); } return r; });
  c = { ...a, name, T, K, M }; delete c.k; clips.set(key, c); return c;
}
function sample(c, t, o) {
  const { T, K, M } = c, m = T.length; if (t <= T[0]) return o.set(K[0]); if (t >= T[m - 1]) return o.set(K[m - 1]); let i = 0; while (t > T[i + 1]) i++;
  const h = T[i + 1] - T[i], u = (t - T[i]) / h, u2 = u * u, u3 = u2 * u, a = 2 * u3 - 3 * u2 + 1, b = (u3 - 2 * u2 + u) * h, d = 3 * u2 - 2 * u3, e = (u3 - u2) * h, A = K[i], B = K[i + 1], m0 = M[i], m1 = M[i + 1]; for (let j = 0; j < N; j++) o[j] = a * A[j] + b * m0[j] + d * B[j] + e * m1[j];
}
const st_ = new Map(); export const stance = (body, s) => { const k = body + '|' + s; let p = st_.get(k); if (!p) { const S = BODY[body].stance || {}; p = pose(pose(null, S.idle || {}), s === 'idle' ? {} : S[s] || {}); st_.set(k, p); } return p; };

// ---- 計算の下じき ----
const eu = new THREE.Euler(0, 0, 0, 'YXZ'), qe = (x, y, z, o) => o.setFromEuler(eu.set(x, y, z)), qa = Q(), qb = Q(), qc = Q(), qf = Q(), qi = Q(), qj = Q(), vj = V(), v1 = V(), v2 = V(), v3 = V(), T = V(), E = V(), u = V(), pl = V(), m4 = new THREE.Matrix4(), fx = V(), fy = V(), fz = V(), X = V(1, 0, 0), Y = V(0, 1, 0), Z = V(0, 0, 1);
function frame(a, b, out) { fx.copy(a).normalize(); fz.copy(b).addScaledVector(fx, -b.dot(fx)); if (fz.lengthSq() < 1e-8) fz.set(fx.y, fx.z, fx.x).addScaledVector(fx, -(fx.y * fx.x + fx.z * fx.y + fx.x * fx.z)); fz.normalize(); fy.crossVectors(fz, fx); return out.setFromRotationMatrix(m4.makeBasis(fx, fy, fz)); }

// ---- 揺れもの ----  姿勢で決めた向きを目標に、重さと勢いで遅れてついてくる鎖
class Chain {
  constructor(o, B, L, off) { Object.assign(this, { k: 14, d: 5, g: .3, w: .4 }, o); this.B = B; this.L = L; this.off = off; this.len = L.map(v => v.length()); this.dir = L.map(v => v.clone().normalize()); this.P = B.map(() => V()); this.O = B.map(() => V()); this.G = B.map(Q); this.tq = B.map(Q); this.fresh = 1; }
  // pp,pq: 親の位置と向き(体の座標) W: 体→世界 rq: その回転 sc: 倍率
  step(dt, pp, pq, W, rq, iq, sc, wind, floor) {
    const a0 = v1.copy(this.off).applyQuaternion(pq).add(pp).applyMatrix4(W), wq = qa.multiplyQuaternions(rq, pq), nB = this.B.length, ax = a0.x, ay = a0.y, az = a0.z; if (this.last && a0.distanceToSquared(this.last) > 9 * sc * sc) this.fresh = 1; (this.last ||= V()).copy(a0);
    const sub = dt > .02 ? 2 : 1, h = this.fresh ? 0 : dt / sub, da = Math.exp(-this.d * h);
    for (let s = 0; s < sub; s++) {
      qb.copy(wq); v2.set(ax, ay, az);
      for (let i = 0; i < nB; i++) {
        qb.multiply(this.tq[i]); const L = this.len[i] * sc, p = this.P[i], o = this.O[i]; v3.copy(this.dir[i]).applyQuaternion(qb); E.copy(v2).addScaledVector(v3, L); if (this.fresh) { p.copy(E); o.copy(E); } else {
          T.copy(p); p.x += (p.x - o.x) * da; p.y += (p.y - o.y) * da - this.g * h * h * 9.8 * sc; p.z += (p.z - o.z) * da; o.copy(T); if (wind) { p.x += wind.x * h * h * this.w; p.z += wind.z * h * h * this.w; } p.lerp(E, 1 - Math.exp(-this.k * (1 - i * .5 / nB) * h));
          if (floor !== null && p.y < floor + this.r) p.y = floor + (this.r || .03); T.subVectors(p, v2); const l = T.length() || 1; p.copy(v2).addScaledVector(T, L / l); }
        T.subVectors(p, v2).normalize(); qc.setFromUnitVectors(v3, T); qb.premultiply(qc); this.G[i].copy(qb); v2.copy(p);
      }
    }
    this.fresh = 0; for (let i = 0; i < nB; i++) { this.G[i].premultiply(iq); qb.copy(i ? this.G[i - 1] : pq).invert(); this.B[i].quaternion.copy(qb.multiply(this.G[i])); }
  }
  still(pq) { qb.copy(pq); for (let i = 0; i < this.B.length; i++) { this.B[i].quaternion.copy(this.tq[i]); this.G[i].copy(qb.multiply(this.tq[i])); } this.fresh = 1; }
}
Chain.prototype.r = .03;

// 翼: 骨ごとに「たたむ」「半ば」「ひらく」の向き [先の向き, 膜の表の向き] を左の翼で書く(cfg.fold / half / open。open がなければ造形のまま)。前ぶちの指がいちばん外・下
function makeWings(cf, ix, par, tip) {
  const out = []; for (const sd of [1, -1]) {
    const s = sd > 0 ? 'L' : 'R', r = []; for (const k of 'abcdefgh') if (ix['w' + k + s] !== undefined) r.push([k, ix['w' + k + s]]); if (!r.length) continue; const mir = a => V(a[0] * sd, a[1], a[2]), nb = cf.wingN || {}, bind = {}, up = i => r.find(q => q[1] === par[i]), dirs = P => { const w = {}, o = {}; for (const [k, i] of r) { const pw = up(i) ? w[up(i)[0]] : Q(); w[k] = P?.[k] ? frame(mir(P[k][0]), mir(P[k][1]), Q()).multiply(bind[k].clone().invert()) : pw.clone(); o[k] = pw.clone().invert().multiply(w[k]); } return o; };
    for (const [k, i] of r) bind[k] = frame(tip(i).clone(), mir(nb[k] || nb.all || [0, 1, 0]), Q()); const fo = dirs(cf.fold), op = dirs(cf.open), hf = cf.half && dirs(cf.half), dep = i => { let d = 0; while (up(i)) { d++; i = par[i]; } return d; }; out.push({ sd, r: r.map(([k, i], j) => ({ k, i, f: fo[k], h: hf?.[k], o: op[k], d: dep(i), j })) });
  } return out;
}
function poseWings(b, cf, e, lq) {
  for (const W of b.wings) { const q = C[W.sd > 0 ? 'wl' : 'wr'].i, o = clamp(e[q], 0, 1.2); for (const w of W.r) { const j = w.d, oo = clamp(o * (1.25 - .12 * j), 0, 1); if (!w.h) qa.copy(w.f).slerp(w.o, smooth(oo)); else if (oo < .5) qa.copy(w.f).slerp(w.h, oo * 2); else qa.copy(w.h).slerp(w.o, oo * 2 - 1); const ph = TAU * b.wph - (j + (w.j - j) * .12) * (cf.flap?.lag ?? .55), am = (b.wa || 0) * (j === 0 ? 1 : cf.flap?.out ?? .42), up = Math.sin(ph) * am + (j === 0 ? e[q + 1] : e[q + 1] * (cf.flap?.curl ?? .12)); qe(e[q + 3] * (j ? .3 : 1) + (j === 0 ? Math.cos(ph) * am * .25 : 0), W.sd * (j ? 0 : -e[q + 2]), W.sd * up, qb); lq[w.i].copy(qb).multiply(qa); } }
}
function makeChains(cf, ix, par, J, B, has, tip) {
  const out = []; for (const c of cf.chains || []) for (const s of c.pair ? ['L', 'R'] : ['']) { let r = []; if (ix[c.b + '1' + s] !== undefined) for (let i = 1; ix[c.b + i + s] !== undefined; i++) r.push(ix[c.b + i + s]); else if (ix[c.b + s] !== undefined) r = [ix[c.b + s]]; if (!r.length || !r.some(i => has.has(i))) continue; const LL = r.map((i, j) => j < r.length - 1 ? V().subVectors(J[r[j + 1]], J[i]) : tip(i)), q = new Chain(c, r.map(i => B[i]), LL, V().subVectors(J[r[0]], J[par[r[0]]])); q.ids = r; q.pi = par[r[0]]; q.sd = s === 'R' ? -1 : 1; out.push(q); } return out;
}
function poseChain(q, b, e) {
  const nB = q.B.length, t = C.t.i; for (let i = 0; i < nB; i++) { const sw = q.sway, y = sw ? sw[0] * D * Math.sin(b.t * sw[1] - i * sw[2]) * (.4 + .6 * i / nB) * (b.dead ? 0 : 1) : 0; if (q.pose === 't') qe((i ? e[t + 2] / Math.max(nB - 1, 1) : e[t]) + (q.curve?.[i] || 0) * D, -(i ? e[t + 3] / Math.max(nB - 1, 1) : e[t + 1]) + y, 0, q.tq[i]); else if (q.pose === 'b') { const w = i ? .5 : 1; q.ax ? q.tq[i].setFromAxisAngle(axb.set(q.ax[0], q.ax[1] * q.sd, q.ax[2] * q.sd), e[C.b.i] * w) : qe(-e[C.b.i] * w, 0, 0, q.tq[i]); } else if (q.pose) q.pose(b, e, q, i, q.tq[i]); else qe(sw && sw[3] ? y : 0, sw && sw[3] ? 0 : y, 0, q.tq[i]); }
}
const axb = V();

// 歩調: 足ごとのずれ [前左 前右 後左 後右]
const GAIT4 = [[.25, .75, 0, .5], [.5, 1, 0, .5], [.45, .57, 0, .12]];
const tg = new Float32Array(N), ac = new Float32Array(N), G0 = { lift: .16, stride: 1, bob: 1, roll: 1, sway: 1, toe: 34, trot: .62, run: 1.7, duty: [.66, .50, .32] };

export class Beast {
  constructor(make, more) {
    const o = typeof make === 'string' ? { beast: make, ...more } : make, cf = BODY[o.beast]; if (!cf) throw new Error('知らない魔物: ' + o.beast); if (cf.person) return new Folk(o, cf);
    this.body = o.beast; this.cfg = cf; this.spec = o; const bin = beasts.bin.get(cf.bin || o.beast); if (!bin) throw new Error('まだ読みこんでいない魔物: ' + o.beast); const parts = (o.opts?.parts || cf.parts || Object.keys(bin.meshes)).filter(k => bin.meshes[k] && !(o.opts?.hide || []).includes(k)), key = o.beast + ':' + parts.join('+'), g = (this.shelf = lend(beasts.geo, key, () => merge(parts.map(k => bin.meshes[k]), true))).g;
    const meta = this.meta = Object.values(bin.meshes).find(m => m.meta?.pts)?.meta || { pts: {}, tips: {} }; this.look = new Look({ ...meta.pal, ...(o.pal || {}) }, { outline: o.outline ?? cf.outline ?? .0024, scale: cf.tex ?? meta.tex ?? 1 });
    const skel = Object.values(bin.skels)[0], bones = this.bones = makeBones(skel); this.group = new THREE.Group(); this.inner = new THREE.Group(); this.group.add(this.inner); this.inner.add(bones[0]); this.inner.updateMatrixWorld(true); const sk = new THREE.Skeleton(bones), I = new THREE.Matrix4();
    this.meshes = [0, 1].map(q => { const m = new THREE.SkinnedMesh(g, this.look.material(!!q)); if (!q) m.layers.enable(1); m.frustumCulled = false; this.inner.add(m); m.bind(sk, I); return m; }); this.outline = this.meshes[1]; this.mats = this.meshes.map(m => m.material);
    this.scale = o.scale || 1; this.group.scale.setScalar(this.scale); this.build(skel, meta, g); const bb = g.boundingBox; this.height = (cf.height ?? bb.max.y) * this.scale; this.radius = (cf.radius ?? .4) * this.scale; this.hover = o.opts?.hover ?? cf.hover ?? 0;
    this.out = stance(this.body, 'idle').slice(); this.off = new Float32Array(N); this.offT = 1; this.offD = .2; this.jump = 0; this.ph = Math.random(); this.t = Math.random() * 10; this.combat = false; this.a = null; this.heading = 0; this.rate = 1; this.vf = 0; this.vs = 0; this.om = 0; this.sp = 0; this.gw = 0; this.air = 0; this.wph = Math.random(); this.acc = 0;
    this.face = 'neutral'; this.talking = 0; this.lookPos = null; this.lookY = 0; this.lookP = 0; this.blink = Math.random() * 4; this.flash = 0; this.jolt = 0; this.joltV = 0; this.joltD = [0, 0]; this.events = []; this.tilt = [0, 0]; this.drop = 0; this.spinY = 0; this.X = {}; this.k = { C, D }; this.eu = eu; this.eff = new Float32Array(N); cf.init?.(this);
  }
  // 骨の役わりを名前から決める
  build(skel, meta, g) {
    const cf = this.cfg, B = this.bones, ix = this.ix = {}; skel.forEach((s, i) => ix[s[0]] = i); this.par = skel.map(s => s[1]); const J = this.J = skel.map(s => V(...s[2])); this.rest = skel.map((s, i) => s[1] < 0 ? J[i].clone() : J[i].clone().sub(J[s[1]])); this.gq = B.map(Q); this.gp = B.map(() => V()); this.lq = B.map(Q); this.rig = { b: Object.fromEntries(B.map(b => [b.name, b])), J: Object.fromEntries(skel.map((s, i) => [s[0], J[i]])) }; const tips = meta.tips || {}, tip = i => V(...(tips[skel[i][0]] || [0, 0, .1])), kind = this.kindOf = new Uint8Array(B.length), run = p => { const r = []; for (let i = 1; ix[p + i] !== undefined; i++) r.push(ix[p + i]); return r; };
    const has = new Set(), si = g.attributes.skinIndex.array, sw = g.attributes.skinWeight.array; for (let i = 0; i < si.length; i++) if (sw[i]) has.add(si[i]); this.used = i => has.has(i);
    this.spine = run('s').concat(ix.chest ?? []); this.heads = []; for (const [k, pre] of [['', ''], ['2', 'L'], ['3', 'R']]) { const h = ix[pre + 'head']; if (h === undefined || (pre && !has.has(h))) continue; const nk = run(pre + 'n'), w = nk.length, wb = nk.map((_, i) => w > 1 ? 1 - i / (w - 1) + .15 : 1), wt = nk.map((_, i) => w > 1 ? i / (w - 1) + .15 : 1), s0 = wb.reduce((a, b) => a + b, 0), s1 = wt.reduce((a, b) => a + b, 0); this.heads.push({ k, h, nk, wb: wb.map(x => x / s0), wt: wt.map(x => x / s1), jaw: ix[pre + 'jaw'], eyes: [ix[pre + 'eyeL'], ix[pre + 'eyeR']].filter(i => i !== undefined), lids: [ix[pre + 'lidL'], ix[pre + 'lidR']].filter(i => i !== undefined), ears: [ix[pre + 'earL'], ix[pre + 'earR']], side: pre === 'L' ? 1 : pre === 'R' ? -1 : 0 }); }
    // 脚
    const L = this.legs = [], leg = (p, sd, slot, pole, off) => { const s = sd > 0 ? 'L' : 'R', a = ix[p + 'a' + s], b = ix[p + 'b' + s]; if (a === undefined) return; const c = ix[p + 'c' + s], d = ix[p + 'd' + s], four = d !== undefined, bi = four ? d : c, ball = bi !== undefined ? J[bi].clone() : J[b].clone().add(tip(b)), mid = four ? J[c] : ball, q = { p, sd, slot, a, b, c: four ? c : -1, d: bi ?? -1, off, A: J[a], ball, la: J[a].distanceTo(J[b]), lb: J[b].distanceTo(mid), mv: four ? V().subVectors(ball, mid) : V(), pole, st: { w: V(), sw: 1, from: V(), pt: 0, up: 0, y: 0 } }; q.Lm = q.la + q.lb; q.H = J[a].y - ball.y; q.R = q.Lm + q.mv.length() * .97; v1.subVectors(mid, J[a]).normalize(); v2.subVectors(J[b], J[a]); const pr = q.rp = v2.clone().addScaledVector(v1, -v2.dot(v1)); if (pr.length() < .02 * q.Lm) pr.set(pole[0] * sd, pole[1], pole[2]); pr.normalize(); q.rA = frame(v3.subVectors(J[b], J[a]), pr, Q()).invert(); q.rB = frame(v3.subVectors(mid, J[b]), pr, Q()).invert(); q.has4 = four; for (const k of [a, b, c, d]) if (k !== undefined) kind[k] = 1; L.push(q); };
    if (ix.faL !== undefined) { leg('f', 1, 0, [0, .1, -1], 0); leg('f', -1, 1, [0, .1, -1], 0); } if (ix.haL !== undefined) { leg('h', 1, 2, [0, .1, 1], 0); leg('h', -1, 3, [0, .1, 1], 0); }
    if (ix.p1aL !== undefined) { let k = 0; while (ix[`p${k + 1}aL`] !== undefined) k++; for (let i = 0; i < k; i++) for (const sd of [1, -1]) leg('p' + (i + 1), sd, i * 2 + (sd > 0 ? 0 : 1), cf.legPole || [.35, 1, 0], ((i + (sd > 0 ? 0 : 1)) % 2) * .5 + i * (cf.wave ?? .06)); this.crawl = 1; }
    this.arms = []; for (const sd of [1, -1]) { const s = sd > 0 ? 'L' : 'R', a = ix['ka' + s]; if (a === undefined) continue; const b = ix['kb' + s], c = ix['kc' + s], d = ix['kd' + s], po = cf.armPole || [1, .4, -.3], q = { sd, a, b, c, d, ch: sd > 0 ? 'al' : 'ar', la: J[a].distanceTo(J[b]), lb: J[b].distanceTo(J[c]), pole: po, base: J[c].clone() }; v1.subVectors(J[c], J[a]).normalize(); v2.subVectors(J[b], J[a]); const pr = v2.clone().addScaledVector(v1, -v2.dot(v1)); if (pr.length() < .02) pr.set(po[0] * sd, po[1], po[2]); pr.normalize(); q.rA = frame(v3.subVectors(J[b], J[a]), pr, Q()).invert(); q.rB = frame(v3.subVectors(J[c], J[b]), pr, Q()).invert(); for (const k of [a, b, c]) kind[k] = 1; this.arms.push(q); }
    this.h = cf.h ?? (L.length ? Math.max(...L.map(l => l.A.y)) : bbH(g)); const zs = L.map(l => l.ball.z), xs = L.map(l => Math.abs(l.ball.x)); this.len = zs.length ? Math.max(...zs) - Math.min(...zs) : 0; this.wid = xs.length ? Math.max(...xs) : .3; this.piv = cf.piv ? V(...cf.piv) : V(0, J[0].y, zs.length ? (Math.max(...zs) + Math.min(...zs)) / 2 : J[0].z);
    // 足の届く幅: 肩・腰のすべり gl をふくめて、立ち位置から前後にどこまで踏めるか rx。歩調と歩幅はこれを越えない
    this.rm = 1e3; if (!this.crawl) for (const l of L) { l.gl = this.h * (L.length > 2 ? l.slot < 2 ? .16 : .08 : .06); l.rx = Math.sqrt(Math.max(l.R ** 2 - (l.H - .045 * this.h) ** 2, (.15 * this.h) ** 2)) + l.gl * .9; l.oz = (l.A.z - l.ball.z) * .8; this.rm = Math.min(this.rm, l.rx); }
    this.wings = makeWings(cf, ix, this.par, tip);
    this.axis = {}; for (const k in meta.axis || {}) if (ix[k] !== undefined) this.axis[ix[k]] = V(...meta.axis[k]);
    // 揺れもの
    this.chains = makeChains(cf, ix, this.par, J, B, has, tip); for (const q of this.chains) for (const i of q.ids) kind[i] = 2;
    this.tail = this.chains.find(c => c.pose === 't'); this.pts = meta.pts || {};
  }
  stanceName() { return this.combat ? 'fight' : 'idle'; }
  setCombat(on) { if (this.combat === on) return; this.combat = on; this.jump = .35; }
  sheath() { }
  get acts() { return Object.keys(this.cfg.acts); }
  act(name, o = {}) { if (!this.cfg.acts[name]) return null; const c = clip(this.body, name, this.stanceName()); this.a = { c, t: o.at || 0, sp: o.speed || 1, o, done: 0 }; this.jump = o.fade ?? .12; this.events.length = 0; return c; }
  stop(fade = .25) { if (this.a) { this.a = null; this.jump = fade; } }
  get acting() { return this.a && !this.a.c.up && !(this.a.c.stay && this.a.t >= this.a.c.d) ? this.a.c.name : null; }
  // ---- 毎フレーム ---- m: { vx, vz, air, ground(x,z), wind }
  update(dt, m = {}) {
    dt = Math.min(dt * this.rate, .05); if (dt <= 0) return; this.t += dt; const G = this.group, cf = this.cfg, hd = G.rotation.y, sc = this.scale, near = this.lod < 2;
    let mx = 0, mz = 0; if (this.lp) { mx = (G.position.x - this.lp[0]) / dt; mz = (G.position.z - this.lp[1]) / dt; } const om0 = this.lp ? wrapPi(hd - this.heading) / dt : 0; if (!this.lp || hyp(mx, mz) * dt > 1.5 + this.h * sc) { this.plantAll(m); mx = mz = 0; } this.lp = [G.position.x, G.position.z]; this.heading = hd;
    const gx = m.vx || 0, gz = m.vz || 0, vg = hyp(gx, gz), tread = vg > .15 && hyp(mx, mz) < vg * .2; if (tread) { for (const l of this.legs) { l.st.w.x -= gx * dt; l.st.w.z -= gz * dt; } mx = gx; mz = gz; } this.tread = tread;
    const s = Math.sin(hd), c = Math.cos(hd), vf = mx * s + mz * c, vs = mx * c - mz * s, pv = this.vf; this.vf = damp(this.vf, vf, 14, dt); this.vs = damp(this.vs, vs, 14, dt); this.om = damp(this.om, clamp(om0, -8, 8), 14, dt); this.wv = this.wv || [0, 0]; this.wv[0] = damp(this.wv[0], mx, 18, dt); this.wv[1] = damp(this.wv[1], mz, 18, dt); this.acc = damp(this.acc, clamp((this.vf - pv) / dt, -12, 12), 5, dt);
    const spd = hyp(this.vf, this.vs) / sc, a = this.a; this.dead = !!a && a.c.name === 'die' && a.t > a.c.d * .7; this.sp = damp(this.sp, spd, 10, dt); this.air = damp(this.air, m.air ? 1 : 0, 14, dt); tg.set(stance(this.body, this.stanceName())); cf.walk?.(this, tg, dt); let spin = 0;
    if (a) {
      const k = a.c; a.t += dt * a.sp; if (k.loop && a.t >= k.d) a.t %= k.d; const t = Math.min(a.t, k.d); sample(k, t, ac); if (k.up) { for (const q of ['s', 'n', 'm', 'd', 'j', 'n2', 'm2', 'd2', 'j2', 'n3', 'm3', 'd3', 'j3', 'e', 'b', 't', 'al', 'ar', 'g', 'look']) for (let i = C[q].i, e = i + C[q].c; i < e; i++) tg[i] = ac[i]; } else tg.set(ac);
      if (k.spin) for (const [t0, t1, w] of k.spin) spin += TAU * w * smooth((t - t0) / (t1 - t0)) * (t >= t1 ? 0 : 1); if (a.t >= k.d && !k.stay && !k.loop) { this.a = null; this.jump = .22; a.o.end?.(); }
    }
    this.aimW = 0; if (a && this.lookPos && a.c.hit?.length && this.heads[0]?.nk.length > 2 && (a.c.aim ?? /^(bite|peck|snap)$/.test(a.c.name))) { const c = a.c, h0 = c.hit[0][0], h1 = c.hit.at(-1)[1], s0 = Math.min(c.sw ?? h0 - .1, h0 - .06) - .05; this.aimW = smooth((a.t - s0) / (h0 - s0)) * (1 - smooth((a.t - h1 - .04) / .34)); if (!a.aimP || a.t < s0) { a.aimP ??= new THREE.Vector3(); a.aimP.copy(this.lookPos); a.aimP.y -= .3; } this.aimP = a.aimP; }
    this.spinY = spin; this.gw = damp(this.gw, a && !a.c.up && !a.c.walk ? 0 : 1, 9, dt);
    const O = this.out; if (this.jump) { for (let i = 0; i < N; i++) this.off[i] = O[i] - tg[i]; this.offT = 0; this.offD = this.jump; this.jump = 0; } if (this.offT < this.offD) { this.offT += dt; const w = 1 - smooth(this.offT / this.offD); for (let i = 0; i < N; i++) O[i] = tg[i] + this.off[i] * w; } else O.set(tg);
    const e = this.eff; e.set(O); this.breathe(e, dt); if (this.legs.length) this.steps(e, dt, m, tread); this.flap(e, dt); this.lookUpdate(e, dt); cf.live?.(this, e, dt, m); this.shake(e, dt);
    this.inner.rotation.y = spin; this.inner.scale.set(1 + e[C.q.i], 1 + e[C.q.i + 1], 1 + e[C.q.i + 2]); this.inner.updateMatrix(); G.updateMatrixWorld(); this.solve(e, dt, m, near); G.updateMatrixWorld(true);
    if (this.flash > 0) { this.flash = Math.max(0, this.flash - dt * 6); this.look.u.uFlash.value.w = this.flash * .85; }
  }
  breathe(e, dt) { const cf = this.cfg, f = cf.breath ?? 1.6, q = 1 - sat(this.sp / 2), w = this.dead ? 0 : 1, b = Math.sin(this.t * f); e[C.p.i + 1] += b * .008 * q * w; e[C.s.i] += b * 1.1 * D * q * w; e[C.n.i] -= b * 1.6 * D * q * w; e[C.d.i] += Math.sin(this.t * f - .7) * 1.4 * D * q * w; if (!this.a) { e[C.d.i + 2] += Math.sin(this.t * .37) * 3 * D * w; e[C.n.i + 1] += Math.sin(this.t * .29 + 1) * 4 * D * q * (this.lookPos ? .3 : 1); e[C.p.i] += Math.sin(this.t * .41 + 2) * .015 * q; } }
  shake(e, dt) { if (Math.abs(this.jolt) > .001 || Math.abs(this.joltV) > .01) { this.joltV += (-160 * this.jolt - 15 * this.joltV) * dt; this.jolt += this.joltV * dt; const j = this.jolt, w = 1.15 - (this.cfg.weight ?? .4) * .8; e[C.r.i] -= j * .30 * this.joltD[1] * w; e[C.r.i + 2] -= j * .30 * this.joltD[0] * w; e[C.s.i] -= j * .35 * this.joltD[1] * w; e[C.s.i + 1] += j * .3 * this.joltD[0] * w; e[C.n.i] += j * .5 * w; e[C.d.i + 1] += j * .5 * this.joltD[0] * w; e[C.p.i + 2] -= j * .08 * this.joltD[1] * w; } }
  // ---- 足どり ----  接地した足は世界に固定し、次の一歩だけを動かす
  plantAll(m) { const G = this.group, hd = G.rotation.y, s = Math.sin(hd), c = Math.cos(hd), sc = this.scale; for (const l of this.legs) { const x = l.ball.x * sc, z = l.ball.z * sc; l.st.w.set(G.position.x + x * c + z * s, 0, G.position.z - x * s + z * c); l.st.w.y = m.ground && this.lod < 2 ? m.ground(l.st.w.x, l.st.w.z) : G.position.y; l.st.sw = 1; } for (const q of this.chains) q.fresh = 1; }
  steps(e, dt, m, tread) {
    const G = this.group, g = this.gt || (this.gt = { ...G0, ...this.cfg.gait }), hd = G.rotation.y, s = Math.sin(hd), c = Math.cos(hd), sc = this.scale, h = this.h, hw = h * sc, v = this.sp, L = this.legs, om = this.om, turn = Math.abs(om) * Math.max(this.len * .5, this.wid) / 1, s1 = v + turn * .8, fr = s1 / Math.sqrt(9.8 * h), k1 = sstep(g.trot * .8, g.trot * 1.25, fr), k2 = g.gallop === 0 ? 0 : sstep(g.run * .85, g.run * 1.15, fr), duty = lerp(lerp(g.duty[0], g.duty[1], k1), g.duty[2], k2);
    const stride = h * 2.3 * g.stride * Math.max(Math.pow(Math.max(fr * fr, .02), .3), .40), Tc = Math.min(clamp(stride / Math.max(s1, .28 * Math.sqrt(h)), .22, 2.6), Math.max(Math.min(1.88 * this.rm / (duty * Math.max(v + Math.abs(om) * hyp(this.len * .5, this.wid), .01)), (this.crawl ? 9 : .95) / (duty * Math.max(Math.abs(om), .01))), .24)), dp = dt / Tc; this.ph = (this.ph + dp) % 1; this.Tc = Tc; const Tsw = Math.max((1 - duty) * Tc, .10), cen = this.crawl || this.a ? 0 : sat(s1 * 1.5); let up = 0;
    for (const l of L) {
      const st = l.st, i = C['f' + l.slot].i, kk = Math.max(e[i + 4], 0), nx = (l.ball.x + e[i] * h * l.sd * (1 - kk)) * sc, nz = (l.ball.z + (l.oz || 0) * cen + e[i + 2] * h * (1 - kk)) * sc, wx = G.position.x + nx * c + nz * s, wz = G.position.z - nx * s + nz * c;
      const off = L.length === 4 && !this.crawl ? lerp(lerp(GAIT4[0][l.slot], GAIT4[1][l.slot], k1), GAIT4[2][l.slot], k2) : L.length === 2 ? (l.sd > 0 ? 0 : .5) : l.off, f = (this.ph + off) % 1;
      // 踏み出す先: 真ん中で体の下に来るように
      const rx = wx - G.position.x, rz = wz - G.position.z, vx = (tread ? this.wv[0] : this.wv[0]) + om * rz, vz = this.wv[1] - om * rx, hs = Math.min(Tc * duty * .5, .6), cl = Math.min(1, (this.crawl ? .62 * hw : l.rx * .97 * sc) / Math.max(hyp(vx, vz) * hs, 1e-4)), th = om * hs * cl, ct = Math.cos(th), sth = Math.sin(th), lx = G.position.x + rx * ct + rz * sth + this.wv[0] * hs * cl, lz = G.position.z - rx * sth + rz * ct + this.wv[1] * hs * cl;      // 曲がる弧にそって
      const er = hyp(st.w.x - wx, st.w.z - wz), tol = hw * (this.a ? .22 : .07), far = this.crawl ? hw * .8 : (l.rx * 1.10 + .03 * h) * sc, win = f >= duty && f < duty + Math.max(.35 * (1 - duty), dp * 1.5); st.f = f;
      if (st.sw >= 1 && kk < .5 && ((win && (s1 > .12 || er > tol)) || er > far)) { st.sw = 0; st.rx = st.w.x - G.position.x; st.rz = st.w.z - G.position.z; st.y0 = st.w.y; st.hd = hd; st.big = sat(er / (hw * .35) + s1 * .3 / Math.sqrt(h)); st.T = er > far ? Math.min(Tsw, .16) : Math.min(Tsw, Math.max((1 - (f >= duty ? f : duty)) * Tc, .09)); }
      if (st.sw < 1) {
        st.sw = Math.min(1, st.sw + dt / st.T); const q = st.sw, q2 = q * q, q3 = q2 * q, r0 = 2 * q3 - 3 * q2 + 1, r1 = 3 * q2 - 2 * q3, t0 = (q3 - 2 * q2 + q), t1 = (q3 - q2), k = -.75 * st.T; const rx1 = lx - G.position.x, rz1 = lz - G.position.z; st.w.x = G.position.x + st.rx * r0 + rx1 * r1 + (t0 + t1) * vx * k; st.w.z = G.position.z + st.rz * r0 + rz1 * r1 + (t0 + t1) * vz * k;
        const gy = m.ground && this.lod < 2 ? m.ground(lx, lz) : G.position.y; st.w.y = lerp(st.y0, gy, r1); const qq = Math.pow(q, l.slot > 1 && !this.crawl ? .85 : 1); st.up = Math.sin(Math.PI * qq) * hw * g.lift * lerp(.35, 1, st.big) * (1 + k2 * .8); const fold = Math.sin(Math.PI * Math.min(q * 1.25, 1)); st.pt = lerp((1 - r1) * g.toe * D * (.4 + .6 * st.big), -8 * D, r1) + fold * (l.slot < 2 && !this.crawl ? g.fold ?? 52 : g.fold2 ?? 34) * D * st.big; if (q >= 1) { st.up = 0; st.pt = 0; st.w.y = gy; }
      } else { const bk = ((wx - st.w.x) * vx + (wz - st.w.z) * vz) / Math.max(hyp(vx, vz), .05); st.pt = damp(st.pt, sstep(.25, 1, bk / (.40 * hw)) * g.toe * D * sat(s1 * 1.5), 24, dt); st.up = 0; }
      if (kk > .5) { st.kx = 1; } else if (st.kx) st.kx = 0; up += st.sw < 1 ? 1 : 0;
    }
    // 踏んでいる足に届かないぶんだけ、腰を落とす
    if (!this.crawl) { let nd = 0; for (const l of L) { const w = l.st.w; if (l.st.sw < 1 || e[C['f' + l.slot].i + 4] > .5) continue; const ax = l.A.x * sc, az = l.A.z * sc, hx = hyp(w.x - G.position.x - ax * c - az * s, w.z - G.position.z + ax * s - az * c) / sc; nd = Math.max(nd, l.H + this.drop - (l.A.z - this.piv.z) * Math.sin(this.tilt[0]) + (G.position.y - w.y) / sc - Math.sqrt(Math.max((l.R + l.gl * .7) ** 2 - hx * hx, .2 * l.H * l.H))); } this.dip = damp(this.dip || 0, clamp(nd, 0, .10 * h), 14, dt); e[C.p.i + 1] -= this.dip / h * (1 - this.air) * (1 - sat(e[C.air.i])); }
    // 体の上下と傾き
    const on = sat(s1 / (.55 * Math.sqrt(h))) * this.gw * (1 - this.air) * (1 - sat(e[C.air.i])), P2 = TAU * this.ph, w0 = 1 - k1, w1 = k1 * (1 - k2), b = g.bob, bd = L.length === 2; e[C.p.i + 1] += on * b * (bd ? Math.cos(2 * P2 - TAU * duty) * lerp(.018, .045, k1) - .02 : w0 * Math.cos(2 * P2) * .014 + w1 * Math.cos(2 * P2 - 1.6) * .035 + k2 * (Math.sin(P2 - .9) * .085 + .03)); e[C.r.i] += on * b * (k2 * Math.sin(P2 + .4) * 8.5 * D + w0 * Math.sin(2 * P2) * .8 * D); const rl = g.roll * on; e[C.r.i + 2] += rl * (w0 * Math.sin(P2 + 1.2) * 3.0 + w1 * 1.2 * Math.sin(P2)) * D; e[C.r.i + 1] += rl * Math.cos(P2 + .4) * (bd ? 5 : 3.2) * (1 - k2) * D; e[C.p.i] += rl * Math.sin(P2 + 1.2) * .018 * (1 - k2); e[C.s.i + 1] -= rl * Math.cos(P2 + .4) * (bd ? 7 : 6) * (1 - k2) * D; e[C.s.i] += on * k2 * Math.sin(P2 + 2.4) * 15 * D * g.sway; e[C.n.i] += on * (-k2 * Math.sin(P2 + 1.4) * 12 - w0 * Math.sin(2 * P2 - .6) * 2.2 + (bd ? Math.sin(2 * P2) * 5 : 0)) * D; e[C.d.i] += on * (k2 * Math.sin(P2 + 1.0) * 6 + w0 * Math.sin(2 * P2 - 1.2) * 1.6) * D; e[C.t.i] += on * (k2 * Math.sin(P2 + .2) * 14 + w1 * Math.sin(2 * P2) * 4) * D; e[C.t.i + 1] += rl * Math.sin(P2) * 5 * (1 - k2) * D;
    // 曲がるとき・加速するとき
    const bk = clamp(-om * v * .09, -.22, .22) * this.gw * (g.bank ?? 1); e[C.r.i + 2] += bk; e[C.s.i + 1] += clamp(om * .13, -.35, .35) * this.gw; e[C.n.i + 1] += clamp(om * .14, -.4, .4) * this.gw; e[C.t.i + 1] += clamp(om * .10, -.5, .5); e[C.r.i] -= clamp(this.acc * .010, -.10, .10) * this.gw;
    // 地面の傾き
    let fy = 0, fn = 0, hy = 0, hn = 0, ly = 0, ry = 0; for (const l of L) { const y = l.st.w.y - G.position.y; if (l.ball.z > this.piv.z) { fy += y; fn++; } else { hy += y; hn++; } l.sd > 0 ? ly += y : ry += y; } const k = L.length / 2, tp = fn && hn ? -Math.atan2(fy / fn - hy / hn, this.len * sc) : 0, trl = Math.atan2(ly / k - ry / k, this.wid * 2 * sc) * .5, dr = L.reduce((q, l) => q + Math.min(l.st.w.y - G.position.y, .15 * hw), 0) / L.length; this.tilt[0] = damp(this.tilt[0], clamp(tp, -.6, .6), 8, dt); this.tilt[1] = damp(this.tilt[1], clamp(trl, -.4, .4), 8, dt); this.drop = damp(this.drop, clamp(dr / sc, -.5 * h, .3 * h), 10, dt);
  }
  // ---- 羽ばたき ----
  flap(e, dt) { if (!this.wings.length) return; const cf = this.cfg, w = cf.flap || { f: 1.6, a: 34, lag: .55 }, k = e[C.fw.i]; this.wph = (this.wph + dt * w.f * lerp(.75, 1.25, sat(this.sp / 6)) * (.6 + .4 * k)) % 1; const s = Math.sin(TAU * this.wph); this.wa = w.a * D * k; if (this.hover && !cf.noBob) e[C.p.i + 1] -= Math.sin(TAU * this.wph + .5) * k * e[C.air.i] * (w.bob ?? .06); }
  lookUpdate(e, dt) {
    const h = this.heads[0], mx = this.cfg.lookMax || [1.0, .5]; let y = 0, p = 0; if (this.lookPos && h) { v1.copy(this.lookPos); this.group.worldToLocal(v1).sub(this.gp[h.h]); const yaw = Math.atan2(v1.x, v1.z), d = hyp(v1.x, v1.z); if (Math.abs(yaw) < 2.3) { y = clamp(yaw, -mx[0], mx[0]); p = clamp(-Math.atan2(v1.y, d) + (this.cfg.lookDn ?? 0), -mx[1], mx[1]); } } this.lookY = damp(this.lookY, y, 5, dt); this.lookP = damp(this.lookP, p, 5, dt);
  }
  // ---- 骨へ解く ----
  solve(e, dt, m, near) {
    const { lq, gq, gp, par, rest, kindOf, bones: B, J, h } = this, cf = this.cfg, c = k => C[k].i, r = c('r'), p = c('p'); for (const q of lq) q.identity();
    // 根もと
    qe(e[r] + this.tilt[0] * (1 - e[c('air')]), e[r + 1], e[r + 2] + this.tilt[1] * (1 - e[c('air')]), qa); v1.subVectors(J[0], this.piv).applyQuaternion(qa).add(this.piv); v1.x += e[p] * h; v1.y += e[p + 1] * h + this.drop + this.hover * e[c('air')]; v1.z += e[p + 2] * h; gp[0].copy(v1); gq[0].copy(qa); B[0].position.copy(v1); B[0].quaternion.copy(qa);
    // 背・首・頭
    const s = c('s'), ns = this.spine.length; for (const i of this.spine) qe(e[s] / ns, e[s + 1] / ns, e[s + 2] / ns, lq[i]);
    const L = e[c('look')]; for (const H of this.heads) { const k = H.k, a = c('n' + k), b = c('m' + k), d = c('d' + k), side = H.side, lw = L * (side ? .7 : 1), hv = side && !e[a] && !e[b] && !e[d] ? 1 : 0; if (hv) { const t = this.t; e[d + 1] = Math.sin(t * .7 + side * 2) * .16; e[a] = Math.sin(t * .53 + side) * .08; }
      H.nk.forEach((i, j) => { const x = H.wb[j], y = H.wt[j]; qe(e[a] * x + e[b] * y + this.lookP * .45 * lw / H.nk.length, e[a + 1] * x + e[b + 1] * y + this.lookY * .55 * lw / H.nk.length, e[a + 2] * x + e[b + 2] * y, lq[i]); }); const nk = H.nk.length ? .5 : 1; qe(e[d] + this.lookP * nk * lw, e[d + 1] + this.lookY * nk * lw, e[d + 2], lq[H.h]);
      if (H.jaw !== undefined) { const j = e[c('j' + k)] + (this.talking > 0 ? (Math.sin(this.t * 17) * .5 + .5) * 9 * D : 0); qe(j - (cf.jaw0 ?? 0) * D, 0, 0, lq[H.jaw]); }
      if (!side) { this.blink -= dt; if (this.blink < -.16) this.blink = 1.8 + Math.random() * 4.5; } const bl = this.blink < 0 ? 1 - Math.abs(1 + this.blink / .08) : 0, cl = clamp(Math.max(e[c('e')], bl), 0, 1); if (H.lids.length) for (const i of H.lids) lq[i].setFromAxisAngle(this.axis[i] || X, cl * (cf.lid ?? 70) * D); else for (const i of H.eyes) B[i].scale.y = Math.max(.06, 1 - cl); if (cf.gaze) for (const i of H.eyes) qe(clamp(this.lookP * .5, -.2, .2), clamp(this.lookY * .4, -.3, .3), 0, lq[i]); for (const i of H.ears) if (i !== undefined && kindOf[i] !== 2) qe(e[c('b')] * -1, 0, 0, lq[i]); }
    // 翼
    poseWings(this, cf, e, lq);
    cf.bones?.(this, e, lq, dt);
    for (let i = 1; i < B.length; i++) { if (kindOf[i]) continue; const a = par[i]; gq[i].multiplyQuaternions(gq[a], lq[i]); gp[i].copy(rest[i]).applyQuaternion(gq[a]).add(gp[a]); B[i].quaternion.copy(lq[i]); }
    if (this.aimW > .002) this.strikeAt(this.heads[0], this.aimW);
    for (const l of this.legs) this.leg(l, e, m); for (const a of this.arms) this.arm(a, e);
    // 鎖
    const G = this.inner.matrixWorld; G.decompose(v2, qf, v3); const sc = v3.x, W = qf.clone(), iq = qi.copy(W).invert().clone();
    for (const q of this.chains) {
      poseChain(q, this, e); const nB = q.B.length;
      if (near) q.step(dt, gp[q.pi], gq[q.pi], G, W, iq, sc, m.wind, q.floor === undefined ? null : this.group.position.y + q.floor * sc); else q.still(gq[q.pi]);
      for (let i = 0; i < nB; i++) { const id = q.ids[i], a = i ? q.ids[i - 1] : q.pi; gq[id].copy(q.G[i]); gp[id].copy(rest[id]).applyQuaternion(i ? q.G[i - 1] : gq[a]).add(gp[a]); }
    }
  }
  // 長い首のかみつき: 口がねらい(aimP)に届くよう、首の関節を少しずつ曲げる。縦の面の中だけで解く
  strikeAt(H, w) {
    const { gq, gp, par, kindOf, bones: B } = this, p = this.pts.mouth, N0 = H.nk, n = N0.length; if (!p || p[0] !== 'head') return;
    H.sub ??= [...N0, H.h].map(r => { const S = []; for (let i = r; i < B.length; i++) { if (kindOf[i]) continue; let j = i; while (j > r) j = par[j]; if (j === r) S.push(i); } return S; });
    const y = H.y ??= new Float64Array(n + 1), z = H.z ??= new Float64Array(n + 1), A = H.acc ??= new Float64Array(n), T = v3.copy(this.aimP); this.group.worldToLocal(T); for (let j = 0; j <= n; j++) { const q = gp[j < n ? N0[j] : H.h]; y[j] = q.y; z[j] = q.z; } v1.set(p[1], p[2], p[3]).applyQuaternion(gq[H.h]); const oy = v1.y, oz = v1.z; A.fill(0); let sum = 0;
    for (let it = 0; it < 14; it++) for (let j = 0; j < n; j++) {
      const k0 = sum * .6, c0 = Math.cos(k0), s0 = Math.sin(k0), my = y[n] + oy * c0 - oz * s0, mz = z[n] + oy * s0 + oz * c0; let k = wrapPi(Math.atan2(my - y[j], mz - z[j]) - Math.atan2(T.y - y[j], T.z - z[j])) * .45; k = clamp(A[j] + k, -.8, .8) - A[j]; if (Math.abs(k) < 1e-4) continue; A[j] += k; sum += k;
      const c = Math.cos(k), s = Math.sin(k); for (let i = j + 1; i <= n; i++) { const dy = y[i] - y[j], dz = z[i] - z[j]; y[i] = y[j] + dy * c - dz * s; z[i] = z[j] + dy * s + dz * c; }
    }
    for (let j = 0; j <= n; j++) { const r = j < n ? N0[j] : H.h, k = j < n ? A[j] * w : -sum * .4 * w, O = v1.copy(gp[r]); qa.setFromAxisAngle(X, k); for (const i of H.sub[j]) { gq[i].premultiply(qa); if (i !== r) gp[i].sub(O).applyQuaternion(qa).add(O); } }
    for (let j = 0; j <= n; j++) { const r = j < n ? N0[j] : H.h; B[r].quaternion.copy(gq[par[r]]).invert().multiply(gq[r]); }
  }
  heel(l, pt, A) { qa.setFromAxisAngle(X, pt); qb.copy(qf).multiply(qa); return E.copy(T).sub(v2.copy(l.mv).applyQuaternion(qb)).distanceTo(A); }
  leg(l, e, m) {
    const { gq, gp, rest, par, bones: B, h } = this, i = C['f' + l.slot].i, st = l.st, G = this.group, sc = this.scale, hd = G.rotation.y, s = Math.sin(hd), c = Math.cos(hd), pa = par[l.a], A = gp[l.a].copy(rest[l.a]).applyQuaternion(gq[pa]).add(gp[pa]), kk = sat(e[i + 4]), air = Math.max(sat(e[C.air.i]), this.air * .8);
    // 接地している足の位置(世界 → 体)
    let dx = (st.w.x - G.position.x) / sc, dz = (st.w.z - G.position.z) / sc; T.set(dx * c - dz * s, (st.w.y - G.position.y + st.up) / sc + l.ball.y, dx * s + dz * c); let pt = st.pt;
    if (kk > 0) { v1.set(l.ball.x + e[i] * h * l.sd, l.ball.y + e[i + 1] * h + (st.w.y - G.position.y) / sc * .7, l.ball.z + e[i + 2] * h); T.lerp(v1, kk); pt = lerp(pt, e[i + 3], kk); if (kk > .6 && e[i + 1] < .02 && !this.tread) { st.w.x = G.position.x + (T.x * c + T.z * s) * sc; st.w.z = G.position.z + (-T.x * s + T.z * c) * sc; st.sw = 1; } }
    qf.identity(); if (air > 0) { v1.copy(l.ball).sub(this.J[0]); v1.x += e[i] * h * l.sd; v1.y += e[i + 1] * h; v1.z += e[i + 2] * h; v1.applyQuaternion(gq[0]).add(gp[0]); T.lerp(v1, air); qf.slerp(gq[0], air); pt = lerp(pt, e[i + 3] + (kk > 0 ? 0 : .5), air); const fl = l.ball.y * .6 - (G.position.y - (m.ground && this.lod < 2 ? G.position.y : G.position.y)) / sc; if (T.y < fl) T.y = fl; }
    const B0 = B[l.a].position.copy(rest[l.a]); if (l.gl) {      // まず肩(腰)が足のほうへすべる
      if (l.has4) { qa.setFromAxisAngle(X, pt); E.copy(T).sub(v2.copy(l.mv).applyQuaternion(qb.copy(qf).multiply(qa))); } else E.copy(T);
      const ex = Math.min(E.distanceTo(A) - l.Lm * .985, l.gl); if (ex > 0) { v1.subVectors(E, A).normalize().multiplyScalar(ex); A.add(v1); B0.add(v1.applyQuaternion(qa.copy(gq[pa]).invert())); }
    }
    if (l.has4) {
      // それでも届かないときは、甲を脚の線にそろえるほうへ、いるだけ傾ける
      const mx = l.Lm * .995; if (this.heel(l, pt, A) > mx) { v1.subVectors(A, T).applyQuaternion(qa.copy(qf).invert()); const p0 = pt, p1 = clamp(wrapPi(Math.atan2(v1.z, v1.y) - Math.atan2(-l.mv.z, -l.mv.y)), -.7, 1.35); let a0 = 0, a1 = 1; for (let q = 0; q < 6; q++) { const k = (a0 + a1) / 2; this.heel(l, lerp(p0, p1, k), A) > mx ? a0 = k : a1 = k; } this.heel(l, pt = lerp(p0, p1, a1), A); }
      gq[l.c].copy(qb); v3.copy(E);
    } else v3.copy(T);
    u.subVectors(v3, A); let d = u.length(); const mx = l.Lm * .998; u.divideScalar(d || 1); if (d > mx) d = mx; const mn = Math.abs(l.la - l.lb) + .02 * l.Lm; if (d < mn) d = mn; v3.copy(A).addScaledVector(u, d);
    pl.set(l.pole[0] * l.sd, l.pole[1], l.pole[2]).applyQuaternion(gq[pa]); pl.addScaledVector(u, -pl.dot(u)); if (pl.lengthSq() < 1e-5) pl.copy(l.rp); pl.normalize(); const ca = clamp((l.la * l.la + d * d - l.lb * l.lb) / (2 * l.la * d), -1, 1), sa = Math.sqrt(1 - ca * ca); E.copy(A).addScaledVector(u, ca * l.la).addScaledVector(pl, sa * l.la);
    v1.subVectors(E, A); frame(v1, pl, gq[l.a]).multiply(l.rA); gp[l.b].copy(E); v1.subVectors(v3, E); frame(v1, pl, gq[l.b]).multiply(l.rB); this.put(l.a, pa); this.put(l.b, l.a);
    if (l.has4) { gp[l.c].copy(v3); this.put(l.c, l.b); gp[l.d].copy(l.mv).applyQuaternion(gq[l.c]).add(v3); const fl = sat(st.up / (h * sc * .08) + e[i + 1] * kk * 8 + air); qa.setFromAxisAngle(X, clamp(pt, -.4, 1.5) * fl * .9); gq[l.d].copy(qf).multiply(qa); this.put(l.d, l.c); }
    else if (l.d >= 0) { gp[l.d].copy(v3); qa.setFromAxisAngle(X, pt); gq[l.d].copy(qf).multiply(qa); this.put(l.d, l.b); }
  }
  arm(a, e) {       // はさみ・枝の腕。手先の位置で決める
    const { gq, gp, rest, par, h, bones: B, lq } = this, i = C[a.ch].i, pa = par[a.a], A = gp[a.a].copy(rest[a.a]).applyQuaternion(gq[pa]).add(gp[pa]); v3.copy(a.base).sub(this.J[pa]); v3.x += e[i] * h * a.sd; v3.y += e[i + 1] * h; v3.z += e[i + 2] * h; v3.applyQuaternion(gq[pa]).add(gp[pa]); u.subVectors(v3, A); let d = u.length(); u.divideScalar(d || 1); d = clamp(d, Math.abs(a.la - a.lb) + .02, (a.la + a.lb) * .998); v3.copy(A).addScaledVector(u, d);
    pl.set(a.pole[0] * a.sd, a.pole[1], a.pole[2]).applyQuaternion(gq[pa]); pl.addScaledVector(u, -pl.dot(u)).normalize(); const ca = clamp((a.la * a.la + d * d - a.lb * a.lb) / (2 * a.la * d), -1, 1), sa = Math.sqrt(1 - ca * ca); E.copy(A).addScaledVector(u, ca * a.la).addScaledVector(pl, sa * a.la); v1.subVectors(E, A); frame(v1, pl, gq[a.a]).multiply(a.rA); gp[a.b].copy(E); v1.subVectors(v3, E); frame(v1, pl, gq[a.b]).multiply(a.rB); this.put(a.a, pa); this.put(a.b, a.a);
    gp[a.c].copy(v3); gq[a.c].copy(gq[a.b]).slerp(gq[pa], this.cfg.wrist ?? .6).multiply(lq[a.c]); this.put(a.c, a.b); if (a.d !== undefined) { qe(0, a.sd * e[i + 3], 0, qa); if (this.cfg.pinch) this.cfg.pinch(a, e[i + 3], qa); B[a.d].quaternion.copy(qa); gq[a.d].multiplyQuaternions(gq[a.c], qa); gp[a.d].copy(rest[a.d]).applyQuaternion(gq[a.c]).add(gp[a.c]); }
  }
  put(i, p) { this.bones[i].quaternion.copy(this.gq[p]).invert().multiply(this.gq[i]); }
  // ---- 外から ----
  hit(dx, dz, k = 1) { const s = Math.sin(this.group.rotation.y), c = Math.cos(this.group.rotation.y); this.joltV = 13 * Math.min(k, 1.6); this.joltD = [dx * c - dz * s, -(dx * s + dz * c)]; this.flash = 1; }
  setFlash(r, g, b) { this.look.u.uFlash.value.set(r, g, b, 0); }
  point(name, o) { const p = this.pts[name]; if (p) { const b = this.rig.b[p[0]]; return o.set(p[1], p[2], p[3]).applyMatrix4(b.matrixWorld); } const b = this.rig.b[name]; return o.setFromMatrixPosition(b ? b.matrixWorld : this.group.matrixWorld); }
  set lod(v) { if (this._lod === v) return; this._lod = v; this.outline.visible = v < 1; } get lod() { return this._lod || 0; }
  dispose() { if (!this.shelf) return; this.group.removeFromParent(); for (const m of this.mats) m.dispose(); this.meshes[0].skeleton.dispose(); giveBack(this.shelf); this.shelf = null; }
}
// ================= 人型の魔物 =================  人の動き(Person)に、耳・尾・あご・まぶた・翼・浮遊を足す
// cfg: { person: o => 人物の指定(kind, parts…), x: { 動作名: { d, k:[[時刻,{ j b e t w fw … }]…] } }, stance:{ idle, fight }, chains, fold/half/open, flap, hover, jaw0, wkind, height, radius }
export class Folk extends Person {
  constructor(o, cf) {
    const q = cf.person(o); super({ ...q, pal: { ...(q.pal || {}), ...(o.pal || {}) }, scale: (o.scale || 1) * (q.scale || 1), outline: o.outline ?? q.outline ?? cf.outline }); this.body = o.beast; this.fcfg = cf; const nm = partsOf(q).filter(n => lib.part.has(n)), ms = nm.map(n => lib.part.get(n).meta || {}), skel = lib.info.skels[this.kind], bones = this.rig.bones; const tips = Object.assign({}, ...ms.map(m => m.tips)), ax = Object.assign({}, ...ms.map(m => m.axis)); this.pts = Object.assign({}, ...ms.map(m => m.pts));
    const ix = this.ix = {}; skel.forEach((s, i) => ix[s[0]] = i); const par = skel.map(s => s[1]), J = skel.map(s => V(...s[2])), tip = i => V(...(tips[skel[i][0]] || [0, 0, .1])), g = this.meshes[0].geometry, has = new Set(), si = g.attributes.skinIndex.array, sw = g.attributes.skinWeight.array; for (let i = 0; i < si.length; i++) if (sw[i]) has.add(si[i]);
    this.wings = makeWings(cf, ix, par, tip).filter(w => w.r.some(r => has.has(r.i))); this.chains = makeChains(cf, ix, par, J, bones, has, tip); this.parOf = par; this.nameOf = skel.map(s => s[0]); this.lq = bones.map(Q); this.lids = ['lidL', 'lidR'].filter(k => ix[k] !== undefined && has.has(ix[k])).map(k => [ix[k], V(...(ax[k] || [1, 0, 0]))]); this.eyes = ['eyeL', 'eyeR'].map(k => ix[k]).filter(i => i !== undefined);
    this.e = stance(this.body, 'idle').slice(); this.wph = Math.random(); this.wa = 0; this.hover = o.opts?.hover ?? cf.hover ?? 0; this.lean = [0, 0]; this.sp = 0; if (cf.wkind) { this.wkind = cf.wkind; this.wlen = cf.wlen || 1; } if (cf.height) this.height = cf.height * this.scale; if (cf.radius) this.radius = cf.radius * this.scale;
  }
  act(name, o) { return super.act(this.fcfg.alias?.[name] || name, o); }
  get acting() { const a = this.a; return a && (!a.c.up || a.c.run) && !(a.c.stay && a.t >= a.c.d) ? a.c.name : null; }
  update(dt, m = {}) {
    const cf = this.fcfg, hv = this.hover, G = this.group; if (this.a?.c.run && this.lp && dt > 0) m = { ...m, vx: (G.position.x - this.lp.x) / dt, vz: (G.position.z - this.lp.z) / dt }; (this.lp ||= V()).copy(G.position); const vx = m.vx || 0, vz = m.vz || 0; super.update(dt, hv ? { ...m, vx: 0, vz: 0, ground: null } : m); dt = Math.min(dt * this.rate, .05); if (dt <= 0) return; const a = this.a, s = this.combat ? 'fight' : 'idle', B = this.rig.bones, ix = this.ix, e = this.e, sc = this.scale; this.dead = !!a && a.c.name === 'die' && a.t > a.c.d * .6; this.sp = damp(this.sp, hyp(vx, vz) / sc, 8, dt);
    // 表情とつばさの目標
    tg.set(stance(this.body, s)); if (a) { const xc = (cf.x || {})[a.c.name] || FX[a.c.name]; if (xc) sample(clip(this.body, a.c.name, s), Math.min(a.t, a.c.d), tg); else for (const [t0, t1] of a.c.hit || []) if (a.t > t0 - .16 && a.t < t1 + .06) tg[C.j.i] = Math.max(tg[C.j.i], (cf.bite ?? 24) * D); } const f = 1 - Math.exp(-20 * dt); for (let i = 0; i < N; i++) e[i] += (tg[i] - e[i]) * f;
    const q = this.lq; if (ix.jaw !== undefined) { qe(e[C.j.i] - (cf.jaw0 ?? 0) * D + Math.sin(this.t * 1.7) * .02 + (this.talking > 0 ? (Math.sin(this.t * 17) * .5 + .5) * 9 * D : 0), 0, 0, q[ix.jaw]); B[ix.jaw].quaternion.copy(q[ix.jaw]); }
    const bl = this.blink < 0 ? 1 - Math.abs(1 + this.blink / .065) : 0, cl = clamp(Math.max(e[C.e.i], bl), 0, 1); if (this.lids.length) for (const [i, x] of this.lids) B[i].quaternion.setFromAxisAngle(x, cl * (cf.lid ?? 70) * D); else for (const i of this.eyes) B[i].scale.y = Math.max(.08, 1 - cl);
    if (this.wings.length) { const w = cf.flap || { f: 1.6, a: 34 }, k = e[C.fw.i]; this.wph = (this.wph + dt * w.f * (.7 + .3 * k) * lerp(.8, 1.25, sat(this.sp / 6))) % 1; this.wa = w.a * D * k; if (!this.wd) { this.wd = 1; } poseWings(this, cf, e, q); for (const W of this.wings) for (const r of W.r) B[r.i].quaternion.copy(q[r.i]); }
    if (hv) { const h = G.rotation.y, sn = Math.sin(h), cs = Math.cos(h), vf = (vx * sn + vz * cs) / sc, vs = (vx * cs - vz * sn) / sc; this.lean[0] = damp(this.lean[0], clamp(vf * .06, -.35, .5), 5, dt); this.lean[1] = damp(this.lean[1], clamp(-vs * .06, -.35, .35), 5, dt); const k = this.dead ? sat(1 - (a.t - a.c.d * .6) * 2.5) : 1; this.hk = damp(this.hk ?? 1, a && (a.c.name === 'die' || a.c.name === 'down') ? (a.c.name === 'die' ? 0 : .12) : 1, 4.5, dt); this.inner.position.y += hv * this.hk + Math.sin(TAU * this.wph + .5) * -(cf.flap?.bob ?? .04) * k * e[C.fw.i] + Math.sin(this.t * 1.7) * .03 * this.hk; qe(this.lean[0] * this.hk, 0, this.lean[1] * this.hk, qa); this.inner.quaternion.multiply(qa); }
    cf.live?.(this, e, dt, m); G.updateMatrixWorld(true);
    if (this.chains.length) { const M = this.inner.matrixWorld; M.decompose(v2, qf, v3); const k = v3.x, W = qf.clone(), iq = qi.copy(W).invert().clone(); for (const c of this.chains) { poseChain(c, this, e); const nm = this.nameOf[c.pi]; let pq = this.rig.gq[nm], pp = this.rig.gp[nm]; if (!pq) { const o = this.nameOf[this.parOf[c.pi]]; pq = qj.copy(this.rig.gq[o]).multiply(B[c.pi].quaternion); pp = vj.copy(B[c.pi].position).applyQuaternion(this.rig.gq[o]).add(this.rig.gp[o]); } if (this.lod < 2) c.step(dt, pp, pq, M, W, iq, k, m.wind, c.floor === undefined ? null : G.position.y + c.floor * sc); else c.still(pq); } this.inner.updateMatrixWorld(true); }
  }
  point(name, o) { const p = this.pts[name]; if (p) { const b = this.rig.b[p[0]]; if (b) return o.set(p[1], p[2], p[3]).applyMatrix4(b.matrixWorld); } return super.point(name === 'mouth' ? 'head' : name, o); }
}
// 動作に合わせた顔の変化(体ごとの x に無いとき)
const FX = {
  hurt: { d: .45, k: [[.06, { j: 20, b: 40, e: 1 }], [.24, {}], [.45, BACK]] }, hurt2: { d: .5, k: [[.06, { j: 24, b: 45, e: 1 }], [.28, {}], [.5, BACK]] }, stagger: { d: 1.2, k: [[.08, { j: 26, b: 50, e: 1 }], [.5, { j: 16, e: .7 }], [1.2, BACK]] },
  down: { d: 1, k: [[.2, { j: 12, b: 50, e: .8 }], [1, {}]] }, die: { d: 1.4, k: [[.10, { j: 26, b: 50, e: .8 }], [.9, { j: 14, e: 1, fw: 0 }], [1.4, { j: 10, e: 1 }]] }, taunt: { d: 1.2, k: [[.25, { j: 4, b: 10 }], [.45, { j: 30, b: -14 }], [.9, { j: 24 }], [1.2, BACK]] },
};
const bbH = g => { g.computeBoundingBox(); return g.boundingBox.max.y * .6; };
