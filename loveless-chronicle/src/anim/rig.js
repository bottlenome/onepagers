// 人型の骨組み。姿勢は数字の並び(pose)で持ち、補間・合成したあと一度だけ骨へ解く。
// 腕の向きは肩を中心に [振り, 開き](度)。振り: 0=真下 90=前 180=真上 -90=後ろ / 開き: 90=真横の外 マイナス=体の内側
import * as THREE from 'three';
import { clamp, sat, lerp } from '../core/util.js';
import { STRAIGHT } from './hand.js';

export const P = {}; let n = 0; const def = (k, c) => { P[k] = n; n += c; };
def('h', 3); def('H', 3); def('s', 3); def('c', 3); def('n', 3); def('d', 3);      // 腰の位置, 腰・背・胸・首・頭の回転
def('R', 6); def('Rw', 4); def('L', 6); def('Lw', 4);                               // 腕 [振り 開き のび ひじ 肩上げ 肩前] と 持ち物の向き(xyz)+効き
def('fR', 6); def('fL', 6);                                                         // 足 [x y z 向き つま先下げ ひざ開き]
def('cu', 2); def('two', 2); def('look', 1); def('ix', 2);                          // 指の曲げ(右,左), 左手を持ち物に添える [効き, 位置], 視線, 人さし指を伸ばす(右,左)
export const N = n; const D = Math.PI / 180;
const ANG = new Uint8Array(N); for (const k of ['H', 's', 'c', 'n', 'd']) for (let i = 0; i < 3; i++) ANG[P[k] + i] = 1; for (const k of ['R', 'L']) for (const i of [0, 1, 3, 4, 5]) ANG[P[k] + i] = 1; for (const k of ['fR', 'fL']) for (const i of [3, 4, 5]) ANG[P[k] + i] = 1;
export const dirOf = (sw, ab, side, o) => { const s = sw * D, a = ab * D; o[0] = side * Math.sin(a); o[1] = -Math.cos(a) * Math.cos(s); o[2] = Math.cos(a) * Math.sin(s); return o; };

// 書きやすい形 {h,H,…,Rw:[振り,開き]} を数字の並びへ。base に上書きする
const tmp3 = [0, 0, 0];
export function pose(base, o = {}) {
  const p = base ? base.slice() : new Float32Array(N);
  if (!base) { p[P.R] = 8; p[P.R + 1] = 14; p[P.R + 2] = .97; p[P.L] = 8; p[P.L + 1] = 14; p[P.L + 2] = .97; for (let i = P.R; i < P.R + 2; i++) p[i] *= D; for (let i = P.L; i < P.L + 2; i++) p[i] *= D; p[P.Rw + 1] = 0; p[P.Rw + 2] = 1; p[P.Lw + 2] = 1; p[P.cu] = .25; p[P.cu + 1] = .25; p[P.look] = 1; }
  for (const k in o) {
    const i = P[k], v = o[k]; if (i === undefined) continue;
    if (k === 'Rw' || k === 'Lw') { if (v) { dirOf(v[0], v[1], k === 'Lw' ? 1 : -1, tmp3); p[i] = tmp3[0]; p[i + 1] = tmp3[1]; p[i + 2] = tmp3[2]; p[i + 3] = v[2] ?? 1; } else p[i + 3] = 0; }
    else if (typeof v === 'number') p[i] = ANG[i] ? v * D : v;
    else for (let j = 0; j < v.length; j++) if (v[j] !== undefined && v[j] !== null) p[i + j] = ANG[i + j] ? v[j] * D : v[j];
  }
  return p;
}

const V = () => new THREE.Vector3(), Q = () => new THREE.Quaternion();
const X = V().set(1, 0, 0), Y = V().set(0, 1, 0), Z = V().set(0, 0, 1);
// (向き a, 手前 b) の組から回転をつくる
const m4 = new THREE.Matrix4(), fx = V(), fy = V(), fz = V();
function frame(a, b, out) { fx.copy(a).normalize(); fz.copy(b).addScaledVector(fx, -b.dot(fx)); if (fz.lengthSq() < 1e-8) fz.set(fx.y, fx.z, fx.x).addScaledVector(fx, -(fx.y * fx.x + fx.z * fx.y + fx.x * fx.z)); fz.normalize(); fy.crossVectors(fz, fx); m4.makeBasis(fx, fy, fz); return out.setFromRotationMatrix(m4); }
const eu = new THREE.Euler(0, 0, 0, 'YXZ'); const qe = (x, y, z, o) => o.setFromEuler(eu.set(x, y, z));

export class HumanRig {
  constructor(bones, info, kind) {
    this.b = {}; for (const b of bones) this.b[b.name] = b; this.bones = bones; const J = this.J = {}; for (const b of bones) { const v = V(); let q = b; while (q && q.isBone) { v.add(q.userData.rest); q = q.parent; } J[b.name] = v; }
    this.h = J.legL.y / .92; this.la = J.armL.distanceTo(J.foreL); this.lf = J.foreL.distanceTo(J.handL); this.ll = J.legL.distanceTo(J.shinL); this.ls = J.shinL.distanceTo(J.footL);
    const g = info.grip[kind], gp = V().fromArray(g[0]), gd = V().fromArray(g[1]), gn = V().fromArray(g[2]);
    // grip は右手の値。左右それぞれの手の基準(D=腕の向き, P=手のひら, W=持ち物の向き)
    const mk = (s, side) => { const d = gd.clone(), p = gn.clone(), o = gp.clone(); if (Math.sign(d.x) !== side) { d.x *= -1; p.x *= -1; o.x *= -1; } d.normalize(); p.addScaledVector(d, -p.dot(d)).normalize(); const w = V(); side < 0 ? w.crossVectors(d, p) : w.crossVectors(p, d); return { side, d, p, w, off: o.sub(J['hand' + s]), qh: hb(d, p, w, side, Q()).invert(), rA: frame(V().subVectors(J['fore' + s], J['arm' + s]), Z, Q()).invert(), rF: frame(V().subVectors(J['hand' + s], J['fore' + s]), p, Q()).invert(), arm: 'arm' + s, fore: 'fore' + s, hand: 'hand' + s, clav: 'clav' + s, fing: 'fing' + s }; };
    this.A = { L: mk('L', 1), R: mk('R', -1) };
    this.G = { L: { leg: 'legL', shin: 'shinL', foot: 'footL', toe: 'toeL', side: 1 }, R: { leg: 'legR', shin: 'shinR', foot: 'footR', toe: 'toeR', side: -1 } };
    for (const s of ['L', 'R']) { const g = this.G[s]; g.rL = frame(V().subVectors(J[g.shin], J[g.leg]), Z, Q()).invert(); g.rS = frame(V().subVectors(J[g.foot], J[g.shin]), Z, Q()).invert(); g.ball = V().subVectors(J[g.toe], J[g.foot]); g.ball.y = -J[g.foot].y; g.heel = V().set(0, -J[g.foot].y, -.055 * this.h); }
    this.gq = {}; this.gp = {}; for (const k of ['hips', 'spine', 'chest', 'neck', 'head', 'clavL', 'clavR', 'armL', 'armR', 'foreL', 'foreR', 'handL', 'handR', 'legL', 'legR', 'shinL', 'shinR', 'footL', 'footR']) { this.gq[k] = Q(); this.gp[k] = V(); }
    this.wq = Q(); this.wp = V(); this.lookQ = [0, 0]; this.lookAt = null; this.wOff = 0; this.wlen = 0; this.dig = .05; this.floor = null;
  }
  // 骨 k の全体回転を決め、親から見た回転に直して書きこむ
  set(k, par, q) { this.gq[k].copy(q); const b = this.b[k]; b.quaternion.copy(this.gq[par]).invert().multiply(q); }
  loc(k, par, q) { this.b[k].quaternion.copy(q); this.gq[k].multiplyQuaternions(this.gq[par], q); }
  pos(k, par) { const J = this.J; this.gp[k].subVectors(J[k], J[par]).applyQuaternion(this.gq[par]).add(this.gp[par]); }
  solve(p, foot) {
    const { b, J, gq, gp } = this, h = this.h, hips = b.hips; hips.position.set(J.hips.x + p[P.h] * h, J.hips.y + p[P.h + 1] * h + (foot ? foot.drop : 0), J.hips.z + p[P.h + 2] * h); gp.hips.copy(hips.position); qe(p[P.H], p[P.H + 1], p[P.H + 2], qa); hips.quaternion.copy(qa); gq.hips.copy(qa);
    for (const [k, par, i] of SP) { this.pos(k, par); qe(p[i], p[i + 1], p[i + 2], qa); if (k === 'neck' || k === 'head') { const w = p[P.look] * (k === 'neck' ? .38 : .62); if (w) { qe(this.lookQ[1] * w, this.lookQ[0] * w, 0, qb); qa.premultiply(qb); } } this.loc(k, par, qa); }
    this.arm(p, 'R'); if (p[P.two] > .001) this.arm(p, 'L', p[P.two], p[P.two + 1]); else this.arm(p, 'L'); this.leg(p, 'L', foot && foot.L); this.leg(p, 'R', foot && foot.R);
  }
  arm(p, s, two = 0, along = 0) {
    const A = this.A[s], i = P[s], w = P[s + 'w'], side = A.side, { gq, gp } = this, L = this.la + this.lf; this.pos(A.clav, 'chest'); qe(0, side * -p[i + 5], side * p[i + 4], qa); this.loc(A.clav, 'chest', qa); this.pos(A.arm, A.clav); const S = gp[A.arm];
    const sw = p[i], ab = p[i + 1]; u.set(side * Math.sin(ab), -Math.cos(ab) * Math.cos(sw), Math.cos(ab) * Math.sin(sw)).applyQuaternion(gq.chest); T.copy(S).addScaledVector(u, clamp(p[i + 2], .28, .998) * L); const sv = p[i + 3];
    Wd.set(p[w], p[w + 1], p[w + 2]).applyQuaternion(gq.chest); let ww = sat(p[w + 3]);
    for (let it = 0; it < (two > 0 ? 3 : 1); it++) {
      if (two > 0) { Wd.lerp(this.wW, two).normalize(); ww = lerp(ww, 1, two); if (it === 0) hq.copy(gq[A.hand]); v1.copy(this.wG).addScaledVector(this.wW, along); v2.copy(A.off).applyQuaternion(it === 0 && !this.warm ? gq.chest : gq[A.hand]); v1.sub(v2); if (it === 0) T0.copy(T); T.copy(T0).lerp(v1, two); }
      u.subVectors(T, S); let d = u.length(); d = clamp(d, Math.abs(this.la - this.lf) + .02, L * .998); u.normalize(); T.copy(S).addScaledVector(u, d);
      pl.set(side * .55, -.78, -.42).applyQuaternion(gq.chest); pl.addScaledVector(u, -pl.dot(u)); if (pl.lengthSq() < 1e-4) pl.set(side, 0, -.2).applyQuaternion(gq.chest).addScaledVector(u, -pl.dot(u)); pl.normalize(); if (sv) pl.applyQuaternion(qb.setFromAxisAngle(u, sv * side));
      const ca = clamp((this.la * this.la + d * d - this.lf * this.lf) / (2 * this.la * d), -1, 1), sa = Math.sqrt(1 - ca * ca); E.copy(S).addScaledVector(u, ca * this.la).addScaledVector(pl, sa * this.la);
      v1.subVectors(E, S); v2.copy(pl).negate(); frame(v1, v2, qa).multiply(A.rA); this.set(A.arm, A.clav, qa); gp[A.fore].copy(E);
      r1.subVectors(T, E).normalize(); // 前腕の向き
      nt.copy(pl).negate().addScaledVector(r1, pl.dot(r1)).normalize(); wv.copy(nt).lerp(Wd, ww).normalize(); side < 0 ? pn.crossVectors(wv, r1) : pn.crossVectors(r1, wv); const deg = pn.length(); if (deg < .45) { v1.set(-side * .8, -.6, 0).applyQuaternion(gq.chest); v1.addScaledVector(wv, -v1.dot(wv)).normalize(); pn.addScaledVector(v1, (.45 - deg)); } pn.normalize(); side < 0 ? dn.crossVectors(pn, wv) : dn.crossVectors(wv, pn);
      frame(r1, pn, qa).multiply(A.rF); this.set(A.fore, A.arm, qa); gp[A.hand].copy(T); hb(dn, pn, wv, side, qa).multiply(A.qh); this.set(A.hand, A.fore, qa);
      // 武器の先が地面にもぐるなら、向きを起こして地面にのせる(dig: 突き刺す深さ)
      if (side < 0 && this.wlen) { v1.copy(A.off).applyQuaternion(gq.handR).add(T); const n = this.wlen, lo = (this.floor ? this.floor(v1.x + wv.x * n, v1.z + wv.z * n) : 0) - this.dig; if (v1.y + wv.y * n < lo) { const y = clamp((lo - v1.y) / n, -.98, .7), k = Math.sqrt(1 - y * y) / (Math.hypot(wv.x, wv.z) || 1e-4); wv.set(wv.x * k, y, wv.z * k).normalize(); pn.crossVectors(wv, r1); if (pn.lengthSq() < .04) { v1.set(.8, -.6, 0).applyQuaternion(gq.chest); pn.addScaledVector(v1.addScaledVector(wv, -v1.dot(wv)), .5); } pn.normalize(); dn.crossVectors(pn, wv); hb(dn, pn, wv, side, qa).multiply(A.qh); this.set(A.hand, A.fore, qa); } }
    }
    const r = s === 'R' ? 0 : 1, cu = p[P.cu + r], sg = side < 0 ? 1 : -1; this.b[A.fing].quaternion.setFromAxisAngle(A.w, sg * cu * 1.25); if (this.b.ix1L) { const x = p[P.ix + r]; for (let i = 0; i < 3; i++) this.b[IX[r][i]].quaternion.setFromAxisAngle(A.w, sg * ((i ? 0 : cu * 1.25 * (1 - x)) - x * STRAIGHT[i])); }
    if (s === 'R') { this.wG.copy(A.off).applyQuaternion(gq.handR).add(gp.handR); this.wW.copy(wv); this.warm = 1; }
  }
  leg(p, s, gr) {
    const G = this.G[s], i = P['f' + s], { J, gq, gp } = this, h = this.h, ft = J[G.foot]; this.pos(G.leg, 'hips'); const H = gp[G.leg], yaw = p[i + 3] * G.side, pt = p[i + 4];
    qe(pt, yaw, 0, qf); T.set(ft.x + p[i] * h * G.side, ft.y + p[i + 1] * h, ft.z + p[i + 2] * h); const pv = pt > 0 ? G.ball : G.heel; v1.copy(pv).applyQuaternion(qe(0, yaw, 0, qb)); v2.copy(pv).applyQuaternion(qf); T.add(v1).sub(v2);
    if (gr) { T.y += gr.y; if (gr.w > 0) { qb.setFromAxisAngle(X, gr.rx * gr.w); qf.premultiply(qb); qb.setFromAxisAngle(Z, gr.rz * gr.w); qf.premultiply(qb); } }
    u.subVectors(T, H); let d = u.length(); const Lm = (this.ll + this.ls) * .9985; if (d > Lm) d = Lm; u.normalize(); T.copy(H).addScaledVector(u, d); const ky = yaw * .7 + p[i + 5] * G.side; pl.set(Math.sin(ky), .18, Math.cos(ky)); v1.set(0, 0, 1).applyQuaternion(gq.hips); pl.x += v1.x * .5; pl.z += v1.z * .5; pl.addScaledVector(u, -pl.dot(u)).normalize();
    const ca = clamp((this.ll * this.ll + d * d - this.ls * this.ls) / (2 * this.ll * d), -1, 1), sa = Math.sqrt(1 - ca * ca); E.copy(H).addScaledVector(u, ca * this.ll).addScaledVector(pl, sa * this.ll);
    v1.subVectors(E, H); frame(v1, pl, qa).multiply(G.rL); this.set(G.leg, 'hips', qa); gp[G.shin].copy(E); v1.subVectors(T, E); frame(v1, pl, qa).multiply(G.rS); this.set(G.shin, G.leg, qa); gp[G.foot].copy(T); this.set(G.foot, G.shin, qf);
    const near = sat(1 - p[i + 1] * 9); this.b[G.toe].quaternion.setFromAxisAngle(X, pt > 0 ? -pt * .85 * near : -.05);
  }
}
const IX = ['R', 'L'].map(s => [1, 2, 3].map(i => 'ix' + i + s));
const SP = [['spine', 'hips', P.s], ['chest', 'spine', P.c], ['neck', 'chest', P.n], ['head', 'neck', P.d]];
const qa = Q(), qb = Q(), qf = Q(), hq = Q(), u = V(), T = V(), T0 = V(), E = V(), pl = V(), v1 = V(), v2 = V(), r1 = V(), nt = V(), wv = V(), pn = V(), dn = V(), Wd = V(), hbm = new THREE.Matrix4();
HumanRig.prototype.wG = V(); HumanRig.prototype.wW = V();
function hb(d, p, w, side, o) { side < 0 ? hbm.makeBasis(d, p, w) : hbm.makeBasis(p, d, w); return o.setFromRotationMatrix(hbm); }

// ---- 揺れもの(髪・外套・すそ) ----
const CARRY = .72;   // まわりの空気が体といっしょに動く割合。0 だと走っただけで髪も外套も真横になびく
const g0 = V(), g1 = V(), dv = V(), a0 = V(), b0 = V(), pp = V(), pq = Q(), pl2 = Q(), iq = Q(), rq = Q();
const fwd = V(), dwn = V(), bend = (p, o) => Math.atan2((p.x - o.x) * fwd.x + (p.y - o.y) * fwd.y + (p.z - o.z) * fwd.z, (p.x - o.x) * dwn.x + (p.y - o.y) * dwn.y + (p.z - o.z) * dwn.z);
export class Springs {
  constructor(rig, list, low) {      // low: 二つ目の布が、すねの向きに従う(c.low)  list: [{ bones:[名前…], par:'chest', k:かたさ, d:減衰, g:重さ, hit:[[骨a,骨b,半径]…], tip:先端までの長さ }]
    this.rig = rig; this.low = low; this.C = list.filter(c => rig.b[c.bones[0]]).map(c => { const J = rig.J, B = c.bones.map(n => rig.b[n]), R = c.bones.map(n => J[n]); const L = B.map((b, i) => i < B.length - 1 ? R[i + 1].clone().sub(R[i]) : (i ? R[i].clone().sub(R[i - 1]) : V().set(0, -1, 0)).normalize().multiplyScalar(c.tip || .12)); const far = R.map((p, i) => (c.hit || []).map(([a, b, r, k]) => { if (k === undefined) return r; const e = p.clone().add(L[i]), d = J[b].clone().sub(J[a]), t = e.clone().sub(J[a]).dot(d) / d.lengthSq(); const l = e.distanceTo(J[a].clone().addScaledVector(d, clamp(t, 0, 1))); return k ? (t < .02 || t > .98 ? r : l * k) : Math.min(r, l * .98); }));       // k: 仕立てた時の距離に対する割合まで近づける。0: 仕立てた時の形を押し広げない
      return { ...c, B, L, far, len: L.map(v => v.length()), P: B.map(() => V()), O: B.map(() => V()), root: V().subVectors(R[0], J[c.par]) }; }); this.fresh = 1;
  }
  reset() { this.fresh = 1; }
  update(dt, root, wind) {      // root: 人物の Group(matrixWorld 更新済み)
    const { rig } = this; dt = Math.min(dt, .04); root.getWorldQuaternion(rq); const sc = root.matrixWorld.getMaxScaleOnAxis(); const sub = dt > .02 ? 2 : 1, h = dt / sub;
    for (const c of this.C) {
      pq.multiplyQuaternions(rq, rig.gq[c.par] || rig.gq.hips); a0.copy(c.root).applyQuaternion(rig.gq[c.par]).add(rig.gp[c.par]).applyMatrix4(root.matrixWorld);
      if (c.push) { fwd.set(0, 0, 1).applyQuaternion(pq); dwn.set(0, -1, 0).applyQuaternion(pq); }
      const lo = this.low && c.low ? pl2.copy(pq).premultiply(c.low(rig, pq)) : pq; const up = lo !== pq && c.up || c.lead; if (up) pq.premultiply(up(rig, pq));
      const hits = (c.hit || []).map(q => { const A = q.A || (q.A = V()), B = q.B || (q.B = V()); A.copy(rig.gp[q[0]]).applyMatrix4(root.matrixWorld); B.copy(rig.gp[q[1]]).applyMatrix4(root.matrixWorld); return q; });
      if (this.fresh || a0.distanceToSquared(c.last || a0) > 4) { let q = g0.copy(a0); c.B.forEach((b, i) => { dv.copy(c.L[i]).applyQuaternion(i ? lo : pq).multiplyScalar(sc); q = c.P[i].copy(i ? c.P[i - 1] : a0).add(dv); c.O[i].copy(c.P[i]); }); (c.vb ||= V()).set(0, 0, 0); } else if (dt > 1e-4) c.vb.lerp(g0.subVectors(a0, c.last).multiplyScalar(1 / dt), 1 - Math.exp(-12 * dt)); (c.last ||= V()).copy(a0);
      b0.copy(c.vb).multiplyScalar(h * CARRY);
      for (let s = 0; s < sub; s++) for (let i = 0; i < c.B.length; i++) {
        const p = c.P[i], o = c.O[i], par = i ? c.P[i - 1] : a0; g0.copy(p); p.add(dv.subVectors(p, o).sub(b0).multiplyScalar(Math.exp(-c.d * h)).add(b0)); o.copy(g0); p.y -= c.g * h * h * 9.8; if (wind) { p.x += wind.x * h * h * (c.w || 1); p.z += wind.z * h * h * (c.w || 1); }
        g1.copy(c.L[i]).applyQuaternion(i ? lo : pq).multiplyScalar(sc).add(par); p.lerp(g1, 1 - Math.exp(-c.k * (1 - i * .18) * h * 60 * .02));
        if (c.push && (bend(g1, par) - bend(p, par)) * c.push > 0) p.copy(g1);          // 前へ出た脚には、布はおくれずに押し上げられる。落ちる時だけ、ふわりとおくれる
        for (const q of hits) { const f = c.far[i][hits.indexOf(q)], r = (q[3] > 0 ? Math.max(q[2], f) : f) * sc; dv.subVectors(q.B, q.A); const t = clamp(g1.subVectors(p, q.A).dot(dv) / Math.max(dv.lengthSq(), 1e-6), 0, 1); g1.copy(q.A).addScaledVector(dv, t); dv.subVectors(p, g1); const l = dv.length(); if (l < r && l > 1e-5) p.copy(g1).addScaledVector(dv, r / l); }
        dv.subVectors(p, par); const l = dv.length() || 1; p.copy(par).addScaledVector(dv, c.len[i] * sc / l);
      }
      // 骨の回転へ
      let gq0 = rig.gq[c.par]; iq.copy(rq).invert(); const G = c.G || (c.G = c.B.map(() => Q())); let prev = gq0; for (let i = 0; i < c.B.length; i++) { dv.subVectors(c.P[i], i ? c.P[i - 1] : a0).normalize().applyQuaternion(iq); g1.copy(c.L[i]).normalize().applyQuaternion(prev); qa.setFromUnitVectors(g1, dv).multiply(prev); c.B[i].quaternion.copy(prev).invert().multiply(qa); G[i].copy(qa); prev = G[i]; }
    }
    this.fresh = 0;
  }
}
