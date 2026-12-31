// 始まりの5分(opening.js)だけで使う道具: 荷車、転がる剣、関守と「ふさがる傷」、山道の霧
import * as THREE from 'three';
import { lib } from '../anim/person.js';
import { loadBin } from '../gfx/models.js';
import { makeBody } from '../game/spawn.js';
import { Prop } from '../game/props.js';
import { Foe } from '../game/foe.js';
import { strike, inLine } from '../game/combat.js';
import { MOVE } from '../data/bosses.js';
import * as R from '../game/rules.js';
import { COL, F } from '../gfx/fx.js';
import { at, locate, yawAt, half, GATE_S } from '../world/pass.js';
import { TAU, clamp, sat, lerp, damp, wrapPi, rand, pick, sstep } from '../core/util.js';

const V = new THREE.Vector3(), W = new THREE.Vector3(), Q = new THREE.Quaternion(), UP = new THREE.Vector3(0, 1, 0), { M, S } = MOVE;
let got = null;
export const loadKit = () => got ||= Promise.all([loadBin(lib.base + 'opening.bin').then(b => { Object.assign(lib.props, b.meshes); }), lib.need(['mon_gatekeeper'])]);
export const roadY = (g, s, w = 0) => { const [x, z] = at(s, w); return g.world.floor(x, z); };

// ---- 荷車 ----  s: 山道のどこにいるか。dir: 1 なら坂の上へ、-1 なら坂の下へ引く。車輪は進んだ分だけ回る
const RAD = .50, AXLE = [.74, .52, -.12];
export class Cart {
  constructor(g, s) { this.g = g; this.s = s; this.w = 0; this.v = 0; this.dir = 1; this.roll = 0; this.jolt = 0; this.riders = []; this.p = new Prop(g, 'cart', 0, 0, 0); this.group = this.p.group; this.group.rotation.order = 'YXZ'; this.wheel = [-1, 1].map(k => { const w = this.p.part('cart_wheel') || new THREE.Group(); w.position.set(AXLE[0] * k, AXLE[1], AXLE[2]); w.rotation.y = k > 0 ? 0 : Math.PI; w.userData.k = k; return w; }); this.set(s); }
  get yaw() { return this.group.rotation.y; } get pos() { return this.group.position; }
  set(s, dir = this.dir) { this.s = s; this.dir = dir; const g = this.g, [x, z] = at(s, this.w), a = roadY(g, s + 1.1, this.w), b = roadY(g, s - 1.1, this.w); this.group.position.set(x, (a + b) / 2, z); this.group.rotation.set(-Math.atan2(a - b, 2.2) * dir, yawAt(s) + (dir < 0 ? Math.PI : 0), 0); this.group.updateMatrixWorld(true); }
  // 荷車から見た位置(右, 上, 前) → 世界
  to(x, y, z, o = new THREE.Vector3()) { return o.set(x, y, z).applyMatrix4(this.group.matrixWorld); }
  go(v, end) { this.want = v; this.end = end; }
  update(dt) {
    let v = this.want || 0; if (this.end !== undefined) { const l = (this.end - this.s) * this.dir; v = Math.min(v, Math.max(0, l * .9)); if (l < .02) v = 0; } this.v = damp(this.v, v, 2.6, dt); if (this.v < .01) this.v = 0; const d = this.v * dt; if (d) { this.set(this.s + d * this.dir); this.roll += d / RAD; for (const w of this.wheel) w.rotation.x = this.roll * w.userData.k; this.trip = (this.trip || 0) + d;
      if (this.trip > (this.v > 3 ? 1.6 : .9)) { this.trip = 0; this.g.sfx('step_wood', this.pos, this.v > 3 ? .5 : .28); this.jolt = (this.v > 3 ? .03 : .012); if (this.v > 1) { const q = this.to(pick([-.74, .74]), .02, -.2, V); this.g.fxs.dust(q.x, q.y, q.z, this.v > 3 ? 2 : 1, .5); } } }
    this.jolt *= Math.exp(-9 * dt); this.group.position.y += this.jolt * Math.sin(this.roll * 9) * .5; for (const r of this.riders) r.body.update(dt, { vx: 0, vz: 0, air: false, wind: null, ground: null });
  }
  // 人を荷台に乗せる。体だけを荷車につなぐので、荷車と一緒に動く
  seat(body, [x, y, z, yaw], act, face) { this.group.add(body.group); body.group.position.set(x, y, z); body.group.rotation.set(0, yaw, 0); body.heading = yaw; body.lookPos = null; body.setCombat?.(false); body.sheath?.(true); if (act) body.act(act); if (face) body.face = face; for (let i = 0; i < 5; i++) body.update(.3, { vx: 0, vz: 0 }); this.riders.push({ body }); }
  clear() { for (const r of this.riders) { r.body.group.removeFromParent(); r.body.dispose(); } this.riders.length = 0; }
  dispose() { this.clear(); this.p.dispose(); }
}
// 荷車につく人。k 秒ごとに置き直すのではなく、荷車と同じ速さで歩かせて、ずれだけを直す
export function tend(cart, a, x, z, back) { a.aimed = 1; a.scripted = () => { const q = cart.to(x, 0, z, W), y = cart.yaw + (back ? Math.PI : 0), k = cart.v * cart.dir, f = yawAt(cart.s); a.wantX = Math.sin(f) * k + (q.x - a.pos.x) * 3; a.wantZ = Math.cos(f) * k + (q.z - a.pos.z) * 3; const l = Math.hypot(a.wantX, a.wantZ), m = Math.max(1.2, cart.v + 1.2); if (l > m) { a.wantX *= m / l; a.wantZ *= m / l; } if (l < .12) a.wantX = a.wantZ = 0; a.faceTo = y; }; const q = cart.to(x, 0, z, W); a.place(q.x, q.z, cart.yaw + (back ? Math.PI : 0), cart.g.world.floor(q.x, q.z)); }

// ---- 坂を転がり落ちてくる、折れた剣 ----
export function tumble(g, s0, s1, T = 1.7) {
  const p = new Prop(g, 'broken_sword', 0, 0, 0, 0, 1.15), o = p.group; o.rotation.order = 'YXZ'; let t = 0, hop = 0, spin = rand(0, 3); const hops = [[0, .30, 1.2], [.30, .55, .75], [.55, .75, .42], [.75, .89, .2], [.89, 1, .07]];
  return { p, done: new Promise(res => { p.tick = dt => { if (t >= 1) return; t = Math.min(1, t + dt / T); const e = 1 - (1 - t) ** 1.7, s = lerp(s0, s1, e), w = .9 * Math.sin(e * 5) * (1 - e), [x, z] = at(s, w), i = hops.findIndex(h => t <= h[1]), [a, b, H] = hops[i < 0 ? 4 : i], u = (t - a) / (b - a), y = g.world.floor(x, z) + .05 + H * 4 * u * (1 - u) * .8; if (i !== hop) { hop = i; g.sfx(i < 3 ? 'hit_hard' : 'step_stone', { x, y, z }, .8 - i * .13); g.fxs.dust(x, y, z, 2, .5); g.fxs.burst(5, x, y, z, { col: [COL.ember, COL.gold], frame: [F.dot], add: 1, v0: 1, v1: 3, dy: 2, l0: .15, l1: .35, s0: .015, s1: .03, grav: 9 }); } spin += dt * 13 * (1 - e * .86); o.position.set(x, y, z); o.rotation.set(t < 1 ? spin : 0, yawAt(s) + .7 + spin * .3 * (1 - t), t < 1 ? spin * .4 : Math.PI / 2); p.pos.copy(o.position); if (t >= 1) { o.rotation.set(-.03, yawAt(s) + .9, Math.PI / 2 - .12); res(p); } }; p.tick(0); }) };
}

// ---- ふさがる傷 ----  よろいの面にそって走る裂け目。はじは光り、少しすると、まわりの岩が寄ってきて、ふさがる
const skinOf = body => { const L = []; body.group.traverse(o => { if (o.isSkinnedMesh && !o.userData.shadowOnly && !L.some(q => q.geometry === o.geometry)) L.push(o); }); return L; };
function hull(body) {      // 何もしない姿勢での、胴のまわりの形。向きと高さごとに、いちばん外の面までの長さ
  const m = skinOf(body), c = body.rig.b.chest, inv = new THREE.Matrix4(), A = 48, H = 40, y0 = .35, y1 = 1.9, T = new Float32Array(A * H); if (!m.length || !c) return null; const p = new THREE.Vector3(), k = new THREE.Vector3(); for (const o of m) { const P = o.geometry.attributes.position; const i0 = o.skeleton?.bones.indexOf(c); if (i0 < 0) continue; inv.copy(o.skeleton.boneInverses[i0]); k.setFromMatrixPosition(inv.clone().invert()); for (let i = 0; i < P.count; i++) { p.fromBufferAttribute(P, i); const h = Math.floor((p.y - y0) / (y1 - y0) * H); if (h < 0 || h >= H || Math.abs(p.x) > .5) continue; const a = Math.floor((Math.atan2(p.x, p.z) / TAU + 1) % 1 * A), r = Math.hypot(p.x, p.z), q = h * A + a; if (r > T[q]) T[q] = r; } }
  const at = (a, y) => { const u = ((a / TAU + 1) % 1) * A - .5, v = clamp((y - y0) / (y1 - y0) * H - .5, 0, H - 1.01), i = Math.floor(u), j = Math.floor(v), f = u - i, g = v - j, q = (x, z) => T[z * A + (x + A) % A] || Math.max(T[z * A + (x + 1 + A) % A], T[z * A + (x - 1 + A) % A], .2); return lerp(lerp(q(i, j), q(i + 1, j), f), lerp(q(i, j + 1), q(i + 1, j + 1), f), g); };
  return { at, k, bone: c };
}
const woundMat = () => new THREE.ShaderMaterial({ transparent: true, depthWrite: false, side: THREE.DoubleSide, polygonOffset: true, polygonOffsetFactor: -4, polygonOffsetUnits: -4, uniforms: { uHot: { value: 1 }, uA: { value: 1 } }, vertexShader: 'attribute float e; varying float vE; void main(){ vE = e; gl_Position = projectionMatrix * modelViewMatrix * vec4(position, 1.); }', fragmentShader: 'varying float vE; uniform float uHot, uA; void main(){ float r = abs(vE); vec3 c = mix(vec3(.012,.010,.014), vec3(2.6,.75,.16) * uHot, smoothstep(.42,.86,r)); gl_FragColor = vec4(c, uA * (1. - smoothstep(.93,1.,r))); }' });
export class Wound {
  // a: 体の正面から測った向き, y: 高さ, tilt: 裂け目のかたむき, len: 長さ, wide: 幅(いずれも、もとの大きさの体での m)
  constructor(g, body, H, o = {}) {
    this.g = g; this.t = 0; this.o = { a: 0, y: 1.25, tilt: .8, len: .42, wide: .055, hold: .85, shut: .7, ...o }; const q = this.o, N = 15, n = N + 1; this.C = []; this.D = []; const ct = Math.cos(q.tilt), st = Math.sin(q.tilt);
    for (let i = 0; i <= N; i++) { const u = i / N * 2 - 1, j = (i % 2 ? 1 : -1) * .012 * (1 - u * u) + rand(-.005, .005), dx = ct * u * q.len / 2 - st * j, dy = st * u * q.len / 2 + ct * j, pt = (dx, dy) => { const y = q.y + dy, r0 = H.at(q.a, y), a = q.a + dx / Math.max(.14, r0), r = H.at(a, y) + .014; return new THREE.Vector3(Math.sin(a) * r - H.k.x, y - H.k.y, Math.cos(a) * r - H.k.z); }, w = q.wide * Math.pow(1 - u * u, .7) * (1 + rand(-.25, .25)); this.C.push(pt(dx, dy)); this.D.push([pt(dx - st * w, dy + ct * w), pt(dx + st * w, dy - ct * w)]); }
    const G = this.G = new THREE.BufferGeometry(), E = new Float32Array(n * 3), I = []; for (let i = 0; i < n; i++) { E[i * 3] = -1; E[i * 3 + 1] = 0; E[i * 3 + 2] = 1; if (i < N) for (const k of [0, 1]) { const a = i * 3 + k; I.push(a, a + 1, a + 3, a + 1, a + 4, a + 3); } } this.P = new THREE.BufferAttribute(new Float32Array(n * 9), 3); G.setAttribute('position', this.P); G.setAttribute('e', new THREE.BufferAttribute(E, 1)); G.setIndex(I); this.mat = woundMat(); this.mesh = new THREE.Mesh(G, this.mat); this.mesh.frustumCulled = false; this.mesh.renderOrder = 3; H.bone.add(this.mesh); this.bone = H.bone; this.open(1);
  }
  open(k) { const P = this.P.array; this.C.forEach((c, i) => { const [a, b] = this.D[i], o = i * 9; for (let j = 0; j < 3; j++) { const q = 'xyz'[j]; P[o + j] = lerp(c[q], a[q], k); P[o + 3 + j] = c[q]; P[o + 6 + j] = lerp(c[q], b[q], k); } }); this.P.needsUpdate = true; }
  mid(v) { return v.copy(this.C[this.C.length >> 1]).applyMatrix4(this.bone.matrixWorld); }
  update(dt) {
    const o = this.o; this.t += dt; const t = this.t - o.hold, k = sat(t / o.shut); this.mat.uniforms.uHot.value = lerp(1.25, .5, sat(this.t / o.hold)); if (t > 0) { if (!this.began) { this.began = 1; this.mid(V); this.g.sfx('stone_crack', V, .55); } this.open(Math.max(0, 1 - k * k * (3 - 2 * k))); const n = o.len > .5 ? 3 : 1; for (let i = 0; i < n; i++) if (Math.random() < dt * 40) { const c = pick(this.C); V.copy(c).applyMatrix4(this.bone.matrixWorld); const a = rand(0, TAU), r = rand(.25, .7), y = rand(-.4, .4), L = rand(.18, .34); this.g.fxs.one({ x: V.x + Math.cos(a) * r, y: V.y + y, z: V.z + Math.sin(a) * r, vx: -Math.cos(a) * r / L, vy: -y / L, vz: -Math.sin(a) * r / L, life: L, s0: rand(.03, .09), s1: .02, col: COL.stone, frame: F.shard, drag: 0, vr: rand(-6, 6) }); } } if (k >= 1) { this.dead = true; this.dispose(); this.o.done?.(); }
  }
  dispose() { this.mesh.removeFromParent(); this.G.dispose(); this.mat.dispose(); }
}

// ---- 関守 ----  傷はつくが、すぐにふさがる。持ち場からは離れない
export const GATE = { reach: { kn_cut: [3.2, .01], kn_sweep: [2.9, .06], kn_back: [3.0, .01] }, post: [53.5, GATE_S], hp: 150, limit: 46, floor: 22 };
export class Gate extends Foe {
  static async make(g) { const body = await makeBody({ beast: 'gatekeeper', pal: {}, scale: 2 }); return new Gate(g, body); }
  constructor(g, body) {
    const m = { id: 'gate', name: '関守', level: R.monster('boss_gate').level, maxHp: GATE.hp, atk: 40, def: 6, matk: 20, mdef: 6, spd: 14, resist: null, boss: true, drops: {} };
    super(g, { radius: 1.05, walk: 1.2, run: 2.6, weight: .97, voice: 'mon_brute', turn: 3.2, keep: 3.4, attacks: [M('kn_cut', 4.4, 120, 1, 2.2, [0, 4.4], { wind: .85 }), M('kn_sweep', 4.6, 190, 1.05, 4.2, [0, 4.4], { wind: 1.05, heavy: 1 }), S('gk_smash', 2.3, 3.3, 1.35, 5, [0, 6.4], { wind: 1.15 })] }, m, body);
    this.bid = 'gate'; this.brkMax = 1e9; this.noReward = true; this.wounds = []; this.closed = 0; this.H = hull(body); this.hp = this.maxHp = GATE.hp; this.aggro = 0; this.calm = 0;
  }
  farOf(act) { return GATE.reach[act]; }
  // 主人公の守りに合わせて、ふつうの一撃で体力の三割を失う強さにする。どの職業で始めても、同じくらいの長さで負けるように
  weigh(h) { const f = a => R.bossBlow(a, h.st.def, () => .5) * this.g.diff.bdmg; let a = 1, b = 4000; for (let i = 0; i < 40; i++) { const c = (a + b) / 2; if (f(c) < h.maxHp * .3) a = c; else b = c; } this.st.atk = a; }
  hurt(a, n, h, crit) { super.hurt(a, n, h, crit); if (this.hp < this.maxHp * .12) this.hp = this.maxHp * .12; const big = h.heavy || crit || n > this.maxHp * .07; const y = a ? wrapPi(this.to(a) - this.yaw) : 0; this.cut({ a: clamp(y, -1.1, 1.1) + rand(-.35, .35), y: rand(1.02, 1.42), tilt: rand(.35, 1.1) * (Math.random() < .5 ? -1 : 1), len: big ? rand(.36, .46) : rand(.22, .32), wide: big ? .05 : .034 }); this.healT = Math.max(this.healT || 0, .8); }
  cut(o = {}) { if (!this.H) return null; if (this.wounds.length > 5) { const w = this.wounds.shift(); w.dispose(); } const w = new Wound(this.g, this.body, this.H, { ...o, done: () => { this.closed++; o.done?.(); } }); this.wounds.push(w); this.body.group.updateMatrixWorld(true); w.mid(V); this.g.fxs.burst(o.len > .5 ? 26 : 8, V.x, V.y, V.z, { col: [COL.stone, COL.dust], frame: [F.shard], v0: 1.5, v1: 5, dy: 1.5, l0: .3, l1: .8, s0: .03, s1: .1, grav: 9, vr: 8 }); return w; }
  think(dt) {
    super.think(dt); if (this.healT > 0) this.healT -= dt; else if (this.hp < this.maxHp) this.hp = Math.min(this.maxHp, this.hp + this.maxHp * dt * .55); if (this.g.frozen || this.busy) return;
    // 持ち場: 道のせまい所。相手が下がっても、追いかけては下りない
    const [a, b] = GATE.post, q = locate(this.pos.x, this.pos.z), t = this.target, far = t && locate(t.pos.x, t.pos.z).s < a - 5; const ds = this.wantX * Math.sin(yawAt(q.s)) + this.wantZ * Math.cos(yawAt(q.s)); if (far) { const [x, z] = at(GATE_S); this.walkTo({ x, z }, 1.4, .5); if (t) this.faceTo = this.to(t); this.strafe = true; } else if (q.s < a && ds < 0 || Math.abs(q.w) > half(q.s) - 1.5) { const [x, z] = at(clamp(q.s, a, b), 0), l = Math.hypot(x - this.pos.x, z - this.pos.z) || 1; this.wantX = (x - this.pos.x) / l * 1.2; this.wantZ = (z - this.pos.z) / l * 1.2; }
  }
  update(dt) { super.update(dt); for (const w of this.wounds) w.update(dt); if (this.wounds.some(w => w.dead)) this.wounds = this.wounds.filter(w => !w.dead); }
  // 逃げ場のない一撃: 剣を道に打ちこみ、道はばいっぱいの岩の波を走らせる
  finish(h) {
    const g = this.g, y = this.to(h), T = 1.7, P = this.pos; this.stop(); this.atkT = 9; const len = 22, tl = g.tele('line', P.x, P.y, P.z, y, { width: 13, len, time: T, type: 'phys', by: this }); g.sfx('charge', P);
    const f = this.attack({ act: 'gk_smash', kind: 'slam', radius: 3, at: 3, pow: 0, cd: 9, wind: T, heavy: 1, track: .2 }, h); const hit = () => { tl.end(); g.fxs.quake(1.1); g.sfx('quake', P); for (let i = 0; i < 12; i++) g.later(i * .035, () => { const d = 2 + i * 1.7, x = P.x + Math.sin(y) * d, z = P.z + Math.cos(y) * d, r = 1.4 + i * .3; for (let k = -1; k <= 1; k++) { const X = x + Math.cos(y) * k * r, Z = z - Math.sin(y) * k * r, Y = g.world.floor(X, Z); g.fxs.dust(X, Y, Z, 4, 1.8); g.fxs.burst(5, X, Y + .2, Z, { col: [COL.stone, COL.dust], frame: [F.shard], v0: 2, v1: 6, dy: 4, l0: .4, l1: .9, s0: .06, s1: .2, grav: 11, vr: 7 }); } }); g.later(.12, () => { if (inLine(P.x, P.z, y, len, 9, h)) { h.inv = 0; strike(g, this, h, { raw: h.maxHp * 9, pow: 3, type: 'physical', heavy: 1, sure: 1, kb: 11 }); } }); }; g.later(T, hit); return f;
  }
  dispose() { for (const w of this.wounds) w.dispose(); this.wounds.length = 0; super.dispose(); }
}
// 構えの中の、剣の先の動きを調べる。[時刻, 前, 高さ, 右](体の向きを基準に m)
export function tipPath(body, act, combat = true, step = .02) {
  const G = body.group, p = G.position.clone(), r = G.rotation.y, o = [], par = G.parent; G.position.set(0, 0, 0); G.rotation.y = 0; body.setCombat?.(combat); const c = body.act(act, { fade: 0 }); if (!c) return o; const T = c.d; for (let t = 0; t < T; t += step) { body.update(step, { vx: 0, vz: 0, air: false, ground: null }); G.updateMatrixWorld(true); body.point('tip', V); if (par) G.parent.worldToLocal(V); o.push([body.a ? body.a.t : T, V.z, V.y, -V.x]); } body.stop?.(0); G.position.copy(p); G.rotation.y = r; body.update(.02, {}); return o;
}

// ---- 山道の霧 ----  低く流れる、うすい霧のかたまり
export class Mist {
  constructor(g) { this.g = g; this.t = 0; }
  update(dt) { const g = this.g, X = g.fxs; if ((this.t -= dt) > 0) return; this.t = X.k > .8 ? .22 : .4; const c = g.eng.focus, q = locate(c.x, c.z), s = q.s + rand(-10, 22), w = rand(-1, 1) * (half(s) + 2), [x, z] = at(s, w); if (Math.hypot(x - g.cam.pos.x, z - g.cam.pos.z) < 5) return; const y = g.world.floor(x, z); X.one({ x, y: y + rand(.3, 1.3), z, vx: rand(.15, .5), vy: .03, vz: rand(-.45, -.1), life: rand(5, 8), s0: rand(1.6, 2.6), s1: rand(3.6, 5), col: [.80, .84, .88], frame: pick([F.smoke, F.smoke2, F.soft]), drag: 0, vr: rand(-.12, .12), a: .10 }); }
}
