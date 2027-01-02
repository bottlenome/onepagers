// 台本の絵: ゲームの人・場所・カメラをそのまま使い、場面のひと組(動きと台詞)ごとに一枚ずつ撮る。shoot.mjs がこれを組み立て、ブラウザの中で動かす
import * as THREE from 'three';
import { Game } from '../../../src/game/game.js';
import { Director } from '../../../src/story/director.js';
import { UI } from '../../../src/ui/ui.js';
import { AudioMan } from '../../../src/audio/audio.js';
import { lib } from '../../../src/anim/person.js';
import { warm } from '../../../src/gfx/warm.js';
import { Look } from '../../../src/gfx/materials.js';
import { Opening, shape, rocks } from '../../../src/story/opening.js';
import { Cart, Gate } from '../../../src/story/opening-kit.js';
import { Prop } from '../../../src/game/props.js';
import { Interior } from '../../../src/world/site.js';
import { at as road, yawAt } from '../../../src/world/pass.js';
import { CAST, TOONS, heroSpec } from '../../../src/data/cast.js';
import { INNER } from '../../../src/world/places.js';
import { COL, F } from '../../../src/gfx/fx.js';
import * as R from '../../../src/game/rules.js';
import { PEOPLE, heroAs } from './people.js';
import { ROOMS } from './rooms.js';
import { SCENES } from './scenes.js';

const BASE = new URL('/assets/', location.href).href, RAD = Math.PI / 180, V3 = (x, y, z) => new THREE.Vector3(x, y, z), hexL = h => new THREE.Color(h).toArray();
let g, D, S, O, E0 = [];
async function boot() {
  TOONS.on = 1; const cv = document.querySelector('#cv'), audio = new AudioMan(BASE + 'audio/', { max: 1 }); for (const k of ['bgm', 'se', 'amb']) audio.v[k] = 0;
  g = new Game(cv, { quality: 'medium', audio }); g.auto = true; g.eng.resize(innerWidth, innerHeight, 1); const kit = warm(g.eng); await lib.init(BASE + 'models/'); await g.world.load(BASE, () => {}, shape); rocks(g.eng.flora, (x, z) => g.world.floor(x, z));
  const ui = new UI(document.querySelector('#ui'), g, audio); D = new Director(g, ui); S = D.S; await Promise.all([kit, warm(g.eng, 1)]); O = new Opening(ui); await O.open(); await O.ready; S.on = true; S.autoCam = false; g.frozen = g.noAggro = true; g.input.ctx = 'cut'; D.update = () => {}; g.env.frozen = true;
}
const step = (n, dt = 1 / 30) => { for (let i = 0; i < n; i++) try { g.tick(dt); } catch (e) { if (E0.length < 6) E0.push(String(e.stack || e).slice(0, 400)); } };

// ---- 部屋(ゲームにまだない家や城の一室)。板を組んだだけの、仮の部屋 ----
const rockGeo = () => { const b = new THREE.IcosahedronGeometry(.5, 1), q = b.attributes.position; for (let i = 0; i < q.count; i++) { const x = q.getX(i), y = q.getY(i), z = q.getZ(i), h = Math.sin(x * 91.7 + y * 47.3 + z * 73.1) * 43.7, k = .84 + .3 * (h - Math.floor(h)); q.setXYZ(i, x * k, y * k, z * k); } b.computeVertexNormals(); return b; };
const boxGeo = kind => {
  const b0 = kind === 1 ? new THREE.CylinderGeometry(.5, .5, 1, 20) : kind === 2 ? rockGeo() : kind === 3 ? new THREE.ConeGeometry(.5, 1, 5) : new THREE.BoxGeometry(1, 1, 1), b = b0.index ? b0.toNonIndexed() : b0, q = lib.prop('chest').attributes, n = b.attributes.position.count, like = (a, v) => { const A = new a.array.constructor(n * 4); for (let i = 0; i < n; i++) A.set(v, i * 4); return new THREE.BufferAttribute(A, 4, a.normalized); };
  const one = q.aCol.normalized ? (q.aCol.array instanceof Uint8Array ? 255 : 1) : 1, o = new THREE.BufferGeometry(); o.setAttribute('position', b.attributes.position); o.setAttribute('normal', b.attributes.normal); o.setAttribute('aCol', like(q.aCol, [one * .82, one * .82, one * .82, one])); o.setAttribute('aMat', like(q.aMat, [0, 0, 0, 1])); return o;
};
const GEO = [], geo = k => GEO[k] ||= boxGeo(k), LK = new Map(), look = c => { if (!LK.has(c)) { const k = new Look({ main: c }, { outline: .0018, double: 1 }); LK.set(c, [k.material(false), k.material(true)]); } return LK.get(c); };
const solid = (kind, c) => { const o = new THREE.Group(); look(c).forEach((m, i) => { const e = new THREE.Mesh(geo(kind), m); if (!i) e.layers.enable(1); o.add(e); }); return o; };
function room(id) {
  const P = ROOMS[id], grp = new THREE.Group(), I = Object.create(Interior.prototype);
  for (const [x, y, z, w, h, d, c, ry = 0, rx = 0, kind = 0] of P.box) { const o = solid(kind, c); o.scale.set(w, h, d); o.position.set(x, y + h / 2, z); o.rotation.set(rx * RAD, ry * RAD, 0); grp.add(o); }
  const [X, Z] = P.half; Object.assign(I, { id, group: grp, spots: {}, rooms: [], chests: [], ores: [], flowers: [], chunks: [], json: {}, air: { up: '#cfc0b0', dn: '#8a7060', amb: .26, body: 1.9, fog: '#3a3038', d: .004, max: .5, key: '#ffe9c8', keyk: .5, keyd: [.3, .85, .4], shadow: .6, sky: '#a9cdf0', far: 120, ...(P.air || {}) },
    floor: () => 0, ceil: () => 9, dist: () => 1, collide: () => false, update() {}, lights: () => P.light || [], ray: (a, b) => { let t = 1; for (const [p, q, L] of [[a.x, b.x, X], [a.z, b.z, Z]]) if (Math.abs(q) > L) t = Math.min(t, (Math.sign(q) * L - p) / (q - p)); return Math.max(.05, t); } });
  grp.updateMatrixWorld(true); INNER[id] ||= { name: id, gate: 'castle', music: 'castle', area: null }; g.world.cache.set(id, I);
}

// ---- 場面のあいだ、使う道具。位置は [右, 前](m)、向きは場面の前を 0 とした度(90 で右、180 で手前)。カメラは [右, 高さ, 前] ----
class Set_ {
  constructor() { this.P = new Map(); this.props = []; this.foes = []; this.extra = []; }
  async open(sc) {
    this.sc = sc; const W = g.world; W.airLock = false; O.show(O.carrier, false); O.gate.body.group.visible = false; g.weather && (g.weather.to = 0);
    const [a, b, dr = 0, df = 0, dy = 0] = sc.at; this.pass = a === 'pass'; if (this.pass) { W.leave(); W.sites?.ready?.('bridge1'); this.F = null; const [x, z] = road(b, 0); this.o = { x, z, y: W.floor(x, z), yaw: yawAt(b) }; O.air(sc.fog ?? 1); } else {
      if (ROOMS[a]) { if (!W.cache.has(a)) room(a); await W.enter(a); this.o = { x: 0, y: 0, z: 0, yaw: Math.PI }; } else if (INNER[a]) { await W.enter(a); } else W.leave();
      if (!ROOMS[a]) { const q = Array.isArray(b) ? { x: b[0], z: b[1], y: W.floor(b[0], b[1], b[3] ?? 1e4), yaw: (b[2] || 0) * RAD } : W.spot(a, b); this.o = { ...q }; const yaw = q.yaw + dy * RAD; const p = this.w(dr, df); this.o = { x: p.x, z: p.z, y: W.floor(p.x, p.z, q.y + 1.4), yaw }; if (sc.y !== undefined) this.o.y = sc.y; }
    }
    g.env.hour = sc.hour ?? 10; g.env.frozen = true; const h = g.hero; h.place(this.o.x, this.o.z, this.o.yaw, this.o.y); g.eng.focus.copy(h.pos); W.snapAir = true; W.extra = sc.lights ? sc.lights.map(([r, y, f, c, k = 1, range = 9]) => { const p = this.w(r, f), q = hexL(c); return { x: p.x, y: this.o.y + y, z: p.z, r: q[0] * k, g: q[1] * k, b: q[2] * k, range }; }) : []; g.cam.cut({ pos: V3(this.o.x + 4, this.o.y + 3, this.o.z + 4), look: V3(this.o.x, this.o.y + 1, this.o.z), t: 0 });
    if (!W.inner && !this.pass) await Promise.race([W.sites?.ready?.(a) || 0, new Promise(r => setTimeout(r, 9000))]); step(3); this.air_ = sc.air; this.mood();
    for (const k of sc.who || []) await this.need(k);
  }
  mood() { if (this.air_) { g.world.airLock = true; const { tint, ...r } = this.air_; Object.assign(g.env.air, r, tint ? { tint, tintL: hexL(tint) } : {}); } }
  w(r, f) { const { x, z, yaw } = this.o, s = Math.sin(yaw), c = Math.cos(yaw); return { x: x + s * f - c * r, z: z + c * f + s * r }; }
  xyz([r, h, f]) { if (this.pass) { const s = this.sc.at[1] + f, [x, z] = road(s, r), y = g.world.floor(x, z); return V3(x, y + h, z); } const p = this.w(r, f); return V3(p.x, this.o.y + h, p.z); }
  async need(k, spec) {
    if (this.P.has(k)) return this.P.get(k); let a; const d = spec || PEOPLE[k];
    if (k === 'hero') { const job = this.sc.job || 'warrior'; await g.setHero(heroAs(job).p, heroSpec(heroAs(job).p)); a = g.hero; }
    else if (k === 'gate') { a = O.gate; a.body.group.visible = true; if (!g.foes.includes(a)) g.addFoe(a, this.o.x, this.o.z, this.o.yaw, this.o.y); this.foes.push(a); }
    else if (d.boss) { a = await D.sp.boss(d.boss, this.o.x, this.o.z, this.o.yaw, this.o.y); a.mode = 'idle'; this.foes.push(a); }
    else if (d.mob) { a = await D.sp.make(d.mob, d.lv || 1); g.addFoe(a, this.o.x, this.o.z, this.o.yaw, this.o.y); this.foes.push(a); }
    else a = await S.bring(k, null, { spec: typeof d === 'function' ? d() : d, name: k, yaw: 0 }); if (a.untouch !== undefined) { a.o && (a.o.gest = 'nod'); a.think = () => { a.body.lookPos = a.look || null; }; }
    this.tame(a); this.P.set(k, a); a.body.group.visible = false; return a;
  }
  tame(a) { a.scripted = () => { const v = a.runV || 0, y = a.fix?.yaw || 0; a.wantX = Math.sin(y) * v; a.wantZ = Math.cos(y) * v; }; }
  // その場で走らせる(位置は動かさない)
  run(k, v = 5) { this.a(k).runV = v; }
  async job(k, job) { const a = this.P.get(k); const h = heroAs(job, k); if (k === 'hero') { await g.setHero(h.p, heroSpec(h.p)); this.tame(g.hero); this.P.set('hero', g.hero); } else { S.drop(k); this.P.delete(k); await this.need(k, h.spec); } }
  a(k) { const a = this.P.get(k); if (!a) throw new Error('まだ呼んでいない人: ' + k); return a; }
  fl(r, f) { const p = this.w(r, f); return g.world.floor(p.x, p.z); }
  hour(h) { g.env.hour = h; g.env.frozen = true; step(2); this.mood(); }
  // 別の場所へ移る(同じ世界の中だけ)。q: [x, z, 向き(ラジアン)]
  async move(at) { const sc = { ...this.sc, ...at, who: [] }, keep = this.P; this.clearProps(); for (const a of keep.values()) a.body.group.visible = false; await this.open(sc); }
  // 人を置く
  put(k, r, f, yaw = 0, act, face, o = {}) {
    const a = this.a(k), q = this.xyz([r, 0, f]), y = this.pass ? yawAt(this.sc.at[1] + f) : this.o.yaw; if (!this.pass && !ROOMS[this.sc.at[0]] && !o.y) q.y = g.world.floor(q.x, q.z, this.o.y + 1.6); q.y += o.y || 0; a.place(q.x, q.z, y - yaw * RAD, q.y); a.runV = 0; a.vx = a.vz = a.kx = a.kz = 0; a.aimed = 1; a.faceTo = undefined; a.fix = { x: q.x, y: q.y, z: q.z, yaw: y - yaw * RAD }; a.body.group.visible = true; a.look = null; a.body.lookPos = null; a.seat = true;
    if (act !== undefined) this.act(k, act, o); else this.act(k, null); a.body.face = face || 'neutral'; return a;
  }
  // 動き。t があれば、その時刻で止める
  act(k, act, o = {}) {
    const a = this.a(k), b = a.body; b.stop?.(0); b.setCombat?.(!!o.fight); if (b.wp) b.sheath?.(!(o.arm ?? o.fight), true); a.idleAct = null; for (let i = 0; i < 3; i++) b.update(.3, { vx: 0, vz: 0, air: false, ground: null });
    if (!act) return; b.act(act, { fade: 0 }); if (b.a && o.t !== undefined) { b.a.t = o.t; b.a.sp = 0; } else for (let i = 0; i < 4; i++) b.update(.2, { vx: 0, vz: 0, air: false, ground: null });
  }
  face(k, f) { this.a(k).body.face = f; }
  look(k, to) { const a = this.a(k); if (!to) { a.look = null; return; } a.look = Array.isArray(to) ? this.xyz(to) : S.headOf(this.a(to)).clone(); a.body.lookPos = a.look; }
  turn(k, to) { const a = this.a(k), q = Array.isArray(to) ? this.xyz([to[0], 0, to[1]]) : this.a(to).pos, y = Math.atan2(q.x - a.pos.x, q.z - a.pos.z); a.yaw = y; a.fix.yaw = y; a.body.group.rotation.y = y; a.body.heading = y; }
  to(a, b) { this.turn(a, b); this.turn(b, a); this.look(a, b); this.look(b, a); }
  hide(...L) { for (const k of L) this.a(k).body.group.visible = false; }
  only(...L) { for (const [k, a] of this.P) a.body.group.visible = L.includes(k); }
  prop(id, r, h, f, yaw = 0, s = 1, rot) { const q = this.xyz([r, h, f]), p = new Prop(g, id, q.x, q.y, q.z, this.o.yaw - yaw * RAD, s); if (rot) { p.group.rotation.order = 'YXZ'; p.group.rotation.x = rot[0] * RAD; p.group.rotation.z = rot[1] * RAD; } this.props.push(p); return p; }
  // 板。[右, 高さ, 前, 幅, 高さ, 奥, 色, 向き]
  box(r, h, f, w, hh, d, c, yaw = 0, tip = 0, kind = 0) { const o = solid(kind, c), q = this.xyz([r, h + hh / 2, f]); if (!this.pass && !this.sc.room && !ROOMS[this.sc.at[0]]) q.y += g.world.floor(q.x, q.z, this.o.y + 1.6) - this.o.y; o.scale.set(w, hh, d); o.position.copy(q); o.rotation.order = 'YXZ'; o.rotation.set(tip * RAD, this.o.yaw - yaw * RAD, 0); g.actors.add(o); const p = { group: o, dispose: () => o.removeFromParent() }; this.props.push(p); return p; }
  rock(r, h, f, w, hh, d, c = '#5f5a52', yaw = 0) { return this.box(r, h, f, w, hh, d, c, yaw, 0, 2); }
  // 氷のとげ
  spikes(L, c = '#8fc4ee') { L.forEach(([r, f, s], i) => this.box(r, -.05, f, s * .42, s, s * .42, c, i * 50, (i * 37 % 30) - 15, 3)); }
  // 机(皿とコップつき)
  desk(r, f, yaw = 0) { const k = (x, z) => { const a = yaw * RAD; return [r + x * Math.cos(a) + z * Math.sin(a), f - x * Math.sin(a) + z * Math.cos(a)]; }, b = (x, h, z, ...o) => { const [p, q] = k(x, z); return this.box(p, h, q, o[0], o[1], o[2], o[3], yaw, 0, o[4] || 0); }; b(0, .68, 0, 1.9, .06, .8, '#7d5a3e'); b(-.8, 0, 0, .08, .68, .6, '#523a2a'); b(.8, 0, 0, .08, .68, .6, '#523a2a'); for (const x of [-.55, .1, .6]) { b(x, .74, .05, .27, .025, .27, '#ece4d2', 1); b(x, .76, .05, .17, .05, .17, '#a8743a', 1); b(x + .22, .74, .2, .09, .13, .09, '#9a6b45', 1); } }
  // 寝台に寝かせる(f は寝台の真ん中)
  sleep(k, r, f, c = '#a8705a') { this.put(k, r, f + .25, 180, 'lie', 'closed', { y: .6 }); const B = this.a(k).body.rig?.b || {}; for (const n of ['legL', 'legR', 'foreR']) B[n]?.scale.setScalar(.02); this.box(r, .47, f - .3, 1.07, .26, 1.5, c); this.box(r, .7, f - .1, .5, .1, .95, c); }
  // 手に持った紙
  paper(k) { const b = this.a(k).body.rig?.b?.handR; if (!b) return; const o = solid(0, '#efe6cf'); o.scale.set(.17, .22, .012); o.position.set(0, -.1, .06); b.add(o); this.props.push({ dispose: () => o.removeFromParent() }); }
  // かけ布団
  quilt(r, f, c = '#a8705a', h = .5) { this.box(r, h, f, 1.04, .36, 1.15, c); }
  // 岩のようになった腕
  stoneArm(k, c = '#2b2732') { const B = this.a(k).body.rig?.b || {}; for (const [n, L] of [['armL', [[0, .02, .17, .2], [.0, -.1, .17, .2]]], ['foreL', [[0, .0, .19, .2], [0, -.12, .2, .22]]], ['handL', [[0, -.02, .2, .2]]]]) if (B[n]) for (const [x, y, w, h] of L) { const o = solid(2, c); o.scale.set(w, h, w); o.position.set(x, y, 0); B[n].add(o); this.props.push({ dispose: () => o.removeFromParent() }); } }
  clearProps() { for (const p of this.props) p.dispose(); this.props = []; this.cart_ = null; }
  cart(s, dir = 1) { if (!this.cart_) { this.cart_ = new Cart(g, this.sc.at[1] + s); this.props.push(this.cart_); } this.cart_.set(this.sc.at[1] + s, dir); return this.cart_; }
  cartAt(r, f, yaw = 0) { const c = this.cart_ ||= (() => { const c = new Cart(g, 0); this.props.push(c); return c; })(), q = this.xyz([r, 0, f]); q.y = g.world.floor(q.x, q.z, this.o.y + 1.5); c.group.position.copy(q); c.group.rotation.set(0, this.o.yaw - yaw * RAD, 0); c.group.updateMatrixWorld(true); return c; }
  // 荷車に対して人を置く [右, 前] / 荷台に乗せる
  by(k, x, z, back, act, face) { const a = this.a(k), q = this.cart_.to(x, 0, z), y = this.cart_.yaw + (back ? Math.PI : 0); a.place(q.x, q.z, y, g.world.floor(q.x, q.z, this.o.y + 1.6)); a.fix = { x: q.x, y: a.pos.y, z: q.z, yaw: y }; a.body.group.visible = true; a.look = null; this.act(k, act); a.body.face = face || 'neutral'; }
  seat(k, x, z, yaw = 0, act = 'sitg', face, h = .74) { const a = this.a(k), q = this.cart_.to(x, h, z), y = this.cart_.yaw - yaw * RAD; a.place(q.x, q.z, y, q.y); a.fix = { x: q.x, y: q.y, z: q.z, yaw: y }; a.body.group.visible = true; a.look = null; this.act(k, act); a.body.face = face || 'neutral'; }
  // カメラ
  cam(p, l, fov = 38, o = {}) { const P = this.xyz(p), L = this.xyz(l); g.cam.cut({ pos: P, look: L, fov, t: 0, sway: 0, roll: o.roll }); const f = g.eng.pipe.p.dof, d = P.distanceTo(L); f.set(o.dof ?? (d < 3 ? .35 : 0), d, 0); }
  // 顔の寄り。yaw: 人の正面から何度ずらすか
  close(k, yaw = 25, dist = 1.7, h = .05, fov = 32) { const a = this.a(k), H = S.headOf(a), y = a.fix.yaw + yaw * RAD, L = V3(H.x, H.y - .12, H.z); g.cam.cut({ pos: V3(L.x + Math.sin(y) * dist, L.y + h, L.z + Math.cos(y) * dist), look: L, fov, t: 0, sway: 0 }); g.eng.pipe.p.dof.set(.4, dist, 0); }
  // ふたりを横から / b の肩ごしに a を
  pair(a, b, { side = 1, dist = 2.7, lean = .45, fov = 36, h = .02 } = {}) { const A = S.headOf(this.a(a)).clone(), B = S.headOf(this.a(b)).clone(), m = A.clone().add(B).multiplyScalar(.5), d = B.clone().sub(A).setY(0).normalize(), c = m.clone().add(V3(-d.z * side, 0, d.x * side).multiplyScalar(dist)).addScaledVector(d, lean * dist); c.y = m.y + h; m.y -= .3; g.cam.cut({ pos: c, look: m, fov, t: 0, sway: 0 }); g.eng.pipe.p.dof.set(.25, c.distanceTo(m), 0); }
  over(a, b, { side = 1, back = 1.15, off = .62, fov = 36, h = .1 } = {}) { const A = S.headOf(this.a(a)).clone(), B = S.headOf(this.a(b)).clone(), d = B.clone().sub(A).setY(0).normalize(), c = B.clone().addScaledVector(d, back).add(V3(-d.z * side, 0, d.x * side).multiplyScalar(off)); c.y = Math.max(A.y, B.y) + h; const L = A.clone().lerp(B, .1); L.y -= .2; g.cam.cut({ pos: c, look: L, fov, t: 0, sway: 0 }); g.eng.pipe.p.dof.set(.25, c.distanceTo(A), 0); }
  fx(f) { f(g, this); }
  fire(r, h, f, n = 26, s = 1) { const q = this.xyz([r, h, f]); this.T ||= []; this.T.push(() => { for (let i = 0; i < n; i++) g.fxs.one({ x: q.x + (Math.random() - .5) * s, y: q.y + Math.random() * s * .4, z: q.z + (Math.random() - .5) * s, vy: .6 + Math.random() * 1.6 * s, life: .35 + Math.random() * .5, s0: .35 * s, s1: .06, col: Math.random() < .5 ? COL.fire : COL.ember, frame: F.flame, add: 1, vr: 1 }); }); }
  smoke(r, h, f, n = 14, s = 1) { const q = this.xyz([r, h, f]); this.T ||= []; this.T.push(() => { for (let i = 0; i < 3; i++) { const a = Math.random() * 6.3, d = Math.random() * s * .4; g.fxs.dust(q.x + Math.cos(a) * d, q.y + Math.random() * s * .25, q.z + Math.sin(a) * d, Math.max(1, n / 18 | 0), Math.min(2.4, s * .5)); } }); }
  snow(n = 90, R = 7) { this.T ||= []; this.T.push(() => { const c = g.eng.camera, d = new THREE.Vector3(); c.getWorldDirection(d); for (let i = 0; i < n; i++) { const t = 1.5 + Math.random() * R; g.fxs.one({ x: c.position.x + d.x * t + (Math.random() - .5) * t * 1.6, y: c.position.y + d.y * t + (Math.random() - .5) * t, z: c.position.z + d.z * t + (Math.random() - .5) * t * 1.6, vy: -.5, life: 1.2, s0: .022, s1: .022, a: .9, col: [.95, .97, 1], frame: F.dot }); } }); }
  // 光の壁 / 青い光
  wall(r, f, h = 1.3, R = 1.1, c = 'light') { this.T ||= []; this.T.push(() => { for (let i = 0; i < 46; i++) { const a = Math.random() * 6.283, d = Math.random() < .5 ? R : Math.sqrt(Math.random()) * R, q = this.xyz([r + Math.cos(a) * d, h + Math.sin(a) * d, f]); g.fxs.one({ x: q.x, y: q.y, z: q.z, life: .5, s0: .07, s1: .03, a: .8, col: COL[c], frame: Math.random() < .3 ? F.star : F.dot, add: 1 }); } }); }
  glow(r, h, f, c = 'rune', s = 1) { const q = this.xyz([r, h, f]); this.T ||= []; this.T.push(() => { g.fxs.one({ x: q.x, y: q.y, z: q.z, life: .6, s0: .5 * s, s1: .4 * s, a: .5, col: COL[c], frame: F.dot, add: 1 }); for (let i = 0; i < 10; i++) g.fxs.one({ x: q.x + (Math.random() - .5) * s, y: q.y + (Math.random() - .6) * s * 1.6, z: q.z + (Math.random() - .5) * s, vy: .5 + Math.random(), life: .7, s0: .05, s1: .01, col: COL[c], frame: F.dot, add: 1 }); }); }
  burst(r, h, f, col, n = 40, sp = 5) { const q = this.xyz([r, h, f]); this.T ||= []; this.T.push(() => g.fxs.burst(n, q.x, q.y, q.z, { col: col.map(c => COL[c] || c), frame: [F.dot, F.star], add: 1, v0: 1, v1: sp, dy: 1, l0: .3, l1: .8, s0: .04, s1: .12, grav: 3 })); }
  async snap(w = 800, q = .8) {
    g.fxs.clear();
    const pin = () => { for (const a of this.P.values()) if (a.fix && a.body.group.visible) { a.pos.set(a.fix.x, a.fix.y, a.fix.z); if (!a.runV) a.vx = a.vz = 0; a.vy = 0; a.yaw = a.fix.yaw; a.body.blink = 1; a.body.group.position.copy(a.pos); a.body.group.rotation.y = a.yaw; if (a.look) a.body.lookPos = a.look; } }; pin(); const N = [...this.P.values()].some(a => a.runV) ? 20 : 8; for (let i = 0; i < N; i++) { if (i > N - 5) for (const f of this.T || []) f(); step(1, 1 / 20); pin(); } this.T = null;
    g.draw(1 / 30); pin(); g.draw(1 / 30); const cv = g.eng.renderer.domElement, b = await new Promise(r => cv.toBlob(r, 'image/webp', q)); const u = new Uint8Array(await b.arrayBuffer()); let s = ''; for (let i = 0; i < u.length; i += 8192) s += String.fromCharCode(...u.subarray(i, i + 8192)); return btoa(s);
  }
  close_() { this.clearProps(); for (const f of this.foes) { if (f === O.gate) { const i = g.foes.indexOf(f); if (i >= 0) g.foes.splice(i, 1); f.body.group.visible = false; } else g.removeFoe?.(f); } this.foes = []; for (const k of this.P.keys()) if (k !== 'hero' && k !== 'gate') S.drop(k); this.P.clear(); g.world.extra = []; }
}
// 場面ひとつを撮る。L: 台本の行 [{id, k, t}]。[行のid, 絵] を順に渡す
window.__shoot = async (id, L, only) => {
  const sc = SCENES[id]; if (!sc) return { miss: 1 }; const W = new Set_(), bad = []; let n = 0; E0 = []; try {
    await W.open(sc); for (const [key, fn] of Object.entries(sc.shots)) { const l = L.find(x => x.t.replace(/^「/, "").startsWith(key)); if (!l) { bad.push('台本にない: ' + key); continue; } try { await fn(W); if (!only || only.includes(l.id)) { await window.__got(l.id, await W.snap()); n++; } } catch (e) { bad.push(key + ' ' + String(e.stack || e).slice(0, 300)); } }
  } finally { try { W.close_(); } catch (e) { bad.push('片づけ ' + e); } } return { n, bad, err: E0 };
};
boot().then(() => { window.__ready = 1; }).catch(e => { window.__fail = String(e.stack || e); });
