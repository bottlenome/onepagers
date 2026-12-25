// 野や町の生きもの: 草を食み、歩き、こちらに気づき、走れば逃げる。戦いには加わらず、傷つくこともない。町の猫は、じっとしていると寄ってきて、なでられる
import * as THREE from 'three';
import { Actor } from './actor.js';
import { Detail } from '../gfx/lod.js';
import { Beast, beasts } from '../anim/beast.js';
import { LIFE, HERDS, CATS } from '../data/critters.js';
import { TAU, hyp, rand, damp, dampAngle, clamp, sat } from '../core/util.js';

const v1 = new THREE.Vector3(), asleep = g => g.env.hour < 5.3 || g.env.hour > 19.4 || g.env.rain > .5;
const some = L => { let s = Math.random() * L.reduce((a, e) => a + e[3], 0); for (const e of L) if ((s -= e[3]) <= 0) return e; return L[0]; };
// 歩いて行ける所か: 水・段差・壁を見る
const fits = (W, x, z, y, r = .4) => { const f = W.floor(x, z, y + 1.4); if (Math.abs(f - y) > 1.6 || W.water(x, z) > f - .06) return false; v1.set(x, f, z); W.move(v1, r, .02, 0); return hyp(v1.x - x, v1.z - z) < .12; };

export class Critter extends Actor {
  // H: 群れ { x, y, z, R, L }
  constructor(g, kind, H, o = {}) { super(g, new Beast({ beast: kind, scale: o.s || 1, pal: o.pal }), { team: 'wild', hp: 1, weight: .9 }); this.kind = kind; this.K = LIFE[kind]; this.H = H; this.cat = o.cat; this.tame = !!(o.tame || o.cat); this.untouch = true; this.turn = kind === 'hen' || kind === 'gull' ? 8 : 4.5; this.mood = 'stay'; this.T = rand(0, 3); this.doing = null; this.cryT = this.K.cry ? rand(3, 30) : 1e9; this.still = 0; this.saw = 0; this.met = 0; }
  // 次のしぐさ。one: くり返さない動作は、間をおいて続ける
  do(n, T) { this.doing = n; this.T = T; if (n) this.body.act(n, { fade: .45 }); else this.body.stop(.4); }
  go(x, z, mood = 'walk', T = 14) { this.goal = [x, z]; this.mood = mood; this.T = T; this.stuck = 0; if (this.doing) this.do(null, T); }
  next() {
    const H = this.H, K = this.K, p = this.pos, far = hyp(p.x - H.x, p.z - H.z); this.mood = 'stay';
    if (this.g.director?.S?.on) { const [n, a, b] = some(K.day); return this.do(n, rand(a, b)); }      // 場面のあいだは、歩きださない
    if (far > H.R + .6 || (!asleep(this.g) && Math.random() < .4)) for (let i = 0; i < 10; i++) { const a = rand(0, TAU), home = far > H.R, d = home ? Math.sqrt(Math.random()) * H.R * .7 : rand(.5, 1) * K.step, x = (home ? H.x : p.x) + Math.sin(a) * d, z = (home ? H.z : p.z) + Math.cos(a) * d; if (hyp(x - H.x, z - H.z) < H.R && hyp(x - p.x, z - p.z) > .5 && fits(this.g.world, x, z, p.y, this.r)) { this.haste = far > H.R + 3 ? 2.6 : 1; return this.go(x, z, 'walk', hyp(x - p.x, z - p.z) / (K.walk * this.haste) + 3); } }
    if (asleep(this.g) && K.night) return this.do(K.night, rand(20, 50)); const [n, a, b] = some(K.day); this.do(n, rand(a, b));
  }
  flee(t) {
    const K = this.K, p = this.pos, H = this.H, a0 = Math.atan2(p.x - t.pos.x, p.z - t.pos.z); if (K.fly) return this.up(); let best, bs = -1e9;
    for (let i = -4; i <= 4; i++) { const a = a0 + i * .34, x = p.x + Math.sin(a) * K.far, z = p.z + Math.cos(a) * K.far, s = -Math.abs(i) * .4 - Math.max(0, hyp(x - H.x, z - H.z) - H.R - K.far * 1.3) * .4 - (fits(this.g.world, x, z, p.y, this.r) ? 0 : 5) + Math.random() * .5; if (s > bs) { bs = s; best = [x, z]; } }
    this.go(best[0], best[1], 'flee', K.far / K.run + rand(.2, .7)); this.from = t; if (Math.random() < .4) this.cry();
  }
  cry() { const c = this.K.cry; if (!c) return; this.cryT = rand(c[1], c[2]); if (this.g.camDist(this.pos) < 34) this.g.sfx(c[0], this.pos, c[3] * rand(.75, 1)); }
  up() { if (this.wing) return; const p = this.pos, a = this.yaw + rand(-1, 1); this.wing = new Wing(this.g, p.x, p.y + .1, p.z, { x: this.H.x + Math.sin(a) * 9, y: this.H.y + rand(6, 10), z: this.H.z + Math.cos(a) * 9, r: rand(9, 15), yaw: this.yaw, kick: 1 }); this.body.group.visible = false; this.T = rand(14, 26); this.mood = 'air'; this.cry(); if (this.g.camDist(p) < 30) this.g.sfx('wing', p, .22); }
  update(dt) {
    if (this.wing) {      // 空にいるあいだ
      const w = this.wing, g = this.g, h = g.hero; this.T -= dt; w.update(dt); if (this.T <= 0 && !w.land) { const q = this.spot(); if (!q || (h && hyp(h.pos.x - q.x, h.pos.z - q.z) < 9) || g.battle.on) { this.T = 4; return; } w.land = q; }
      if (w.down) { this.place(w.land.x, w.land.z, w.yaw, w.land.y + .2); this.body.plantAll({}); this.body.group.visible = true; w.dispose(); this.wing = null; this.mood = 'stay'; this.do(null, rand(1, 3)); } else this.pos.copy(w.pos); return;
    }
    super.update(dt);
  }
  spot() { const H = this.H; for (let i = 0; i < 12; i++) { const a = rand(0, TAU), d = Math.sqrt(Math.random()) * H.R, x = H.x + Math.sin(a) * d, z = H.z + Math.cos(a) * d; if (fits(this.g.world, x, z, H.y, this.r)) return { x, y: this.g.world.floor(x, z, H.y + 1.4), z }; } return null; }
  think(dt) {
    const g = this.g, K = this.K, p = this.pos, h = g.hero, d = h ? hyp(h.pos.x - p.x, h.pos.z - p.z) : 99, v = h ? hyp(h.vx, h.vz) : 0, fight = g.battle.on || !!h?.move?.atk, sleepy = this.doing === 'sleep' || this.doing === 'rest'; this.wantX = this.wantZ = 0; this.faceTo = undefined; this.T -= dt; this.saw -= dt;
    this.body.lookPos = this.mood !== 'flee' && !sleepy && d < K.see * (this.met ? 1.4 : 1) ? h.lookPoint : null;
    // おどろく
    if (this.mood !== 'flee' && this.mood !== 'pet') { let t = null; const R = (v > (this.cat ? 6.6 : 3.4) ? K.shy[0] : v > .4 ? K.shy[1] : K.shy[1] * .4) * (this.tame && !this.cat ? .35 : 1); if (d < (fight ? K.shy[0] * 1.5 : R)) t = h; else if (g.battle.on) for (const f of g.foes) if (!f.dead && this.dist(f) < K.shy[0]) { t = f; break; } if (t) return this.flee(t); }
    // 気づいて、顔を上げる
    if (this.mood === 'stay' && d < K.see && this.saw <= 0 && this.doing === 'graze') { this.saw = rand(12, 26); this.do(null, rand(1.4, 3)); }
    if ((this.cryT -= dt) <= 0) { this.cry(); if (!sleepy && this.mood === 'stay' && this.body.acts.includes('taunt') && !this.cat) this.do('taunt', 1.6); }
    if (this.cat && this.friend(dt, h, d, v, fight)) return;
    if (this.mood === 'stay') { if (this.T <= 0) this.next(); else if (this.doing && !this.body.a) { this.gap = (this.gap || 0) + dt; if (this.gap > .5) { this.gap = 0; this.body.act(this.doing, { fade: .25 }); } } return; }
    const [x, z] = this.goal, dx = x - p.x, dz = z - p.z, l = hyp(dx, dz), run = this.mood === 'flee'; this.stuck = this.hitWall ? this.stuck + dt : 0;
    if (l < (run ? .8 : .3) || this.T <= 0 || this.stuck > .8) { if (run) { this.mood = 'stay'; this.do(null, rand(1.5, 4)); if (this.from && !this.from.gone) this.yaw0 = this.to(this.from); } else this.next(); return; }
    const s = run ? K.run : K.walk * (this.haste || 1); this.wantX = dx / l * s; this.wantZ = dz / l * s;
  }
  // 猫: じっとしている人のそばへ来て、座る
  friend(dt, h, d, v, fight) {
    const p = this.pos;
    if (this.mood === 'pet') { if (!this.nap) this.faceTo = this.to(h) + .5; if (this.T <= 0 || h.move?.act !== 'pet') { this.mood = 'stay'; this.met = 1; if (this.nap) this.T = rand(8, 20); else this.do('sit', rand(4, 9)); } return true; }
    this.still = v < .3 && !fight && d < 7 && !this.g.director?.S?.on ? this.still + dt : 0;
    if (this.mood === 'stay' && this.doing !== 'sleep' && this.still > (this.met ? .6 : 2.4) && d > 1.15 && d < (this.met ? 7 : 4.5)) { const k = .86 / d; this.go(h.pos.x + (p.x - h.pos.x) * k, h.pos.z + (p.z - h.pos.z) * k, 'come', d / this.K.walk + 2); return true; }
    if (this.mood === 'come') { if (d < 1.05 || this.T <= 0 || this.stuck > .8 || v > 1) { this.mood = 'stay'; this.do('taunt', 1.3); if (d < 2) this.g.sfx('meow', p, .5); this.after = 'sit'; return true; } this.stuck = this.hitWall ? this.stuck + dt : 0; this.goal = [h.pos.x, h.pos.z]; const dx = h.pos.x - p.x, dz = h.pos.z - p.z; this.wantX = dx / d * this.K.walk * 1.5; this.wantZ = dz / d * this.K.walk * 1.5; return true; }
    if (this.after && this.T <= 0) { this.do(this.after, rand(6, 12)); this.after = null; return true; } if (this.mood === 'stay' && d < 2.2 && this.doing === 'sit') this.faceTo = this.to(h); return false;
  }
  petted() { this.nap = this.doing === 'sleep'; this.mood = 'pet'; this.T = 3.1; this.after = null; if (!this.nap && this.doing !== 'sit') { this.do('sit', 3.1); } }
  idle(dt) { if (this.wing) this.wing.idle(dt); else this.body.update(dt, { vx: 0, vz: 0, air: false, wind: this.g.windVec }); }
  dispose() { this.wing?.dispose(); super.dispose(); }
}

// 空のかもめ。輪をえがいて舞う。land に地面の一点を入れると、そこへ降りる
export class Wing {
  constructor(g, x, y, z, o) { this.g = g; this.o = o; this.K = LIFE.gull_fly; this.body = new Beast({ beast: 'gull_fly', scale: o.s || 1 }); const G = this.body.group; this.pos = G.position; this.pos.set(x, y, z); this.yaw = o.yaw ?? rand(0, TAU); G.rotation.order = 'YXZ'; this.a = Math.atan2(x - o.x, z - o.z); this.dir = o.dir || (Math.random() < .5 ? 1 : -1); this.sp = o.kick ? 1.2 : 6.4; this.vy = o.kick ? 2.4 : 0; this.t = rand(0, 9); this.cryT = rand(3, 24); this.detail = new Detail(this.body); g.actors.add(G); this.r = .3; this.h = .3; }
  update(dt) {
    const o = this.o, p = this.pos, G = this.body.group, g = this.g; this.t += dt; let tx, ty, tz, sp = 6.4;
    if (this.land) { tx = this.land.x; ty = this.land.y + .12; tz = this.land.z; const l = hyp(tx - p.x, tz - p.z); sp = clamp(l * .9, .7, 6); ty += Math.min(6, l * .30); if (l < .35 && p.y - this.land.y < .5) { this.down = true; return; } }
    else { this.a += this.dir * dt * 6.4 / o.r; const q = this.a + this.dir * .5; tx = o.x + Math.sin(q) * o.r; tz = o.z + Math.cos(q) * o.r; ty = o.y + Math.sin(this.t * .31) * 1.6; }
    this.sp = damp(this.sp, sp, 1.6, dt); this.yaw = dampAngle(this.yaw, Math.atan2(tx - p.x, tz - p.z), this.land ? 3.4 : 1.7, dt); this.vy = damp(this.vy, clamp((ty - p.y) * .8, -2.6, 2.6), 2, dt); p.x += Math.sin(this.yaw) * this.sp * dt; p.z += Math.cos(this.yaw) * this.sp * dt; p.y += this.vy * dt;
    G.rotation.y = this.yaw; G.rotation.x = damp(G.rotation.x, clamp(-this.vy * .13, -.5, .4), 4, dt); if ((this.cryT -= dt) <= 0) { const c = this.K.cry; this.cryT = rand(c[1], c[2]); if (g.camDist(p) < 60 && !asleep(g)) g.sfx(c[0], p, c[3]); }
    const far = g.camDist(p); this.body.lod = far > 40 ? 2 : far > 20 ? 1 : 0; this.detail.set(far); this.acc = (this.acc || 0) + dt; if (this.acc >= (far > 70 ? .1 : far > 40 ? .05 : 0)) { this.body.update(this.acc, { vx: 0, vz: 0, air: true, wind: g.windVec }); this.acc = 0; }
  }
  idle(dt) { this.body.update(dt, { vx: 0, vz: 0, air: true, wind: this.g.windVec }); }
  dispose() { this.gone = true; this.detail.dispose(); this.body.dispose(); }
}

// 近くの群れだけを用意して、離れたら片づける
export class Critters {
  constructor(g, D) { this.g = g; this.D = D; this.L = []; this.t = 0; g.critters = this; this.H = HERDS.map(([kind, x, z, R, n, o]) => ({ kind, x, z, R, n, o })); for (const id in CATS) { const [, , , [site, at, r, f, R], pal] = CATS[id]; this.H.push({ kind: 'cat', cat: id, site, at, r, f, R, n: 1, o: { pal } }); } }
  get near() { return this.g.eng.q?.parts <= 500 ? 44 : 70; }
  update(dt) {
    const g = this.g, W = g.world, D = this.D, h = g.hero; if (!h || !D.st) return; if ((this.t -= dt) <= 0) { this.t = .5; this.stream(); }
    for (let i = 0; i < this.L.length; i++) { const a = this.L[i]; if (a.gone) { this.L.splice(i--, 1); continue; } g.floorY = a.pos.y; a.update(dt); }
    this.manners();
    for (const H of this.H) if (H.L) for (let i = 0; i < H.L.length; i++) for (let j = i + 1; j < H.L.length; j++) { const a = H.L[i], b = H.L[j]; if (a.wing || b.wing || !a.mood || !b.mood) continue; const dx = b.pos.x - a.pos.x, dz = b.pos.z - a.pos.z, l = hyp(dx, dz) || .01, k = (a.r + b.r) * 1.15 - l; if (k > 0) { const s = k * Math.min(1, dt * 5) / l * .5; W.move(a.pos, a.r, -dx * s, -dz * s); W.move(b.pos, b.r, dx * s, dz * s); } }
  }
  // 場面の行儀: 画の手前をふさぐ子と、人に重なっている子は、その画のあいだだけ隠れる。画が変わるたびに見なおす
  manners() {
    const g = this.g, s = this.D.S?.on ? g.cam.shot : null; if (s === this.sh0 && !this.fresh) return; this.sh0 = s; this.fresh = 0; const C = s?.pos, L = s?.look;
    for (const a of this.L) {
      const w = a.wing || a, p = w.pos; let bad = false; if (s) { const vx = L.x - C.x, vz = L.z - C.z, t = ((p.x - C.x) * vx + (p.z - C.z) * vz) / (vx * vx + vz * vz + .01), y = C.y + (L.y - C.y) * t, d = Math.hypot(Math.max(0, hyp(p.x - C.x - vx * t, p.z - C.z - vz * t) - w.r), y - clamp(y, p.y, p.y + (w.h || .5))); bad = t > -.1 && t < 1.05 && d < .15 + .2 * t * hyp(vx, vz) || !a.wing && [...g.party, ...g.npcs].some(q => !q.gone && hyp(q.pos.x - p.x, q.pos.z - p.z) < w.r + .2); }
      if (bad !== !!w.hid) { w.hid = bad; w.body.group.visible = !bad; }
    }
  }
  // 群れのいる所。猫は町の印から
  locate(H) { const W = this.g.world; if (H.y !== undefined) return true; if (H.cat) { const q = W.sites?.ready && W.spot(H.site, H.at); if (!q || q.miss) return false; const s = Math.sin(q.yaw), c = Math.cos(q.yaw); H.x = q.x + s * H.f + c * H.r; H.z = q.z + c * H.f - s * H.r; H.y = W.floor(H.x, H.z, q.y + 1); return true; } H.y = W.floor(H.x, H.z); return true; }
  stream() {
    const g = this.g, W = g.world, h = g.hero, D = this.D, off = W.inner || D.step?.id === 'c0' || D.moving; const N = this.near;
    for (const H of this.H) { if (H.x === undefined && !(H.cat && !W.inner && D.site === H.site && this.locate(H))) continue; const d = hyp(h.pos.x - H.x, h.pos.z - H.z); if (H.on) { if (W.inner || d > N * 1.3 + 12 || (H.y !== undefined && W.blankAt(H.x, H.y, H.z) > .5)) this.clear(H); } else if (!off && d < N && this.locate(H) && !(W.blankAt(H.x, H.y, H.z) > .1)) this.make(H); }
  }
  async make(H) {
    const g = this.g, W = g.world, o = H.o || {}, q = {}; H.on = q; H.L = []; await beasts.need([LIFE[H.kind].fly || H.kind]); if (H.on !== q) return; if (!beasts.has(LIFE[H.kind].fly || H.kind)) { setTimeout(() => { if (H.on === q) this.clear(H); }, 8e3); return; } const n = this.near < 60 ? Math.ceil(H.n * .6) : H.n;
    if (o.air) { for (let i = 0; i < n; i++) { const r = o.air[1] * rand(.6, 1.2), a = rand(0, TAU), y = Math.max(H.y, 0) + o.air[0] + rand(-3, 4), w = new Wing(g, H.x + Math.sin(a) * r, y, H.z + Math.cos(a) * r, { x: H.x + rand(-6, 6), y, z: H.z + rand(-6, 6), r, dir: i % 3 ? 1 : -1 }); H.L.push(w); this.L.push(w); } return; }
    for (let i = 0; i < n; i++) { const a = new Critter(g, H.kind, H, { s: o.s?.[i], tame: o.tame, cat: H.cat, pal: o.pal }); if (H.cat) a.met = this.D.st.cats?.[H.cat] ? 1 : 0; const p = i || !H.cat ? a.spot() : null; a.place(p?.x ?? H.x, p?.z ?? H.z, rand(0, TAU), p?.y ?? H.y); a.T = 0; g.actors.add(a.body.group); H.L.push(a); this.L.push(a); } this.fresh = 1;
  }
  clear(H) { for (const a of H.L || []) { a.dispose(); const i = this.L.indexOf(a); if (i >= 0) this.L.splice(i, 1); } H.L = null; H.on = null; }
  reset() { for (const H of this.H) if (H.on) this.clear(H); this.t = 0; }
  // なでられる猫
  cat(h) { let b = null, bs = 1.5; for (const a of this.L) if (a.cat && a.mood !== 'pet' && a.mood !== 'flee') { const d = hyp(a.pos.x - h.pos.x, a.pos.z - h.pos.z); if (d < bs && Math.abs(a.pos.y - h.pos.y) < 1 && h.off(a) < 1.5) { bs = d; b = a; } } return b; }
}
