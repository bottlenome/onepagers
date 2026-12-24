// 舞台: 台本を「せりふ・しぐさ・カメラ・間」に直す。画面のない検証でも同じ台本が動く
import * as THREE from 'three';
import { CAST } from '../data/cast.js';
import { Npc } from '../game/npc.js';
import { COL, F } from '../gfx/fx.js';
import { TAU, clamp, sat, lerp, damp, wrapPi, hyp, rand } from '../core/util.js';

const V = new THREE.Vector3(), W = new THREE.Vector3(), idle = function () { this.wantX = this.wantZ = 0; };
export class Stage {
  constructor(g, ui) { this.g = g; this.ui = ui; this.extra = new Map(); this.on = false; this.skip = false; this.autoCam = true; this.side = 1; this.log = []; this.pick = null; }
  get st() { return this.g.state; } get hero() { return this.g.hero; }
  actor(k) { if (!k) return null; if (typeof k === 'object') return k; const g = this.g; return k === 'hero' ? g.hero : this.extra.get(k) || g.ally(k) || g.npcs.find(n => n.key === k) || g.foes.find(f => f.kind === k) || null; }
  nameOf(k) { return k === 'hero' ? this.st.p.name : k === 'player' ? '' : CAST[k]?.name || this.actor(k)?.name || k; }
  // ---- 幕のあけしめ ----
  async run(fn, o = {}) {
    const g = this.g; if (this.on) return; this.on = true; this.skip = false; this.last = null; const inp = g.input; inp.ctx = 'cut'; inp.drain(); inp.unlock?.(); g.frozen = g.noAggro = true; g.hero.lock = null; g.hero.stop?.(); this.ui.scene(true, o); this.hold(); this.autoCam = o.cam !== false; this.prev = null; g.emit('scene', true);
    let r; try { r = await fn(this); } catch (e) { console.error('scene', e); if (g.strict) throw e; }
    this.free(); this.on = false; g.frozen = g.noAggro = !!o.stay; if (g.cam.shot) { if (this.skip || o.cut) { g.cam.shot = null; g.cam.snap(o.yaw ?? g.hero.yaw); } else g.cam.release(o.back ?? .9); } this.ui.scene(false, o); inp.ctx = 'field'; inp.drain(); g.emit('scene', false); return r;
  }
  hold() { for (const a of this.g.party) { a.scripted = idle.bind(a); a.wantX = a.wantZ = 0; a.faceTo = undefined; a.strafe = false; a.body.lookPos = null; } } free() { for (const a of this.g.party) { a.scripted = null; a.faceTo = undefined; a.body.lookPos = null; a.body.talking = 0; if (a.body.a?.c.stay || a.body.a?.c.loop) a.body.stop(); a.body.face = a.key === 'lila' ? 'soft' : 'neutral'; } for (const k of [...this.extra.keys()]) this.drop(k); }
  // ---- 時間 ----
  wait(t) { return new Promise(r => { if (this.skip || t <= 0) return r(); const e = this.g.later(t, r); this.pend = e; }); }
  // ---- 人 ----
  async bring(k, at, o = {}) { const g = this.g; let n = this.extra.get(k) || g.npcs.find(q => q.key === k); const p = this.at(at); if (!n) { const b = await g.makePerson({ ...(o.spec || CAST[k]), ...(o.over || {}) }); n = new Npc(g, b, { key: k, name: o.name || CAST[k]?.name || k, act: o.act, blind: 1, solid: false }); g.npcs.push(n); g.actors.add(b.group); this.extra.set(k, n); } n.scripted = idle.bind(n); if (p) n.place(p.x, p.z, o.yaw ?? p.yaw ?? 0, p.y); if (o.act) n.body.act(o.act); if (o.face) n.body.face = o.face; return n; }
  drop(k) { const n = this.extra.get(k); if (!n) return; this.extra.delete(k); const g = this.g, i = g.npcs.indexOf(n); if (i >= 0) g.npcs.splice(i, 1); n.dispose(); }
  at(p) { if (!p) return null; if (typeof p === 'string') { const a = this.actor(p); return a ? { x: a.pos.x, y: a.pos.y, z: a.pos.z, yaw: a.yaw } : null; } if (Array.isArray(p)) { if (typeof p[0] === 'string') { const s = this.g.world.spot(p[0], p[1]); if (!s) return null; if (p[2] || p[3]) { const S = Math.sin(s.yaw), C = Math.cos(s.yaw), r = p[2] || 0, f = p[3] || 0; const x = s.x + S * f - C * r, z = s.z + C * f + S * r; return { x, z, y: this.g.world.floor(x, z, s.y + 1), yaw: s.yaw }; } return s; } return { x: p[0], z: p[1], y: this.g.world.floor(p[0], p[1], p[3] ?? 1e4), yaw: p[2] || 0 }; } if (p.pos) return { x: p.pos.x, y: p.pos.y, z: p.pos.z, yaw: p.yaw }; return p; }
  place(k, p, yaw) { const a = this.actor(k), q = this.at(p); if (a && q) a.place(q.x, q.z, yaw ?? q.yaw, q.y); return a; }
  // 一行を場所のまわりに並べる
  party(p, o = {}) { const q = this.at(p), g = this.g, yaw = o.yaw ?? q.yaw; const S = Math.sin(yaw), C = Math.cos(yaw), L = { hero: [0, 0], lila: [-1.15, -.35], bartolo: [1.5, -.7], nerine: [-2.3, -.9], ...(o.slot || {}) }; for (const a of g.party) { const k = a.isHero ? 'hero' : a.key, [r, f] = L[k] || [0, -2]; const x = q.x + S * f - C * r, z = q.z + C * f + S * r; a.place(x, z, yaw, g.world.floor(x, z, q.y + 1)); } }
  face(k, to, o = {}) { const a = this.actor(k); if (!a) return; const q = typeof to === 'number' ? null : this.at(to), yaw = q ? Math.atan2(q.x - a.pos.x, q.z - a.pos.z) : to; if (this.skip || o.now) { a.yaw = yaw; a.faceTo = undefined; a.body.group.rotation.y = yaw; } else a.faceTo = yaw; a.turn = o.turn || 7; }
  look(k, to) { const a = this.actor(k), b = this.actor(to); if (!a) return; if (!to) { a.body.lookPos = null; a.look = null; return; } const p = new THREE.Vector3(); a.look = p; a.body.lookPos = p; const f = () => { if (a.look !== p || a.gone) return; if (b) p.set(b.pos.x, b.pos.y + b.h * .92, b.pos.z); else { const q = this.at(to); p.set(q.x, q.y + 1.5, q.z); } a.body.lookPos = p; if (b && this.on) this.g.later(.05, f); }; f(); }
  act(k, c, o) { const a = this.actor(k); if (!a) return; if (!c) a.body.stop?.(); else a.body.act(c, o); } expr(k, f) { const a = this.actor(k); if (a) a.body.face = f; }
  // 歩く。t秒を越えたら置き直す
  walk(k, to, o = {}) {
    const a = this.actor(k), q = this.at(to); if (!a || !q) return Promise.resolve(); if (this.skip) { a.place(q.x, q.z, o.yaw ?? q.yaw ?? a.yaw, q.y); return Promise.resolve(); } const v = o.speed || 1.5; const L = hyp(q.x - a.pos.x, q.z - a.pos.z), T = L / v + 2.5, t0 = this.g.time; if (a.body.a?.c.stay || a.body.a?.c.loop) a.body.stop();
    return new Promise(res => { const done = () => { a.wantX = a.wantZ = 0; a.scripted = idle.bind(a); if (o.yaw !== undefined) a.faceTo = o.yaw; res(); }; a.faceTo = undefined; a.scripted = dt => { const dx = q.x - a.pos.x, dz = q.z - a.pos.z, l = hyp(dx, dz); if (l < (o.near || .18) || this.skip) { if (this.skip) a.place(q.x, q.z, o.yaw ?? q.yaw ?? a.yaw, q.y); return done(); } if (this.g.time - t0 > T) { a.place(q.x, q.z, o.yaw ?? a.yaw, q.y); return done(); } const s = Math.min(v, l * 3 + .4); a.wantX = dx / l * s; a.wantZ = dz / l * s; }; });
  }
  // ---- カメラ ----
  // 人から見た位置(前, 高さ, 右)
  v(k, f = 0, h = 1, r = 0) { const a = this.actor(k), S = Math.sin(a.yaw), C = Math.cos(a.yaw); return new THREE.Vector3(a.pos.x + S * f - C * r, a.pos.y + h, a.pos.z + C * f + S * r); }
  shot(pos, look, o = {}) { const g = this.g, W0 = g.world; const f = W0.ray({ x: look.x, y: look.y, z: look.z }, pos, .18); if (f < .999 && !o.free) { pos.x = lerp(look.x, pos.x, Math.max(.2, f - .04)); pos.y = lerp(look.y, pos.y, Math.max(.2, f - .04)); pos.z = lerp(look.z, pos.z, Math.max(.2, f - .04)); } const gy = W0.floor(pos.x, pos.z, pos.y + .5) + .3; if (pos.y < gy) pos.y = gy; g.cam.cut({ pos, look, fov: o.fov || 36, t: this.skip ? 0 : o.t || 0, sway: o.sway ?? .015, tick: o.tick, roll: o.roll }); this.prev = o; const p = g.eng.pipe.p.dof; const d = Math.hypot(pos.x - look.x, pos.y - look.y, pos.z - look.z); p.set(o.dof ?? (d < 5 ? .5 : 0), d, 0); return pos; }
  // 顔: k を yaw(正面からの角度)で
  close(k, o = {}) { const a = this.actor(k); if (!a) return; const h = (a.h || 1.7) + (a.hover || 0), S = a.h / 1.72, y = a.yaw + (o.yaw ?? .45), d = (o.dist || 1.75) * Math.max(S, .75), L = new THREE.Vector3(a.pos.x, a.pos.y + h * (o.ly || .9), a.pos.z), P = new THREE.Vector3(L.x + Math.sin(y) * d, L.y + (o.h ?? .05) * S, L.z + Math.cos(y) * d); if (o.off) { L.x += Math.cos(y) * o.off; L.z -= Math.sin(y) * o.off; } if (o.push) { const p0 = P.clone(); o.tick = (s, t) => { const k = Math.min(1, t / 6) * o.push; s.pos.lerpVectors(p0, s.look, k); }; } this.shot(P, L, { fov: 32, ...o }); }
  // 二人: a の肩ごしに b
  over(a, b, o = {}) { const A = this.actor(a), B = this.actor(b); if (!A || !B) return this.close(b, o); const y = Math.atan2(B.pos.x - A.pos.x, B.pos.z - A.pos.z), s = (o.side || this.side) * .62, d = o.dist || 1.5; const P = new THREE.Vector3(A.pos.x - Math.sin(y) * d - Math.cos(y) * s, A.pos.y + Math.max(A.h * .98, .9) + (o.h || .08), A.pos.z - Math.cos(y) * d + Math.sin(y) * s), L = new THREE.Vector3(B.pos.x, B.pos.y + (B.hover || 0) + B.h * .82, B.pos.z); this.shot(P, L, { fov: 34, ...o }); }
  two(a, b, o = {}) { const A = this.actor(a), B = this.actor(b); if (!A || !B) return; const y = Math.atan2(B.pos.x - A.pos.x, B.pos.z - A.pos.z) + (o.side || this.side) * Math.PI / 2 + (o.yaw || 0), m = new THREE.Vector3().addVectors(A.pos, B.pos).multiplyScalar(.5), D = A.pos.distanceTo(B.pos), d = o.dist || Math.max(3.2, D * 1.5 + 1.6); m.y = Math.min(A.pos.y, B.pos.y) + (o.ly || 1.15) * Math.max(.7, Math.max(A.h, B.h) / 1.75); this.shot(new THREE.Vector3(m.x + Math.sin(y) * d, m.y + (o.h ?? .25), m.z + Math.cos(y) * d), m, { fov: 34, ...o }); }
  wide(p, o = {}) { const q = this.at(p); if (!q) return; const y = o.yaw ?? (q.yaw || 0) + .5, d = o.dist || 9, L = new THREE.Vector3(q.x, q.y + (o.ly ?? 1.2), q.z), P = new THREE.Vector3(L.x + Math.sin(y) * d, L.y + (o.h ?? 2.4), L.z + Math.cos(y) * d); if (o.orbit) { const y0 = y; o.tick = (s, t) => { const a = y0 + t * o.orbit; s.pos.x = L.x + Math.sin(a) * d; s.pos.z = L.z + Math.cos(a) * d; }; } if (o.rise) { const h0 = P.y; o.tick = (s, t) => { s.pos.y = h0 + Math.min(1, t / 8) * o.rise; }; } this.shot(P, L, { fov: 42, dof: 0, ...o }); }
  from(p, l, o) { const a = this.at(p), b = this.at(l); this.shot(new THREE.Vector3(a.x, (o?.py ?? a.y + 1.6), a.z), new THREE.Vector3(b.x, o?.ly ?? b.y + 1.2, b.z), o); }
  // 話し手に合わせて自動で切り返す
  frame(k) { const a = this.actor(k); if (!a || !this.autoCam) return; if (this.fr === k && this.g.cam.shot && Math.random() < .6) return; const L = this.other(a); this.fr = k; if (!L) return this.close(k); const D = a.pos.distanceTo(L.pos), r = Math.random(); if (D < 1 || D > 9 || r < .42) this.close(k, { yaw: this.side * rand(.3, .55), dist: rand(1.55, 2.1), h: rand(-.05, .12), off: -this.side * .14 }); else if (r < .8 && L.h > a.h * .72) this.over(L, a, { fov: rand(30, 35) }); else this.two(L, a, { yaw: rand(-.25, .25) }); }
  other(a) { const h = this.g.hero; if (a !== h) return this.partner && this.partner !== a ? this.partner : h; return this.partner || this.extra.values().next().value || this.g.ally('lila'); }
  hero_cam() { this.g.cam.release(.8); this.g.eng.pipe.p.dof.x = 0; }
  // ---- ことば ----
  async say(k, text, o = {}) { const a = this.actor(k); if (a && k !== 'hero') this.partner = a; if (a) { if (o.face) a.body.face = o.face; if (o.act) a.body.act(o.act); if (o.to) this.face(k, o.to); if (!o.nocam) this.frame(k); } this.log.push([this.nameOf(k), text]); if (this.log.length > 160) this.log.shift(); if (this.skip) return; if (a?.body) a.body.talking = 60; const n = o.name || (k === 'hero' ? this.st.p.name : this.nameOf(k)); await this.ui.say({ who: k, name: n, text, o, done: () => { if (a?.body) a.body.talking = 0; } }); if (a?.body) a.body.talking = 0; }
  async tell(text, o = {}) { this.log.push(['', text]); if (this.skip && !o.keep) return; await this.ui.say({ who: '', name: '', text, o }); }
  async lines(L) { for (const x of L) { if (typeof x === 'function') await x(this); else if (typeof x === 'string') await this.tell(x); else await this.say(x[0], x[1], typeof x[2] === 'string' ? { face: x[2], act: x[3] } : x[2]); } }
  async choose(opts, o = {}) { const i = this.pick ? this.pick(opts, o) : await this.ui.choose(opts, o); this.log.push([this.st.p.name, '▷ ' + (typeof opts[i] === 'string' ? opts[i] : opts[i]?.t)]); return i; }
  // ---- 画面と音 ----
  async fade(on, t = .6, col = 'ink') { this.ui.fade(on, this.skip ? 0 : t, col); await this.wait(t); } sfx(id, k, v) { const a = this.actor(k); this.g.sfx(id, a?.pos || null, v); } music(id, t) { this.g.audio?.music?.(id, t); this.g.musicLock = id; } unmusic() { this.g.musicLock = null; } jingle(id) { this.g.audio?.jingle?.(id); }
  async card(t, s, o) { if (this.skip) return; await this.ui.card(t, s, o); }
  shake(k = .5) { this.g.fxs.quake(k); }
  // 選ばせて進める小さな場面で使う近道
  async heroSays(opts, o) { const i = await this.choose(opts, o); return i; }
}
