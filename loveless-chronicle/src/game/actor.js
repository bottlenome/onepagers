// 戦う者すべての土台: 動き、動作の時間割、状態、当たり判定
import { Detail } from '../gfx/lod.js';
import * as THREE from 'three';
import { TAU, clamp, sat, lerp, damp, dampAngle, wrapPi, hyp, rand } from '../core/util.js';
import { COL } from '../gfx/fx.js';
import { FAR } from '../data/reach.js';

const sm = x => { x = sat(x); return x * x * (3 - 2 * x); }, v1 = new THREE.Vector3(), v2 = new THREE.Vector3();
let uid = 1;
export class Actor {
  constructor(g, body, o = {}) {
    this.g = g; this.id = uid++; this.body = body; this.pos = body.group.position; this.yaw = o.yaw || 0; body.group.rotation.y = this.yaw; this.team = o.team || 'foe'; this.name = o.name || ''; this.lv = o.lv || 1;
    this.st = o.st || { atk: 5, def: 5, matk: 5, mdef: 5, spd: 5 }; this.maxHp = o.hp || 30; this.hp = this.maxHp; this.maxMp = o.mp || 0; this.mp = this.maxMp; this.r = o.radius || body.radius; this.h = body.height; this.weight = o.weight ?? .5;
    this.vx = this.vz = this.vy = 0; this.kx = this.kz = 0; this.air = false; this.fx = {}; this.freeze = 0; this.inv = 0; this.dead = false; this.down = false; this.brk = 0; this.brkMax = o.brkMax || 10; this.broken = 0; this.move = null; this.mvK = 1; this.target = null; this.combo = 0; this.moveSpd = 0; this.wantX = this.wantZ = 0; this.turn = 12; this.stepT = 0; this.voice = o.voice; this.hover = o.hover || 0; this.alpha = 1; this.lodT = Math.random();
    this.wind = g.windVec; this.trail = null; this.look = null; this.detail = new Detail(body);
  }
  // ---- 位置 ----
  dist(o) { return Math.max(0, hyp(o.pos.x - this.pos.x, o.pos.z - this.pos.z) - this.r - o.r); }
  center(o = v1) { return o.set(this.pos.x, this.pos.y + this.hover + this.h * .55, this.pos.z); }
  to(o) { return Math.atan2(o.pos.x - this.pos.x, o.pos.z - this.pos.z); }
  off(o) { return Math.abs(wrapPi(this.to(o) - this.yaw)); }
  face(o, k = 14, dt = .016) { this.yaw = dampAngle(this.yaw, this.to(o), k, dt); }
  place(x, z, yaw, y) { this.pos.set(x, y ?? this.g.world.floor(x, z, y === undefined ? 1e4 : y + 1), z); if (yaw !== undefined) { this.yaw = yaw; this.body.group.rotation.y = yaw; this.body.heading = yaw; } this.vx = this.vz = this.vy = this.kx = this.kz = 0; this.air = false; }
  // ---- 状態 ---- fx[id] = {t, …}
  add(id, t, o = {}) { this.fx[id] = { t, ...o }; }
  has(id) { return this.fx[id]; }
  // ---- 動作 ----
  get busy() { return this.move || this.broken > 0 || this.down || this.dead || this.stunT > 0; }
  // def: { act, speed, hit(i,first), shot(), begin(), end(), target, reach, track, tell, mv, trail:[色,色], safe }
  start(def) {
    const c = this.body.act(def.act, { speed: def.speed || 1, fade: def.fade }); if (!c) return false; if (c.hit && !c.hit.length) c.hit = undefined; this.move = def; def.c = c; def.t = 0; def.wins = new Set(); def.hits = new Set(); this.shotDone = false; const t = def.target; this.mvK = def.mvK ?? 1;
    const q = t && def.reach && c.hit && !def.lunge && this.farOf(def.act); if (q) { const tot = (c.mv || []).reduce((s, m) => s + Math.max(0, m[0] < c.hit[0][0] ? m[2] : 0), 0) || .5, h0 = c.hit[0][0] + (q[1] || 0), stop = Math.max(.08, q[0] - .14); def.late = q.slice(1); def.lunge = { a: Math.min(c.mv?.[0][0] ?? .1, h0 * .4), b: h0, stop, L: clamp(this.dist(t) - stop, 0, Math.max(1.8, tot * (def.mvMax || 1.5)) * (this.body.scale || 1)) }; }
    else if (t && c.mv && def.reach) { const tot = c.mv.reduce((s, m) => s + m[2], 0), need = this.dist(t) - def.reach * .45; if (tot > 0) this.mvK = clamp(need / tot, 0, def.mvMax || 1.5); }
    def.begin?.(); return true;
  }
  // 近接わざの本当の長さ [体の端から武器の先まで, 当たり窓ごとに伸びきるまでの遅れ…]。測っていないわざは undefined
  farOf(act) { const m = FAR[this.farKey], q = m?.[act]; if (!q || !m.len) return q; return [Math.max(.1, q[0] + ((this.body.wlen || m.len[0]) - m.len[0]) * .9), ...q.slice(1)]; }
  stop() { if (this.move) { const m = this.move; this.move = null; m.cancel?.(); } this.body.stop?.(.12); if (this.trail) this.trail.on = false; }
  get cancelable() { const m = this.move; return !m || (m.c.next !== undefined && m.t >= m.c.next); }
  tickMove(dt, t0, t1) {
    const m = this.move, c = m.c; m.t = t1; const s = Math.sin(this.yaw), co = Math.cos(this.yaw);
    if (m.lunge) this.stepIn(m, c, t0, t1, s, co); else if (c.mv && !m.noMv) for (const [a, b, d] of c.mv) { if (t1 <= a || t0 >= b) continue; const k = d * (sm((t1 - a) / (b - a)) - sm((t0 - a) / (b - a))) * this.mvK * (this.body.scale || 1); this.g.world.move(this.pos, this.r, s * k, co * k, { air: c.air || this.hover > 0 }); }
    if (m.target && !m.target.dead && t1 < (c.hit ? c.hit[0][0] : .2) * (m.track ?? 1)) this.face(m.target, m.turn || 16, dt); else if (m.aim !== undefined && t1 < (c.hit ? c.hit[0][0] : .2)) this.yaw = dampAngle(this.yaw, m.aim, 20, dt);
    if (c.sw !== undefined && t0 <= c.sw && t1 > c.sw) { this.sound('swing', m); if (this.trail && !m.noTrail) this.trail.on = true; } const last = c.hit ? c.hit.at(-1)[1] : 0; if (this.trail && t1 > last + .06) this.trail.on = false;
    if (c.shot !== undefined && t0 <= c.shot && t1 > c.shot) m.shot?.();
    if (c.hit && m.hit) for (let i = 0; i < c.hit.length; i++) { const [a0, b] = c.hit[i], a = Math.min(a0 + (m.late?.[i] || 0), b - .004); if (t1 >= a && t0 <= b) { const first = !m.wins.has(i); if (first) { m.wins.add(i); if (!m.once) m.hits.clear(); } m.hit(i, first, c.hit.length); if (this.move !== m) return; } }
    m.tick?.(t0, t1, dt); if (t1 >= c.d - 1e-3 && !c.stay && !c.loop) { this.move = null; m.end?.(); }
  }
  // 踏みこみ: 当たる瞬間に、武器の先が相手に届く所(stop)まで進みおえる。相手がどいたぶんは追わない(L より先へは進まない)
  stepIn(m, c, t0, t1, s, co) {
    const l = m.lunge, t = m.target, S = this.body.scale || 1, left = () => t && !t.dead ? this.dist(t) - l.stop : 9, go = (a, b, L) => { const k = L * (sm((t1 - a) / (b - a)) - sm((t0 - a) / (b - a))); if (k) this.g.world.move(this.pos, this.r, s * k, co * k, { air: c.air || this.hover > 0 }); };
    if (t1 > l.a && t0 < l.b) { if (l.k === undefined) l.k = clamp(left(), 0, l.L); go(l.a, l.b, l.k); } if (c.mv) for (const [a, b, d] of c.mv) if (b > l.b + .08 && t1 > a && t0 < b) { const a1 = Math.max(a, l.b); if (t1 <= a1) continue; if (l.n !== a) { l.n = a; l.q = d < 0 ? d * S : clamp(left(), 0, d * S * 1.3); } go(a1, b, l.q); }
  }
  sound(k, m) { this.g.sfx(k === 'swing' ? (m?.heavy || m?.c?.heavy ? 'swing_h' : this.body.wkind === 'dagger' ? 'swing_dagger' : 'swing_l') : k, this.pos, m?.vol); }
  // ---- 毎フレーム ----
  update(dt) {
    const g = this.g, W = g.world, p = this.pos; if (this.gone) return; for (const k in this.fx) if ((this.fx[k].t -= dt) <= 0) { const f = this.fx[k]; delete this.fx[k]; f.end?.(); } if (this.inv > 0) this.inv -= dt;
    let bd = dt; if (this.freeze > 0) { this.freeze -= dt; bd = dt * .04; } const slow = this.has('slow') ? .55 : 1, sd = bd * slow;
    if (this.broken > 0) { this.broken -= sd; if (this.broken <= 0) { this.broken = 0; this.brk = 0; this.recover?.(); } } if (this.stunT > 0) this.stunT -= sd;
    if (!this.dead && !this.scripted) this.think(sd); else if (this.scripted) this.scripted(sd);
    // 望む速さへ
    const can = !this.move && !this.busy || this.move?.walk, tx = can ? this.wantX : 0, tz = can ? this.wantZ : 0, acc = this.air ? 3 : (tx || tz ? 13 : 16); this.vx = damp(this.vx, tx, acc, sd); this.vz = damp(this.vz, tz, acc, sd); if (Math.abs(this.vx) + Math.abs(this.vz) < .02) this.vx = this.vz = 0;
    if (can && !this.strafe && hyp(tx, tz) > .1) this.yaw = dampAngle(this.yaw, Math.atan2(tx, tz), this.turn, sd); if (this.faceTo !== undefined && can) this.yaw = dampAngle(this.yaw, this.faceTo, this.turn, sd);
    this.kx *= Math.exp(-7 * sd); this.kz *= Math.exp(-7 * sd); const mx = (this.vx + this.kx) * sd, mz = (this.vz + this.kz) * sd; if (mx || mz) this.hitWall = W.move(p, this.r, mx, mz, { air: this.air || this.hover > 0, free: this.hover > 1.5 }); if (this.solid !== false && this.team !== 'none') g.separate(this, sd);
    // 上下
    const f = W.floor(p.x, p.z, p.y + (this.air ? .3 : .65)); if (this.air) { this.vy -= 21 * sd; p.y += this.vy * sd; if (p.y <= f && this.vy <= 0) { p.y = f; this.air = false; this.vy = 0; this.landed?.(); } } else if (p.y - f > .55 && !this.hover) { this.air = true; this.vy = 0; } else p.y = damp(p.y, f, p.y < f ? 26 : 20, dt);
    this.body.group.rotation.y = this.yaw; const a0 = this.body.a, t0 = a0 ? a0.t : 0, m0 = this.move; if (m0 && a0 && m0.tell && a0.t < (m0.c.sw ?? .2)) a0.sp = (m0.speed || 1) * m0.tell; else if (m0 && a0) a0.sp = m0.speed || 1; this.wasAir = this.air;
    const far = g.camDist ? g.camDist(p) : 0; this.body.lod = far > 46 ? 2 : far > 22 ? 1 : 0; this.detail.set(far); this.lodT += sd; const step = far > 60 ? .1 : far > 34 ? .05 : 0; this.acc = (this.acc || 0) + sd; if (this.acc >= step || m0) { this.body.update(this.acc, { vx: this.move && !this.move.walk ? 0 : this.vx, vz: this.move && !this.move.walk ? 0 : this.vz, air: this.air, ground: far < 24 && !this.hover ? g.floorFn : null, wind: this.wind }); this.acc = 0; }
    if (this.hover) this.body.group.position.y = p.y;
    if (m0 && this.move === m0) { if (this.body.a === a0 && a0) this.tickMove(sd, t0, a0.t); else if (!a0 || this.body.a !== a0) { if (a0 && m0.t < a0.c.d) this.tickMove(sd, t0, a0.c.d); if (this.move === m0) { this.move = null; m0.end?.(); } } }
    if (this.trail) { if (this.trail.on && this.body.point) { this.body.point('base', v1); this.body.point('tip', v2); this.trail.push(v1, v2); } }
    if (!this.air && !this.hover && far < 34) { const v = hyp(this.vx, this.vz); if (v > .6 && !this.move) { this.stepT += v * sd; const L = v > 3 ? 1.35 : .72; if (this.stepT > L) { this.stepT = 0; g.step(this, v); } } } this.post?.(sd);
  }
  think() {} post() {}
  // 前方の弧にいる相手
  inArc(reach, arc, list) { const o = []; for (const e of list) { if (e.dead || e.gone || e.untouch) continue; const d = this.dist(e); if (d > reach || Math.abs(e.pos.y - this.pos.y) > 2.6 + e.hover) continue; if (arc < 6 && d > .25 && this.off(e) > arc / 2 + Math.atan2(e.r, d + this.r + e.r)) continue; o.push(e); } return o; }
  foes() { return this.team === 'hero' ? this.g.foes : this.g.party; }
  knock(dx, dz, k) { k *= 1 - this.weight * .92; this.kx += dx * k; this.kz += dz * k; }
  dispose() { this.gone = true; if (this.trail) { this.g.fxs.dropTrail(this.trail); this.trail = null; } this.detail.dispose(); this.body.dispose(); }
}
