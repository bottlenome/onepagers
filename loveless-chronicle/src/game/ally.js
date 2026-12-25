// 仲間: ついて歩く、共に戦う、起こしてくれる
import * as THREE from 'three';
import { Actor } from './actor.js';
import { strike, useSkill, shoot, area } from './combat.js';
import { INIT, STATS } from '../data/tables.js';
import { COL, F } from '../gfx/fx.js';
import { TAU, clamp, sat, lerp, damp, dampAngle, wrapPi, hyp, rand, pick } from '../core/util.js';

const GROW = {   // 1レベルごとの伸び + 装備のかわり
  bartolo: { hp: 7.6, mp: .5, atk: 2.7, def: 3.6, matk: .1, mdef: 1.6, spd: .6, gear: [14, .9, 1.3] }, nerine: { hp: 4.4, mp: 1.5, atk: 2.9, def: 1.4, matk: 1.8, mdef: 2.4, spd: 2.4, gear: [10, 1.0, .6] }, lila: { hp: 4, mp: 3, atk: .3, def: 1.2, matk: 2, mdef: 3, spd: 1, gear: [5, 0, .4] },
};
// 仲間も、主人公の周回につきあって育つ(半分ずつ残るので、伸びはだんだん小さくなる)
export const allyLoop = n => 2 - Math.pow(.5, n || 0);
export function allyStats(id, lv, loops = 0) { const G = GROW[id], s = {}, L = allyLoop(loops); for (const k of STATS) s[k] = Math.round(INIT[k] + G[k] * (lv - 1 + (L - 1) * 29)); s.atk += Math.round(4 + lv * G.gear[1]); s.def += Math.round(3 + lv * G.gear[2]); s.mdef += Math.round(lv * .5); s.hp += G.gear[0] + lv; return s; }
// 立ち位置 [横, 前]。ひらけた所では主人公の両わきに並び(カメラの前をふさがない)、狭い所では後ろにつく
const SLOT = { lila: [-1.1, -1.5], bartolo: [1.5, -2.0], nerine: [-1.9, -2.9] }, WING = { lila: [1.6, .35], bartolo: [-1.85, -.05], nerine: [2.8, 1.25] };
const spot = (S, h, yaw, m, k = 1) => { const s = Math.sin(yaw), c = Math.cos(yaw); if (h.g.cam?.c.aspect < 1) m *= .68;   /* 縦長の画面では詰めて歩く */ return { x: h.pos.x + (S[0] * m * c + S[1] * s) * k, z: h.pos.z + (-S[0] * m * s + S[1] * c) * k }; };
export class Ally extends Actor {
  get farKey() { return this.key; }
  constructor(g, id, body, lv) { const s = allyStats(id, lv, g.hero?.p.loops); super(g, body, { team: 'hero', name: { lila: 'リラ', bartolo: 'バルトロ', nerine: 'ネリネ' }[id], lv, st: s, hp: s.hp, mp: s.mp, radius: id === 'bartolo' ? .42 : .3, weight: id === 'bartolo' ? .8 : .35, brkMax: 0 }); this.key = id; this.cd = {}; this.atkT = rand(.5, 1.5); this.hate = id === 'bartolo' ? 1.9 : .8; if (id === 'lila') { this.untouch = true; this.solid = false; } else { this.trail = g.fxs.trail(); this.trail.color(id === 'bartolo' ? [1.5, 1.1, .6] : [.8, 1.6, 1.2], [.5, .4, .25], .7, 0); } this.reviveUsed = false; this.supT = 8; this.idleT = 0; this.stuck = 0; this.turn = 9; this.hope = 0; }
  level(lv) { const k = this.hp / this.maxHp, s = allyStats(this.key, lv, this.g.hero?.p.loops); this.lv = lv; this.st = s; this.maxHp = s.hp; this.hp = Math.round(s.hp * k); }
  outMul(h) { const s = this.g.hero?.strat; return (s === 'fury' && h.type !== 'magical' ? 1.12 : s === 'calm' ? .92 : 1) * .82; }
  inMul() { const s = this.g.hero?.strat; return (s === 'calm' ? .8 : 1) * (this.key === 'bartolo' ? .75 : 1) * (this.has('guardUp') ? .4 : 1); }
  evade() { return this.inv > 0 || (this.move?.dodge && this.move.t < .4); }
  hurt(a, n, h) { if (this.hp <= 0) return; if (this.key === 'bartolo' && !h.heavy) return; if (h.quiet || this.move?.skill) return; if (this.stunT > 0) return; if (n > this.maxHp * .1 || h.heavy) { this.stop(); this.stunT = h.heavy ? .5 : .25; this.body.act(h.heavy ? 'stagger' : 'hurt', { fade: .05 }); } }
  fall() { if (this.dead) return; this.stop(); this.dead = this.down = true; this.hp = 0; this.body.act('down'); this.body.face = 'closed'; this.downT = 13; this.g.num(this, '倒れた', 'hurt'); this.g.barkOf(this, 'down'); }
  revive(k = .4) { this.dead = this.down = false; this.hp = Math.floor(this.maxHp * k); this.stop(); this.body.act('getup'); this.body.face = 'neutral'; this.inv = 2; this.stunT = .8; this.g.fxs.heal(this.pos.x, this.pos.y, this.pos.z); }
  sidestep() {}
  // 主人公のうしろへ
  post(dt) { if (this.down && this.downT > 0 && (this.downT -= dt) <= 0) this.revive(.35); }
  think(dt) {
    const g = this.g, h = g.hero; if (!h) return; for (const k in this.cd) if (this.cd[k] > 0) this.cd[k] -= dt; if (this.stunT > 0 || this.busy && !this.move) { this.wantX = this.wantZ = 0; return; } if (!g.inBattle) { this.hp = Math.min(this.maxHp, this.hp + this.maxHp * dt * .06); this.mp = this.maxMp; this.reviveUsed = false; }
    if (this.key === 'lila') return this.lila(dt); const fight = g.inBattle && this.pick(dt); if (!fight) { if (this.body.combat && !g.inBattle) { this.outT = (this.outT || 0) + dt; if (this.outT > 1.6) { this.body.setCombat(false); this.outT = 0; } } return this.follow(dt); } this.outT = 0; if (!this.body.combat) this.body.setCombat(true); const t = this.target; const dg = g.danger(this, .55);
    if (dg && this.key !== 'bartolo' && !this.move) { if (this.dgId !== dg.id) { this.dgId = dg.id; this.dgOk = Math.random() < .7; } if (this.dgOk) { this.wantX = dg.x * 5.4; this.wantZ = dg.z * 5.4; this.strafe = false; this.faceTo = undefined; return; } } if (dg && this.key === 'bartolo' && !this.move && !(this.cd.guard > 0)) { this.cd.guard = 4; this.add('guardUp', 1.2); this.body.act('guard', { fade: .08 }); g.later(1, () => { if (this.body.acting === 'guard' || this.body.a?.c.name === 'guard') this.body.stop(); }); }
    this[this.key](dt, t, this.dist(t));
  }
  pick(dt) { const g = this.g; if ((this.pT = (this.pT || 0) - dt) > 0 && this.target && !this.target.dead && !this.target.untouch) return this.target; this.pT = 1.1; const h = g.hero, L = g.foes.filter(e => !e.dead && !e.untouch && !e.hidden && e.mode !== 'idle' && hyp(e.pos.x - h.pos.x, e.pos.z - h.pos.z) < 26); if (!L.length) return this.target = null; const ht = h.target; return this.target = L.sort((a, b) => (this.dist(a) - (a === ht ? 4 : 0) - (a.target === h && this.key === 'bartolo' ? 3 : 0)) - (this.dist(b) - (b === ht ? 4 : 0) - (b.target === h && this.key === 'bartolo' ? 3 : 0)))[0]; }
  go(t, d, near, far, v, dt) { const a = this.to(t), s = Math.sin(a), c = Math.cos(a); let f = d > far ? v : d < near ? -2.4 : 0; if ((this.sdT = (this.sdT || 0) - dt) <= 0) { this.sdT = rand(1, 2.6); this.sd = pick([-1, 0, 0, 1]); } const q = d < far + 2 ? this.sd * 1.5 : 0; this.wantX = s * f + c * q; this.wantZ = c * f - s * q; this.strafe = d < 12; this.faceTo = this.strafe ? a : undefined; }
  swing(act, pow, reach, arc, o = {}) { const g = this.g, def = { act, speed: o.speed || 1, target: this.target, reach, mvMax: 1.6, heavy: o.heavy, hit: () => { for (const e of this.inArc(reach, arc / 57.3, g.foes)) if (!def.hits.has(e)) { def.hits.add(e); strike(g, this, e, { pow, type: 'physical', heavy: o.heavy, brk: o.brk || 1, kb: o.kb }); } } }; return this.start(def); }
  bartolo(dt, t, d) {
    const g = this.g, h = g.hero; this.go(t, d, .5, 1.6, 5.4, dt); if (this.move && !this.cancelable) return; if (!(this.cd.taunt > 0) && g.foes.filter(f => !f.dead && this.dist(f) < 14 && f.target !== this).length && (h.hp / h.maxHp < .6 || Math.random() < dt * .4)) { this.cd.taunt = 15; const def = { act: 'taunt', shot: 0, hit: (i, f) => { if (f) { g.fxs.buff(this.pos.x, this.pos.y, this.pos.z, COL.gold); g.fxs.wave(this.pos.x, this.pos.y, this.pos.z, 9, { col: COL.gold }); for (const e of g.foes) if (!e.dead && this.dist(e) < 15) e.taunt?.(this, 5); g.barkOf(this, 'taunt'); g.sfx('buff', this.pos); } } }; this.add('guardUp', 4); this.start(def); return; }
    if ((this.atkT -= dt) > 0 || d > 3.2) return; if (!(this.cd.big > 0) && Math.random() < .5) { this.cd.big = 9; this.atkT = 1; const P = this.pos; const def = { act: 'leap', heavy: 1, target: t, reach: 2, hit: (i, f) => { if (!f) return; const x = P.x + Math.sin(this.yaw) * 1.4, z = P.z + Math.cos(this.yaw) * 1.4; g.fxs.wave(x, P.y, z, 3.4, { col: COL.gold }); g.fxs.dust(x, P.y, z, 10, 2); g.fxs.quake(.25, P, g.cam.pos); g.sfx('hit_heavy', P); area(g, this, 'hero', x, z, P.y, 3.2, { pow: 1.7, type: 'physical', heavy: 1, brk: 2 }); } }; this.start(def); return; }
    this.comb = ((this.comb || 0) + 1) % 3; if (this.comb === 2) { this.swing('bash', 1, 2.4, 120, { heavy: 1, brk: 2.4, kb: 6 }); this.atkT = rand(1.3, 2.2); } else { this.swing(this.comb ? 'over' : 'side', .95, 2.8, 140); this.atkT = rand(.15, .6); }
  }
  nerine(dt, t, d) {
    const g = this.g; this.go(t, d, 6.5, 13, 5.2, dt); if (this.move && !this.cancelable) return; if ((this.atkT -= dt) > 0 || d > 20) return; if (d < 3 && !(this.cd.hop > 0)) { this.cd.hop = 3; this.yaw = this.to(t); this.start({ act: 'hop', dodge: 1, mvK: -1.3, noTrail: 1 }); return; }
    if (!(this.cd.rain > 0) && (g.foes.filter(f => !f.dead && hyp(f.pos.x - t.pos.x, f.pos.z - t.pos.z) < 5).length > 1 || t.boss) && Math.random() < .5) { this.cd.rain = 12; this.atkT = 1.2; useSkill(g, this, 'arrow_rain', { target: t }); return; } if (!(this.cd.mark > 0)) { this.cd.mark = 14; this.atkT = .8; const def = { act: 'bow3', target: t, shot: () => { shoot(g, this, { yaw: this.yaw, h: { pow: 1.5, type: 'physical', heavy: 1, crit: .3, brk: 1.4 }, kind: 'arrow', speed: 46, col: 'wind' }); g.sfx('bow_shot', this.pos); g.later(.25, () => { if (!t.dead) { t.add('mark', 8); g.num(t, '見抜いた', 'tag'); } }); } }; this.start(def); return; }
    this.comb = ((this.comb || 0) + 1) % 2; this.start({ act: this.comb ? 'bow1' : 'bow2', target: t, shot: () => { shoot(g, this, { yaw: this.yaw, h: { pow: .8, type: 'physical' }, kind: 'arrow', speed: 36, home: .8, target: t }); g.sfx('bow_shot', this.pos, .7); } }); this.atkT = rand(.3, .8);
  }
  lila(dt) {
    const g = this.g, h = g.hero; if (g.inBattle) {
      let ax = 0, az = 0; for (const f of g.foes) if (!f.dead && f.mode !== 'idle') { const dx = h.pos.x - f.pos.x, dz = h.pos.z - f.pos.z, l = hyp(dx, dz) || 1; ax += dx / l / l; az += dz / l / l; } const l = hyp(ax, az) || 1, q = .95 * (this.sb ||= Math.random() < .5 ? 1 : -1), cq = Math.cos(q), sq = Math.sin(q), tx = h.pos.x + (ax * cq - az * sq) / l * 5.2, tz = h.pos.z + (ax * sq + az * cq) / l * 5.2, dx = tx - this.pos.x, dz = tz - this.pos.z, d = hyp(dx, dz); if (!this.move && d > 1.2) { const v = d > 5 ? 5.8 : 3.2; this.wantX = dx / d * v; this.wantZ = dz / d * v; this.strafe = false; this.faceTo = undefined; } else { this.wantX = this.wantZ = 0; this.faceTo = this.to(h); if (!this.body.a) this.body.act('write'); }
      if (h.dead && !this.reviveUsed) { this.revT = (this.revT || 0) + dt; if (this.revT > 1.3) { this.revT = 0; this.reviveUsed = true; g.reviveHero(this); } return; } this.revT = 0; this.supT -= dt * (h.strat === 'even' ? 1.6 : 1); const need = g.party.find(a => !a.dead && !a.untouch && a.hp / a.maxHp < (h.strat === 'even' ? .72 : .5)); if (this.supT <= 0 && need && !this.move) { this.supT = 13; const def = { act: 'pray', shot: () => { g.fxs.circle(this.pos.x, this.pos.y, this.pos.z, 1.6, { col: COL.lilac, life: 1 }); g.sfx('heal', this.pos); g.healParty(h.strat === 'even' ? .2 : .13, this, COL.lilac); if (Math.random() < .4) g.barkOf(this, 'heal'); } }; this.start(def); }
      return;
    } this.supT = Math.min(this.supT, 7); this.follow(dt);
  }
  // 並んで歩く位置。カメラの向きを基準に、左右は近いほうへ入れかわる。壁や水ぎわで立てないときは null
  wing(dt, h, hv) {
    const g = this.g; if (g.fT !== g.time) { g.fT = g.time; if (g.fY === undefined || g.fN === undefined) { g.fY = h.yaw; g.fN = 1; } if (hv > .4) g.fY = dampAngle(g.fY, g.cam.yaw, 4, dt); if ((g.fQ = (g.fQ || 0) - dt) <= 0) { g.fQ = .4; const cost = m => g.allies.reduce((a, b) => { const q = spot(WING[b.key], h, g.fY, m); return a + (b.dead ? 0 : hyp(q.x - b.pos.x, q.z - b.pos.z)); }, 0); if (hv > .4 && cost(-g.fN) < cost(g.fN) - 1.6) g.fN = -g.fN; } }
    const q = spot(WING[this.key], h, g.fY, g.fN, g.world.inner ? .72 : 1); if ((this.wT = (this.wT || 0) - dt) <= 0) { this.wT = .3; const W = g.world, y = W.floor(q.x, q.z, h.pos.y + 1); this.wOk = Math.abs(y - h.pos.y) < 1.3 && W.water(q.x, q.z) - y < .7 && W.ray({ x: h.pos.x, y: h.pos.y + 1, z: h.pos.z }, { x: q.x, y: Math.max(y, h.pos.y) + 1, z: q.z }, .25) > .97; } return this.wOk ? q : null;
  }
  // 立ち止まっているあいだ、見る人と主人公のあいだをふさいでいたら、あいているほうの横へ一歩ゆずる
  give(dt, h, hv) {
    const g = this.g, cam = g.cam; if (!cam?.hides || hv > .4 || g.inBattle || cam.shot || this.post_ || this.stuck > .8) { this.gv = null; this.gT = this.stuck > .8 ? -4 : 0; return null; }
    if (this.gv && hyp(this.gv.x - h.pos.x, this.gv.z - h.pos.z) > 3.3) this.gv = null;   // 主人公が場面ごと移ったら、よけた場所は忘れる
    this.gT = cam.hides(this, h) < .92 ? (this.gT || 0) + dt : Math.min(this.gT || 0, 0); if (this.gT < .5) return this.gv; this.gT = -2; const W = g.world, dx = h.pos.x - cam.pos.x, dz = h.pos.z - cam.pos.z, L = hyp(dx, dz) || 1, ux = dx / L, uz = dz / L, ax = this.pos.x - h.pos.x, az = this.pos.z - h.pos.z, al = ax * ux + az * uz, k = this.r * .45 + .95;
    for (const s of ax * uz - az * ux >= 0 ? [k, -k] : [-k, k]) { const q = { x: h.pos.x + ux * al + uz * s, z: h.pos.z + uz * al - ux * s }, y = W.floor(q.x, q.z, this.pos.y + 1); if (Math.abs(y - this.pos.y) < .6 && W.water(q.x, q.z) - y < .4 && W.ray({ x: this.pos.x, y: this.pos.y + 1, z: this.pos.z }, { x: q.x, y: y + 1, z: q.z }, .25) > .97) { this.gv = q; break; } }
    return this.gv;
  }
  follow(dt) {
    const g = this.g, h = g.hero, S = SLOT[this.key], s = Math.sin(h.yaw), c = Math.cos(h.yaw), k = g.world.inner ? .7 : 1; if (this.body.a?.c.name === 'write') this.body.stop(); let tx = h.pos.x + (S[0] * c + S[1] * s) * k, tz = h.pos.z + (-S[0] * s + S[1] * c) * k; const hv0 = hyp(h.vx, h.vz), w = !g.inBattle && this.wing(dt, h, hv0); if (w) { tx = w.x; tz = w.z; } if (this.post_) { tx = this.post_.x; tz = this.post_.z; } const gv = this.give(dt, h, hv0); if (gv) { tx = gv.x; tz = gv.z; } const dx = tx - this.pos.x, dz = tz - this.pos.z, d = hyp(dx, dz), hv = hyp(h.vx, h.vz), dh = hyp(h.pos.x - this.pos.x, h.pos.z - this.pos.z);
    if (dh > 34 || (this.stuck > 1.6 && dh > 6) || Math.abs(h.pos.y - this.pos.y) > 9) { const a = h.yaw + Math.PI + rand(-.5, .5), r = 3.4; const q = { x: h.pos.x, y: h.pos.y, z: h.pos.z }; g.world.move(q, this.r, Math.sin(a) * r, Math.cos(a) * r, {}); this.place(q.x, q.z, h.yaw, h.pos.y); this.stuck = 0; return; }
    const moving = hv > .4; if (gv ? d > (this.mvg ? .12 : .3) : (moving && d > 1.1) || d > 2.6 || (this.mvg && d > .9)) { this.mvg = true; let v = clamp(d > 6 ? 9.4 : d > 3 ? hv + 2.2 : Math.max(hv * .98, 1.6), 1.4, 9.6), ux = dx / d, uz = dz / d; if (w && d < 6) { let x = h.vx + dx * 1.7, z = h.vz + dz * 1.7; const m = hyp(x, z) || 1; v = clamp(m, moving ? 0 : 1.2, Math.min(9.6, hv + 3)); ux = x / m; uz = z / m; const hx = h.pos.x - this.pos.x, hz = h.pos.z - this.pos.z, al = hx * dx / d + hz * dz / d, ac = hx * dz / d - hz * dx / d; if (al > 0 && al < d && Math.abs(ac) < 1) { const q = (ac > 0 ? -1 : 1) * (1 - Math.abs(ac)) * 1.3; ux += dz / d * q; uz -= dx / d * q; const n = hyp(ux, uz) || 1; ux /= n; uz /= n; } } this.wantX = ux * v; this.wantZ = uz * v; this.faceTo = undefined; this.strafe = false; if (hyp(this.vx, this.vz) < v * .3) this.stuck += dt; else this.stuck = 0; if (this.stuck > .5) { const q = Math.sin(g.time * 3 + this.id) > 0 ? 1 : -1; this.wantX += -dz / d * v * q; this.wantZ += dx / d * v * q; } this.idleT = 0; } else { this.mvg = false; this.wantX = this.wantZ = 0; this.stuck = 0; this.idleT += dt; this.faceTo = this.idleT > .5 && this.idleT < 1.4 ? this.to(h) : undefined; }
    this.body.lookPos = g.photo || (this.idleT > 1 ? h.lookPoint : null);
  }
}
