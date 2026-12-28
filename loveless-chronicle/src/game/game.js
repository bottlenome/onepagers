// ゲーム本体: 時間、一行、戦いのはじまりと決着、報酬、危険の知らせ
import { detailStep, tidy } from '../gfx/lod.js';
import * as THREE from 'three';
import { Engine } from '../gfx/engine.js';
import { FX, COL } from '../gfx/fx.js';
import { World } from '../world/world.js';
import { Person, lib, partsOf } from '../anim/person.js';
import { Input } from './input.js';
import { Cam } from './camera.js';
import { Shots, DIFF, strike, area } from './combat.js';
import { Hero } from './hero.js';
import { Ally } from './ally.js';
import { Foe } from './foe.js';
import * as R from './rules.js';
import { CAST, heroSpec } from '../data/cast.js';
import { ITEMS, EQUIPS, RES_DROP, MAX_LV } from '../data/tables.js';
import { TRAITS, RELIC, RELIC_RATE, BOSS_RATE } from '../data/traits.js';
import { SKILLS } from '../data/skills.js';
import { U } from '../gfx/env.js';
import { TAU, clamp, sat, lerp, damp, wrapPi, hyp, rand, pick, Bus } from '../core/util.js';

const V = new THREE.Vector3(), nil = () => {};
const SND = { wind: 'wind_gust', wind_big: 'wind_gust', stone: 'stone_crack', stone_big: 'quake', acid: 'ink', acid_big: 'ink', ink_big: 'dark', poison: 'ink', feather: 'bow_shot', arcane: 'staff_shot', arcane_big: 'rune', rune_big: 'rune', meteor: 'meteor_hit', meteor_big: 'meteor_hit', meteor_hit_big: 'meteor_hit' };   // 属性の名 → 音
export class Game extends Bus {
  constructor(canvas, o = {}) {
    super(); this.eng = o.engine || new Engine(canvas, o.quality || 'medium'); this.env = this.eng.env; this.fxs = new FX(this.eng.q.parts); this.eng.scene.add(this.fxs.group); this.actors = new THREE.Group(); this.eng.scene.add(this.actors); this.world = new World(this.eng); this.input = new Input(canvas); this.cam = new Cam(this); this.shots = new Shots(this); this.audio = o.audio || null; this.hud = null;
    this.time = 0; this.real = 0; this.party = []; this.allies = []; this.foes = []; this.npcs = []; this.props = []; this.dangers = []; this.T = []; this.diffId = 'normal'; this.slowT = 0; this.slowK = 1; this.battle = { on: false, t: 0 }; this.auto = true; this.state = null; this.stats = {}; this.frozen = false; this.windVec = new THREE.Vector3(1, 0, .4); this.fxs.floor = (x, z, y) => this.world.floor(x, z, y + 1.2); this.floorFn = (x, z) => this.world.floor(x, z, this.floorY + .7); this.world.fxLights = this.fxs.lights; this.arrows = []; this.uid = 1; this.hurtK = 0;
  }
  get diff() { return DIFF[this.diffId]; } get inBattle() { return this.battle.on; }
  // ---- つなぎ ----
  sfx(id, pos, vol = 1) { this.audio?.sfx(SND[id] || id, pos, vol); } num(a, t, c = '') { this.hud?.num(a, t, c); } toast(t, o) { this.hud?.toast(t, o); this.emit('toast', t); } banner(t, c) { this.hud?.banner(t, c); } stat(k, n = 1) { this.stats[k] = (this.stats[k] || 0) + n; if (this.battle.on) this.battle[k] = (this.battle[k] || 0) + n; } later(t, f) { const e = { t, f }; this.T.push(e); return e; }
  slowmo(k, t, all) { this.slowK = k; this.slowT = t; this.slowAll = all; } camDist(p) { return this.cam.pos.distanceTo(p) * this.zoom; } hurtFx(k) { this.hurtK = Math.max(this.hurtK, k); }
  // ---- 一行 ----
  async makePerson(spec) { await lib.need(partsOf(spec)); return new Person(spec); }
  async setHero(p, spec) { const body = await this.makePerson(spec || heroSpec(p)); const old = this.hero; const h = new Hero(this, body, p); if (old) { h.place(old.pos.x, old.pos.z, old.yaw, old.pos.y); h.stance = old.stance; h.ult = old.ult; h.auto_ = old.auto_; this.party.splice(this.party.indexOf(old), 1); old.dispose(); } else if (p.stance !== undefined) h.stance = p.stance; h.trailColor(); this.hero = h; h.lookPoint = new THREE.Vector3(); this.party.unshift(h); this.actors.add(body.group); this.emit('hero', h); return h; }
  async reequip() { const h = this.hero, p = h.p, s = heroSpec(p); h.body.spec.shield = s.shield; h.body.setWeapon(s.weapon); if (s.shield) h.body.setShield(s.shield); else h.body.setShield(null); h.refresh(); }
  async setAllies(ids) { for (const a of [...this.allies]) if (!ids.includes(a.key)) { this.allies.splice(this.allies.indexOf(a), 1); this.party.splice(this.party.indexOf(a), 1); a.dispose(); } for (const id of ids) if (!this.allies.some(a => a.key === id)) { const b = await this.makePerson(CAST[id]); const a = new Ally(this, id, b, this.allyLv()); this.allies.push(a); this.party.push(a); this.actors.add(b.group); if (this.hero) { const y = this.hero.yaw + Math.PI + rand(-.8, .8); const q = { x: this.hero.pos.x, y: this.hero.pos.y, z: this.hero.pos.z }; this.world.move(q, .3, Math.sin(y) * 2, Math.cos(y) * 2); a.place(q.x, q.z, this.hero.yaw, this.hero.pos.y); } } this.emit('party'); }
  allyLv() { return Math.max(1, this.hero ? Math.max(this.hero.p.lv, this.hero.p.maxLv) : 1); }
  ally(k) { return this.allies.find(a => a.key === k); }
  // ---- 敵 ----
  addFoe(f, x, z, yaw = 0, y) { f.place(x, z, yaw, y); f.home = { x, z }; this.foes.includes(f) || this.foes.push(f); this.actors.add(f.body.group); return f; }
  removeFoe(f) { const i = this.foes.indexOf(f); if (i >= 0) this.foes.splice(i, 1); f.dispose(); this.emit('foeGone', f); }
  clearFoes() { for (const f of [...this.foes]) this.removeFoe(f); this.shots.clear(); for (const d of this.dangers) d.g?.end(); this.dangers.length = 0; }
  tokenFree(f) { let n = 0; for (const e of this.foes) if (e !== f && !e.dead && e.move?.foe) n++; return n < this.diff.tokens + (this.party.length > 2 ? 1 : 0); }
  separate(a, dt) { if (a.solid === false || a.dead) return; for (const L of [this.party, this.foes, this.npcs]) for (const b of L) { if (b === a || b.dead || b.solid === false || b.gone) continue; if (a.move?.dodge && b.team !== a.team) continue; if (a.ghostT > 0) continue; const dx = a.pos.x - b.pos.x, dz = a.pos.z - b.pos.z, d2 = dx * dx + dz * dz, R0 = (a.r + b.r) * (a.team === b.team && a.team === 'hero' ? .8 : .95); if (d2 >= R0 * R0 || Math.abs(a.pos.y - b.pos.y) > 1.8 + (a.hover || 0) + (b.hover || 0)) continue; const d = Math.sqrt(d2) || .01, k = (R0 - d) * Math.min(1, dt * 14) * (b.weight > a.weight ? 1 : .55); this.world.move(a.pos, a.r, dx / d * k, dz / d * k, { air: a.air || a.hover > 0 }); } if (a.ghostT > 0) a.ghostT -= dt; }
  // ---- 予兆と危険 ----
  tele(kind, x, y, z, yaw, o) { const g = this.fxs.tele(kind, x, y, z, yaw, o), d = { id: this.uid++, kind, x, y, z, yaw, r: o.r || 0, width: o.width, len: o.len, ang: o.ang, inner: o.inner, t: o.time, by: o.by, follow: o.follow, g }, n = g.gen, mine = () => !g.free && g.gen === n; this.dangers.push(d); const me = this; return { g, moveTo(nx, nz) { d.x = nx; d.z = nz; if (mine()) g.shape(g.o.kind || 'disc', nx, me.world.floor(nx, nz, y + 2), nz, yaw, kind === 'line' ? o.width / 2 : o.r, g.o); }, turn(q) { d.yaw = q; if (mine()) g.shape(kind, d.x, y, d.z, q, o.r, g.o); }, end() { if (mine()) g.end(); d.t = 0; } }; }
  danger_(by, o) { this.dangers.push({ id: this.uid++, x: by.pos.x, y: by.pos.y, z: by.pos.z, yaw: by.yaw, by, ...o }); }
  danger(a, lead) { let best = null; for (const d of this.dangers) { if (d.t > lead + .25 || d.t <= 0) continue; if (d.by && a.foes().includes(d.by) === false) continue; const dx = a.pos.x - d.x, dz = a.pos.z - d.z, m = a.r + .35; let ex = 0, ez = 0, inn = false; if (d.kind === 'line') { const s = Math.sin(d.yaw), c = Math.cos(d.yaw), f = dx * s + dz * c, q = dx * c - dz * s; if (f > -m && f < d.len + m && Math.abs(q) < d.width / 2 + m) { inn = true; const k = q >= 0 ? 1 : -1; ex = c * k; ez = -s * k; } } else { const l = hyp(dx, dz); if (l < d.r + m) { if (d.kind === 'cone' && Math.abs(wrapPi(Math.atan2(dx, dz) - d.yaw)) > d.ang / 2 + .3) continue; if (d.inner && l < d.r * d.inner - a.r) continue; inn = true; if (d.inner && l - d.r * d.inner < d.r - l) { ex = -dx / (l || 1); ez = -dz / (l || 1); } else if (l > .05) { ex = dx / l; ez = dz / l; } else { ex = 1; } if (d.kind === 'cone' && d.r > 4) { const k = wrapPi(Math.atan2(dx, dz) - d.yaw) >= 0 ? 1 : -1; const q = d.yaw + k * Math.PI / 2; ex = Math.sin(q); ez = Math.cos(q); } } } if (inn && (!best || d.t < best.t)) best = { id: d.id, t: d.t, x: ex, z: ez, d }; } return best; }
  updDanger(dt) { for (let i = 0; i < this.dangers.length; i++) { const d = this.dangers[i]; if ((d.t -= dt) <= 0 || d.by?.dead) { if (d.by?.dead) d.g?.end(); this.dangers.splice(i--, 1); continue; } if (d.follow && d.by) { d.x = d.by.pos.x; d.z = d.by.pos.z; d.yaw = d.by.yaw; if (d.g && !d.g.free && !d.g.ending) d.g.shape('cone', d.x, d.by.pos.y, d.z, d.yaw, d.r, d.g.o); } } }
  // ---- 癒し ----
  heal(a, n, o) { if (a.dead) return; n = Math.round(n); a.hp = Math.min(a.maxHp, a.hp + n); this.num(a, '+' + n, 'heal'); this.fxs.heal(a.pos.x, a.pos.y, a.pos.z, o); }
  healParty(k, by, col) { for (const a of this.party) if (!a.dead && !a.untouch) this.heal(a, a.maxHp * k, { col }); }
  // ---- 矢 ----
  arrowMesh() { let m = this.arrows.pop(); if (!m) { const g = lib.weapon('arrow'), L = new Person.Look_(g.userData.pal || {}, { outline: 0 }); m = new THREE.Mesh(g, L.material()); const p = new THREE.Group(); m.rotation.x = -Math.PI / 2; m.position.y = 0; p.add(m); this.eng.scene.add(p); m = p; } m.visible = true; return m; }
  arrowFree(m) { m.visible = false; this.arrows.push(m); }
  arrowFall(x, y, z) { const m = this.arrowMesh(), T = .22; let t = 0; const f = () => { t += .016; const k = Math.min(1, t / T); m.position.set(x + (1 - k) * 2, y + .35 + (1 - k) * 12, z - (1 - k) * 1); m.quaternion.setFromUnitVectors(U_UP, V.set(-2, -12, 1).normalize()); if (k < 1) this.later(.016, f); else { this.fxs.dust(x, y, z, 1, .6); this.later(1.4, () => this.arrowFree(m)); } }; f(); }
  // ---- 戦い ----
  startBattle(boss) { const b = this.battle; if (b.on) { if (boss) b.boss = boss; return; } this.battle = { on: true, t: 0, end: 0, kills: [], exp: 0, gold: 0, drops: {}, ups: [], boss: boss || this.foes.find(f => f.boss && f.mode !== 'idle') || null, lv0: this.hero.p.lv }; for (const a of this.party) { if (a.key !== 'lila') a.body.setCombat(true); a.sheathT = 0; if (a.body.sheathed) a.body.sheath(false); } this.emit('battle', this.battle); this.stat('battle'); }
  killed(f, by) {
    const b = this.battle, p = this.hero.p; b.kills?.push(f.kind); p.kills[f.kind] = (p.kills[f.kind] || 0) + 1; this.stat('kill'); this.emit('kill', f); if (f.noReward) return; const e = f.boss ? f.m.exp ?? f.lv * 5 : R.expGain(p.lv, f.lv), g = f.boss ? f.m.gold ?? f.lv * 30 : R.goldOf(f.lv); const G = Math.round(g * (p.job === 'thief' ? 1.2 : 1)); b.exp = (b.exp || 0) + e; b.gold = (b.gold || 0) + G; p.gold += G; const bon = (p.job === 'thief' ? .05 : 0) + (R.resonance(p)?.rate || 0) * .25; const D = f.m.drops || {}; for (const id in D) if (Math.random() < D[id] + bon) this.loot(id, f); if (b.res && !b.resDrop && RES_DROP[f.area || this.area]) { const [id, c] = RES_DROP[f.area || this.area]; if (Math.random() < c + .15) { b.resDrop = 1; this.loot(id, f); } } const rl = RELIC[f.kind]; if (rl && Math.random() < (f.boss ? BOSS_RATE : RELIC_RATE) * (p.job === 'thief' || p.job === 'ninja' ? 1.5 : 1) * (f.elite ? 3 : 1)) this.relic(rl, f); this.gainExp(e);
  }
  loot(id, f) { const b = this.battle; b.drops = b.drops || {}; b.drops[id] = (b.drops[id] || 0) + 1; R.give(this.hero.p, id); this.later(.7, () => this.sfx('item_get')); this.toast((EQUIPS[id] || ITEMS[id]).name + 'を手に入れた', { icon: EQUIPS[id] ? 'eq' : 'item', rare: !!EQUIPS[id] || (ITEMS[id]?.price >= 200) }); this.emit('loot', id); }
  // 迷宮の、めったに出ない武具
  relic(id, f) { const b = this.battle, p = this.hero.p, e = EQUIPS[id]; b.drops = b.drops || {}; b.drops[id] = (b.drops[id] || 0) + 1; R.give(p, id); if (!(p.relics ??= []).includes(id)) p.relics.push(id); this.fxs.pillar(f.pos.x, f.pos.y, f.pos.z, .45, 10, { col: COL.gold, life: 2 }); this.fxs.circle(f.pos.x, f.pos.y, f.pos.z, 1.8, { col: COL.gold, life: 2 }); this.later(.5, () => { this.banner(e.name, 'relic'); this.audio?.jingle?.('j_item'); this.toast(`めったに出ない「${e.name}」。特性「${TRAITS[e.t].name}」`, { icon: 'eq', rare: 1 }); }); this.emit('relic', id); }
  gainExp(n) { const h = this.hero, p = h.p; if (n <= 0 || p.lv >= MAX_LV) return; const before = R.skills(p); p.hp = h.hp; p.mp = h.mp; const ups = R.addExp(p, n); if (!ups.length) return; h.hp = p.hp; h.mp = p.mp; h.refresh(); this.battle.ups?.push(...ups); this.fxs.levelup(h.pos.x, h.pos.y, h.pos.z); this.audio?.jingle?.('j_levelup'); const learned = R.skills(p).filter(s => !before.includes(s)); this.emit('levelup', { lv: p.lv, ups, learned }); this.hud?.levelup?.({ lv: p.lv, ups, learned }); for (const a of this.allies) a.level(this.allyLv()); }
  updBattle(dt) {
    const b = this.battle, on = this.foes.some(f => !f.dead && (f.mode === 'alert' || f.mode === 'fight') && !f.untouch); if (!b.on) { if (on) this.startBattle(); return; } b.t += dt; if (on) { b.end = 0; return; } b.end += dt; if (b.end > (b.kills.length ? .9 : 1.6) && !this.holdBattle && !this.hero.dead) this.endBattle();
  }
  endBattle(quiet) { const b = this.battle; if (!b.on) return; b.on = false; this.shots.clear(); const h = this.hero; if (b.kills.length && !quiet) { if (h.p.job === 'priest') this.heal(h, h.maxHp * .1); this.emit('victory', b); this.hud?.result?.(b); } this.emit('battleEnd', b); h.lock = null; h.target = null; this.later(1.2, () => { if (!this.battle.on && !this.keepArms) for (const a of this.party) { if (a.dead) continue; a.body.setCombat(false); if (!a.body.sheathed && a.key !== 'lila') a.body.sheath(true); } }); for (const a of this.allies) if (a.down) a.downT = Math.min(a.downT, 1.2); }
  heroDown() { this.sfx('down'); this.hud?.down?.(true); const l = this.ally('lila'); this.slowmo(.35, .8, true); this.downAt = this.time; /* どの「倒れた」の時計かを数えておく。起こされたあとに、前の時計で負けにしないため */ const n = this.downs = (this.downs || 0) + 1, end = () => { if (this.downs !== n || !this.hero.dead) return; if (this.rising === n) this.later(.5, end); else this.gameOver(); }; this.later(!l || l.reviveUsed || this.noRevive ? 1.6 : 7, end); }
  reviveHero(l) { const h = this.hero, n = this.rising = this.downs; l.body.act('pray'); this.barkOf(l, 'revive'); this.sfx('heal', h.pos); this.fxs.circle(h.pos.x, h.pos.y, h.pos.z, 2.2, { col: COL.lilac, life: 1.6 }); this.later(.9, () => { if (this.rising === n) this.rising = 0; if (this.downs !== n || !h.dead || this.over) return; h.revive(.45); this.hud?.down?.(false); this.emit('revived'); }); }
  gameOver() { if (this.over) return; this.over = true; this.emit('gameover'); }
  barkOf(a, k) { this.emit('bark', a, k); }
  step(a, v) { const s = this.world.surface(a.pos.x, a.pos.z, a.pos.y); if (a.isHero || (a.team === 'hero' && this.camDist(a.pos) < 14)) this.sfx('step_' + s, a.pos, (a.isHero ? .5 : .22) * (v > 3 ? 1 : .6)); if (s === 'water') this.fxs.splash(a.pos.x, this.world.water(a.pos.x, a.pos.z) + .02, a.pos.z, v > 3 ? 1 : .5); else if (v > 5 && this.eng.q.parts > 500) this.fxs.dust(a.pos.x, a.pos.y, a.pos.z, 1, .7); }
  ultCam(h) { if (this.input.mode === 'none' || this.noUltCam) return; const y = h.yaw, s = Math.sin(y + .75), c = Math.cos(y + .75); const p = new THREE.Vector3(h.pos.x + s * 2.6, h.pos.y + .9, h.pos.z + c * 2.6); p.y = Math.max(p.y, this.world.floor(p.x, p.z, p.y + 1) + .3); this.cam.cut({ pos: p, look: new THREE.Vector3(h.pos.x, h.pos.y + 1.35, h.pos.z), fov: 40, t: .05, ult: 1 }); const e = { t: .42 }; this.realT = this.realT || []; this.realT.push([.42, () => { if (this.cam.shot?.ult) this.cam.release(.35); }]); }
  // ---- 毎フレーム ----
  tick(rdt) {
    rdt = Math.min(rdt, .1); const n = Math.max(1, Math.ceil(rdt / .034)), dt = rdt / n; this.real += rdt; if (this.realT) for (let i = 0; i < this.realT.length; i++) if ((this.realT[i][0] -= rdt) <= 0) this.realT.splice(i--, 1)[0][1]();
    this.input.frame(rdt, this.battle.on); if (this.paused) { this.menuTick?.(rdt); this.cam.update(0, rdt); this.audio?.update?.(rdt, this.cam.pos, this.cam.yaw); return; } let k = 1; if (this.slowT > 0) { this.slowT -= rdt; k = this.slowT <= 0 ? 1 : this.slowT < .15 ? lerp(1, this.slowK, this.slowT / .15) : this.slowK; } this.ts = k;
    const h = this.hero; for (let s = 0; s < n; s++) {
      const w = dt * k; this.time += w; this.director?.update(w); if (h) { this.floorY = h.pos.y; h.update(this.slowAll ? w : dt * Math.max(k, this.slowT > 0 ? .9 : 1)); h.lookPoint.set(h.pos.x, h.pos.y + 1.6, h.pos.z); }
      for (const a of this.allies) { this.floorY = a.pos.y; a.update(w); } for (let i = 0; i < this.foes.length; i++) { const f = this.foes[i]; this.floorY = f.pos.y; f.update(w); if (f.gone) i--; } for (const a of this.npcs) { this.floorY = a.pos.y; a.update(w); } this.shots.update(w); this.updDanger(w); this.timers(w); this.updBattle(w); this.systems?.(w);
    }
    this.fxs.update(rdt * k, this.cam.pos); this.cam.update(rdt * k, rdt); const p = this.eng.pipe.p; this.hurtK = Math.max(0, this.hurtK - rdt * 1.4); const low = h && !h.dead ? sat(1 - h.hp / h.maxHp / .28) * .45 : h?.dead ? .8 : 0; p.hurt = damp(p.hurt, Math.max(this.hurtK, low), 14, rdt); p.slow = damp(p.slow, this.slowT > 0 && !this.slowAll ? 1 : 0, 10, rdt); if (h) this.eng.focus.copy(this.cam.shot ? this.cam.look : h.pos);
    this.world.update(rdt, this.cam.pos, this.eng.focus); this.windVec.set(U.uWind.value.x, 0, U.uWind.value.y).multiplyScalar(.8); this.audio?.update?.(rdt, this.cam.pos, this.cam.yaw);
  }
  // 呼ばれた側が新しく足した予定は、次の回から数える
  timers(w) { const L = this.T, due = []; let j = 0; for (let i = 0; i < L.length; i++) { const e = L[i]; if ((e.t -= w) <= 0) due.push(e); else L[j++] = e; } L.length = j; for (const e of due) e.f?.(); }
  zoom = 1;   // 望遠で写しているときは、遠くの人も細かく描く
  draw(dt) { this.weather?.draw(); this.zoom = Math.tan(this.eng.camera.fov * Math.PI / 360) / .466; detailStep(); if ((this.tidyT = (this.tidyT || 0) + dt) > 8) { this.tidyT = 0; tidy(); } this.eng.render(dt); }
}
const U_UP = new THREE.Vector3(0, 1, 0);
