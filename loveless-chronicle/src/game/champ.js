// お城の闘技場の相手。ほかの人が育てた主人公を、その能力・技・特性のまま戦わせる
import { Boss } from './boss.js';
import { slipOf } from './combat.js';
import { SKILLS } from '../data/skills.js';
import { EQUIPS } from '../data/tables.js';
import { TK } from '../data/traits.js';
import { MOVE } from '../data/bosses.js';
import { traitsOf } from '../data/guests.js';
const { M, S, C, N, O, K } = MOVE, PHYS = t => t === 'physical' || t === 'hybrid';
// 一対一が、およそ20〜90秒で決まるように。HP は hp 倍して add を足し、技の威力は、相手に見える予兆のあるぶん、主人公が使うときより小さくする
export const CHAMP = { hp: 5, add: 900, base: .5, k: .36, heal: .2, cd: 1.15 };
const pw = v => +(CHAMP.base + v * CHAMP.k).toFixed(2);
// 主人公の技 → 相手が使う形。当たり方と、名と、待ち時間を引き継ぐ
export function moveOf(id, bow) {
  const s = SKILLS[id], o = { name: s.name, type: s.type, magic: s.type === 'magical' || s.type === 'hybrid' ? 1 : 0, elem: s.elem, crit: s.crit, brk: s.brk, slow: s.slow, w: 1.6, mp: s.cost }, p = pw(s.power || 0), cd = s.cd * CHAMP.cd, big = s.power >= 2 ? 1 : 0;
  if (s.type === 'heal') return { act: 'pray', kind: 'mend', k: s.power * CHAMP.heal, cd, range: [0, 40], name: s.name, w: 3, mp: s.cost }; if (s.type === 'buff') return { act: s.act, kind: 'buff', fx: s.effect, n: s.n, dur: s.dur, cd, range: [0, 40], name: s.name, w: 1.3, mp: s.cost };
  if (bow && s.type === 'physical' && s.form !== 'area') return O('bow3', p, cd, [2, 24], { ...o, shot: 'arrow', v: 30, wind: .7 });
  if (s.form === 'arc') return M(s.act, s.reach, s.arc, pw(s.total || s.power), cd, [0, s.reach + 1], { ...o, heavy: big, multi: s.hits ? 1 : 0, wind: .65 }); if (s.form === 'blink') return { act: 'dash', kind: 'blink', reach: 3, arc: s.arc, pow: p, cd, range: [2, 18], ...o }; if (s.form === 'dash') return C(s.act, s.len + 2, s.width, p, cd, [1.5, s.len + 4], { ...o, wind: .7 });
  if (s.form === 'ring') return N(s.act, s.radius, p, cd, { ...o, wind: .95 }); if (s.form === 'cone') return { act: s.act, kind: 'breath', reach: s.reach + 1, arc: s.arc, dur: s.dur + .3, pow: p, cd, range: [1, s.reach], wind: .95, from: 'handL', ...o }; if (s.form === 'beam') return C(s.act === 'cast' ? 'staff3' : s.act, s.len, s.width, p, cd, [2, s.len], { ...o, still: 1, wind: 1, quakeLine: s.elem ? 0 : 1 });
  if (s.form === 'shot') return O(s.act === 'cast' ? 'staff1' : s.act, s.n > 1 ? +(p * .6).toFixed(2) : p, cd, [2, 22], { ...o, ...(s.wave ? { wave: 1, v: 17, r: 1.1, size: 1.9, col: s.elem } : s.radius ? { boom: s.radius, v: 15, size: .55 } : { count: s.n, spread: .3, home: 1.2 }) });
  if (s.at) return S(s.act, s.radius, 0, p, cd, [1, 11], { ...o, jump: 1 }); return K(s.act === 'rain' && !bow ? 'castup' : s.act, s.elem === 'ice' ? 'spike' : s.elem === 'meteor' ? 'meteor' : s.fx === 'arrows' ? 'arrows' : s.elem || 'light', s.radius, .7 + s.delay, p, cd, [0, 24], { ...o, sfx: s.elem === 'meteor' ? 'meteor_hit' : undefined, elem: s.elem || 'wind' });
}
// ふつうの攻撃。武器ごと
const BASE = {
  sword: [M('sword1', 3, 130, .8, 1.5, [0, 4], { wind: .5, chain: ['sword2', .95, 'sword3', .7] })], dagger: [M('dagger1', 2.8, 120, .46, 1.1, [0, 3.4], { wind: .4, chain: ['dagger2', 1, 'dagger3', .9, 'dagger5', .7] })],
  staff: [O('staff1', .6, 1.9, [2, 22], { count: 2, spread: .25, home: 1.4 }), N('plant', 4, .7, 7, { magic: 1, elem: 'arcane', wind: 1, kb: 13 })], bow: [O('bow1', .8, 1.6, [0, 24], { magic: 0, shot: 'arrow', v: 25 })], fist: [M('fist1', 2.4, 120, .55, 1, [0, 3.2], { wind: .4, chain: ['fist1', 1] })],
};
export function champSpec(q) {
  const id = q.eq[0]?.[0], sub = id ? EQUIPS[id].sub : 'fist', bow = sub === 'bow', T = traitsOf(q), far = sub === 'staff' || bow, moves = [...BASE[sub].map(k => ({ ...k, chain: k.chain && [...k.chain] })), ...q.bar.map(s => moveOf(s, bow))]; for (const k of moves) { if (T.thrift && k.mp) k.mp = Math.ceil(k.mp * TK.thrift); if (T.haste && k.name) k.cd *= TK.haste; }
  return { sub, sp: { walk: 1.8, run: 5.2 + Math.min(2.4, q.st.spd * .007), weight: .7, turn: 9, limit: [60, 25, '息が、あがってきた。'], keep: far ? 9 : 2, attacks: moves }, m: { id: 'guest', name: q.name, level: q.lv, boss: true, maxHp: Math.round(q.st.hp * CHAMP.hp + CHAMP.add), atk: q.st.atk, def: q.st.def, matk: q.st.matk, mdef: q.st.mdef, spd: q.st.spd, out: 1, resist: null, drops: {}, exp: 0, gold: 0 } };
}
export class Champ extends Boss {
  constructor(g, q, sp, m, body) { super(g, 'duel', sp, m, body); this.q = q; this.tr = traitsOf(q); this.jobsN = new Set([...q.path, q.job]).size; this.maxHp = this.hp = m.maxHp; this.hpK = this.maxHp / Math.max(1, q.st.hp); this.maxMp = this.mp = q.st.mp; }
  think(dt) { this.mp = Math.min(this.maxMp, this.mp + dt * (1 + this.maxMp * .02)); super.think(dt); }
  attack(k, t = this.target) { const r = super.attack(k, t); if (r && k.mp && !k.paid) this.mp = Math.max(0, this.mp - k.mp); return r; }
  evade(a, h) { if (h.blank || h.quiet || this.stunT > 0 || this.broken > 0 || Math.random() >= slipOf(this, a)) return false; this.inv = .3; this.edge = this.g.time + 3; this.g.num(this, 'かわした', 'guard'); this.g.sfx('dodge', this.pos); return true; }
  buffUp(k) { const d = super.buffUp(k); if (d && k.n) { const f = d.shot; d.shot = () => { f(); if (this.fx[k.fx]) this.fx[k.fx].n = k.n; }; } return d; }
  // 力溜めと精神集中。主人公と同じで、次の一撃が2倍
  outMul(h) { let m = this.q.job === 'hero' && this.hp < this.maxHp * .5 ? 1.25 : 1; for (const [f, ok] of [['atkup', PHYS(h.type)], ['matkup', h.type === 'magical']]) if (ok && this.fx[f]) { m *= 2; this.fx[f].t = Math.min(this.fx[f].t, .4); } return m; }
  inMul(h, a) { return super.inMul(h, a) * (this.q.job === 'warrior' ? .9 : 1); }
}
