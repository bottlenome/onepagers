// ルールの単体テスト: node test/rules.mjs
import assert from 'node:assert/strict';
import * as R from '../src/game/rules.js';
import * as ST from '../src/game/state.js';
import { ARENA, JOBS, EQUIPS, ITEMS, SHOPS, SYNTH, SMITH, MONSTERS, BOSSES, STATS, INIT, RES_DROP, STEP, DUE } from '../src/data/tables.js';
import { SKILLS, SKILL_OF, COMBO, ULT, BOW_ACT, LEAN } from '../src/data/skills.js';
let n = 0; const t = (name, f) => { f(); n++; };
t('表の参照がすべて存在する', () => {
  for (const [k, [, l]] of Object.entries(SHOPS)) for (const id of l) assert(EQUIPS[id] || ITEMS[id], k + ' ' + id);
  for (const r of [...SYNTH, ...SMITH]) { assert(EQUIPS[r.out] || ITEMS[r.out], r.out); for (const id in r.need) assert(EQUIPS[id] || ITEMS[id], id); assert(r.rate > 0 && r.rate <= 1); }
  for (const j in JOBS) for (const [, id] of JOBS[j].skills || []) assert(SKILLS[id], id); for (const e of Object.values(EQUIPS)) assert(SKILLS[SKILL_OF[e.sub]], e.id);
  for (const m of [...Object.values(MONSTERS), ...Object.values(BOSSES)]) { for (const d in m.drops) assert(EQUIPS[d] || ITEMS[d], d); if (m.special) assert(SKILLS[m.special]); } for (const a in RES_DROP) assert(ITEMS[RES_DROP[a][0]]);
  assert.equal(Object.keys(MONSTERS).length, 57, '原作と同じ57種'); assert.equal(Object.keys(SKILLS).length, 41, '原作の37の技と、勇者の4つ'); for (const id in SKILLS) assert(STATS.includes(LEAN[id]?.[0]) && [1, 2].includes(LEAN[id][1]), 'のびの傾きがない ' + id);
});
t('新しい主人公', () => { const p = R.newHero('テスト', 'warrior'), s = R.stats(p); assert.equal(s.hp, 35); assert.equal(s.atk, 7); assert.equal(p.hp, 35); assert.deepEqual(R.skillbar(p), ['slash', 'evasion', null, null]); });
t('経験値は原作どおり', () => { assert.equal(R.expGain(1, 1), 16); assert.equal(R.expGain(10, 20), 55); assert.equal(R.expGain(10, 8), 15); assert.equal(R.expGain(10, 4), 0); assert.equal(R.needExp(7), 70); });
t('成長と上限', () => { const p = R.newHero('a', 'warrior'); R.addExp(p, 99999, () => 0); assert.equal(p.lv, 30); assert.equal(p.grow.atk, 29 * STEP.atk, 'ぜんぶ当たると、毎回一段'); assert.equal(p.exp, 0); });
t('転職: 下級は半分残り、思い出で55%', () => {
  const mk = () => { const p = R.newHero('a', 'warrior'); R.addExp(p, 99999, () => 0); return p; }; let p = mk(); const g = R.naked(p).atk - INIT.atk; assert(!R.canChange(p, 'warrior')); assert(R.changeJob(p, 'mage')); assert.equal(p.lv, 1); assert.equal(p.base.atk, Math.floor(g * .5)); assert.equal(p.loops, 1); p = mk(); R.changeJob(p, 'mage', true); assert.equal(p.base.atk, Math.floor(g * .55));
  p = R.newHero('a', 'thief'); assert(!R.canChange(p, 'ninja')); p.lv = 15; assert(R.canChange(p, 'ninja')); R.changeJob(p, 'ninja'); assert.equal(p.lv, 15); assert(!R.canChange(p, 'knight'), '上級職から上級職へは直接移れない'); assert(R.canChange(p, 'mage'));
});
t('のびは、職・武器・防具・飾り・技で決まる。武具は何かをのびにくくする', () => {
  const p = R.newHero('a', 'warrior'), r0 = R.rates(p); p.eq.weapon = R.newEquip('steel_sword'); const r1 = R.rates(p); assert(r1.atk > r0.atk && r1.mdef < r0.mdef); p.eq.accessory = R.newEquip('power_ring'); assert(R.rates(p).atk > r1.atk + .2, '飾りと、飾りの技');
  for (const e of Object.values(EQUIPS)) if (Object.values(e.g).some(v => v > 0) && e.sub !== 'dragon') assert(Object.values(e.g).some(v => v < 0) || e.id === 'phantom_armor' || e.id === 'cursed_armor', '下がるのびがない ' + e.id);
  const k = R.newHero('a', 'warrior'); k.lv = 15; R.changeJob(k, 'knight'); k.lv = 30; k.skillbar = ['devastating_blow', 'power_strike', 'slash', null]; const a = R.rates(k); k.skillbar = ['iron_wall', 'shield_bash', 'evasion', 'slash']; const b = R.rates(k); assert(a.atk > b.atk && a.def < b.def, '枠の技で、のびが変わる');
  const q = R.newHero('a', 'mage'); q.eq.weapon = R.newEquip('demon_staff'); q.eq.accessory = R.newEquip('magic_amulet'); for (let i = 0; i < 20; i++) R.levelUp(q); assert(q.grow.atk >= 0, 'のびは負にならない');
});
t('のびは確率: 平均は表のとおり、外れつづけても借りの分までで当たる、200%をこえると三段', () => {
  const kn = () => { const p = R.newHero('a', 'warrior'); p.lv = 15; R.changeJob(p, 'knight'); p.lv = 1; p.loops = 1; p.eq.weapon = R.newEquip('steel_sword'); p.grow = Object.fromEntries(STATS.map(k => [k, 0])); return p; }, N = 400, S = {}; let q; for (let i = 0; i < N; i++) { const p = kn(); q = R.odds(p); while (p.lv < 30) R.levelUp(p); for (const k of STATS) S[k] = (S[k] || 0) + p.grow[k] / N; } for (const k of STATS) { const m = q[k] * STEP[k] * 29; assert(S[k] > m * .93 - 2 && S[k] < m * 1.09 + 2, `${k} ${S[k].toFixed(0)} / ${m.toFixed(0)}`); }
  const u = R.newHero('a', 'warrior'); while (u.lv < 30) R.levelUp(u, () => .9999); const w = R.odds(u); for (const k of STATS) assert(u.grow[k] >= (w[k] * 29 - DUE[0] - 1) * STEP[k], '運が悪くても、置いていかれない ' + k); assert(R.luckOf(u) < 0 && R.fortune(u).every(x => x[1] < 0));
  const p = kn(); assert(R.odds(p).hp > 1 && R.odds(p).hp < 2, '騎士の体力は、かならず一段、ときどき二段'); assert.equal(R.levelUp(p, () => .9999).gain.hp, STEP.hp); const r = R.levelUp(p, () => 0); assert.equal(r.gain.hp, STEP.hp * 2); assert(!r.burst.hp); JOBS.knight.rate.hp += 1.2; const z = R.levelUp(p, () => 0); JOBS.knight.rate.hp -= 1.2; assert.equal(z.gain.hp, STEP.hp * 3); assert(z.burst.hp && z.lucky.hp, '限界突破');
});
t('勇者も技を受け継ぐ。無職で受け継いだ技を、そのまま持っていける', () => {
  const p = R.newHero('a', 'warrior'); p.lv = 15; R.changeJob(p, 'knight'); p.lv = 25; R.changeJob(p, 'jobless', false, ['shield_bash', 'iron_wall']); p.brave = true; R.changeJob(p, 'hero'); assert.deepEqual(p.heir, ['shield_bash', 'iron_wall']); assert(R.skills(p).includes('iron_wall')); p.lv = 25; assert.deepEqual(R.heirPool(p), ['shield_bash', 'iron_wall', 'dawn_slash', 'rally', 'four_hands', 'last_line']);
  R.changeJob(p, 'jobless', false, ['iron_wall', 'last_line']); assert.deepEqual(p.heir, ['iron_wall', 'last_line'], '勇者の技と、受け継いだ技から選べる'); R.changeJob(p, 'thief'); assert.deepEqual(p.heir, []); p.lv = 15; R.changeJob(p, 'ninja'); p.lv = 25; R.changeJob(p, 'hero'); assert.deepEqual(p.heir, ['twin_strike', 'fatal_blow'], '上級職から、じかに勇者へも'); assert(R.growth(p, 'jobless').atk.p > 0);
});
t('無職: 前の職の技を受け継ぎ、次の職には残らない', () => {
  const p = R.newHero('a', 'warrior'); p.lv = 15; R.changeJob(p, 'knight'); p.lv = 25; assert(R.canChange(p, 'jobless')); R.changeJob(p, 'jobless'); assert.equal(p.lv, 1); assert.deepEqual(p.heir, ['iron_wall', 'devastating_blow'], '選ばなければ、あとの二つ'); assert(R.skills(p).includes('iron_wall') && !R.skills(p).includes('shield_bash'), '受け継ぐのは、一部だけ');
  { const q = R.newHero('a', 'warrior'); q.lv = 15; R.changeJob(q, 'knight'); q.lv = 25; R.changeJob(q, 'jobless', false, ['shield_bash', 'meteor', 'power_strike', 'iron_wall']); assert.deepEqual(q.heir, ['shield_bash', 'power_strike'], '選んだ技。覚えていない技と、三つめは入らない'); } p.lv = 20; assert(!R.canChange(p, 'knight'), '無職から上級職へは、じかに移れない'); assert(!R.canChange(p, 'jobless'));
  R.changeJob(p, 'mage'); assert.deepEqual(p.heir, []); assert(!R.skills(p).includes('iron_wall')); R.changeJob(p, 'jobless'); assert.deepEqual(p.heir, [], '下級職には、受け継ぐ技がない');
});
t('勇者: 無職で闘技場を無敗で勝ちぬくと、なれる', () => {
  const mk = () => { const p = R.newHero('a', 'warrior'); R.changeJob(p, 'jobless'); p.lv = 30; return p; }; const N = ARENA.foes.length, Z = N - 1; assert.equal(N, 15); let p = mk(); assert(!R.canChange(p, 'hero')); for (let i = 0; i < Z; i++) assert(!R.arenaEnd(p, i, true)); assert(!R.arenaEnd(p, Z, false)); assert.equal(p.streak, 0); for (let i = 0; i < N; i++) assert(!R.arenaEnd(p, i, true), '一度負けた無職は、もう数えない'); R.changeJob(p, 'warrior'); assert(!R.arenaEnd(p, 0, false) && !p.fell, '職のある人の負けは、関係ない'); R.changeJob(p, 'jobless'); p.lv = 30; assert(!R.arenaEnd(p, Z, true), '途中からでは数えない'); for (let i = 0; i < Z; i++) R.arenaEnd(p, i, true); assert(R.arenaEnd(p, Z, true)); assert(R.canChange(p, 'hero')); R.changeJob(p, 'hero'); assert.equal(p.lv, 1); p.lv = 30; assert(R.skills(p).includes('last_line'));
  p = mk(); for (let i = 0; i < 3; i++) R.arenaEnd(p, i, true); R.changeJob(p, 'mage'); assert.equal(p.streak, 0, '転職すると、数えなおし'); p.lv = 30; for (let i = 0; i < ARENA.foes.length; i++) assert(!R.arenaEnd(p, i, true), '職のある人は、なれない'); assert(!p.brave);
});
t('闘技場の表: Lv15 からの15人。階層は上がりつづけ、職は重ならず、賞品は本当にある品', () => {
  const F = ARENA.foes; assert.equal(F[0].lv, 15); for (let i = 1; i < F.length; i++) assert(F[i].lv > F[i - 1].lv); assert.equal(new Set(F.map(f => f.job)).size, 15); const names = new Set(Object.values(JOBS).map(j => j.name)); for (const f of F) { assert.equal(!names.has(f.job), !!f.x, f.job + ' の印'); assert.equal(f.k.length, 6); assert(f.hint && f.say); } assert.equal(F.filter(f => f.x).length, 5); for (const k in ARENA.prize) assert(EQUIPS[ARENA.prize[k]] && F[k - 1]);
});
t('前の記録: 6人の闘技場で勝ちぬいた数は、階層の合う所へ移る', () => {
  const mk = (arena, streak, v = 1) => { const s = ST.newState('a', 'warrior'); s.v = v; s.arena = arena; s.p.streak = streak; ST.save(s, 2); return ST.load(2); }; for (const [a, b] of [[0, 0], [1, 1], [3, 7], [5, 13], [6, 15]]) assert.equal(mk(a, 0).arena, b, a + '→' + b); assert.equal(mk(4, 2).p.streak, 4); assert(mk(6, 0).flags.arena_pz15); assert.equal(mk(3, 3, 2).arena, 3, '新しい記録は、そのまま'); const s = mk(3, 0); ST.save(s, 2); assert.equal(ST.load(2).arena, 7, '二度は移さない'); ST.erase(2);
});
t('魔物の能力', () => { const m = R.monster('kobold', 4, { hp: 1 }); assert.equal(m.hp, 50); assert.equal(m.atk, 14); assert.equal(m.def, 11); assert.equal(m.mdef, 5); });
t('店・装備・傷み・修理', () => { const p = R.newHero('a', 'warrior'); assert.equal(R.buy(p, 'town1_general', 'copper_sword'), null); assert.equal(p.gold, 50); R.equip(p, p.bag[0]); assert.equal(p.eq.weapon.id, 'copper_sword'); assert.equal(p.bag.length, 1); p.eq.weapon.dur = 1; assert.equal(R.wear(p), 'broken'); assert.equal(p.eq.weapon, null); const e = R.newEquip('iron_sword'); e.dur = 3; p.bag.push(e); p.gold = 100; assert.equal(R.repair(p, e), null); assert.equal(e.max, 33); assert.equal(p.gold, 60); });
t('強化は失敗で壊れる', () => { const p = R.newHero('a', 'warrior'); p.gold = 9999; assert.equal(R.enhance(p, p.eq.weapon, () => 0), 'ok'); assert.equal(R.stats(p).atk, 9); assert.equal(R.enhance(p, p.eq.weapon, () => .999), 'broken'); assert.equal(p.eq.weapon, null); });
t('合成と鍛冶', () => { const p = R.newHero('a', 'mage'); p.gold = 500; p.items = { herb: 2, copper_ore: 2 }; assert(R.craft(p, SYNTH[0], () => 0).ok); assert.equal(p.items.hi_herb, 1); assert(!p.items.herb); const r = R.craft(p, SMITH[0], () => 0); assert(r.ok && r.skill); assert.equal(p.gold, 480); assert.equal(R.craft(p, SMITH[0]), null); R.give(p, 'power_ring'); R.give(p, 'magic_amulet'); assert(R.craft(p, SYNTH[3], () => 0).ok); assert(p.bag.some(e => e.id === 'dragon_amulet')); assert(!p.bag.some(e => e.id === 'power_ring')); });
t('銀行・倉庫・死', () => { const p = R.newHero('a', 'mage'); assert.equal(R.deposit(p, 100), 95); assert.equal(R.withdraw(p, 50), 50); assert.equal(R.storeIn(p, 'herb', 2), null); assert.equal(p.gold, 40); assert.equal(R.storeOut(p, 'herb', 2), null); assert.equal(p.items.herb, 3); p.gold = 100; assert.equal(R.dieLoss(p), 15); });
t('共鳴の型', () => { const p = R.newHero('a', 'warrior'); assert.equal(R.resonance(p), null); p.eq.weapon = R.newEquip('iron_sword'); p.eq.armor = R.newEquip('chainmail'); const r = R.resonance(p); assert.equal(r.type, 'fury'); assert(Math.abs(r.rate - .18) < 1e-9); });
console.log('OK', n, 'まもの', Object.keys(MONSTERS).length, '技', Object.keys(SKILLS).length);
