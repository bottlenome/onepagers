// 台本の絵に出る人の姿。まだ決まっていない人は、いまのゲームにある人の姿を仮に当てている
import { CAST, OPENERS, heroSpec, townsfolk } from '../../../src/data/cast.js';
import * as R from '../../../src/game/rules.js';
const ARM = { warrior: 'iron_sword', knight: 'steel_sword', mage: 'magic_staff', priest: 'magic_staff', thief: 'dagger', rune_knight: 'mithril_sword', paladin: 'steel_sword', sage: 'sage_staff', archmage: 'sage_staff', jobless: null, ninja: 'ninja_blade' };
export function heroAs(job, who = 'hero') { const p = R.newHero('主人公', 'warrior', { ...OPENERS[who] }); p.job = job; if (ARM[job]) p.eq.weapon = R.newEquip(ARM[job]); return { p, spec: heroSpec(p) }; }
const five = i => { const [job, look] = OPENERS.five[i], p = R.newHero('冒険者', job, look); return () => heroSpec(p, i > 1 && i < 4 ? { noWeapon: true } : {}); }, c = (k, o) => ({ ...CAST[k], ...o }), t = (n, o) => () => ({ ...townsfolk(n), ...o });
export const PEOPLE = {
  hero: 1, gate: 1, kanna: () => heroAs('warrior', 'kanna').spec, carrier: OPENERS.carrier, a1: five(0), a2: five(1), a3: five(2), a4: five(3), a5: five(4),
  marta: c('marta'), karla: c('karla'), irma: c('irma'), smith: t(343, { scale: .97 }), kid: t(265), mother: t(58), father: t(232), hans: c('farmer'), m1: t(45), m2: t(21), m3: t(71), m4: t(354), m5: t(332), m6: t(321),
  kmother: t(301, { pal: { hair: '#a8452f', main: '#6f7d5a', skin: '#ffe3d3' }, gear: [], wrinkle: .35 }), borgo: c('miner'), elza: c('elza'), mina: c('mina'), dan: t(321, { gear: [], hair: 'wolf', beard: 'goat', weapon: null, wrinkle: .25 }),
  king: c('king'), guard: c('guard'), captain: t(276, { outfit: 'villager', beard: 'full', wrinkle: .7, pal: { hair: '#9a9690', main: '#4f5f7e', skin: '#eec7a4' } }), merchant: t(71), townie: t(542), townman: t(531), doctor: t(214), nerine: c('nerine'), sequoia: c('sequoia'), elfkid: t(474), elf1: t(401), elf2: t(412), elf3: t(441), elfking: c('laurel', { weapon: null }),
  heath: { name: 'ヒース', kind: 'C', age: 'man', outfit: 'heath', head: 'n', hair: 'swept', beard: 'full', wrinkle: .6, pal: { hair: '#6f665c', skin: '#e2b48e' }, gear: [], weapon: null }, heathbed: { name: 'ヒース', kind: 'A', age: 'man', scale: 1.05, outfit: 'villager', head: 'n', hair: 'swept', beard: 'full', wrinkle: .6, pal: { hair: '#6f665c', skin: '#e2b48e', main: '#8b8f86' }, gear: [], weapon: null }, sion: c('sion', { weapon: null, age: 'oldm', wrinkle: .7 }), sionfight: c('sion', { age: 'oldm', wrinkle: .7 }),
  wolf: { mob: 'wolf' }, slime: { mob: 'slime' }, dragon: { boss: 'boss_dragon' }, frost: { boss: 'boss_laurel' }, black: { boss: 'boss_heath' }, kmon: () => ({ ...heroAs('warrior', 'kanna').spec, ghost: [.16, .08, .30, .80], scale: 1.18 }),
};
