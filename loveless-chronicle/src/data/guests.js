// お城の闘技場。育てた主人公を「栞」という文字に写して、ほかの人とやりとりする。サーバーがないので、文字のまま手渡しする
// 栞は、だれが書いたものかわからない。読むときは、形・長さ・知っている名か・力の上限を、ひとつずつ確かめる。名は文字としてしか画面に出さない
import { JOBS, STATS, EQUIPS, MAX_LV } from './tables.js';
import { SKILLS } from './skills.js';
import { TRAITS } from './traits.js';
import { HAIRS } from './cast.js';
import * as R from '../game/rules.js';
export const MARK = 'LC1.', PHRASES = ['よろしく。', '手かげんは、しない。', 'ためしに、殴ってみて。', 'これが、いちばん楽しい育て方。', '運が、よかっただけ。', '弱点は、さがして。', 'まだ、育てているところ。', '通りすがりです。'];
const SLOTS = ['weapon', 'armor', 'accessory'], LOOK = ['hair', 'hc', 'eye', 'skin'], CAP = { hp: 1500, mp: 800 }, TOP = 900, LONG = 1600;   // 力の上限。何百周しても、ここまでは届かない
// 主人公 → 栞の中身
export function guestOf(p, say = 0) { const st = R.stats(p), L = p.look || {}; return { name: p.name, job: p.job, lv: p.lv, loops: p.loops, say, st, look: { body: L.body || 'A', hair: L.hair | 0, hc: L.hc | 0, eye: L.eye | 0, skin: L.skin | 0, bare: !!L.bare }, eq: SLOTS.map(k => p.eq[k] ? [p.eq[k].id, p.eq[k].enh || 0] : null), bar: R.skillbar(p).filter(Boolean), train: p.train || null, path: [...p.trail.map(t => t.job), p.job].slice(-10) }; }
const sum = s => { let a = 7; for (const c of s) a = (a * 31 + c.charCodeAt(0)) >>> 0; return (a % 46656).toString(36).padStart(3, '0'); };
const b64 = s => { let o = ''; for (const b of new TextEncoder().encode(s)) o += String.fromCharCode(b); return btoa(o).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, ''); };
const un64 = s => new TextDecoder('utf-8', { fatal: true }).decode(Uint8Array.from(atob(s.replace(/-/g, '+').replace(/_/g, '/')), c => c.charCodeAt(0)));
export function encode(q) { const L = q.look, b = b64(JSON.stringify([q.name, q.job, q.lv, q.loops, q.say, STATS.map(k => q.st[k]), [L.body, ...LOOK.map(k => L[k]), L.bare ? 1 : 0], q.eq.map(e => e || 0), q.bar, q.train || 0, q.path])); return MARK + sum(b) + b; }
const own = (o, k) => typeof k === 'string' && Object.hasOwn(o, k), int = (v, a, b) => Number.isInteger(v) && v >= a && v <= b, arr = (v, n) => Array.isArray(v) && v.length <= n;
// 文字 → 中身。だめなら { bad: 理由 }
export function decode(text) {
  const no = bad => ({ bad }); if (typeof text !== 'string') return no('栞の文字ではない'); const m = /LC1\.([0-9a-z]{3})([A-Za-z0-9_-]+)/.exec(text.slice(0, LONG * 2).replace(/\s+/g, '')); if (!m) return no('栞の文字ではない'); if (m[2].length > LONG || sum(m[2]) !== m[1]) return no('文字が、途中で欠けている');
  let a; try { a = JSON.parse(un64(m[2])); } catch { return no('文字が、途中で欠けている'); }
  if (!arr(a, 11) || a.length !== 11) return no('読めない栞'); const [name, job, lv, loops, say, st, look, eq, bar, tr, path] = a, bad = no('読めない栞');
  const nm = typeof name === 'string' ? [...name.replace(/[\p{C}\p{Zl}\p{Zp}<>]/gu, '').trim()].slice(0, 10).join('') : ''; if (!nm || !own(JOBS, job) || !int(lv, 1, MAX_LV) || !int(loops, 0, 99999) || !int(say, 0, PHRASES.length - 1)) return bad;
  if (!arr(st, 7) || st.length !== 7 || !st.every((v, i) => int(v, 0, 1e6))) return bad; if (!st.every((v, i) => v <= (CAP[STATS[i]] || TOP)) || st[0] < 1) return no('力が大きすぎる。書きかえた栞のよう');
  if (!arr(look, 6) || look.length !== 6 || !own(HAIRS, look[0]) || !look.slice(1).every(v => int(v, 0, 63))) return bad;
  if (!arr(eq, 3) || eq.length !== 3 || !eq.every((e, i) => e === 0 || arr(e, 2) && own(EQUIPS, e[0]) && EQUIPS[e[0]].slot === SLOTS[i] && int(e[1], 0, 20))) return bad;
  if (!arr(bar, 4) || !bar.every(k => own(SKILLS, k)) || new Set(bar).size !== bar.length) return bad; if (tr !== 0 && !(own(TRAITS, tr) && TRAITS[tr].train)) return bad; if (!arr(path, 10) || !path.every(k => own(JOBS, k))) return bad;
  return { name: nm, job, lv, loops, say, st: Object.fromEntries(STATS.map((k, i) => [k, st[i]])), look: { body: look[0], ...Object.fromEntries(LOOK.map((k, i) => [k, look[i + 1]])), bare: !!look[5] }, eq: eq.map(e => e ? [e[0], e[1]] : null), bar: [...bar], train: tr || null, path: [...path] };
}
// 栞の人が持っている特性
export const traitsOf = q => { const o = {}; if (q.train) o[q.train] = 1; for (const e of q.eq) { const t = e && EQUIPS[e[0]].t; if (t) o[t] = 1; } return o; };

// ---- 見本の八人 ---- 作り手が、遊び手と同じしくみ(R.levelUp と R.changeJob)で育てた人たち。能力値は手で書かず、毎回ここで育てて出す
// path: [下級職, 上級職, 終わりのLv, 武具, 修行] のならび。種が同じなら、いつも同じ身体になる
const seeded = s => () => { s = s + 0x6D2B79F5 | 0; let t = Math.imul(s ^ s >>> 15, 1 | s); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; };
const SW = ['steel_sword', 'iron_armor', 'power_ring'], ST = ['sage_staff', 'magic_robe', 'magic_amulet'], DG = ['ninja_blade', 'ninja_garb', 'swift_boots'], SA = [
  { name: 'トゲマル', hint: '殴った人が、傷つく。', seed: 3, look: { body: 'A', hair: 1, hc: 2 }, path: [['priest', 'paladin', 26, SW], ['warrior', 'knight', 28, ['mithril_sword', 'cursed_armor', 'hp_ring'], 'body']], end: ['mithril_sword', 'cursed_armor', 'hp_ring'], train: 'leech', bar: ['shield_bash', 'iron_wall', 'slash'] },
  { name: 'コダマ', hint: '一本の矢が、二度あたる。', seed: 5, look: { body: 'B', hair: 2, hc: 3 }, path: [['warrior', 'knight', 24, SW], ['thief', 'ninja', 28, DG]], end: ['twin_bow', 'ninja_garb', 'power_ring'], train: 'eye', bar: ['arrow_rain', 'fatal_blow', 'shadow_strike'] },
  { name: 'ガンテツ', hint: 'HPの成長率が200%をこえる組み合わせ。減ってからが、こわい。', seed: 11, look: { body: 'A', hair: 0, hc: 0 }, path: [['warrior', 'knight', 30, ['iron_sword', 'headless_mail', 'miner_belt'], 'body'], ['warrior', 'knight', 30, ['iron_sword', 'headless_mail', 'miner_belt'], 'body'], ['warrior', 'knight', 30, ['iron_sword', 'headless_mail', 'miner_belt'], 'body']], end: ['mithril_sword', 'headless_mail', 'miner_belt'], train: 'grit', bar: ['devastating_blow', 'power_strike', 'iron_wall'] },
  { name: 'ホシミ', hint: 'MPがたっぷりあるうちに、大きな魔法をつづける。', seed: 8, look: { body: 'B', hair: 1, hc: 5 }, path: [['warrior', '', 16, SW], ['priest', 'sage', 28, ST], ['mage', 'archmage', 30, ['spirit_staff', 'star_robe', 'magic_amulet']]], end: ['spirit_staff', 'star_robe', 'magic_amulet'], train: 'thrift', bar: ['meteor', 'thunder', 'fireball', 'blizzard'] },
  { name: 'セッカ', hint: '技の待ち時間が短い。とぎれない。', seed: 21, look: { body: 'A', hair: 3, hc: 1 }, path: [['warrior', 'knight', 26, SW], ['mage', 'archmage', 28, ST], ['priest', 'sage', 28, ST], ['warrior', 'rune_knight', 30, ['clock_hand', 'mithril_armor', 'swift_boots']]], end: ['clock_hand', 'mithril_armor', 'power_ring'], train: 'leech', bar: ['rune_burst', 'rune_strike', 'rune_slash', 'quick_stab'] },
  { name: 'カスミ', hint: '速さに寄せて、弱化を重ねる。攻撃が、まず当たらない。', seed: 14, look: { body: 'A', hair: 5, hc: 6 }, path: [['thief', 'ninja', 30, DG], ['thief', 'ninja', 30, DG], ['warrior', 'knight', 28, SW], ['thief', 'ninja', 30, ['dew_dagger', 'phantom_armor', 'wind_feather']], ['thief', 'ninja', 30, ['dew_dagger', 'phantom_armor', 'wind_feather']]], end: ['dew_dagger', 'phantom_armor', 'wind_feather'], train: 'weaken', bar: ['twin_strike', 'shadow_strike', 'fatal_blow', 'smoke_bomb'] },
  { name: 'サイノメ', hint: 'ばくちの賽で育てて、いちばんよく出た身体。', seed: 2, best: 24, look: { body: 'B', hair: 8, hc: 4 }, path: [['warrior', 'knight', 28, SW], ['mage', 'archmage', 28, ST], ['priest', 'paladin', 30, SW], ['thief', 'ninja', 30, DG], ['warrior', 'knight', 30, ['mithril_sword', 'mithril_armor', 'gambler_dice']]], end: ['century_sword', 'mithril_armor', 'gambler_dice'], train: 'eye', bar: ['devastating_blow', 'power_strike', 'slash'] },
  { name: 'ナナシ', hint: '職がない。壊滅撃とメテオを、同じ手で使う。', seed: 9, look: { body: 'A', hair: 6, hc: 7 }, path: [['warrior', 'knight', 28, SW], ['priest', 'sage', 28, ST], ['thief', 'ninja', 30, DG], ['priest', 'paladin', 30, SW], ['mage', 'archmage', 30, ST], ['warrior', 'knight', 30, SW], ['jobless', '', 30, ['two_staff', 'demon_robe', 'nameless_ring'], '', ['devastating_blow', 'iron_wall']]], end: ['two_staff', 'demon_robe', 'dragon_amulet'], train: 'grit', bar: ['devastating_blow', 'iron_wall', 'magic_bolt', 'dragon_breath'] },
];
function grow(d, seed) {
  const rnd = seeded(seed), p = R.newHero(d.name, d.path[0][0], { eye: d.seed % 6, skin: d.seed % 3, ...d.look }), wear = L => SLOTS.forEach((k, i) => { p.eq[k] = L[i] ? R.newEquip(L[i]) : null; });
  d.path.forEach(([job, adv, lv, gear, train, heir], i) => { if (i) R.changeJob(p, job, false, heir); wear(gear); p.train = train || null; while (p.lv < lv) { if (adv && p.lv === 15) R.changeJob(p, adv); R.levelUp(p, rnd); } }); wear(d.end); for (const k of ['weapon', 'armor']) if (p.eq[k]) p.eq[k].enh = 1; p.train = d.train; p.skillbar = [...d.bar]; return p;
}
const best = d => { let p = grow(d, d.seed); for (let i = 1; i < (d.best || 1); i++) { const q = grow(d, d.seed + i * 97), t = o => R.stats(o).atk + R.stats(o).def + R.stats(o).hp * .3; if (t(q) > t(p)) p = q; } return p; };
export const people = () => SA.map(best);          // 試験で、遊び手の側にも立たせる
let made = null; export const samples = () => made ??= SA.map(d => ({ ...guestOf(best(d)), sample: 1, hint: d.hint }));
