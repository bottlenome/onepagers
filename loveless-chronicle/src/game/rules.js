// 能力・成長・経済・製作の計算。画面にも時間にも触れない(test/rules.mjs で検証)
import { STATS, INIT, MAX_LV, MAX_ENH, CARRY, CARRY_MEMORY, ENH_RATE, JOBS, EQUIPS, ITEMS, RES_OF, SYNTH, SMITH, RARE, MONSTERS, BOSSES, ADV_LV, DEATH_LOSS, BANK_FEE, STORE_FEE, SHOPS, ARENA, HP_UNIT } from '../data/tables.js';
import { SKILLS, SKILL_OF, LEAN, LEAN_RATE } from '../data/skills.js';

const zero = () => Object.fromEntries(STATS.map(k => [k, 0]));
export const newEquip = id => ({ id, enh: 0, dur: EQUIPS[id].dur, max: EQUIPS[id].dur });
export function newHero(name, job = 'warrior', look = {}) {
  const w = { warrior: 'wooden_stick', mage: 'wooden_staff', priest: 'wooden_staff', thief: 'dagger' }[job];
  const p = { name, job, look, lv: 1, exp: 0, hp: 1, mp: 1, base: zero(), grow: zero(), gold: 100, bank: 0, eq: { weapon: newEquip(w), armor: newEquip('cloth'), accessory: null }, bag: [], items: { herb: 3 }, store: { items: {}, eq: [] }, done: [], loops: 0, maxLv: 1, titles: [], title: '', kills: {}, boss: {}, memories: [], arena: 0, skillbar: [], heir: [], streak: 0, fell: false, brave: false, trail: [], wore: {}, from: null };
  const s = stats(p); p.hp = s.hp; p.mp = s.mp; return p;
}
export const naked = p => { const s = {}; for (const k of STATS) s[k] = INIT[k] + (p.base[k] || 0) + (p.grow[k] || 0); return s; };
export function stats(p) {
  const s = naked(p); for (const slot of ['weapon', 'armor', 'accessory']) { const e = p.eq[slot]; if (!e) continue; const b = EQUIPS[e.id]; for (const k in b.s) s[k] += b.s[k]; if (e.enh && slot !== 'accessory') { if (slot === 'weapon') s[b.sub === 'staff' ? 'matk' : 'atk'] += e.enh * 2; else s.def += e.enh * 2; } }
  return s;
}
// のびやすさ = 職 + 武器・防具・飾り + 枠に入れた技。1を超えた分は「必ず+1、さらに確率で+1」、0を割った分は職の決まったのびから引く
export function rates(p) { const r = { ...JOBS[p.job].rate }, add = (k, v) => { r[k] = (r[k] || 0) + v; }; for (const slot in p.eq) { const e = p.eq[slot]; if (e) for (const [k, v] of Object.entries(EQUIPS[e.id].g)) add(k, v); } for (const id of skillbar(p)) { const l = leanOf(id); if (l) add(l[0], l[2]); } return r; }
// 武具が、どの能力をのばすか(2=よくのびる 1=のびる -1=のびにくい)
export const growOf = id => Object.entries(EQUIPS[id].g).map(([k, v]) => [k, v < 0 ? -1 : v >= (k === 'hp' ? .84 : .35) ? 2 : 1]);
// 枠に入れた技が傾けるのび [能力, 1か2, 確率]
export const leanOf = id => { const l = LEAN[id]; return l ? [l[0], l[1], LEAN_RATE[l[1]] * (l[0] === 'hp' ? HP_UNIT : 1)] : null; };
// その職を、いまの武具と技で育てたときの、のびの大きさ(1レベルあたり)。 0〜3 の段と、武具と技が助けているか(1)邪魔しているか(-1)
export function growth(p, job = p.job) { const j = JOBS[job], q = job === p.job ? p : { ...p, job, heir: job === 'jobless' ? heirsOf(p) : [] }, r = rates(q), o = {}; for (const k of STATS) { const z = k === 'hp' ? 2 : 1, v = Math.max(0, (j.base[k] || 0) + (r[k] || 0)) / z, d = (r[k] || 0) - (j.rate[k] || 0), u = k === 'hp' ? .24 : .1; o[k] = { n: v >= 3 ? 3 : v >= 1.9 ? 2 : v >= .75 ? 1 : 0, gear: d > u - .001 ? 1 : d < -u + .001 ? -1 : 0 }; } return o; }
export const needExp = lv => lv * 10;
export function expGain(lv, mlv) { if (lv > mlv) { const d = lv - mlv; return d > 5 ? 0 : Math.max(1, Math.floor(15 + mlv - d * 4)); } return Math.floor(15 + mlv + (mlv - lv) * 2); }
export function levelUp(p, rnd = Math.random) { const j = JOBS[p.job], r = rates(p), gain = {}, lucky = {}, gear = {}; for (const k of STATS) { const x = r[k] || 0, own = j.rate[k] || 0, f = Math.floor(x + 1e-9), q = x - f; let g = (j.base[k] || 0) + f; const hit = q > 1e-9 && rnd() < q; if (hit) g++; g = Math.max(0, g); if (hit || f) { if (x > own + .01) gear[k] = 1; if (hit) lucky[k] = 1; } p.grow[k] += g; gain[k] = g; } wearing(p); p.lv++; p.maxLv = Math.max(p.maxLv, p.lv); const s = stats(p); p.hp = Math.min(s.hp, p.hp + gain.hp + Math.ceil(s.hp * .25)); p.mp = Math.min(s.mp, p.mp + gain.mp + Math.ceil(s.mp * .25)); return { lv: p.lv, gain, lucky, gear }; }
// 育つあいだ、どの武具を身につけていたか(彫り跡に残す)
function wearing(p) { p.wore ??= {}; for (const slot of ['weapon', 'armor', 'accessory']) { const e = p.eq[slot]; if (e) { const w = p.wore[slot] ??= {}; w[e.id] = (w[e.id] || 0) + 1; } } }
export const woreMost = p => ['weapon', 'armor', 'accessory'].map(s => Object.entries(p.wore?.[s] || {}).sort((a, b) => b[1] - a[1])[0]?.[0] || null);
// いまの周の彫り跡: どの職で、何を着けて、何がのびたか
export function traceNow(p) { const adv = JOBS[p.job].type === 'advanced', K = STATS.filter(k => k !== 'mp').map(k => [k, (p.grow[k] || 0) / (k === 'hp' ? 2.4 : 1)]).sort((a, b) => b[1] - a[1]); return { job: adv ? p.from || null : p.job, adv: adv ? p.job : null, lv: p.lv, kit: woreMost(p), up: K.filter(x => x[1] > 0 && x[1] >= K[0][1] * .62).slice(0, 3).map(x => x[0]) }; }
export function addExp(p, n, rnd) { const ups = []; if (p.lv >= MAX_LV) { p.exp = 0; return ups; } p.exp += n; while (p.lv < MAX_LV && p.exp >= needExp(p.lv)) { p.exp -= needExp(p.lv); ups.push(levelUp(p, rnd)); } if (p.lv >= MAX_LV) p.exp = 0; return ups; }

// 転職。下級職は Lv1 に戻り、のびた力の一部が身体に残る
export function canChange(p, job) { const j = JOBS[job]; if (!j || job === p.job) return false; if (j.type === 'hidden') return !!p.brave; if (j.type === 'advanced') return p.lv >= ADV_LV && JOBS[p.job].type === 'basic'; return true; }
export function previewChange(p, job, memory) { if (JOBS[job].type === 'advanced') return null; const n = naked(p), o = {}; for (const k of STATS) o[k] = INIT[k] + Math.floor((n[k] - INIT[k]) * (memory ? CARRY_MEMORY : CARRY)); return o; }
// いまの職で覚えた技。無職になると、これをそのまま受け継ぐ(その次の職には残らない)
// 無職が受け継ぐ技。前の職で覚えたものから HEIR 個まで選ぶ(選ばなければ、あとに覚えたもの)
export const HEIR = 2, heirsOf = (p, pick) => { const L = learned(p), P = (pick || []).filter((id, i, a) => L.includes(id) && a.indexOf(id) === i).slice(0, HEIR); return P.length ? P : L.slice(-HEIR); };
export const learned = p => (JOBS[p.job].skills || []).filter(([lv]) => p.lv >= lv).map(x => x[1]);
// 闘技場の結果。第一試合から順に、続けて一度も負けずに勝った数を数える。無職のまま勝ちぬいたら true(勇者への道がひらく)
export function arenaEnd(p, i, win) { if (!win) { p.streak = 0; if (p.job === 'jobless') p.fell = true; return false; } if (p.fell) return false; if (i === p.streak) p.streak++; if (p.job !== 'jobless' || p.brave || p.streak < ARENA.foes.length) return false; p.brave = true; return true; }
export function changeJob(p, job, memory = false, pick) {
  if (!canChange(p, job)) return false; if (!p.done.includes(p.job)) p.done.push(p.job);
  p.streak = 0; p.fell = false; if (JOBS[job].type !== 'advanced') { (p.trail ??= []).push({ ...traceNow(p), mem: memory ? 1 : 0 }); if (p.trail.length > 60) p.trail.shift(); p.heir = job === 'jobless' ? heirsOf(p, pick) : []; p.wore = {}; p.from = null; const n = naked(p); for (const k of STATS) p.base[k] = Math.floor((n[k] - INIT[k]) * (memory ? CARRY_MEMORY : CARRY)); p.grow = zero(); p.lv = 1; p.exp = 0; p.loops++; } else { p.from = p.job; for (const k of STATS) p.grow[k] += Math.floor((JOBS[job].base[k] || 0) * 3); }
  p.job = job; const s = stats(p); p.hp = s.hp; p.mp = s.mp; return true;
}
export function skills(p) { const o = learned(p); if (p.job === 'jobless') for (const id of p.heir || []) if (SKILLS[id]) o.push(id); for (const slot of ['weapon', 'armor', 'accessory']) { const e = p.eq[slot]; if (!e) continue; const id = SKILL_OF[EQUIPS[e.id].sub]; if (id && !o.includes(id)) o.push(id); if (e.skill && !o.includes(e.skill)) o.push(e.skill); } return o; }
// 技の枠4つ。自分で決めた並びを保ち、空きは覚えている技で埋める
export function skillbar(p) { const own = skills(p), bar = (p.skillbar || []).map(id => own.includes(id) ? id : null); while (bar.length < 4) bar.push(null); const rest = own.filter(id => !bar.includes(id)); for (let i = 0; i < 4; i++) if (!bar[i] && rest.length) bar[i] = rest.shift(); return bar.slice(0, 4); }
export function resonance(p) { const w = p.eq.weapon, a = p.eq.armor; let best = null, rate = 0; for (const e of [w, a]) { if (!e) continue; const b = EQUIPS[e.id], r = b.res ? b.res + e.enh * .02 : 0; rate += r; if (r && (!best || e === w)) best = best || RES_OF[b.sub]; } return best ? { type: best, rate } : null; }

// 魔物の能力。lv は階層
export function monster(id, lv, o = {}) {
  const b = BOSSES[id]; if (b) return { id, boss: true, ...b, maxHp: b.hp, level: b.lv };
  const m = MONSTERS[id], s = { hp: lv * 10 + 10, atk: Math.floor(lv * 3 + 2), def: lv * 2, matk: lv * 2, mdef: lv * 2, spd: lv * 2 + 2 }; if (m.resist === 'p') { s.def = Math.floor(s.def * 1.4); s.mdef = Math.floor(s.mdef * .7); } if (m.resist === 'm') { s.mdef = Math.floor(s.mdef * 1.4); s.def = Math.floor(s.def * .7); }
  s.hp = Math.round(s.hp * (o.hp || 2.4)); return { id, name: m.name, level: lv, ...s, maxHp: s.hp, resist: m.resist, special: m.special, drops: m.drops, boss: false };
}
// 敵から受ける傷は割合の式。引き算だと、鎧の厚い職は1、薄い職は半分も減ってしまう
export const foeDamage = (atk, def, rnd = Math.random) => Math.max(1, Math.round(atk * .52 * Math.pow(atk / (atk + def * .9), .8) + .5 + rnd() * 2));
// ボス戦の傷(与えるのも受けるのも)。攻めと守りの比がはっきり効く。引き算だと、倍率の高い技が守りを突き抜けて、どんな育て方でも通ってしまう
export const bossBlow = (atk, def, rnd = Math.random) => atk * 2.2 * Math.pow(atk / (atk + def), 4) * (.95 + rnd() * .1);   // 受けるほうは、もう一段きびしい
export const bossHit = (atk, def, rnd = Math.random) => { const r = atk / (atk + def); return atk * 1.15 * r * r * (.95 + rnd() * .1); };
export const damage = (atk, def, rnd = Math.random) => Math.max(1, Math.floor(atk - def * .5 + rnd() * 5 - 2));
export const goldOf = (lv, rnd = Math.random) => lv * 3 + Math.floor(rnd() * (lv * 2 + 1));

// ---- 持ち物 ----
export const has = (p, id, n = 1) => (p.items[id] || 0) >= n || (EQUIPS[id] && p.bag.filter(e => e.id === id && !e.enh).length >= n);
export const give = (p, id, n = 1) => { if (EQUIPS[id]) { for (let i = 0; i < n; i++) p.bag.push(newEquip(id)); } else p.items[id] = (p.items[id] || 0) + n; };
export const take = (p, id, n = 1) => { if (!has(p, id, n)) return false; if (EQUIPS[id]) { for (let i = 0; i < n; i++) p.bag.splice(p.bag.findIndex(e => e.id === id && !e.enh), 1); } else { p.items[id] -= n; if (p.items[id] <= 0) delete p.items[id]; } return true; };
export const nameOf = e => typeof e === 'string' ? (EQUIPS[e] || ITEMS[e])?.name || e : EQUIPS[e.id].name + (e.enh ? '+' + e.enh : '');
export const priceOf = id => (EQUIPS[id] || ITEMS[id]).price;
export const sellPrice = e => { const id = typeof e === 'string' ? e : e.id, b = EQUIPS[id]; if (!b) return Math.floor(ITEMS[id].price * .5); const v = b.price || 1200; return Math.floor(v * .5 * (1 + (e.enh || 0) * .25)); };
export function buy(p, shop, id, n = 1) { if (!SHOPS[shop][1].includes(id)) return 'なし'; const c = priceOf(id) * n; if (p.gold < c) return 'ゴールドが足りない'; p.gold -= c; give(p, id, n); return null; }
export function sell(p, e, n = 1) { if (typeof e === 'string') { if (!has(p, e, n)) return 0; const g = sellPrice(e) * n; take(p, e, n); p.gold += g; return g; } const i = p.bag.indexOf(e); if (i < 0) return 0; p.bag.splice(i, 1); const g = sellPrice(e); p.gold += g; return g; }
const fit = p => { const s = stats(p); p.hp = Math.min(p.hp, s.hp); p.mp = Math.min(p.mp, s.mp); };
export function equip(p, e) { const i = p.bag.indexOf(e); if (i < 0) return; const slot = EQUIPS[e.id].slot; p.bag.splice(i, 1); if (p.eq[slot]) p.bag.push(p.eq[slot]); p.eq[slot] = e; fit(p); }
export function unequip(p, slot) { if (!p.eq[slot]) return; p.bag.push(p.eq[slot]); p.eq[slot] = null; fit(p); }
export function useItem(p, id) { const it = ITEMS[id]; if (!it || it.type !== 'use' || !has(p, id)) return null; const s = stats(p); let hp = 0, mp = 0; if (it.hp) hp = Math.min(s.hp - p.hp, it.hp < 0 ? s.hp : it.hp); if (it.mp) mp = Math.min(s.mp - p.mp, it.mp < 0 ? s.mp : it.mp); if (!hp && !mp && (it.hp || it.mp)) return null; take(p, id); p.hp += hp; p.mp += mp; return { hp, mp }; }
// 武器の傷み。0になると壊れる(もともと0の武器は壊れない)
export function wear(p) { const e = p.eq.weapon; if (!e || !e.max) return null; e.dur--; if (e.dur <= 0) { p.eq.weapon = null; fit(p); return 'broken'; } return e.dur <= 5 ? 'low' : null; }
export const repairCost = e => Math.max(5, Math.floor((EQUIPS[e.id].price || 1500) * .2));
export function repair(p, e) { if (!e.max || e.dur >= e.max) return '傷んでいない'; const c = repairCost(e); if (p.gold < c) return 'ゴールドが足りない'; p.gold -= c; e.max = Math.max(1, Math.floor(e.max * .95)); e.dur = e.max; return null; }
// 強化: 失敗すると壊れる
export const enhCost = e => Math.floor((EQUIPS[e.id].price || 2500) * (e.enh + 1) * .3), canEnh = e => !!e && EQUIPS[e.id].slot !== 'accessory' && e.enh < MAX_ENH, enhRate = e => ENH_RATE[e.enh] || 0;
export function enhance(p, e, rnd = Math.random) { if (!canEnh(e)) return 'no'; const c = enhCost(e); if (p.gold < c) return 'gold'; p.gold -= c; if (rnd() < enhRate(e)) { e.enh++; return 'ok'; } for (const s in p.eq) if (p.eq[s] === e) p.eq[s] = null; const i = p.bag.indexOf(e); if (i >= 0) p.bag.splice(i, 1); fit(p); return 'broken'; }
export const canCraft = (p, r) => p.gold >= (r.fee || 0) && Object.entries(r.need).every(([id, n]) => has(p, id, n));
export function craft(p, r, rnd = Math.random) { if (!canCraft(p, r)) return null; p.gold -= r.fee || 0; for (const id in r.need) take(p, id, r.need[id]); if (rnd() >= r.rate) return { ok: false }; if (!EQUIPS[r.out]) { give(p, r.out); return { ok: true, id: r.out }; } const e = newEquip(r.out), pool = r.fee !== undefined && RARE[EQUIPS[r.out].slot]; if (pool && rnd() < RARE.chance) { let t = rnd() * pool.reduce((s, x) => s + x[1], 0); for (const [id, w] of pool) { t -= w; if (t <= 0) { e.skill = id; break; } } e.skill ||= pool[0][0]; } p.bag.push(e); return { ok: true, id: r.out, e, skill: e.skill }; }
export const RECIPES = { synth: SYNTH, smith: SMITH };
// 銀行と倉庫
export function deposit(p, n) { n = Math.min(n, p.gold); if (n <= 0) return 0; const fee = Math.floor(n * BANK_FEE); p.gold -= n; p.bank += n - fee; return n - fee; }
export function withdraw(p, n) { n = Math.min(n, p.bank); p.bank -= n; p.gold += n; return n; }
export function storeIn(p, x, n = 1) { if (p.gold < STORE_FEE) return 'ゴールドが足りない'; if (typeof x === 'string') { if (!take(p, x, n)) return 'なし'; p.store.items[x] = (p.store.items[x] || 0) + n; } else { const i = p.bag.indexOf(x); if (i < 0) return 'なし'; p.bag.splice(i, 1); p.store.eq.push(x); } p.gold -= STORE_FEE; return null; }
export function storeOut(p, x, n = 1) { if (typeof x === 'string') { if ((p.store.items[x] || 0) < n) return 'なし'; p.store.items[x] -= n; if (!p.store.items[x]) delete p.store.items[x]; give(p, x, n); } else { const i = p.store.eq.indexOf(x); if (i < 0) return 'なし'; p.store.eq.splice(i, 1); p.bag.push(x); } return null; }
export const dieLoss = p => { const g = Math.floor(p.gold * DEATH_LOSS); p.gold -= g; return g; };
export { SKILLS };
