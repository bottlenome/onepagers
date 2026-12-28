// 冒険の記録。localStorage が使えない所では、その場限りの記憶で動く
import { newHero, HEIR } from './rules.js';
const KEY = 'loveless-chronicle', SET = KEY + '-settings', OLD = 'onepagers-browser-rpg';
const mem = {}; let ok = null;
const store = { get ok() { if (ok === null) { try { localStorage.setItem(KEY + '-t', '1'); localStorage.removeItem(KEY + '-t'); ok = true; } catch { ok = false; } } return ok; }, get(k) { try { return this.ok ? localStorage.getItem(k) : mem[k] ?? null; } catch { return mem[k] ?? null; } }, set(k, v) { mem[k] = v; try { if (this.ok) localStorage.setItem(k, v); return this.ok; } catch { return false; } }, del(k) { delete mem[k]; try { if (this.ok) localStorage.removeItem(k); } catch { } } };
export const canSave = () => store.ok;
export const VERSION = 2;
export function newState(name, job, look, diff = 'normal') { return { v: VERSION, p: newHero(name, job, look), step: 'c0', ch: 1, flags: {}, party: [], quests: {}, flowers: {}, chests: {}, ores: {}, stones: [], lost: [], seen: {}, hour: 9, day: 1, town: 'town1', pos: null, inner: null, diff, time: 0, blanks: 0, mem: 0, arena: 0, shadow: 0, heath: 0, ended: false, snaps: [], stats: { kill: 0, perfect: 0, down: 0, res: 0, ult: 0, ask: 0, askOk: 0, love: 0 }, bark: {}, ship: '', at: Date.now() }; }
export function save(S, slot = 0) { S.at = Date.now(); return store.set(`${KEY}-${slot}`, JSON.stringify(S)); }
export function load(slot = 0) { try { const s = JSON.parse(store.get(`${KEY}-${slot}`)); if (!s || !s.p || !s.p.eq) return null; return migrate(s); } catch { return null; } }
export const erase = (slot = 0) => store.del(`${KEY}-${slot}`);
export const slots = () => [0, 1, 2].map(load);
function migrate(s) { const n = newState(s.p.name, 'warrior', s.p.look); for (const k in n) if (s[k] === undefined) s[k] = n[k]; for (const k in n.stats) s.stats[k] ??= 0; for (const k in n.p) if (s.p[k] === undefined) s.p[k] = n.p[k]; delete s.p.kept; if (s.p.heir.length > HEIR) s.p.heir = s.p.heir.slice(-HEIR); if (!(s.v >= 2)) {          // 闘技場が6人から15人になった。前の6人の階層に合わせて、ぬいた数を移す
    const to = k => k && k * 3 - 2; if (s.arena > 5) { s.arena = 15; s.flags.arena_pz15 = 1; } else s.arena = to(s.arena); s.p.streak = to(s.p.streak);
  } s.v = VERSION; return s; }
// もらった栞(お城の闘技場)。どの記録からも使える。文字のまま置き、使うたびに確かめなおす。[{ c: 文字, w: 勝ち, l: 負け }]
const SHELF = KEY + '-shiori', MANY = 40;
export function shelf() { try { const L = JSON.parse(store.get(SHELF) || '[]'); return Array.isArray(L) ? L.filter(e => e && typeof e.c === 'string').slice(0, MANY).map(e => ({ c: e.c, w: e.w | 0, l: e.l | 0 })) : []; } catch { return []; } }
export const keepShelf = L => store.set(SHELF, JSON.stringify(L.slice(0, MANY)));
export function putShelf(c) { const L = shelf(); if (L.some(e => e.c === c)) return false; keepShelf([{ c, w: 0, l: 0 }, ...L]); return true; }
export const DEF_SET = { quality: 'auto', bgm: .7, se: .8, amb: .6, sens: 1, invert: false, shake: true, num: true, text: 1, auto: true, blood: true, font: 1 };
export function settings() { try { return { ...DEF_SET, ...JSON.parse(store.get(SET) || '{}') }; } catch { return { ...DEF_SET }; } }
export const saveSettings = o => store.set(SET, JSON.stringify(o));
// 原作(browser-rpg)の記録。読むだけで、書きかえも送信もしない
export function oldSave() { try { const s = JSON.parse(store.get(OLD) || 'null'); const p = s?.player || s; if (!p || typeof p !== 'object') return null; const name = String(p.name || '').slice(0, 12), job = p.job || p.jobId || p.currentJob; if (!name) return null; return { name, job: typeof job === 'string' ? job : job?.id || null, lv: +p.level || +p.lv || 1 }; } catch { return null; } }
