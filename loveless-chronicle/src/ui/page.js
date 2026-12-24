// 右から差しこむ一枚の頁。メニューも店もこれに書く
import * as THREE from 'three';
import { h, add, ic, kbd, btn, setText, num } from './dom.js';
import { icon, itemIcon } from './icons.js';
import { EQUIPS, ITEMS, STATS, STAT_NAME, SUB_NAME, RES, RES_OF, STRATS } from '../data/tables.js';
import { SKILLS, SKILL_OF } from '../data/skills.js';
import * as R from '../game/rules.js';
export const hints = (ui, L) => h('div.hints', L.filter(Boolean).map(([k, t]) => h('span', [].concat(k).map(q => kbd(ui, q)), t)));
export class Page {
  // o: cls title sub icon who tabs[[id,名,絵]] tab onTab back key foot
  constructor(ui, o) {
    this.ui = ui; this.o = o; this.body = h('div.pg-b'); this.foot = h('footer.pg-f'); this.gold = h('b'); this.purse = h('div.purse', ic('gold'), this.gold); this.head = h('header.pg-h', o.icon ? h('span.pg-i', ic(o.icon)) : null, h('div.pg-t', o.sub ? h('small', o.sub) : null, h('h2', o.title || '')), this.purse, h('button.x', { type: 'button', 'aria-label': 'とじる', onclick: e => { e.stopPropagation(); ui.sfx('ui_cancel'); this.close(); } }, ic('close'))); this.sheet = h('section.pg' + (o.cls ? '.' + o.cls : ''), h('div.pg-bg'), this.head);
    if (o.tabs) { this.tabB = o.tabs.map(([id, n, i]) => h('button.tab', { type: 'button', onclick: e => { e.stopPropagation(); this.go(id); } }, ic(i || id), h('span', n))); add(this.sheet, [h('nav.tabs', kbd(ui, 'tabL'), this.tabB, kbd(ui, 'tabR'))]); } add(this.sheet, [this.body, this.foot]); this.el = h('div.pgw', this.sheet); this.y = ui.layers.push(this.el, { back: () => this.back(), focus: false, key: (k, r, c) => this.key(k, r, c), tab: d => this.turn(d), onpop: () => { this.dead = true; o.onclose?.(); ui.unpage(this); } }); ui.onpage(this, o); ui.sfx(o.snd || 'page'); this.money();
  }
  key(k, rep, code) { if (this.sub?.key?.(k, rep, code)) return true; if (k === 'menu') { this.close(); return true; } return this.o.key?.(k, rep, code); }
  back() { if (this.sub?.back?.()) return; this.close(); }
  close() { if (this.dead) return; this.sub?.leave?.(); this.ui.layers.pop(this.y); }
  turn(d) { const T = this.o.tabs; if (!T) return; const i = T.findIndex(t => t[0] === this.tab); this.go(T[(i + d + T.length) % T.length][0]); }
  go(id, quiet) { if (this.tab === id) return; this.sub?.leave?.(); this.tab = id; this.sub = null; this.tabB?.forEach((b, i) => b.classList.toggle('sel', this.o.tabs[i][0] === id)); if (!quiet) this.ui.sfx('ui_tab'); this.body.className = 'pg-b t-' + id; this.body.scrollTop = 0; this.o.onTab?.(id, this); }
  money() { const p = this.ui.g.state?.p; if (p) setText(this.gold, num(p.gold)); }
  // 中身を入れかえ、前と同じ所を選ぶ
  fill(kids, key) { const c = this.y.cur?.dataset.f, st = this.body.scrollTop; this.body.replaceChildren(); add(this.body, [].concat(kids)); this.body.scrollTop = st; this.ui.layers.refocus(this.y, key ?? c); this.money(); }
  hint(L) { this.foot.replaceChildren(hints(this.ui, L)); }
}
// ---- くらべる札 ----
export const allStats = p => ({ ...R.stats(p) });
export function withEquip(p, e, slot) { const q = { ...p, eq: { ...p.eq, [slot || EQUIPS[e.id].slot]: e } }; return R.stats(q); }
export function diffRows(a, b, o = {}) { return h('div.diff', STATS.filter(k => o.all || a[k] !== b[k] || a[k]).map(k => { const d = b[k] - a[k]; return h('div' + (d > 0 ? '.up' : d < 0 ? '.dn' : ''), h('span', STAT_NAME[k]), h('i', num(a[k])), d ? [h('em', '→'), h('b', num(b[k])), h('u', (d > 0 ? '+' : '−') + num(Math.abs(d)))] : h('b.eqv', '')); })); }
export const equipTags = e => { const b = EQUIPS[e.id], g = Object.keys(b.g || {}), rt = b.res ? RES_OF[b.sub] : null; return h('div.tags', h('span', SUB_NAME[b.sub]), b.dur ? h('span' + (e.max && e.dur <= 5 ? '.warn' : ''), `耐久 ${e.dur ?? b.dur}/${e.max ?? b.dur}`) : null, rt ? h('span.res', { style: { '--c': (RES[rt].strat && STRATS.find(s => s.id === RES[rt].strat).color) || '#9a6d1f' } }, `共鳴 ${RES[rt].name} ${Math.round((b.res + (e.enh || 0) * .02) * 100)}%`) : null, g.length ? h('span.gr', '育ち ' + g.map(k => STAT_NAME[k] + '+' + Math.round(b.g[k] * 100) + '%').join(' ')) : null); };
export const skillLine = id => { const s = SKILLS[id]; return h('div.skl', h('span.skl-i', ic(id)), h('div', h('b', s.name), h('small', s.desc))); };
export function equipCard(ui, p, e, o = {}) {
  const b = EQUIPS[e.id], cur = p.eq[b.slot], same = cur === e, sk = [SKILL_OF[b.sub], e.skill].filter(Boolean); return h('div.card_', h('div.card-h', h('span.card-i', ic(b.sub)), h('div', h('b', R.nameOf(e)), equipTags({ ...R.newEquip(e.id), ...e }))), same ? h('p.mut', 'いま身につけている') : h('div', h('p.mut', cur ? `いま: ${R.nameOf(cur)}` : 'いま: なにも持っていない'), diffRows(R.stats(p), withEquip(p, e))), o.noskill ? null : sk.map(skillLine));
}
export function itemCard(ui, id, o = {}) { const b = ITEMS[id]; return h('div.card_', h('div.card-h', h('span.card-i', { html: itemIcon(id, EQUIPS) }), h('div', h('b', b.name), h('div.tags', h('span', b.type === 'use' ? '使う品' : '素材')))), h('p', b.desc), o.n !== undefined ? h('p.mut', `持っている数 ${o.n}`) : null); }
export const iconOf = id => h('span.r-i', { html: itemIcon(id, EQUIPS) });
// ---- 人を画面の左に立たせる ----
const V = new THREE.Vector3();
export function showcase(ui, a, o = {}) {
  const g = ui.g, W = g.world, fov = o.fov || 30, d0 = (o.dist || 4.1) * Math.max(.7, a.h / 1.72), asp = ui.W / ui.H, up = ui.portrait && !o.top, C = new THREE.Vector3(a.pos.x, a.pos.y + a.h * (o.ly || .54), a.pos.z); let b = null; for (const q of [o.yaw ?? .22, -.22, .7, -.7, 1.2, -1.2, 1.9, -1.9, 2.6, 3.14]) { const y = a.yaw + q; V.set(C.x + Math.sin(y) * d0, C.y + (o.h ?? .25), C.z + Math.cos(y) * d0); const f = W.ray(C, V, .25); if (!b || f > b.f + .05) b = { y, f }; if (f > .97) break; }
  const d = Math.max(1.2, d0 * b.f - (b.f < 1 ? .1 : 0)), th = Math.tan(fov * Math.PI / 360) * d, off = (o.nx ?? (up ? 0 : ui.portrait ? 0 : .52)) * th * asp, dy = o.top ? -th * (o.ny ?? .46) : 0, rx = Math.cos(b.y) * off, rz = -Math.sin(b.y) * off, P = new THREE.Vector3(C.x + Math.sin(b.y) * d + rx, C.y + (o.h ?? .25) + dy, C.z + Math.cos(b.y) * d + rz); const gy = W.floor(P.x, P.z, P.y + .5) + .25; if (P.y < gy) P.y = gy; g.cam.cut({ pos: P, look: new THREE.Vector3(C.x + rx, C.y + dy, C.z + rz), fov, t: o.t ?? .45, sway: .01 }); g.eng.pipe.p.dof.set(o.dof ?? .55, d, 0); ui.reshoot = () => showcase(ui, a, { ...o, t: 0 }); return { yaw: b.y, d };
}
