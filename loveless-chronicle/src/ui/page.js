// 右から差しこむ一枚の頁。メニューも店もこれに書く
import * as THREE from 'three';
import { U } from '../gfx/env.js';
import { h, add, ic, kbd, btn, setText, num, refill } from './dom.js';
import { icon, itemIcon } from './icons.js';
import { EQUIPS, ITEMS, STATS, STAT_NAME, STEP, SUB_NAME, RES, RES_OF, STRATS } from '../data/tables.js';
import { SKILLS, SKILL_OF } from '../data/skills.js';
import { TRAITS } from '../data/traits.js';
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
  hint(L) { refill(this.foot, hints(this.ui, L)); }
}
// ---- くらべる札 ----
export const allStats = p => ({ ...R.stats(p) });
export function withEquip(p, e, slot) { const q = { ...p, eq: { ...p.eq, [slot || EQUIPS[e.id].slot]: e } }; return R.stats(q); }
export function diffRows(a, b, o = {}) { return h('div.diff', STATS.filter(k => o.all || a[k] !== b[k] || a[k]).map(k => { const d = b[k] - a[k]; return h('div' + (d > 0 ? '.up' : d < 0 ? '.dn' : ''), h('span', STAT_NAME[k]), h('i', num(a[k])), d ? [h('em', '→'), h('b', num(b[k])), h('u', (d > 0 ? '+' : '−') + num(Math.abs(d)))] : h('b.eqv', '')); })); }
export const equipTags = e => { const b = EQUIPS[e.id], rt = b.res ? RES_OF[b.sub] : null; return h('div.tags', h('span', SUB_NAME[b.sub]), b.dur ? h('span' + (e.max && e.dur <= 5 ? '.warn' : ''), `耐久 ${e.dur ?? b.dur}/${e.max ?? b.dur}`) : null, rt ? h('span.res', { style: { '--c': (RES[rt].strat && STRATS.find(s => s.id === RES[rt].strat).color) || '#9a6d1f' } }, `共鳴 ${RES[rt].name} ${Math.round((b.res + (e.enh || 0) * .02) * 100)}%`) : null); };
// 成長率の書き方。1レベルで一段のびる見こみ
export const rate = (k, v, sign) => { const n = Math.round(v / STEP[k] * 100); return (sign ? n < 0 ? '−' : '+' : '') + Math.abs(n) + '%'; };
// 武具が、育つときに変えるもの
export const growLine = id => { const L = Object.entries(EQUIPS[id].g).sort((a, b) => b[1] - a[1]); return L.length ? h('p.grow', ic('pen'), h('span', '身につけて育つと、', L.map(([k, v], i) => [i ? '、' : '', h(v < 0 ? 'b.dn' : 'b', STAT_NAME[k] + rate(k, v, 1))]))) : null; };
// 枠に入れた技が、育つときに傾けるもの
export const leanLine = id => { const l = R.leanOf(id); return l ? h('p.grow', ic('pen'), h('span', '枠に入れて育つと、', h('b', STAT_NAME[l[0]] + rate(l[0], l[2], 1)))) : null; };
// 職・武具・技で決まる成長率の札。▲▼は、武具と技の助けと邪魔。200%をこえると、三段のびることがある
export const growMarks = (p, job) => { const G = R.growth(p, job); return h('div.gms', STATS.filter(k => k !== 'mp').map(k => h('div.gm.g' + G[k].n + (G[k].gear > 0 ? '.ge' : G[k].gear < 0 ? '.gd' : '') + (G[k].p > 2 ? '.lim' : ''), h('span', STAT_NAME[k]), h('b', Math.round(G[k].p * 100), h('small', '%')), h('i', G[k].p > 2 ? '限界突破' : G[k].gear > 0 ? '▲' : G[k].gear < 0 ? '▼' : '')))); };
export const growNote = () => h('p.gnote', `レベルが上がるとき、一段のびる見こみ。一段は、HPが${STEP.hp}、ほかは${STEP.atk}。100%をこえた分は、二段めの見こみになる。`, h('br'), '▲ 武具と技が助けている　▼ 邪魔している');
// この周の出来
const LUCK = [[6, '大当たり'], [2, '当たり'], [-2, 'ふつう'], [-6, 'いまひとつ'], [-1e9, 'はずれ']]; export const luckName = n => LUCK.find(x => n >= x[0])[1];
export const luckLine = p => { const L = R.fortune(p); return p.lv < 5 ? null : h('p.luck', '今回の育ち ', h('b', luckName(R.luckOf(p))), L.length ? h('small', '見こみとの差 ', L.map(([k, v], i) => [i ? '、' : '', STAT_NAME[k] + (v > 0 ? '+' : '−') + Math.abs(v)])) : null); };
export const skillLine = id => { const s = SKILLS[id]; return h('div.skl', h('span.skl-i', ic(id)), h('div', h('b', s.name), h('small', s.desc))); };
export const traitLine = (id, from) => h('div.skl.trait', h('span.skl-i', ic('t_' + id)), h('div', h('b', TRAITS[id].name), h('em', from || '特性'), h('small', TRAITS[id].desc)));
export function equipCard(ui, p, e, o = {}) {
  const b = EQUIPS[e.id], cur = p.eq[b.slot], same = cur === e, sk = [SKILL_OF[b.sub], e.skill].filter(Boolean); return h('div.card_', h('div.card-h', h('span.card-i', ic(b.sub)), h('div', h('b', R.nameOf(e)), equipTags({ ...R.newEquip(e.id), ...e }))), same ? h('p.mut', 'いま身につけている') : h('div', h('p.mut', cur ? `いま: ${R.nameOf(cur)}` : 'いま: なにも持っていない'), diffRows(R.stats(p), withEquip(p, e))), b.t ? traitLine(b.t) : null, growLine(e.id), o.noskill ? null : sk.map(skillLine));
}
export function itemCard(ui, id, o = {}) { const b = ITEMS[id]; return h('div.card_', h('div.card-h', h('span.card-i', { html: itemIcon(id, EQUIPS) }), h('div', h('b', b.name), h('div.tags', h('span', b.type === 'use' ? '使う品' : '素材')))), h('p', b.desc), o.n !== undefined ? h('p.mut', `持っている数 ${o.n}`) : null); }
export const iconOf = id => h('span.r-i', { html: itemIcon(id, EQUIPS) });
// ---- 人を画面の左に立たせる ----
const V = new THREE.Vector3();
export function showcase(ui, a, o = {}) {
  const g = ui.g, W = g.world, fov = o.fov || 30, D0 = (o.dist || 4.1) * Math.max(.7, a.h / 1.72), asp = ui.W / ui.H, up = ui.portrait && !o.top, q0 = o.yaw ?? .22, C = new THREE.Vector3(), E = new THREE.Vector3(a.pos.x, a.pos.y + a.h * .88, a.pos.z); let b = null;
  // 全身から胸の上まで。帳場や壁が手前に来ない、いちばん正面に近い構図をえらぶ
  for (const m of o.ly ? [1, .8] : [1, .78, .6, .46]) for (const q of [q0, -q0, .7, -.7, 1.2, -1.2, 1.9, -1.9, 2.6, 3.14]) {
    const d = D0 * m, ly = o.ly ?? .83 - .29 * Math.min(1, (m - .46) / .45), y = a.yaw + q; C.set(a.pos.x, a.pos.y + a.h * ly, a.pos.z); V.set(C.x + Math.sin(y) * d, C.y + (o.h ?? .25), C.z + Math.cos(y) * d); const f1 = W.ray(E, V, .22), f2 = W.ray(C, V, .1), s = (1 - m) * .9 + Math.abs(q - q0) * .5 + (f1 < .97 ? 3 + (1 - f1) * 4 : 0) + (f2 < .97 ? 1.3 : 0); if (!b || s < b.s - .001) b = { s, y, f: Math.min(1, f1), d, ly };
  }
  C.set(a.pos.x, a.pos.y + a.h * b.ly, a.pos.z);
  const d = Math.max(1.2, b.d * b.f - (b.f < .97 ? .1 : 0)), th = Math.tan(fov * Math.PI / 360) * d, off = (o.nx ?? (up ? 0 : ui.portrait ? 0 : .52)) * th * asp, dy = o.top ? -th * (o.ny ?? .46) : 0, rx = Math.cos(b.y) * off, rz = -Math.sin(b.y) * off, P = new THREE.Vector3(C.x + Math.sin(b.y) * d + rx, C.y + (o.h ?? .25) + dy, C.z + Math.cos(b.y) * d + rz); const gy = W.floor(P.x, P.z, P.y + .5) + .25; if (P.y < gy) P.y = gy; g.cam.cut({ pos: P, look: new THREE.Vector3(C.x + rx, C.y + dy, C.z + rz), fov, t: o.t ?? .45, sway: .01 }); g.eng.pipe.p.dof.set(o.dof ?? .55, d, 0); ui.reshoot = () => showcase(ui, a, { ...o, t: 0 }); { const S = U.uSunDir.value, lit = !W.inner && S.y > .06 && W.ray(E, V.copy(S).multiplyScalar(14).add(E), .08) > .97; g.cam.light = [1, .98, .95, lit ? .42 : 1.15]; } ui.clearStage(a, P); return { yaw: b.y, d };
}
