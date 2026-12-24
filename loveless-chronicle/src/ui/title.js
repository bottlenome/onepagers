// 題字の画面と、はじまりの支度(難しさ・名前・職・姿)
import * as THREE from 'three';
import { h, add, ic, btn, kbd, pickRow } from './dom.js';
import { wordSVG } from './icons.js';
import { showcase, hints } from './page.js';
import { settingRows, clock } from './menu.js';
import { STATS, STAT_NAME, JOBS, BASIC, EQUIPS } from '../data/tables.js';
import { HAIRS, HAIRC, EYES, SKINS, LOOK0, CAST, heroSpec } from '../data/cast.js';
import { statueSpec } from '../story/ch1.js';
import { CHAPTERS } from '../story/steps.js';
import { TOWNS, INNER } from '../world/places.js';
import { Npc } from '../game/npc.js';
import * as R from '../game/rules.js';
import * as ST from '../game/state.js';
const DIFS = [['story', 'ものがたり', '敵の力が半分になる。物語を追いたい人に。'], ['normal', '標準', '見切りと作戦で戦う、いつもの手ざわり。'], ['hard', '修羅', '敵は速く、痛い。手をぬくと、すぐに倒れる。']]; export const diffDesc = d => DIFS.find(x => x[0] === d)?.[2] || '';
const rnd = n => Math.floor(Math.random() * n);
export class Title {
  constructor(ui) { this.ui = ui; this.g = ui.g; }
  async show() {
    const ui = this.ui, S = this.S = ST.slots(), done = this.done = S.some(s => s?.ended); this.on = true; const last = this.last = S.map((s, i) => [s, i]).filter(x => x[0]).sort((a, b) => b[0].at - a[0].at)[0]; await this.stage(done && last?.[0]?.ended ? last[0] : done ? S.find(s => s?.ended) : null); ui.audio?.music?.('title', 2); ui.audio?.amb?.('field');
    this.el = h('div.title', h('div.tl', h('div.logo', h('b', h('span', 'LOVE'), done ? null : h('span', 'LESS')), h('small', 'CHRONICLE')), h('p.tl-s', done ? '書かれたものは、在る。' : '欠けた一語の、年代記'), this.m = h('div.tl-m')), h('div.tl-f', h('a', { href: '../index.html' }, '← OnePagers'), h('a', { href: '../browser-rpg/index.html' }, '原作の Loveless Chronicle'), h('span', ui.saveNote(1)))); this.y = ui.layers.push(this.el, { focus: false }); ui.sync(); this.menu(ui.armed);
  }
  // 丘の木の下。石像のそばに、いつもの少女がいる。終わりのあとは、石像のかわりに
  async stage(end) {
    const g = this.g, W = g.world, sp = n => W.spot('lilac', n), P = async (k, spec, q, o = {}) => { const b = await g.makePerson(spec), n = new Npc(g, b, { key: 't_' + k, act: o.act, blind: 1, solid: false }); n.place(q.x, q.z, o.yaw ?? q.yaw, q.y); g.npcs.push(n); g.actors.add(b.group); n.scripted = function () { this.wantX = this.wantZ = 0; }; if (o.face) b.face = o.face; return n; }; this.L = []; const s = sp('statue'), c = sp('statue_c'), f = (q, r, d) => { const S = Math.sin(q.yaw), C = Math.cos(q.yaw), x = q.x + S * d - C * r, z = q.z + C * d + S * r; return { x, z, y: W.floor(x, z, q.y + 1), yaw: q.yaw }; };
    if (end) { this.L.push(await P('hero', heroSpec(end.p, { noWeapon: 1 }), f(s, .55, .3), { act: 'behind', face: 'smile' }), await P('lila', CAST.lila, f(s, -.55, .3), { act: 'hold', face: 'joy' })); } else { this.L.push(await P('statue', statueSpec({ job: 'warrior', look: LOOK0, eq: {} }), s, { act: 'kneel', face: 'closed' })); const q = f(s, -1.15, .1); this.L.push(await P('lila', CAST.lila, q, { act: 'sitg', yaw: s.yaw + .5, face: 'soft' })); }
    g.env.hour = end ? 9.2 : 17.4; g.env.frozen = true; W.snapAir = true; g.eng.focus.set(s.x, s.y, s.z); const wide = !this.ui.portrait, y0 = s.yaw + .38, set = t => { const y = y0 + Math.sin(t * .05) * .16, d = wide ? 5.6 : 6.6, o = wide ? -1.55 : 0, rx = Math.cos(y) * o, rz = -Math.sin(y) * o; return [s.x + Math.sin(y) * d + rx, s.y + (wide ? 1.05 : 1.2), s.z + Math.cos(y) * d + rz, s.x + rx, s.y + (wide ? 1.35 : .4), s.z + rz]; }; const v = set(0), sh = { pos: new THREE.Vector3(v[0], v[1], v[2]), look: new THREE.Vector3(v[3], v[4], v[5]), fov: 34, t: 0, sway: .02, tick: (q, t) => { const v = set(t); q.pos.set(v[0], v[1], v[2]); q.look.set(v[3], v[4], v[5]); } }; g.cam.cut(sh); g.cam.pos.copy(sh.pos); g.eng.pipe.p.dof.set(.22, 6, 0); void c;
  }
  clear() { const g = this.g; for (const n of this.L || []) { const i = g.npcs.indexOf(n); if (i >= 0) g.npcs.splice(i, 1); n.dispose(); } this.L = []; g.env.frozen = false; g.eng.pipe.p.dof.x = 0; g.cam.shot = null; }
  menu(armed) {
    const ui = this.ui, m = this.m; if (!armed) { const go = () => { if (this.armed) return; this.armed = 1; ui.arm(); ui.sfx('ui_ok'); this.menu(1); }; m.replaceChildren(h('p.tl-p', ui.mode === 'touch' ? '画面にふれて、はじめる' : '何かのキーか、クリックで、はじめる')); this.el.onclick = go; this.y.key = () => { go(); return true; }; return; } this.el.onclick = null; this.y.key = null; const last = this.last, B = (t, f, id, s) => btn(ui, [h('span', t), s ? h('small', s) : null], f, { cls: 'tm', id }); m.replaceChildren(); add(m, [last ? B('つづきから', () => this.go(last[1]), 'cont', `${last[0].p.name} ・ ${JOBS[last[0].p.job].name} Lv ${last[0].p.lv}`) : null, B('はじめから', () => this.fresh(), 'new'), this.S.some(Boolean) ? B('記録をえらぶ', () => this.slots(), 'slots') : null, B('設定', () => this.sets(), 'set')]); ui.layers.refocus(this.y);
  }
  modal(cls, title, kids, o = {}) { const ui = this.ui, e = h('div.modal.' + cls, h('h2', title), kids, h('div.mfoot', btn(ui, ['もどる', kbd(ui, 'back')], () => ui.layers.pop(y), { snd: 'ui_cancel' }))); const y = ui.layers.push(e, { back: () => ui.layers.pop(y), ...o }); return y; }
  sets() { this.modal('setm', '設定', h('div.setl', settingRows(this.ui, { boot: 1 }))); }
  info(s) { return s ? [h('b', s.p.name), h('span', `${JOBS[s.p.job].name} Lv ${s.p.lv}`), h('small', `${s.ended ? '結びのあと' : `第${'〇一二三四五六七'[s.ch]}章 ${CHAPTERS[s.ch] || ''}`} ・ ${s.inner ? INNER[s.inner].name : TOWNS[s.town]?.name || ''}`), h('small', `${clock(s.time)} ・ ${new Date(s.at).toLocaleString('ja-JP', { month: 'numeric', day: 'numeric', hour: '2-digit', minute: '2-digit' })}`)] : [h('b.mut', 'まだ、白い頁')]; }
  slots(pick) {
    const ui = this.ui; let y; const latest = () => this.S.map((s, i) => [s, i]).filter(x => x[0]).sort((a, b) => b[0].at - a[0].at)[0];
    const choose = async (s, i) => { if (pick) { if (s && await ui.ask('この頁に、書きなおす', ['書きなおす', 'やめる'], { sub: `${s.p.name}の記録は、消える。` }) !== 0) return; ui.layers.pop(y); pick(i); } else if (s) { ui.layers.pop(y); this.go(i); } };
    const erase = async (s, i) => { if (await ui.ask('記録を消す', ['消す', 'やめる'], { sub: `${s.p.name}(${JOBS[s.p.job].name} Lv ${s.p.lv})の記録。元には戻せない。`, def: 1 }) !== 0) return; ST.erase(i); this.S = ST.slots(); this.last = latest(); this.menu(1); ui.layers.pop(y); if (this.S.some(Boolean)) this.slots(); };
    const rows = this.S.map((s, i) => h('div.slw', btn(ui, [h('i', '一二三'[i]), ...this.info(s)], () => choose(s, i), { cls: 'sl_', id: 's' + i, off: !pick && !s }), s && !pick ? btn(ui, '消す', () => erase(s, i), { cls: 'btn sm', id: 'd' + i }) : null));
    y = this.modal('slm', pick ? 'どの頁に書く?' : '記録をえらぶ', h('div.sls', rows));
  }
  fresh() { const free = this.S.findIndex(s => !s); const go = i => this.level(i); if (free < 0) this.slots(go); else go(free); }
  level(slot) { const ui = this.ui, y = this.modal('lvm', '戦いの手ごたえ', [h('p.mut', 'いつでも、設定から変えられる。'), h('div.dfs', DIFS.map(([id, n, d], i) => btn(ui, [h('b', n), h('small', d)], () => { ui.layers.pop(y); const st = ST.newState('……', 'warrior', { ...LOOK0 }, id); st.slot = slot; this.start(st); }, { cls: 'df', id }))) ], { first: '[data-f=normal]' }); }
  go(i) { const st = ST.load(i); if (!st) return; st.slot = i; this.start(st); }
  async start(st) { const ui = this.ui; if (this.busy) return; this.busy = true; ui.fade(1, .8); ui.audio?.music?.(null, 1.2); await new Promise(r => setTimeout(r, 900)); ui.layers.pop(this.y, 10); this.clear(); this.on = this.busy = false; await ui.begin(st); }
}
// ---- 白い頁に、姿を書く ----
export async function create(ui) {
  const g = ui.g, D = g.director, st = g.state, look = { ...LOOK0, hair: 1, hc: 0 }, o = { name: '', job: 'warrior' }; const mk = () => { const p = R.newHero(o.name || '……', o.job, { ...look }); return p; }; D.busy = true; await g.setAllies([]); await D.put({ at: ['lilac', 'statue_c'], quiet: 1 }); D.T.whiten(1); for (const b of g.world.blanks) b.now = b.r; g.env.hour = 8.5; g.env.frozen = true; let seq = 0, busy = false, want = null; const H = () => g.hero;
  const show = async () => { want = mk(); if (busy) return; busy = true; while (want) { const p = want; want = null; const y = H().yaw; await g.setHero(p); const h1 = H(); h1.yaw = h1.body.group.rotation.y = y; h1.body.act?.('hold'); h1.body.face = 'neutral'; seq++; shoot(seq < 2 ? 0 : .35); } busy = false; }, shoot = t => { const full = H().p && m0 === 'look'; showcase(ui, H(), ui.portrait ? { top: 1, ny: full ? .3 : .5, dist: full ? 3 : 5.4, fov: 30, ly: full ? .78 : .54, dof: 0, yaw: .16, t } : { dist: full ? 2.5 : 4.3, ly: full ? .82 : .54, fov: 30, dof: 0, yaw: .2, t, nx: .46 }); }; let m0 = 'job'; await show(); g.paused = true;
  return new Promise(res => {
    const side = h('p.cr-d'), f = h('input', { type: 'text', maxlength: 10, autocomplete: 'off', placeholder: '名前', 'aria-label': '名前' }); f.addEventListener('input', () => { o.name = f.value.replace(/[\u0000-\u001f<>]/g, '').trim(); }); f.addEventListener('focus', () => nameR.classList.add('ed')); f.addEventListener('blur', () => nameR.classList.remove('ed')); f.addEventListener('keydown', e => { if (e.key === 'Enter' && !e.isComposing) { e.preventDefault(); f.blur(); ui.layers.refocus(y, 'job'); } }); const mode = m => { if (m0 !== m) { m0 = m; shoot(.45); } };
    const nameR = btn(ui, [h('small', '名前'), f], () => { f.focus(); }, { cls: 'cr-n', id: 'name', focus: () => mode('job') }); const row = (n, e, m) => { e._focus = () => mode(m || 'look'); return h('div.sr', h('span', n), e); }; const sw = (L, k) => pickRow(ui, L.map(c => h('i.sw', { style: { background: c } })), look[k], i => { look[k] = i; show(); }, { id: k }); const jb = pickRow(ui, BASIC.map(id => h('span.jbx', ic(JOBS[id].weapon), JOBS[id].name)), BASIC.indexOf(o.job), i => { o.job = BASIC[i]; say(); show(); }, { id: 'job' }); jb.classList.add('jobs'); let hr = h('div');
    const say = () => { const j = JOBS[o.job], top = STATS.map(k => [k, j.rate[k]]).sort((a, b) => b[1] - a[1]).slice(0, 3).map(x => STAT_NAME[x[0]]).join('・'); side.replaceChildren(h('b', j.name), ' ', j.desc, h('br'), h('small', `のびる力 ${top} ・ 天性「${j.passive[0]}」${j.passive[1]}`)); }, hairs = () => { const e = row('髪型', pickRow(ui, HAIRS[look.body].map(x => x[1]), look.hair % HAIRS[look.body].length, i => { look.hair = i; show(); }, { id: 'hair' })); hr.replaceWith(e); hr = e; }; const body = h('div.cr-b');
    const draw = () => { body.replaceChildren(); add(body, [nameR, h('h3', 'できること'), row('', jb, 'job'), side, h('h3', '姿'), row('体つき', pickRow(ui, ['しっかり', 'ほっそり'], look.body === 'B' ? 1 : 0, i => { look.body = 'AB'[i]; look.hair = 0; hairs(); show(); }, { id: 'body' }), 'job'), hr, row('髪の色', sw(HAIRC.map(x => x[0]), 'hc')), row('瞳', sw(EYES.map(x => x[0]), 'eye')), row('肌', sw(SKINS.map(x => x[0]), 'skin'))]); hairs(); say(); };
    const done = async () => { if (!o.name) { ui.toast('名前を、おしえて'); ui.sfx('ui_error'); ui.layers.refocus(y, 'name'); f.focus(); return; } if (await ui.ask(`${o.name}。${JOBS[o.job].name}。`, ['これで書く', 'もう少し'], { sub: 'リラが、本に書きとめる。' }) !== 0) return; ui.sfx('pen'); ui.layers.pop(y); ui.fade(1, 1.1, 'paper'); await new Promise(r => setTimeout(r, 1250)); g.paused = false; g.env.frozen = false; const p = R.newHero(o.name, o.job, { ...look, bare: undefined }); st.p = p; D.T.whiten(0); D.white = false; D.applyBlanks(); g.cam.shot = null; await g.setHero(p); g.eng.pipe.p.dof.x = 0; D.busy = false; ui.sync(); res(); D.play(D.step); };
    const rand = () => { look.body = 'AB'[rnd(2)]; look.hair = rnd(HAIRS[look.body].length); look.hc = rnd(HAIRC.length); look.eye = rnd(EYES.length); look.skin = rnd(SKINS.length); draw(); ui.layers.refocus(y, 'rand'); show(); }; const e = h('div.create', h('section.pg.cr', h('div.pg-bg'), h('header.cr-h', h('small', '声がする'), h('p', 'ねえ、起きて。'), h('p', '…この頁、まだ、まっ白なの。あなたのこと、書いてもいい?')), body, h('div.mfoot', btn(ui, [ic('flower'), 'おまかせ'], rand, { cls: 'btn', id: 'rand' }), btn(ui, [ic('pen'), 'これで書く'], done, { cls: 'btn pri', id: 'ok' })), h('footer.pg-f', hints(ui, [[[], '↑↓ えらぶ  ←→ かえる'], ['ok', '決める']]))));
    draw(); const y = ui.layers.push(e, { first: '[data-f=name]', key: k => { if (k === 'menu') return true; } }); ui.sync(); ui.fade(0, 1.2, 'paper');
  });
}
