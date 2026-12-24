// 画面のまとめ役。進行役と舞台とゲームからの呼び出しを、それぞれの部品へわたす
import { h, add, ic, btn, kbd, label } from './dom.js';
import { setup } from './art.js';
import { Layers } from './dom.js';
import { icon, wordSVG } from './icons.js';
import { Hud } from './hud.js';
import { Talk, rich } from './talk.js';
import { Menu, bloom } from './menu.js';
import { facility } from './shops.js';
import { Title, create, diffDesc } from './title.js';
import { showcase } from './page.js';
import { Atlas } from './map.js';
import { AREAS } from '../data/tables.js';
import { FLOWERS } from '../world/places.js';
import * as ST from '../game/state.js';
import { clamp } from '../core/util.js';
export class UI {
  constructor(root, g, audio) {
    this.root = root; this.g = g; this.audio = audio; this.set = ST.settings(); setup(root); this.mode = g.input.mode === 'kb' && matchMedia('(pointer: coarse)').matches ? 'touch' : g.input.mode; g.input.mode = this.mode; this.running = false; this.pages = []; this.stage = h('div.stage'); this.top = h('div.topl'); this.lay = h('div.lays'); this.hudL = h('div.hudl'); add(root, [this.hudL]); this.layers = new Layers(this, this.lay); const r = this.root; this.root = this.hudL; this.hud = new Hud(this); this.root = this.stage; this.talk = new Talk(this); this.root = r; add(root, [this.stage, this.top, this.lay]); this.stage.before(this.talk.veil); this.top.append(this.hud.ts);
    const I = g.input; I.ui = { wants: () => this.wants(), key: (k, rep, c) => this.key(k, rep, c), scroll: d => this.scroll(d) }; I.onMode = m => this.setMode(m); I.onUnlock = () => { if (this.running && !g.over) this.openMenu(); }; addEventListener('pointerdown', e => { if (e.pointerType === 'touch') I.set('touch'); else if (I.mode !== 'kb') I.set('kb'); this.arm(); }, true); addEventListener('resize', () => this.resize()); addEventListener('orientationchange', () => setTimeout(() => this.resize(), 250)); document.addEventListener('visibilitychange', () => { if (document.hidden) { audio?.hush?.(1); if (this.running && !this.layers.top && !this.talk.on && !g.paused) this.openMenu(); } else audio?.hush?.(0); }); g.on('create', () => create(this)); this.setMode(this.mode, 1); for (const k in this.set) this.applySet(k, 1); this.resize();
  }
  get st() { return this.g.state; } get portrait() { return this.W < this.H * .92; }
  // ---- 大きさと入力の種類 ----
  resize() { const W = this.W = innerWidth, H = this.H = innerHeight, touch = this.mode === 'touch', P = W < H; let em = P ? clamp(W / 32, 11.5, 19) : clamp(Math.min(W / 82, H / 42), touch ? 11.2 : 11.5, 24); em *= this.set.font || 1; this.em = em; document.documentElement.style.fontSize = em + 'px'; const c = this.root.classList; c.toggle('narrow', W / em < 58); c.toggle('port', P); c.toggle('short', H / em < 34); this.hud?.resize(W, H); this.onResize?.(W, H); for (const p of this.pages) p.sub?.resize?.(); if (this.pages.length || this.creating) this.reshoot?.(); }
  setMode(m, first) { this.mode = m; for (const k of ['kb', 'pad', 'touch']) this.root.classList.toggle(k, k === m); for (const e of this.root.querySelectorAll('kbd.k')) label(e, m); if (!first) this.resize(); }
  applySet(k, boot) { const S = this.set, g = this.g, A = this.audio; if (k === 'bgm' || k === 'se' || k === 'amb') A?.vol?.(k, S[k]); if (k === 'sens') g.input.sens = S.sens; if (k === 'invert') g.input.invert = S.invert; if (k === 'shake') g.cam.shakeK = S.shake ? 1 : 0; if (k === 'font' && !boot) this.resize(); if (k === 'quality' && !boot) this.onQuality?.(S.quality); if (!boot) ST.saveSettings(S); }
  sfx(id, v) { this.audio?.sfx?.(id, null, v); } arm() { this.armed = true; this.audio?.unlock?.(); }
  // ---- 入力の行き先 ----
  wants() { return !!this.layers.top || this.talk.on || !this.running || !!this.shotMode; }
  key(k, rep, c) { if (!this.armed) { this.arm(); } if (this.shotMode) return this.photoKey(k, rep, c); if (this.layers.top) return this.layers.key(k, rep, c); if (this.talk.on) { if (!rep) this.talk.key(k); return true; } }
  scroll(d) { if (!d) return; const P = this.pages.at(-1); if (!P || this.layers.top !== P.y) return; if (P.sub?.scroll) P.sub.scroll(d); else P.body.scrollTop += d * 900; }
  // いまの状態から、時間と入力と表示を決める
  sync() { const g = this.g, I = g.input, L = !!this.layers.top, page = this.pages.length > 0 || !!this.shotMode; if (!this.creating) g.paused = page || (this.running && L && !this.talk.on && !this.credits_); if (!this.talk.on) { const f = this.running && !L && !this.shotMode; if (f && I.ctx !== 'field') { I.ctx = 'field'; I.drain(); if (this.mode === 'kb' && this.relock) I.lock(); this.relock = false; } else if (!f && I.ctx === 'field') { this.relock = I.locked; I.ctx = 'ui'; I.drain(); I.unlock(); } } this.hud.show(this.running && !page && (!this.talk.on || this.talk.mini === 'hud' || this.words) && !L); }
  onScene(on, o) { this.running = true; this.sync(); if (!on) this.words = 0; }
  onpage(P, o) { this.pages.push(P); this.sync(); } unpage(P) { this.pages.splice(this.pages.indexOf(P), 1); if (!this.pages.length && this.g.hero && !this.talk.on) { this.g.cam.release(.45); this.g.cam.light = null; this.unhide(); this.g.eng.pipe.p.dof.x = 0; this.reshoot = null; } queueMicrotask(() => this.sync()); }
  // 見せたい一人だけを残して、カメラの前にかぶる人をかくす(頁をとじると戻る)
  clearStage(a, P) { this.unhide(); const g = this.g, ax = a.pos.x - P.x, az = a.pos.z - P.z, L = Math.hypot(ax, az) || 1; this.hid = [g.hero, ...g.allies, ...g.npcs].filter(o => { if (!o || o === a || !o.body?.group?.visible) return false; const x = o.pos.x - P.x, z = o.pos.z - P.z, k = (x * ax + z * az) / L; return k > -.5 && k < L + 3.5 && Math.abs(x * az - z * ax) / L < 1.9; }); for (const o of this.hid) o.body.group.visible = false; }
  unhide() { for (const o of this.hid || []) if (!o.gone) o.body.group.visible = true; this.hid = null; }
  closeAll() { for (const y of [...this.layers.L].reverse()) this.layers.pop(y, 160); this.sync(); }
  // ---- 毎フレーム ----
  frame(dt) { const g = this.g, I = g.input; if (this.running && I.ctx === 'field') { if (I.take('menu')) this.openMenu(); else if (I.take('map')) this.openMenu('map'); else if (I.take('photo')) this.photo(); if (I.take('walk')) { I.walk = !I.walk; this.toast(I.walk ? '歩く' : '走る', { icon: 'walk' }); } if (I.take('auto')) this.flipAuto(); } if (this.layers.n0 !== this.layers.L.length) { this.layers.n0 = this.layers.L.length; this.sync(); } this.hud.frame(dt); if (this.shotMode) this.photoTick(dt); }
  flipAuto() { const g = this.g, H = g.hero; if (g.noAuto) { this.toast('「オート」の文字が、消えている'); this.sfx('ui_error'); return; } H.auto_ = !H.auto_; H.autoOn = H.auto_ && g.inBattle; this.hud.auto(H.auto_); this.sfx(H.auto_ ? 'auto_on' : 'auto_off'); this.toast(H.auto_ ? 'オート: 手をはなすと、身体が戦う' : 'オートを切った', { icon: 'auto' }); }
  idle(dt) { const g = this.g; for (const a of [g.hero, ...g.allies, ...g.npcs]) { if (!a || a.gone) continue; if (a !== g.hero && a.pos.distanceTo(g.cam.pos) > 26) continue; a.body.update(dt, { vx: 0, vz: 0, air: false, wind: g.windVec }); } }
  // ---- 頁をひらく ----
  openMenu(t) { if (this.menu || this.layers.top || this.talk.on || !this.running || this.g.over || this.g.hero?.dead || this.g.director.moving) return; this.menu = new Menu(this, t); return this.menu; }
  facility(kind, o) { return facility(this, kind, o); }
  ask(title, opts, o = {}) { return new Promise(res => { const go = i => { this.layers.pop(y, 180); res(i); }; const e = h('div.modal.askd', h('h2', ...rich(title, this.st)), o.sub ? h('p', o.sub) : null, o.body || null, h('div.mfoot', opts.map((t, i) => btn(this, t, () => go(i), { id: 'a' + i, cls: 'btn' + (i === 0 ? ' pri' : '') })))); const y = this.layers.push(e, { back: () => go(opts.length - 1), first: `[data-f=a${o.def || 0}]` }); this.sfx('ui_open'); }); }
  toTitle() { this.fade(1, .8, 'paper'); setTimeout(() => location.reload(), 850); }
  title_() { this.title = new Title(this); return this.title.show(); }
  // ---- 進行役から ----
  toast(t, o) { this.hud.toast(t, o); } place(a, b) { this.hud.place(a, b); } objective(o) { this.hud.objective(o); } prompt(p) { this.hud.prompt(p); } boss(L) { this.hud.boss(L); } banner(t, c) { this.hud.banner(t, c); } shout(a, t) { this.hud.shout(a, t); } numAt(...a) { this.hud.numAt(...a); } bark(...a) { if (!this.wants()) this.hud.bark(...a); } tip(t, b) { this.hud.tip(t, b); } down(on) { this.hud.down(on); } auto(on) { this.hud.auto(on); }
  scene(on, o) { if (on) this.hud.clear(); this.talk.scene(on, o); } say(o) { return this.talk.say(o); } choose(L, o) { return this.talk.choose(L, o); } fade(on, t, c) { this.talk.fade(on, t, c); } card(a, b) { return this.talk.card(a, b); } poem(L) { return this.talk.poem(L); } glyph(n, on) { return this.talk.glyph(n, on); } draw(st) { return this.talk.draw(st); } async credits(st) { this.credits_ = 1; await this.talk.credits(st); } inkName(t) { return this.talk.inkName(t); } endTitle() { return this.talk.endTitle(); } input(t, o) { return this.talk.input(t, o); } jobResult(o) { return this.talk.jobResult(o); }
  async gameover(o) { this.down(false); return this.talk.gameover(o); }
  // 決戦の終わり: 言葉が画面から消され、書き戻される
  eraseWord(w) { this.words = 1; this.hud.erase(w); this.sync(); this.sfx('tear'); } writeWord(w) { this.words = 1; this.hud.write(w); this.sync(); this.sfx('pen'); }
  async flower(id) { const [n, w, pl, col] = FLOWERS[id], st = this.st, e = h('div.flw', h('span', { html: bloom(id, col) }), h('div', h('small', `${pl}で見つけた`), h('b', n), h('p', ...rich(w, st)))); this.top.append(e); void e.offsetWidth; e.classList.add('in'); this.sfx('page'); setTimeout(() => { e.classList.remove('in'); setTimeout(() => e.remove(), 700); }, 4600); }
  // ---- 地図のための問い合わせ ----
  areaName(id) { return AREAS[id]?.name || ''; } worldTarget() { return this.g.director?.st ? this.g.director.target() : null; } heroAt() { const g = this.g, H = g.hero; if (!H) return null; if (g.world.inner && !this.menu) { const c = g.world.spot(this.doorOf(), 'door'); return c || { x: 0, z: 0, yaw: 0 }; } return { x: H.pos.x, z: H.pos.z, yaw: H.yaw }; } doorOf() { return { mine: 'minegate', oldcastle: 'castlegate', deep: 'castlegate', tower: 'towergate', throne: 'castle' }[this.g.world.innerId]; }
  questMarks() { const D = this.g.director, st = this.st, o = []; if (!st || this.g.world.inner) return o; for (const id in st.quests) { if (st.quests[id].done) continue; const q = D.questMark(id); if (q) o.push(q); } return o; }
  diffDesc(d) { return diffDesc(d); } saveNote(short) { return ST.canSave() ? (short ? 'この端末に記録されます' : '記録は、このブラウザの中だけに残る。75秒ごとと、場所を移ったときに、自動で書きとめる。') : 'このブラウザでは記録を残せません(閉じると消えます)'; }
  // ---- 写真 ----
  photo() { if (this.g.inBattle || this.talk.on) return; const g = this.g, H = g.hero; this.shotMode = { y: g.cam.yaw + Math.PI, p: .1, d: 3.6, h: .6, f: 34 }; const e = this.shotEl = h('div.pho', h('div.pho-b', ['撮る', 'とじる'].map((t, i) => h('button.btn', { type: 'button', onclick: ev => { ev.stopPropagation(); i ? this.photoEnd() : this.snapNext = 1; } }, t)), h('span', this.mode === 'touch' ? 'なぞって回す' : '矢印で回す ・ Q R で寄る引く ・ Enter で撮る'))); this.top.append(e); let q = null; e.addEventListener('pointerdown', v => { q = [v.clientX, v.clientY]; }); e.addEventListener('pointermove', v => { if (!q) return; this.shotMode.y -= (v.clientX - q[0]) * .006; this.shotMode.p = clamp(this.shotMode.p + (v.clientY - q[1]) * .004, -.3, 1.2); q = [v.clientX, v.clientY]; }); e.addEventListener('pointerup', () => { q = null; }); e.addEventListener('wheel', v => { this.shotMode.d = clamp(this.shotMode.d * (v.deltaY > 0 ? 1.1 : .9), 1, 14); }); void H; this.photoTick(0, 1); this.sync(); }
  photoKey(k, rep, c) { const s = this.shotMode; if (k === 'left') s.y += .06; else if (k === 'right') s.y -= .06; else if (k === 'up') s.p = clamp(s.p + .05, -.3, 1.2); else if (k === 'down') s.p = clamp(s.p - .05, -.3, 1.2); else if (k === 'tabL') s.d = clamp(s.d * .92, 1, 14); else if (k === 'tabR') s.d = clamp(s.d * 1.08, 1, 14); else if (k === 'ok' && !rep) this.snapNext = 1; else if ((k === 'back' || k === 'menu') && !rep) this.photoEnd(); return true; }
  photoTick(dt, first) { const g = this.g, H = g.hero, s = this.shotMode; if (!s) return; const cy = H.pos.y + H.h * s.h, C = Math.cos(s.p); if (first) { g.cam.cut({ pos: g.cam.pos.clone(), look: g.cam.look.clone(), fov: s.f, t: 0 }); } const q = g.cam.shot; if (!q) return; q.fov = s.f; q.look.set(H.pos.x, cy, H.pos.z); q.pos.set(H.pos.x + Math.sin(s.y) * C * s.d, Math.max(cy + Math.sin(s.p) * s.d, g.world.floor(q.pos.x, q.pos.z, cy + 2) + .2), H.pos.z + Math.cos(s.y) * C * s.d); }
  snapped() { this.sfx('page'); const f = h('div.flash'); this.top.append(f); setTimeout(() => f.remove(), 500); }
  photoEnd() { this.shotMode = null; this.shotEl.remove(); this.g.cam.release(.3); this.sync(); }
  // ---- 遊びはじめ ----
  async begin(st) { const g = this.g; this.words = 0; this.hud.gone.clear(); if (!this.atlas) this.atlas = new Atlas(g.eng.terrain); this.atlas.open(st); g.noAuto = !!st.flags.noAuto; this.sync(); const p = g.director.begin(st); await p; const first = !this.running; this.running = true; this.sync(); if (first && !this.talk.on) this.fade(0, 1); }
}
