// 始まりの5分(台本 docs/script/1.md の「荷車の仕事」と「関守」)。いまのゲームとは別の頁(opening.html)で試すためのもの
// 記録は残さない。3分までに掴み(坂の上からカンナの叫び声)、5分までに山場(関守の剣が、顔の前で止まる)が来るかを、その場で測って最後に見せる
import * as THREE from 'three';
import { heroSpec, townsfolk, LOOK0 } from '../data/cast.js';
import { TIPS } from './steps.js';
import { create } from '../ui/title.js';
import { h as el } from '../ui/dom.js';
import * as R from '../game/rules.js';
import * as ST from '../game/state.js';
import { COL, F } from '../gfx/fx.js';
import { lib, partsOf } from '../anim/person.js';
import { at, locate, yawAt, half, GATE_S } from '../world/pass.js';
import { Cart, Gate, GATE, Mist, tumble, tend, tipPath, loadKit, roadY } from './opening-kit.js';
import { clamp, lerp, damp, wrapPi, rand, pick } from '../core/util.js';
export { shape, rocks } from '../world/pass.js';

const V = new THREE.Vector3(), hexL = h => new THREE.Color(h).toArray();
const START = -25, STOP = 0, FELL = 53, TIP = .34, KANNA = { body: 'B', hair: 2, hc: 4, eye: 2, skin: 0, bare: 1 }, ARMS = { warrior: 'iron_sword', mage: 'magic_staff', priest: 'magic_staff', thief: 'dagger' };
const BIG = { warrior: ['over', 'fire'], thief: ['leap', 'wind'], mage: ['cast', 'fire'], priest: ['cast', 'light'] };          // カンナの大技: [動き, 色]
const FIVE = [['warrior', { body: 'A', hair: 0, hc: 2 }, 'hold'], ['thief', { body: 'B', hair: 5, hc: 3 }, 'sad'], ['warrior', { body: 'A', hair: 3, hc: 1 }, 'cover'], ['thief', { body: 'A', hair: 1, hc: 3 }, 'hold'], ['priest', { body: 'B', hair: 0, hc: 2 }, 'sad']];
const SEATS = [[-.30, .74, .50, Math.PI, 'sitg'], [.32, .74, .42, Math.PI - .25, 'sitg'], [-.31, .74, -.30, Math.PI + .2, 'sitg'], [.31, .74, -.38, Math.PI, 'sitg'], [0, .74, -.84, Math.PI, 'sitg']];
const t2 = t => { t = Math.max(0, Math.round(t)); return `${Math.floor(t / 60)}分${String(t % 60).padStart(2, '0')}秒`; };

export class Opening {
  constructor(ui) { this.ui = ui; this.g = ui.g; this.D = this.g.director; this.S = this.D.S; this.S.nameOf = k => k === 'hero' ? this.st.p.name : this.S.actor(k)?.name || ''; this.times = {}; this.off = 0; this.bound = null; this.goal = null; this.tk = []; this.mist = new Mist(this.g); this.wall = typeof performance === 'undefined' ? null : () => performance.now() / 1000; }
  get st() { return this.g.state; }
  clock() { return (this.wall ? this.wall() : this.g.real) - this.off; }
  mark(k) { this.times[k] ??= this.clock() - this.t0; }
  // ---- いまのゲームの進行を止めて、この場面だけを動かす ----
  async open() {
    const { g, D, ui } = this; await loadKit(); Object.assign(D, { noSave: true, busy: true, update: dt => this.update(dt), target: () => this.goal, onDown() {}, onKill() {}, barkAny() {}, begin: st => this.begin(st) }); D.sp.on = false; ui.questMarks = () => []; ui.openMenu = () => this.pause(); g.systems = () => this.hold_();
    if (typeof document !== 'undefined') document.addEventListener('visibilitychange', () => { if (document.hidden) this.hid = this.wall(); else if (this.hid) { this.off += this.wall() - this.hid; this.hid = 0; } });
    await ui.begin(ST.newState('……', 'warrior', { ...LOOK0 }, 'normal')); this.ready = this.cast();
  }
  async begin(st) { const g = this.g; g.state = st; g.diffId = st.diff; await g.setHero(st.p); await g.setAllies([]); this.air(1); this.put(-24); }
  put(s, w = 0) { const g = this.g, [x, z] = at(s, w); g.world.leave?.(); g.hero.place(x, z, yawAt(s), g.world.floor(x, z)); g.hero.vx = g.hero.vz = 0; g.cam.snap(yawAt(s)); g.world.snapAir = true; g.eng.focus.copy(g.hero.pos); }
  // 山道の霧。k: 濃さ
  air(k = 1) { const g = this.g; g.world.airLock = true; Object.assign(g.env.air, { d: .015 * k, hf: .012, max: 1, k: .75, sun: 1.05, cloud: .8, sat: 1.02, amb: 1.55, tint: '#cfd6de', tintL: hexL('#cfd6de') }); g.env.setRift?.(0, true); g.env.hour = 8.4; g.env.frozen = true; }
  async start() { await this.open(); await create(this.ui, { place: () => this.put(-24), yaw: yawAt(-24) + Math.PI - .5, head: ['主人公の名前と、始めの職業を決める。'], need: '名前を入れてください', sub: '職業は、あとで転職して変えられる。', ok: '始める' }); return this.play(); }
  async add(k, name, spec) { const n = await this.S.bring(k, null, { spec, name, yaw: 0 }); this.S.extra.delete(k); n.body.group.visible = false; return n; }
  // 名前と職業を決めているあいだに、出てくる人と魔物をそろえておく
  async cast() {
    const g = this.g; this.carrier = await this.add('carrier', '荷運び', townsfolk(167)); this.five = []; for (let i = 0; i < 5; i++) { const [job, look, act] = FIVE[i]; this.five.push(await this.add('adv' + i, '冒険者', heroSpec(R.newHero('冒険者', job, look), i === 4 ? {} : { noWeapon: i > 1 }))); this.five[i].gait = act; }
    const w = this.wolf = await this.D.sp.make('wolf', 1); w.maxHp = w.hp = Math.round(w.maxHp * 1.25); this.gate = await Gate.make(g); this.gate.scripted = () => { this.gate.wantX = this.gate.wantZ = 0; }; for (const job in ARMS) await lib.need(partsOf(this.kLook(job)));
  }
  kLook(job) { const p = R.newHero('カンナ', job, KANNA); p.eq.weapon = R.newEquip(ARMS[job]); return heroSpec(p); }
  show(n, on = true) { n.body.group.visible = on; }
  post(a, s, w, yaw) { const [x, z] = at(s, w); a.place(x, z, yaw ?? yawAt(s), this.g.world.floor(x, z)); a.vx = a.vz = a.kx = a.kz = 0; a.aimed = 1; a.faceTo = undefined; return a; }
  go(a, s, w, o) { const [x, z] = at(s, w); return this.S.walk(a, [x, z], o); }
  fix(t) { return t.replace('{主人公}', this.st.p.name); } say(k, t, o) { return this.S.say(k, this.fix(t), typeof o === 'string' ? { face: o } : o); }
  // 道の上の位置から撮る。a, b: [s, 横, 高さ](o.ride のときは、荷車からの差)。動くものを追うときは、位置を返す関数を渡す
  // tall: 縦長の画面では横がせまいので、別の位置から撮る
  view(a, b, o = {}) {
    if (o.tall && this.ui.portrait) [a, b] = o.tall; const g = this.g, c = this.cart, Y = {}, live = o.ride || o.drift || typeof a === 'function' || typeof b === 'function', D = o.drift || [0, 0, 0];
    const put = (q, v, k, t, dt) => { const p = typeof q === 'function' ? q() : q, m = k === 'a' ? t : 0, s = p[0] + (o.ride ? c.s : 0) + D[0] * m, w = p[1] + D[1] * m, [x, z] = at(s, w), y = roadY(g, s, w); Y[k] = Y[k] === undefined || !dt ? y : damp(Y[k], y, 5, dt); return v.set(x, Y[k] + p[2] + D[2] * m, z); };
    this.S.shot(put(a, new THREE.Vector3(), 'a', 0), put(b, new THREE.Vector3(), 'b', 0), { free: 1, fov: 40, dof: 0, ...o, tick: (s, t, dt) => { if (live) { put(a, s.pos, 'a', t, dt); put(b, s.look, 'b', t, dt); } o.tick?.(s, t, dt); } }); this.S.fresh = false;
  }
  until(f, max = 60) { return new Promise(res => { const t0 = this.g.time, q = { f: () => { if (!f() && this.g.time - t0 < max && !(this.S.on && this.S.skip)) return false; res(); return true; } }; this.tk.push(q); }); }
  // ---- 毎フレーム ----
  update(dt) { const g = this.g, st = this.st; if (!st || !g.hero) return; st.time += dt; this.cart?.update(dt); this.roll?.p.tick(dt); this.mist.update(dt); this.fightTick?.(dt); if (this.tk.length) this.tk = this.tk.filter(q => !q.f()); }
  // 山道から出ない。荷車より下へは戻らず、関守より上へは行けない
  hold_() {
    const g = this.g, B = this.bound, h = g.hero; if (!B || !h || this.S.on) return; for (const a of [h, ...g.foes]) { if (a.dead || a === this.gate) continue; const q = locate(a.pos.x, a.pos.z), s = clamp(q.s, B[0], B[1]), m = Math.max(1.2, half(s) - .5), w = clamp(q.w, -m, m); if (s === q.s && w === q.w) continue; const [x, z] = at(s, w); a.pos.x = x; a.pos.z = z; if (a === h && s < q.s && this.stopAt) this.stopAt(); }
  }
  pause() { const ui = this.ui; if (this.paused || ui.layers.top || ui.talk.on || !ui.running) return; this.paused = 1; const t = this.wall?.() || 0; ui.ask('止めています', ['始めからやり直す', 'つづける'], { def: 1 }).then(i => { this.paused = 0; this.off += (this.wall?.() || 0) - t; if (i === 0) this.again(); }); }
  again() { this.ui.fade(1, .5, 'paper'); setTimeout(() => location.reload(), 550); }
  // ---- 通し ----
  async play() {
    const { g, S, ui, D } = this; D.busy = true; ui.fade(1, 0, 'paper'); this.t0 = this.clock(); await this.ready; this.kSpec = this.kLook(this.st.p.job); this.kanna = await this.add('kanna', 'カンナ', this.kSpec); this.cart = new Cart(g, START); g.audio?.amb?.('waste');
    await S.run(() => this.push(), { cam: false }); await this.wolfFight(); await S.run(() => this.wounded(), { cam: false }); await this.climb(); await S.run(() => this.meet(), { cam: false, cut: 1, yaw: yawAt(50) }); await this.gateFight(); await S.run(() => this.spared(), { cam: false, stay: 1 }); return this.close();
  }
  // ==== 荷車の仕事 ====
  async push() {
    const { g, S, ui, cart: c, carrier: k } = this, h = g.hero; this.show(k); tend(c, k, 0, 1.72); tend(c, h, 0, -1.66); k.body.act('cartpull'); h.body.sheath?.(true, true); h.body.act('cartpush'); S.music('mountain', 2); c.go(1.3, STOP);
    this.view([START + 8.5, 1.9, .9], () => [c.s + .8, 0, 1.0], { fov: 38 }); ui.fade(0, 1.2, 'paper'); await S.wait(3.2); this.view([1.2, -3.7, 1.25], [.1, 0, .95], { ride: 1, fov: 42, drift: [.05, .03, .03], tall: [[4.8, -2.2, 1.7], [.7, .25, .85]] }); S.look('carrier', 'hero');
    await this.say('carrier', '急いでくれ! 関守に、また五人やられたんだ!', { nocam: 1, face: 'serious' }); this.view([-3.7, 1.3, 1.75], [1.2, -.1, 1.0], { ride: 1, fov: 40 });
    const i = await S.choose(['また?', 'もっと速く押そうか']); this.view([4.3, 1.2, 1.35], [1.1, 0, 1.25], { ride: 1, fov: 36 }); if (i === 0) await this.say('carrier', '今年だけで六組目だ。あの怪物、十年も道をふさいで、どく気がないらしい。', { nocam: 1, face: 'serious' }); else { c.want = 1.9; await this.say('carrier', '頼む! まったく、十年も道をふさぎやがって、とんでもない怪物だ。', { nocam: 1, face: 'angry' }); }
    // 狼が飛びだす。荷車は、道がいちばん細い所まで進んで止まる
    if (c.s < STOP - 3) { c.want = 2.6; this.view([-1.5, -3.2, 1.5], [1.5, 0, 1.0], { ride: 1, fov: 44 }); await this.until(() => c.s > STOP - 2.2, 9); } if (S.skip) c.set(STOP); c.go(0); const w = this.wolf, [x, z] = at(STOP + 13, 6.4); g.addFoe(w, x, z, yawAt(STOP) + Math.PI, g.world.floor(x, z)); w.key = 'wolf'; S.music(null, .4); S.sfx('mon_beast', w); this.view([STOP + 3.1, -1.5, 1.35], [STOP + 9.5, .6, .7], { fov: 40 }); S.look('carrier', null);
    await S.walk(w, [...at(STOP + 9, .2)], { speed: 7 }); S.face(w, k); S.act(w, 'taunt'); S.sfx('mon_beast', w); S.look('carrier', w); k.body.act('shock'); await S.wait(.55); await this.say('carrier', '狼だ! 荷車は俺が押さえるから、そいつを頼む!', { nocam: 1, face: 'surprise' });
    k.body.act('cartpull'); h.body.stop(); h.scripted = null; this.view([STOP + 1.2, -2.6, 1.7], [STOP + 7, .3, .8], { fov: 46 }); await this.go('hero', STOP - 1.0, -1.75, { speed: 6 }); await this.go('hero', STOP + 3.6, -.9, { speed: 6.4, yaw: yawAt(STOP) });
  }
  async wolfFight() {
    const { g, D, ui, S } = this, w = this.wolf; this.bound = [STOP + 2.7, STOP + 22]; w.scripted = null; w.home = { x: w.pos.x, z: w.pos.z }; ui.objective({ ch: 1, chapter: '荷車の仕事', text: '狼を倒す' }); ui.tip(...TIPS.fight); g.cam.snap(yawAt(STOP)); w.wake(g.hero, 1); g.startBattle(w); S.music('battle', .5); g.auto = true; D.onDown = () => this.rise(); g.noRevive = 1;
    await this.until(() => w.dead, 900); ui.objective(null); S.music('mountain', 2.5); await D.real(1.5); await this.until(() => !g.inBattle, 4); this.bound = null;
  }
  // 狼に負けても、その場で起きあがる(ここでは終わりにしない)
  rise() { const g = this.g; g.over = false; this.ui.down?.(false); g.hero.revive(.6); }
  async wounded() {
    const { g, S, ui, D, cart: c, carrier: k, five, kanna: K } = this, h = g.hero; this.post(h, STOP + 4.3, -1.1); h.body.setCombat?.(false); h.body.sheath?.(true); S.look('hero', null);
    // 折れた剣が、坂を転がり落ちてくる
    S.music(null, .8); this.view([STOP + 6.6, 1.0, .34], [STOP + 15, -.3, .5], { fov: 42 }); S.sfx('hit_hard'); this.roll = tumble(g, STOP + 24, STOP + 8.0, 2.2); await Promise.race([this.roll.done, S.wait(2.6)]); if (S.skip) this.roll.p.tick(9); await S.wait(.7);
    // 傷だらけの冒険者が五人、霧の中から下りてくる
    const L = [[19.5, -.8], [21, 1.3], [22, -1.9], [23.2, .5], [24.4, -.7]]; five.forEach((a, i) => { this.show(a); this.post(a, STOP + L[i][0], L[i][1], yawAt(STOP + 20) + Math.PI); a.scripted = null; a.body.face = 'pain'; }); this.view([STOP + 2.9, -2.5, 1.75], [STOP + 13, .2, .9], { fov: 40, drift: [.12, 0, 0] });
    const E = [[8.9, -.2], [10.4, 1.9], [11.0, -1.7], [12.2, .6], [13.2, -.7]], came = Promise.all(five.map((a, i) => this.limp(a, STOP + E[i][0], E[i][1], 1.75 - i * .06, a.gait))); S.sfx('step_dirt', five[0]); await Promise.race([came, S.wait(5.2)]); S.look('hero', 'adv0');
    this.view([STOP + 6.0, 1.3, 1.5], [STOP + 10.6, -.2, 1.15], { fov: 36 }); await this.say('adv0', '早く逃げろ! 関守は、まだすぐ上にいるんだ!', { nocam: 1, face: 'pain' }); this.view([STOP + 4.6, 1.5, 1.6], [STOP + 1.7, 0, 1.3], { fov: 38 }); await this.say('carrier', '五人で囲んでも、勝てなかったのか!', { nocam: 1, face: 'surprise' });
    this.view([STOP + 6.9, .9, 1.45], [STOP + 9.4, -.25, 1.32], { fov: 34 }); await this.say('adv0', '道が狭くて、ひとりずつしか前に出られないんだ。よろいに傷をつけても、見てるあいだにふさがっちまう。', { nocam: 1, face: 'pain' });
    // 冒険者たちが荷車に乗る。坂の下から、カンナが走ってくる
    await S.fade(1, .3); five.forEach((a, i) => this.board(a, SEATS[i])); k.body.act('cartpull'); c.set(STOP); this.post(h, STOP + 3.5, 1.2, yawAt(STOP) + Math.PI + .3); tend(c, k, 0, 1.72); this.show(K); K.body.sheath?.(true, true); this.post(K, STOP - 17, -.6); this.view([STOP + 5.2, 1.9, 1.95], [STOP - 5, -.5, 1.0], { fov: 40 }); K.scripted = null; S.sfx('step_dirt', K); S.look('hero', 'kanna'); const run = this.go('kanna', STOP - 2.7, -1.35, { speed: 6.2 }); await S.fade(0, .3); await run; K.body.face = 'serious';
    this.view([STOP + .6, -2.5, 1.55], [STOP - 2.8, -1.3, 1.35], { fov: 36 }); await this.say('kanna', 'ちょっと、そこを通して! 関守は、私が倒すから!', { nocam: 1, face: 'serious' }); this.view([STOP - .4, -2.7, 1.7], [STOP + 1.8, 0, 1.45], { fov: 36 }); k.body.stop(); S.face('carrier', 'kanna'); await this.say('carrier', 'やめておけ、五人でも勝てなかった相手だぞ!', { nocam: 1, face: 'serious' });
    S.act('kanna', 'hipsp'); this.view([STOP - .3, -2.35, 1.5], [STOP - 2.8, -1.3, 1.42], { fov: 32 }); await this.say('kanna', '私は国で一番強い人の弟子だから、大丈夫!', { nocam: 1, face: 'smile' }); K.body.stop(); K.body.face = 'serious'; this.view([STOP + 3.4, 2.2, 1.7], [STOP + 9, -.8, 1.1], { fov: 44, tick: (s, t, dt) => { s.look.lerp(V.set(K.pos.x, K.pos.y + 1.1, K.pos.z), 1 - Math.exp(-5 * dt)); } }); S.look('hero', 'kanna'); S.look('carrier', 'kanna');
    await this.go('kanna', STOP - .6, -1.9, { speed: 6 }); await this.go('kanna', STOP + 5, -1.5, { speed: 6.6 }); const up = this.go('kanna', STOP + 26, 0, { speed: 6.8 }); await S.wait(2.0);
    // 荷運びが、主人公を止める
    this.post(h, STOP + 3.6, .5, yawAt(STOP) + Math.PI); k.body.stop(); S.face('carrier', 'hero', { now: 1 }); S.look('carrier', 'hero'); S.look('hero', 'carrier'); this.view([STOP + 4.6, 1.25, 1.62], [STOP + 1.7, 0, 1.42], { fov: 33 }); await this.say('carrier', '{主人公}、おまえは行くなよ。親が十年もあの向こうで足止めされてるのは知ってるが、死んだら会えないんだ。', { nocam: 1, face: 'serious' }); await up; this.show(K, false);
    // 坂の上から、岩のくずれる音と、カンナの叫び声
    S.look('hero', null); S.look('carrier', null); S.face('hero', yawAt(STOP), { turn: 9 }); S.sfx('quake'); S.sfx('stone_crack'); g.fxs.quake(.9); this.dust(STOP + 12, 10); this.view([STOP + 1.9, -.9, 1.6], [STOP + 13, .4, 2.0], { fov: 44, drift: [.1, 0, 0] }); await S.wait(.9); k.body.face = 'surprise'; h.body.face = 'surprise'; await this.say('kanna', 'うわああっ!', { nocam: 1, voice: 1 }); this.mark('hook'); S.sfx('heartbeat'); await S.wait(.5);
    this.view([STOP + 5.2, -.9, 1.5], [STOP + 3.3, .55, 1.42], { fov: 34 }); h.body.face = 'serious'; const i = await S.choose(['荷車をお願い', 'すぐ戻る']); S.face('hero', yawAt(STOP), { now: 1 }); this.view([STOP + 4.4, 1.6, 1.6], [STOP + 1.6, -.1, 1.4], { fov: 36 }); await this.say('carrier', i === 0 ? 'おい、待て! 荷車押しの仕事だぞ!' : '戻れたやつは、みんなこの荷車に乗ってるんだぞ!', { nocam: 1, face: 'angry' }); this.post(h, STOP + 5, 0); h.body.sheath?.(false);
  }
  // 足を引きずって歩く
  async limp(a, s, w, v, act) { const [x, z] = at(s, w), p = this.S.walk(a, [x, z], { speed: v }); if (act) a.body.act(act); await p; }
  // 町の人の列からはずして、体だけを荷台に乗せる
  board(a, q) { const g = this.g, i = g.npcs.indexOf(a); if (i >= 0) g.npcs.splice(i, 1); a.gone = true; a.detail?.dispose?.(); if (a.trail) { g.fxs.dropTrail(a.trail); a.trail = null; } a.body.setWeapon?.(null); this.cart.seat(a.body, q, q[4], pick(['pain', 'sad', 'closed'])); }
  dust(s, n) { const g = this.g; for (let i = 0; i < n; i++) g.later(rand(0, .8), () => { const sd = Math.random() < .5 ? -1 : 1, q = s + rand(-7, 8), [x, z] = at(q, sd * (half(q) + 1.2)), y = g.world.floor(x, z); g.fxs.dust(x, y, z, 5, 1.6); g.fxs.burst(4, x, y + .6, z, { col: [COL.stone, COL.dust], frame: [F.shard], v0: 1, v1: 3, dy: 1, l0: .5, l1: 1, s0: .05, s1: .16, grav: 9, vr: 6 }); }); }
  // 坂をかけ上がる。霧の向こうで、カンナと関守が戦っている
  async climb() {
    const { g, ui, S, D } = this, h = g.hero, G = this.gate, K = this.kanna; this.bound = [STOP + 2.7, 49]; const lead = s => { const q = Math.min(49, s + 13), [x, z] = at(q, 0); this.goal = { x, z, y: roadY(g, q) }; }; lead(STOP + 5);          // 目印は、いつも道の少し先 ui.objective({ ch: 1, chapter: '荷車の仕事', text: '坂の上へ行く' }); ui.tip(...TIPS.move); S.music('cave', 1.5); g.cam.snap(yawAt(STOP + 6)); g.noAggro = true;
    const [x, z] = at(GATE_S); g.addFoe(G, x, z, yawAt(GATE_S) + Math.PI, g.world.floor(x, z)); G.untouch = true; G.body.setCombat(true); this.show(K); K.body.sheath?.(false); K.body.setCombat(true); this.post(K, 57.4, .3); K.scripted = () => { K.wantX = K.wantZ = 0; }; this.spar = 1; this.sparring(0);
    let shook = 0; await this.until(() => { const s = locate(h.pos.x, h.pos.z).s; lead(s); if (s > 18 && !shook) { shook = 1; g.fxs.quake(.5); S.sfx('quake', G, .7); this.dust(28, 6); } if (s > 33 && shook < 2) { shook = 2; g.fxs.quake(.4); S.sfx('stone_crack', G); this.dust(42, 5); } return s > 46.5; }, 900); this.spar = 0; this.bound = null; this.goal = null; ui.objective(null);
  }
  sparring(i) { if (!this.spar) return; const { g, S } = this, G = this.gate, K = this.kanna, b = BIG[this.st.p.job]; if (i % 2) { S.act(G, 'kn_cut'); g.later(.58, () => { if (this.spar) { S.sfx('swing_h', G); K.body.act('hop'); } }); } else { K.body.act(b[0]); g.later(.35, () => { if (this.spar) { G.cut({ a: rand(-.4, .4), len: .3 }); S.sfx('hit_hard', G); } }); } g.later(1.5, () => this.sparring(i + 1)); }
  // ==== 関守 ====
  async meet() {
    const { g, S, ui, gate: G, kanna: K } = this, h = g.hero, b = BIG[this.st.p.job], up = yawAt(58), dn = up + Math.PI; g.audio?.sfx?.('mon_brute', G.pos); S.music('boss', .6); this.post(h, 46.5, -1.6); h.body.sheath?.(false); h.body.setCombat(true); this.post(K, 56.6, .2, up); this.post(G, GATE_S, 0, dn); G.body.stop?.(); K.body.stop(); K.body.face = 'angry'; void this.go('hero', 50.2, -1.8, { speed: 5.4 });
    // カンナの大技が、よろいに深い傷をつける
    this.view([50.6, 2.7, 1.0], [59.5, .1, 2.3], { fov: 44, drift: [.25, -.05, 0] }); await S.wait(1.1); K.body.act(b[0]); void this.go('kanna', 58.4, .1, { speed: 6 }); await S.wait(.42); this.bigHit(b[1]); await S.wait(.75);
    // 傷が、すぐにふさがる
    const w = this.deep, m = w?.mid(new THREE.Vector3()) || G.center(new THREE.Vector3()), f = new THREE.Vector3(Math.sin(G.yaw), 0, Math.cos(G.yaw)), P = m.clone().addScaledVector(f, 2.7).add(V.set(f.z * .8, -.35, -f.x * .8)); S.shot(P, m, { free: 1, fov: 34, dof: 0 }); S.fresh = false; await S.wait(w ? Math.max(.6, w.o.hold - w.t + w.o.shut + .35) : 1.4);
    this.post(K, 57.0, .3, up); this.view([58.3, -.75, 1.35], [56.9, .3, 1.42], { fov: 34 }); await this.say('kanna', '嘘でしょ、もう傷がふさがってる!', { nocam: 1, face: 'surprise' });
    // カンナが、はじき飛ばされて倒れる
    this.post(G, 60.2, 0, dn); this.view([53.4, 4.6, 1.3], [57.0, -.2, 1.3], { fov: 58, tall: [[49.2, 1.7, 1.5], [56.4, .1, 1.5]] }); S.act(G, 'kn_sweep', { at: .42 }); await S.wait(.42); S.sfx('swing_h', G); S.sfx('hit_heavy', K); g.fxs.quake(.7); const q = K.center(V); g.fxs.hit?.(q.x, q.y, q.z, { big: 1, crit: 0, dx: -Math.sin(up), dz: -Math.cos(up) }); K.body.act('down'); K.body.face = 'pain'; await this.fling(K, 57.0, .3, 53.0, .1, .5); g.fxs.dust(K.pos.x, K.pos.y, K.pos.z, 8, 1.6); S.sfx('step_stone', K); await S.wait(.45);
    // 関守が剣を振りあげる。主人公が、間に飛びこんで剣を受ける
    this.post(G, 58.5, 0, dn); S.act(G, 'gk_smash'); this.view([51.4, 1.3, .55], [57.4, -.2, 2.7], { fov: 48 }); await S.wait(.70); this.post(h, 51.0, -1.6); h.body.setCombat(true); void this.go('hero', 54.7, 0, { speed: 9.5, yaw: up }); await S.wait(.18); await this.until(() => !G.body.a || G.body.a.t > .90 || locate(h.pos.x, h.pos.z).s > 54.4, 1); this.post(h, 54.8, 0, up); h.body.act('guard', { fade: .03 }); if (G.body.a) { G.body.a.t = Math.min(G.body.a.t, .905); G.body.a.sp = 0; } const c = h.center(new THREE.Vector3()); c.y += .75; S.sfx('guard', h); S.sfx('hit_hard', h); g.fxs.quake(1); g.fxs.one({ x: c.x, y: c.y, z: c.z, life: .3, s0: .3, s1: 2.2, col: COL.gold, frame: F.star, add: 1, drag: 0 }); g.fxs.burst(26, c.x, c.y, c.z, { col: [COL.ember, COL.gold, COL.white], frame: [F.dot, F.star], add: 1, v0: 2, v1: 8, dy: 2, l0: .2, l1: .6, s0: .02, s1: .06, grav: 9 }); g.fxs.dust(h.pos.x, h.pos.y, h.pos.z, 8, 1.6); h.body.face = 'angry';
    this.view([53.7, -2.5, 1.0], [55.5, .1, 1.55], { fov: 48, tall: [[51.6, -2.0, 1.2], [56.6, .15, 1.9]] }); await S.wait(1.0); K.body.act('sitg'); K.body.face = 'surprise'; this.post(K, 53.0, .25, up); this.view([54.1, -.9, 1.0], [52.95, .25, .82], { fov: 36 }); await this.say('kanna', '荷車の人? 私はいいから、逃げて!', { nocam: 1, face: 'surprise' }); if (G.body.a) G.body.a.sp = 1; G.body.stop?.(.5); h.body.stop(); h.body.setCombat(true); this.view([52.6, 1.15, 1.0], [58.2, -.05, 2.75], { fov: 42 }); S.sfx('mon_brute', G); await this.say('gate', 'ここは通さん。引き返せ。', { nocam: 1 });
    // 関守が、カンナに向かって、また剣を振りあげる
    S.act(G, 'gk_smash'); this.view([51.8, -1.3, .8], [57.6, .1, 2.9], { fov: 46 }); await S.wait(.74); if (G.body.a) G.body.a.sp = 0; const i = await S.choose(['この人に手を出すな', '通してもらう。親が待ってるんだ']); if (G.body.a) G.body.a.sp = 1; G.body.stop?.(.5); this.view([54.6, -1.7, 1.1], [58.4, .1, 2.9], { fov: 44 }); await this.say('gate', i === 0 ? 'ここは通さん。' : 'だれも通さん。', { nocam: 1 }); this.post(K, 48.2, -Math.min(4.6, half(48) - 1.4), yawAt(48) + .5); K.body.act('kneel'); K.body.face = 'pain'; this.post(h, 53.4, 0, up);
  }
  // 関守の胸に、深い傷
  bigHit(elem) { const { g, S, gate: G } = this; this.deep = G.cut({ a: 0, y: 1.24, tilt: -.75, len: .5, wide: .075, hold: 1.4, shut: 1.3 }); const m = this.deep?.mid(new THREE.Vector3()) || G.center(new THREE.Vector3()); g.fxs.elem(elem, m.x, m.y, m.z, 1.2, { ground: G.pos.y }); g.fxs.hit?.(m.x, m.y, m.z, { crit: 1, big: 1, dx: 0, dz: 1 }); S.sfx('crit', G); S.sfx('hit_hard', G); g.fxs.quake(.8); g.slowmo(.25, .4, true); S.act(G, 'gk_open', { fade: .05 }); }
  fling(a, s0, w0, s1, w1, T) { const { g, S } = this; if (S.skip) { this.post(a, s1, w1, yawAt(s1)); return Promise.resolve(); } const t0 = g.time, y0 = a.yaw; return new Promise(res => { a.scripted = () => { a.wantX = a.wantZ = 0; const k = Math.min(1, (g.time - t0) / T), [x, z] = at(lerp(s0, s1, k), lerp(w0, w1, k)); a.pos.set(x, g.world.floor(x, z) + Math.sin(k * Math.PI) * .7, z); a.yaw = y0; if (k >= 1) { a.scripted = () => { a.wantX = a.wantZ = 0; }; res(); } }; }); }
  // 主人公が、関守と戦う。傷はつくが、つけるたびにふさがる。かならず負ける
  async gateFight() {
    const { g, S, ui, gate: G, kanna: K } = this, h = g.hero; this.D.manual?.(false); this.bound = [47, 60.2]; G.scripted = null; G.untouch = false; G.home = { x: at(GATE_S)[0], z: at(GATE_S)[1] }; G.weigh(h); h.hp = h.maxHp; h.mp = h.maxMp; G.target = h; G.mode = 'fight'; G.atkT = .8; G.closed = 0; h.lock = null; ui.objective({ ch: 1, chapter: '関守', text: '関守と戦う' }); g.cam.snap(yawAt(54)); g.startBattle(G); g.battle.boss = G; g.holdBattle = true; ui.boss([G]); g.noAggro = g.frozen = false; let t = 0, told = 0, end = 0, warn = 0;
    this.stopAt = () => { if (g.time < warn) return; warn = g.time + 9; g.say(G, 'ここは通さん。'); h.knock(-Math.sin(yawAt(60)), -Math.cos(yawAt(60)), 14); };
    return new Promise(res => {
      const fell = () => { if (end === 2) return; end = 2; this.fightTick = null; h.fall = fall0; G.stop(); G.scripted = () => { G.wantX = G.wantZ = 0; }; G.untouch = true; h.stop(); h.hp = 1; h.untouch = true; h.scripted = () => { h.wantX = h.wantZ = 0; }; h.body.act('down', { fade: .06 }); h.body.face = 'closed'; S.sfx('down', h); g.shots.clear(); for (const d of g.dangers) d.g?.end(); g.dangers.length = 0; g.slowmo(.3, 1.0, true); ui.boss(null); ui.objective(null); S.music(null, .6); this.stopAt = null; this.bound = null; g.input.ctx = 'cut'; void this.D.real(2.1).then(() => { h.untouch = false; h.scripted = null; g.holdBattle = false; g.battle.kills.length = 0; g.endBattle(true); res(); }); }, fall0 = h.fall;
      h.fall = () => { if (t < GATE.floor && end < 1) { h.hp = 1; h.inv = Math.max(h.inv || 0, 1.3); return; } fell(); };
      this.fightTick = dt => { if (h.dead || end === 2) return; t += dt; if (!told && (G.closed >= 2 && t > 6 || t > 15)) { told = 1; K.body.act('shock'); ui.bark('カンナ', 'だめだ、あなたのつけた傷もふさがってく!', 'kanna'); S.log.push(['カンナ', 'だめだ、あなたのつけた傷もふさがってく!']); } if (t > GATE.limit && !end) { end = 1; h.hp = Math.min(h.hp, h.maxHp); G.finish(h); g.later(3.4, () => { if (end < 2) fell(); }); } };
    });
  }
  // 剣が、主人公の顔の前で止まる
  async spared() {
    const { g, S, ui, gate: G, kanna: K, cart: c, carrier: k } = this, h = g.hero, up = yawAt(FELL), dn = up + Math.PI; h.hp = Math.max(h.hp, h.maxHp * .32); h.body.setCombat?.(false); this.post(h, FELL, 0, up); h.body.group.position.copy(h.pos); h.body.act('lie'); h.body.face = 'pain'; for (let i = 0; i < 6; i++) h.body.update(.1, {}); this.post(K, 48.6, -1.9, up); K.body.setCombat(false); K.body.act('kneel'); K.scripted = () => { K.wantX = K.wantZ = 0; };
    // 剣の先が、顔のすぐ前へ来る所に、関守を立たせる
    const hd = S.headOf(h, new THREE.Vector3()).clone(), hs = locate(hd.x, hd.z).s; let best = null, was = null; for (const q of tipPath(G.body, 'gk_smash', true, .005)) { if (q[0] < .80 || q[1] < 1) continue; const y = roadY(g, hs + q[1]) + q[2] - hd.y; if (y <= TIP) { const k = was ? (was[0] - TIP) / (was[0] - y) : 1, p = was ? was[1] : q; best = { t: lerp(p[0], q[0], k), f: lerp(p[1], q[1], k), r: lerp(p[3], q[3], k) }; break; } was = [y, q]; } best ||= { t: .93, f: 4.2, r: 0 }; const F0 = new THREE.Vector3(Math.sin(dn), 0, Math.cos(dn)), gx = hd.x - F0.x * (best.f - .1) + F0.z * best.r, gz = hd.z - F0.z * (best.f - .1) - F0.x * best.r; G.place(gx, gz, dn, g.world.floor(gx, gz)); G.aimed = 1; G.faceTo = undefined; G.target = null; G.body.group.position.copy(G.pos); G.vx = G.vz = 0; G.scripted = () => { G.wantX = G.wantZ = 0; }; G.body.setCombat(true); S.act(G, 'gk_smash', { fade: 0 });
    const side = (r, hgt, fwd) => hd.clone().add(new THREE.Vector3(Math.cos(up) * r + Math.sin(up) * fwd, hgt, -Math.sin(up) * r + Math.cos(up) * fwd)); S.shot(side(1.0, .5, -2.6), side(0, 1.7, 3.2), { free: 1, fov: 52, dof: 0 }); S.fresh = false; S.sfx('charge', G); await S.wait(.74); if (G.body.a) G.body.a.sp = 0; await S.wait(.25);
    this.view([49.9, -.5, 1.25], [48.6, -1.9, 1.05], { fov: 36 }); await this.say('kanna', 'やめて!', { nocam: 1, face: 'surprise', auto: .7 }); S.shot(side(1.6, .20, .50), side(0, .15, .14), { free: 1, fov: 44, dof: 0 }); S.fresh = false; if (G.body.a) G.body.a.sp = 1.25; S.sfx('swing_h', G); await this.until(() => !G.body.a || G.body.a.t >= best.t, 1.5); if (G.body.a) { G.body.a.t = best.t; G.body.a.sp = 0; } else if (S.skip) S.act(G, 'gk_smash', { at: best.t, speed: 1e-6 }); this.mark('peak'); g.audio?.amb?.(null); h.body.face = 'surprise'; g.fxs.dust(hd.x, h.pos.y, hd.z, 6, 1.4); g.fxs.quake(.35); await S.wait(1.5); S.sfx('heartbeat'); await S.wait(1.3);
    // 関守は剣を下ろし、元の場所に戻って、道の真ん中に立つ
    if (G.body.a) { G.body.a.sp = 1; } G.body.stop?.(1.0); G.body.setCombat(false); this.view([51.0, 1.5, .7], [60, -.2, 2.1], { fov: 44 }); await S.wait(1.0); await this.go(G, GATE_S, 0, { speed: 1.7, yaw: up }); S.face(G, dn, { turn: 3 }); await S.wait(1.0); g.audio?.amb?.('waste'); this.view([57.4, 1.1, 1.5], [61.6, 0, 3.0], { fov: 42 }); S.sfx('mon_brute', G); await this.say('gate', '帰れ。ここから先は、だれも通さん。', { nocam: 1 });
    h.body.act('sitg'); h.body.face = 'pain'; K.body.stop(); this.post(K, 52.0, .9, up); K.body.act('kneels'); K.body.act('kneel'); K.body.face = 'serious'; S.look('kanna', G); S.look('hero', G); this.view([54.0, .1, 1.25], [52.3, .75, .95], { fov: 40 }); await this.say('kanna', '今、止めたよね? どうして、とどめを刺さないの?', { nocam: 1, face: 'serious' });
    // 荷運びが、空の荷車を引いて坂を上がってくる
    c.clear(); c.set(40.5, 1); tend(c, k, 0, 1.72); k.body.act('cartpull'); c.go(2.7, 48.4); S.look('carrier', 'hero'); this.view([52.6, -2.3, 1.7], [46.8, .1, 1.0], { fov: 44 }); S.sfx('step_wood', k); await S.wait(1.6); await this.say('carrier', '歩けるやつは降りてもらった! ふたりとも、早く乗れ!', { nocam: 1, face: 'angry' }); S.look('kanna', 'hero'); this.view([53.4, -.4, 1.3], [52.1, .8, 1.0], { fov: 34 }); await this.say('kanna', 'つかまって。せーので乗るよ!', { nocam: 1, face: 'serious' });
    // 荷車が、坂を下っていく
    await S.fade(1, .3); c.set(47.5, -1); this.show(h, false); this.show(K, false); const [a, b] = await Promise.all([g.makePerson(heroSpec(this.st.p)), g.makePerson(this.kSpec)]); c.seat(a, [-.30, .74, -.30, Math.PI + .12], 'sitg', 'pain'); c.seat(b, [.32, .74, -.34, Math.PI - .12], 'sitg', 'serious'); k.body.stop(); tend(c, k, 0, 1.72); k.body.act('cartpull'); S.look('carrier', null); S.music('sad', 1.2); c.go(5.4, -30); c.v = 2.5; this.view([5.0, .9, 2.0], [-1.2, 0, 1.15], { ride: 1, fov: 42 }); await S.fade(0, .3); await S.wait(2.7);
    // 霧の中に、関守がひとりで立っている
    this.show(G); this.view([51.5, .5, 1.4], [61.8, 0, 2.0], { fov: 34, drift: [-2.2, 0, .12] }); this.thick = 1; await this.fog(1, 2.1, 3.2); await this.title();
  }
  fog(a, b, T) { const g = this.g, t0 = g.time; if (this.S.skip) { this.air(b); return Promise.resolve(); } return new Promise(res => { this.tk.push({ f: () => { const k = Math.min(1, (g.time - t0) / T); g.env.air.d = .015 * lerp(a, b, k); if (k >= 1) res(); return k >= 1; } }); }); }
  async title() { const ui = this.ui; this.mark('end'); this.S.music('title', 1.5); if (typeof document === 'undefined' || !ui.top) return; const e = el('div.endt.opt', el('div.logo', el('b', el('span', 'LOVE'), el('span.less', 'LESS')), el('small', 'CHRONICLE'))); ui.top.append(e); void e.offsetWidth; e.classList.add('in'); await this.D.real(4.4); e.classList.remove('in'); await this.D.real(.9); e.remove(); }
  // ---- 測った時間を見せる ----
  async close() {
    const { ui, g } = this, T = this.times, row = (t, v, lim) => el('p.opr', el('span', t), el('b', t2(v)), el('small', lim ? (v <= lim * 60 ? `${lim}分以内` : `${lim}分を過ぎた`) : '')); g.audio?.music?.('title', 2);
    if (!ui.layers) return T; let i, t; do { t = this.wall ? this.wall() : g.real; i = await ui.ask('始まりの5分は、ここまでです', document.documentElement.dataset.opening === 'solo' ? ['もう一度'] : ['もう一度', '今のゲームを開く'], { sub: '名前と職業を決めてからの時間', body: el('div.ops', row('坂の上から叫び声が聞こえるまで', T.hook, 3), row('関守の剣が止まるまで', T.peak, 5), row('題名が出るまで', T.end)) }); } while ((this.wall ? this.wall() : g.real) - t < 1.5);          // 文を送る連打で、時間を見る前に閉じてしまわないように
    if (i === 0) this.again(); else location.href = './index.html'; return T;
  }
}
