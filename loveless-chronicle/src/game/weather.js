// 天気。三時間ごとの区切りで、日と場所から決まる(同じ日の同じ刻なら、いつ来ても同じ空)。晴れあがりには虹がかかる
import { U } from '../gfx/env.js';
import { Rain } from '../gfx/rain.js';
import { hash2, clamp, damp, rand, sat } from '../core/util.js';
import { F } from '../gfx/fx.js';

const CHANCE = { grassland: .19, mountain: .15, lost_forest: .32, demon_forest: .10, wasteland: .03 };   // 雨のふりやすさ
export const rainAt = (day, hour, area) => { const s = Math.floor(day * 8 + hour / 3), p = CHANCE[area] || 0; return hash2(s, 31, 7) < p ? .6 + .4 * hash2(s, 5, 2) : 0; };

export class Weather {
  constructor(g) { this.g = g; this.rain = new Rain(g.eng.q); g.eng.scene.add(this.rain.mesh); this.t = 0; this.to = 0; this.bow = 0; this.drip = 0; g.weather = this; }
  // いま降っているか。技の効きと、魔物の耳に関わる
  get wet() { return this.g.env.rain > .4 && !this.g.world.inner; }
  want(D) { const st = D.st, a = D.loc?.area; return !st || D.done === undefined || !D.past('c1_report') || (D.S.on && D.busy) ? 0 : rainAt(st.day, this.g.env.hour, a); }   // 物語の大事な場面では降らせない
  // すぐその空にする(移動したとき)
  snap(D) { this.to = this.want(D); this.g.env.rain = this.g.world.inner ? 0 : this.to; this.bow = 0; U.uBow.value = 0; }
  clear() { this.to = this.bow = this.g.env.rain = 0; U.uBow.value = 0; }
  update(dt, D) {
    const g = this.g, e = g.env, inn = !!g.world.inner; if ((this.t -= dt) <= 0) { this.t = .5; const w = this.want(D), h = e.hour; if (this.to > .4 && !w && e.rain > .5 && !D.S.on && h > 5.6 && h < 18.8) { this.bow = 80; D.barkAny?.('bow'); } if (!(this.to > .4) && w && !inn) { D.tip?.('rain'); this.say = 9; } this.to = w; }
    if (inn) e.rain = 0; else e.rain += clamp(this.to - e.rain, -dt / (D.S.on && D.busy ? 2 : 10), dt / 9); if (this.say > 0 && (this.say -= dt) <= 0 && this.wet) D.barkAny?.('rain');
    this.bow = Math.max(0, this.bow - dt); U.uBow.value = damp(U.uBow.value, inn ? 0 : sat(this.bow / 14) * (1 - e.rain), .5, dt);
    const k = inn ? 0 : e.rain; if (k < .15 || g.eng.q.parts < 800 || !g.fxs) return; this.drip += dt * 46 * k; const c = g.cam.pos, h = g.hero.pos;   // 地面のはね
    while (this.drip > 1) { this.drip--; const a = Math.random() * 6.283, r = 1 + Math.sqrt(Math.random()) * 9, x = h.x + Math.cos(a) * r, z = h.z + Math.sin(a) * r; if (Math.hypot(x - c.x, z - c.z) < 1.4) continue; const y = Math.max(0, g.world.floor(x, z, h.y + 3)); g.fxs.one({ x, y: y + .03, z, vx: rand(-.3, .3), vy: rand(.6, 1.2), vz: rand(-.3, .3), life: rand(.14, .24), s0: .016, s1: .03, col: [.80, .88, .96], frame: F.dot, drag: 0, grav: 7, a: .5 }); }
  }
  // 描く直前: 雨脚
  draw() { this.rain.set(this.g.world.inner ? 0 : this.g.env.rain); }
}
