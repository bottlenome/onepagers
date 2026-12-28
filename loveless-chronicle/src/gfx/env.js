// 時刻・土地ごとの光と空気。全材質が同じ uniform を共有する
import * as THREE from 'three';
import { lerp, sat, sstep } from '../core/util.js';
const V3 = (x = 0, y = 0, z = 0) => new THREE.Vector3(x, y, z), V4 = (x = 0, y = 0, z = 0, w = 0) => new THREE.Vector4(x, y, z, w);
const arr4 = n => Array.from({ length: n }, () => V4());

export const U = {
  uTime: { value: 0 }, uPass: { value: 0 }, uCam: { value: V3() }, uLinePx: { value: 0 }, uLineHard: { value: 0 },
  uSunDir: { value: V3(.5, .7, .5).normalize() }, uSunCol: { value: V3(3, 2.8, 2.4) }, uAmbSky: { value: V3(.5, .6, .8) }, uAmbGnd: { value: V3(.3, .28, .2) },
  uZenith: { value: V3() }, uHorizon: { value: V3() }, uSunGlow: { value: V3() },
  uFog: { value: V4(.002, .012, 10, 1) }, uFogTint: { value: V3(1, 1, 1) },
  uShadow: { value: null }, uShadowM: { value: [new THREE.Matrix4(), new THREE.Matrix4()] }, uShadowP: { value: V4(1 / 2048, 1, 18, 80) }, uShadowC: { value: V3() },
  uLightP: { value: arr4(10) }, uLightC: { value: arr4(10) }, uLightN: { value: 0 },
  uBlank: { value: arr4(6) }, uBlankN: { value: 0 }, uBlankAll: { value: 0 }, uColorWave: { value: V4() },
  uWind: { value: V4(.8, .6, 1, 0) }, uWet: { value: 0 }, uFill: { value: V4(0, 1, 0, 0) }, uFillC: { value: V3(1, 1, 1) },
  uNoise: { value: null }, uSurf: { value: null }, uCut: { value: V4() },
  uHeight: { value: null }, uCtrlA: { value: null }, uCtrlB: { value: null }, uTNormal: { value: null },
  // 空だけが使うもの
  uCloud: { value: V4(.5, 1, 0, 0) }, uCloudLit: { value: V3(1, 1, 1) }, uCloudDark: { value: V3(.6, .65, .75) }, uStars: { value: 0 }, uMoonDir: { value: V3(0, 1, 0) }, uRift: { value: 1 }, uBow: { value: 0 },
};
export const uniforms = extra => ({ ...U, ...extra });

// 時刻ごとの色(sRGBの見た目で書き、線形に直す)
const L = h => { const c = new THREE.Color(h); return [c.r, c.g, c.b]; };
const K = [ // 時, 太陽色, 強さ, 天頂, 地平, 太陽まわり, 環境(空), 環境(地), 雲の明, 雲の暗, 星
  [0, '#8fb0ff', .55, '#0b1230', '#26345e', '#22305c', '#4a5f9c', '#1c2138', '#4b5a86', '#141a33', 1],
  [4.6, '#8fb0ff', .5, '#121a40', '#3b4470', '#3a4270', '#55659e', '#20253c', '#56628e', '#1b2140', .9],
  [5.8, '#ff9a5c', 1.1, '#38508c', '#f0a583', '#ff8a4a', '#8d8fc0', '#4a3a44', '#ffc4a0', '#5d5a86', .25],
  [7.2, '#ffc98a', 2.5, '#4a7cc2', '#f7d3a8', '#ffb066', '#a2b8dc', '#6b5c4c', '#fff0d8', '#93a0c0', 0],
  [10, '#ffe9c4', 3.5, '#3b7fd0', '#bfe0f2', '#ffe2a8', '#a9cbee', '#7c7a5c', '#ffffff', '#a8b9d2', 0],
  [14, '#fff0d2', 3.6, '#3a80d4', '#c4e2f0', '#ffe8b4', '#aacdee', '#7e7c5e', '#ffffff', '#a9bbd4', 0],
  [16.6, '#ffd79a', 3.2, '#437cc6', '#f3dcb0', '#ffc478', '#a8bddc', '#776a52', '#fff2d6', '#9aa6c2', 0],
  [18.2, '#ff9550', 2.3, '#46589c', '#ffb173', '#ff7a35', '#9c93c4', '#5c4648', '#ffc79a', '#6a5f8c', .05],
  [19.2, '#e0708a', .8, '#27306a', '#b0708c', '#c0506a', '#6b6aa4', '#332c44', '#b58aa4', '#3a3862', .5],
  [20.6, '#8fb0ff', .5, '#0f1738', '#2f3a68', '#283468', '#4d5f9c', '#1f233a', '#505e8c', '#181e3a', 1],
  [24, '#8fb0ff', .55, '#0b1230', '#26345e', '#22305c', '#4a5f9c', '#1c2138', '#4b5a86', '#141a33', 1],
].map(k => [k[0], L(k[1]), k[2], L(k[3]), L(k[4]), L(k[5]), L(k[6]), L(k[7]), L(k[8]), L(k[9]), k[10]]);

// 土地の空気: 霧の濃さ, 高さ減衰, 上限, 色の寄せ先, 寄せ具合, 太陽の強さ, 雲量, 画面の彩度, 環境光倍率
export const AIR = {
  grass: { d: .00135, hf: .010, max: 1, tint: '#ffffff', k: 0, sun: 1, cloud: .46, sat: 1, amb: 1 },
  mount: { d: .0016, hf: .006, max: 1, tint: '#d9dcec', k: .15, sun: 1, cloud: .55, sat: .95, amb: 1 },
  forest: { d: .0062, hf: .020, max: .96, tint: '#a9d6bd', k: .45, sun: .82, cloud: .58, sat: 1.02, amb: 1.05 },
  demon: { d: .0105, hf: .022, max: .96, tint: '#a07ac0', k: .72, sun: .42, cloud: .8, sat: .95, amb: .95 },
  waste: { d: .0030, hf: .008, max: 1, tint: '#f1c79a', k: .45, sun: 1.05, cloud: .34, sat: .96, amb: .95 },
  last: { d: .0046, hf: .010, max: 1, tint: '#efeae0', k: .62, sun: .8, cloud: .72, sat: .74, amb: 1.12 },
  tower: { d: .0062, hf: .008, max: .97, tint: '#f6f2ea', k: .8, sun: .75, cloud: .8, sat: .62, amb: 1.2 },
};
const mixA = (a, b, t) => a.map((v, i) => lerp(v, b[i], t));

export class Env {
  constructor() { this.hour = 9; this.speed = 24 / 1500; this.frozen = false; this.air = { ...AIR.grass, tintL: L(AIR.grass.tint) }; this.rain = 0; this.saturation = 1; this.exposure = 1; this.indoor = null; this.rift = 1; }
  // 空の裂け目(1=開いている 0=閉じた)。snap で、すぐその姿に
  setRift(v, snap) { this.rift = v; if (snap) U.uRift.value = v; }
  // 重みつきで空気を混ぜる
  setAir(weights, snap, dt = .016) {
    let tot = 0; const t = { d: 0, hf: 0, max: 0, k: 0, sun: 0, cloud: 0, sat: 0, amb: 0 }, tint = [0, 0, 0];
    for (const id in weights) { const w = weights[id]; if (w <= 0) continue; const a = AIR[id]; tot += w; for (const k in t) t[k] += a[k] * w; const c = L(a.tint); for (let i = 0; i < 3; i++) tint[i] += c[i] * w; }
    if (!tot) return; const e = snap ? 1 : 1 - Math.exp(-dt * .8);
    for (const k in t) this.air[k] = lerp(this.air[k], t[k] / tot, e); this.air.tintL = this.air.tintL.map((v, i) => lerp(v, tint[i] / tot, e));
  }
  update(dt, camPos) {
    if (!this.frozen) this.hour = (this.hour + dt * this.speed) % 24;
    U.uTime.value += dt; U.uCam.value.copy(camPos); const rf = U.uRift, dr = this.rift - rf.value; if (dr) rf.value += Math.sign(dr) * Math.min(Math.abs(dr), dt / 4.5);
    const h = this.hour; let i = 0; while (i < K.length - 2 && K[i + 1][0] <= h) i++;
    const a = K[i], b = K[i + 1], t = sstep(0, 1, (h - a[0]) / (b[0] - a[0])), m = n => mixA(a[n], b[n], t), A = this.air;
    const day = h > 5.3 && h < 19.6, ph = day ? (h - 5.3) / 14.3 : ((h - 19.6 + 24) % 24) / 9.7;
    const az = Math.PI * ph, el = Math.sin(az), s = V3(Math.cos(az) * .85, .16 + el * .92, .34 + .18 * el).normalize();
    if (!day) s.set(Math.cos(az) * .6, .45 + el * .6, -.45).normalize();
    const edge = day ? 1 : Math.min(sstep(19.6, 20.3, h < 12 ? h + 24 : h), 1 - sstep(28.9, 29.3, h < 12 ? h + 24 : h));
    U.uSunDir.value.copy(s); U.uMoonDir.value.set(Math.cos(((h - 19.6 + 24) % 24) / 9.7 * Math.PI) * .6, .6, -.45).normalize();
    const storm = this.rain, I = lerp(a[2], b[2], t) * .335 * A.sun * (1 - storm * .62) * edge, set = (u, c, k = 1) => u.value.set(c[0] * k, c[1] * k, c[2] * k);
    const tk = A.k, T = A.tintL, toned = (c, k) => { const l = c[0] * .3 + c[1] * .5 + c[2] * .2; return c.map((v, j) => lerp(v, T[j] * l * 1.12, k)); };
    set(U.uSunCol, m(1), I); let zen = toned(m(3), tk * .7), hor = toned(m(4), tk); const grey = c => { const l = c[0] * .3 + c[1] * .5 + c[2] * .2; return c.map((v, j) => lerp(v, l * [.82, .9, 1][j] * .72, storm * .85)); };
    zen = grey(zen); hor = grey(hor);
    set(U.uZenith, zen); set(U.uHorizon, hor); set(U.uSunGlow, m(5), (1 - storm) * A.sun * (day ? 1 : .25));
    set(U.uAmbSky, toned(m(6), tk * .5), .66 * A.amb * (1 - storm * .25)); set(U.uAmbGnd, toned(m(7), tk * .35), .52 * A.amb);
    U.uFog.value.set(A.d * (1 + storm * 1.6), A.hf, 12, A.max); U.uFogTint.value.set(1, 1, 1);
    const cl = lerp(A.cloud, .95, storm); U.uCloud.value.set(cl, U.uTime.value * .0042, storm, 0); set(U.uCloudLit, grey(toned(m(8), tk * .6))); set(U.uCloudDark, grey(toned(m(9), tk * .6))); U.uStars.value = lerp(a[10], b[10], t) * (1 - storm) * (1 - tk * .5);
    U.uWet.value = storm; const gust = .75 + .35 * Math.sin(U.uTime.value * .31) + .2 * Math.sin(U.uTime.value * .83); U.uWind.value.set(.8, .6, gust * (1 + storm * 1.1), U.uTime.value);
    if (this.indoor) this.indoor(U);
  }
}
