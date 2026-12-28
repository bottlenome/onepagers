// 立体の顔: 形の読み込みと、表情の素(まぶた・眉・口…)の重ね合わせ
import * as THREE from 'three';
import { fetchGz, clamp } from '../core/util.js';
import { drop } from '../gfx/lod.js';

export async function loadFace(url) {
  const buf = await fetchGz(url), hl = new DataView(buf).getUint32(0, true), h = JSON.parse(new TextDecoder().decode(new Uint8Array(buf, 4, hl))), o = 4 + hl, n = h.v, a = h.at;
  const pos = new Float32Array(buf, o + a.pos, n * 3), A = (T, k, s, norm) => new THREE.BufferAttribute(new T(buf, o + a[k], n * s), s, norm);
  const at = { normal: A(Int8Array, 'nrm', 4, true), aOut: A(Int8Array, 'out', 4, true), uv: A(Int16Array, 'uv', 2, true), aCol: A(Uint8Array, 'col', 4, true), aLay: A(Uint8Array, 'lay', 1, false) }, index = new THREE.BufferAttribute(new Uint16Array(buf, o + a.idx, h.i), 1);
  const tex = new THREE.DataTexture(new Uint8Array(buf, o + h.tex[2], h.tex[0] * h.tex[1] * 4), h.tex[0], h.tex[1]); tex.minFilter = THREE.LinearMipmapLinearFilter; tex.magFilter = THREE.LinearFilter; tex.generateMipmaps = true; tex.needsUpdate = true;
  const mor = {}, names = []; for (const [k, m, ix, d, s] of h.mor) { names.push(k); mor[k] = { ix: new Uint16Array(buf, o + ix, m), d: new Int16Array(buf, o + d, m * 3), s: s / 32767 }; }
  let far = null; if (a.l1 !== undefined) { const L = new Uint16Array(buf, o + a.l1, n), B = new Uint16Array(buf, o + a.l2, n), C = new Uint16Array(n), D = new Uint16Array(n); for (let i = 0; i < n; i++) C[i] = i - L[i]; for (let i = 0; i < n; i++) if (C[i] === i) D[i] = i - B[i]; for (let i = 0; i < n; i++) if (C[i] !== i) D[i] = D[C[i]]; far = [C, D]; }
  const ball = { L: [], R: [] }; for (let i = 0; i < n; i++) if (at.aLay.array[i] === 1) ball[pos[i * 3] > 0 ? 'L' : 'R'].push(i * 3 + 2);          // 目の玉の頂点(奥行きの番地)
  return { pos, at, index, tex, mor, names, eye: h.eye, ball, far, idx: [null, null] };
}

const R9 = new THREE.Matrix3(), M4 = new THREE.Matrix4();
export class FaceMesh {
  // haired: 髪におおわれる頭。頭のてっぺんの肌を 5mm へこませ、面の少ない遠目の髪のすき間から、のぞかないようにする
  constructor(F, look, H, haired) {
    const B = this.B = F.pos.slice(); if (haired) for (let i = 0; i < B.length; i += 3) { const x = B[i], y = B[i + 1], z = B[i + 2] + .006, l = Math.hypot(x, y, z) || 1, t = clamp(((y * .927 - z * .375) / l - .62) / .18, 0, 1), d = t * t * (3 - 2 * t) * .005 / l; B[i] -= x * d; B[i + 1] -= y * d; B[i + 2] -= z * d; }
    this.F = F; const g = this.geo = new THREE.BufferGeometry(); g.setAttribute('position', this.p = new THREE.BufferAttribute(B.slice(), 3)); this.p.setUsage(THREE.DynamicDrawUsage); for (const k in F.at) g.setAttribute(k, F.at[k]); g.setIndex(F.index); g.boundingSphere = new THREE.Sphere(new THREE.Vector3(0, 0, 0), .2); if (F.far) { g.userData.far = F.far; g.userData.idx = F.idx; }
    this.w = {}; this.meshes = [0, 1].map(q => { const m = new THREE.Mesh(g, look.faceMaterial(!!q)); if (!q) m.layers.enable(1); m.frustumCulled = false; m.position.copy(H); return m; }); const u = look.u; this.u = u; u.uFaceT.value = F.tex; u.uEyeP.value.set(F.eye.ir[0] * (F.eye.ir[1] > .0155 ? 1.06 : 1), F.eye.ir[1], F.eye.w, Math.max(.0006, (F.eye.ir[1] - .0118) * .36)); u.uLids.value.z = F.eye.sh; this.outline = this.meshes[1];
  }
  // w: { 素の名前: 重み }。変わったときだけ頂点を書きなおす
  set(w) {
    let ch = false; const W = this.w; for (const k of this.F.names) { const v = w[k] || 0; if (Math.abs(v - (W[k] || 0)) > .004 || (v === 0 && W[k])) { W[k] = v; ch = true; } } if (!ch) return;
    const P = this.p.array, B = this.B; P.set(B); for (const k of this.F.names) { const v = W[k]; if (!v) continue; const m = this.F.mor[k], s = m.s * v, d = m.d, ix = m.ix; for (let i = 0, j = 0; i < ix.length; i++) { const q = ix[i] * 3; P[q] += d[j++] * s; P[q + 1] += d[j++] * s; P[q + 2] += d[j++] * s; } } 
    for (const k of ['L', 'R']) { const c = clamp(((W['blink' + k] || 0) + (W['happy' + k] || 0) - .6) / .35, 0, 1) * .006; if (c > 0) for (const i of this.F.ball[k]) P[i] -= c; } this.p.needsUpdate = true;          // 閉じた目の玉は奥へ引く(面の少ない遠目の形では、まぶたを突きぬけて瞳がのぞく)
  }
  // 頭の向きを材質へ(陰影・ひとみの奥行き用)
  aim() { R9.setFromMatrix4(M4.copy(this.meshes[0].matrixWorld)); const e = R9.elements; for (let c = 0; c < 3; c++) { const l = Math.hypot(e[c * 3], e[c * 3 + 1], e[c * 3 + 2]) || 1; e[c * 3] /= l; e[c * 3 + 1] /= l; e[c * 3 + 2] /= l; } this.u.uHeadI.value.copy(R9).transpose(); }
  // 型ごとに共有する頂点の列は残し、一人ぶんの位置だけを捨てる
  dispose() { const g = this.geo; drop(g); for (const k in this.F.at) g.deleteAttribute(k); g.setIndex(null); g.dispose(); for (const m of this.meshes) { m.removeFromParent(); m.material.dispose(); } }
}
// 表情の値(目の開き・笑い目・眉[高さ 角度 そり]・口[幅 口角 開き])を、素の重みへ
export function weights(c, o = {}) {
  const w = {}, sm = clamp(c[1], 0, 1), op = clamp(c[0], 0, 1), wd = c[5] / .0150, talk = clamp(c[7], 0, 1.2), bad = clamp(-c[6], 0, 1.2) * talk;      // bad: 口角の下がった口を開くとき。上くちびるを持ち上げ、角ばらせる(そのまま開くと、笑った口になる)
  for (const s of ['L', 'R']) { const q = 1 - op * (o['lid' + s] ?? 1), hap = Math.max(sm, o['wink' + s] || 0); w['blink' + s] = q * (1 - hap); w['happy' + s] = q * hap; }
  w.wide = Math.max(0, c[0] - 1) / .35; w.lr = sm * op * 1.1 + (o.lr || 0); w.tilt = o.tilt || 0; w.bh = c[2] / .004 + (o.bh || 0); w.ba = c[3] * 1.5 + .09 + (o.ba || 0); w.bc = (c[4] - 1) * .7; w.bi = Math.max(0, c[3]) * 1.6;
  w.oU = talk * 1.1 + bad * 1.5; w.oL = talk * (.95 - .2 * Math.max(0, 1 - wd)) - bad * .1; w.jaw = talk * .75 + bad * .5; w.wsN = Math.max(0, 1 - wd) * 1.9 + bad * .35; w.wsW = Math.max(0, wd - 1) * 2.6; w.cl = c[6] * .85 - bad * 1.1; w.pk = Math.max(0, .8 - wd) * 1.8; w.ck = Math.max(0, c[6]) * .5 * (sm * .7 + .3); return w;
}
