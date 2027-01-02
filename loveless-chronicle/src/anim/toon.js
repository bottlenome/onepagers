// アニメ風の塗りの頭: 読み込み、表情(形の表を混ぜる)、首のつながり。材質は gfx/toon.js
import * as THREE from 'three';
import { fetchGz, clamp, damp } from '../core/util.js';
import { ToonLook } from '../gfx/toon.js';

// 作ってある顔と髪(tools/hero/people.py と hair_*.py の名)
export const TOON = ['hero', 'kanna', 'woman', 'big', 'vet', 'cat', 'boy', 'fox', 'nun'].map(k => 'tface_' + k).concat(['tied', 'pony', 'short', 'swept', 'bob', 'back', 'veil', 'long'].map(k => 'thair_' + k));
const HEAD_AT = [2.8, 9];
const SIZE = .00046;          // 絵の1px を何m にするか(目からあご先まで 231px = 10.6cm)
const read = async url => { const buf = await fetchGz(url), n = new DataView(buf).getUint32(0, true), h = JSON.parse(new TextDecoder().decode(new Uint8Array(buf, 4, n))), T = { i2: Int16Array, u2: Uint16Array, i1: Int8Array, u1: Uint8Array }; return [h, k => { const [o, l, t] = h.at[k]; return new T[t](buf, 4 + n + o, l); }]; };
function forms([h, a]) {
  const p = a('pos'), P = new Float32Array(p.length); for (let i = 0; i < p.length; i++) P[i] = p[i] / h.q; const B = (x, s, q) => new THREE.BufferAttribute(x, s, q), at = { position: B(P, 3), normal: B(a('nrm'), 4, true), sn: B(a('sn'), 4, true), uv: B(a('uv'), 2, true), aux: B(a('aux'), 4) };
  return ['i0', 'i1', 'i2'].map(k => { const g = new THREE.BufferGeometry(); for (const n in at) g.setAttribute(n, at[n]); g.setIndex(B(a(k), 1)); g.boundingSphere = new THREE.Sphere(new THREE.Vector3(), 600); return g; });
}
// まゆを描く所だけの面(目より上の、顔の前半分)
const part = g => { const P = g.attributes.position.array, I = g.index.array, o = [], on = i => P[i * 3 + 1] > -6 && P[i * 3 + 1] < 130 && P[i * 3 + 2] > 0; for (let i = 0; i < I.length; i += 3) if (on(I[i]) && on(I[i + 1]) && on(I[i + 2])) o.push(I[i], I[i + 1], I[i + 2]); const r = new THREE.BufferGeometry(); for (const n in g.attributes) r.setAttribute(n, g.attributes[n]); r.setIndex(new THREE.BufferAttribute(new I.constructor(o), 1)); r.boundingSphere = g.boundingSphere; return r; };
export async function loadToon(url) {
  const f = await read(url), [h, a] = f, o = { g: forms(f), v: h.v }; if (h.x) { const t = a('x'); o.x = h.x; o.tab = Float32Array.from(t, v => v / 64); o.chin = h.chin; o.brow = o.g.map(part); } else { o.bang = new THREE.DataTexture(a('sh'), h.s, h.s, THREE.RedFormat); o.bang.minFilter = o.bang.magFilter = THREE.LinearFilter; o.bang.needsUpdate = true; o.tie = h.tie; o.tail = h.tail; o.low = h.low; } return o;
}
// ゲームの表情の名前 → [目, まゆ, 口] の混ぜ方。形は tools/hero/expr.py の calm smile angry surprise pain closed glad sad talk shout
export const FACES = {
  neutral: [{ calm: 1 }, { calm: 1 }, { calm: 1 }], smile: [{ smile: 1 }, { smile: 1 }, { calm: .25, smile: .75 }], joy: [{ glad: 1 }, { smile: 1 }, { smile: 1 }], laugh: [{ glad: 1 }, { smile: 1 }, { smile: 1.1 }], soft: [{ smile: 1, closed: .12 }, { smile: .8, calm: .2 }, { calm: 1 }],
  sad: [{ sad: 1 }, { sad: 1 }, { sad: 1 }], cry: [{ sad: .8, closed: .25 }, { pain: 1 }, { sad: .6, pain: .4 }], angry: [{ angry: 1 }, { angry: 1 }, { sad: 1 }], serious: [{ angry: .45, calm: .55 }, { angry: .6, calm: .4 }, { calm: .5, sad: .5 }], shout: [{ angry: .8, calm: .2 }, { angry: 1 }, { shout: 1 }], grit: [{ angry: 1 }, { angry: 1 }, { angry: 1 }],
  surprise: [{ surprise: 1 }, { surprise: 1 }, { surprise: 1 }], pain: [{ pain: 1 }, { pain: 1 }, { pain: 1 }], closed: [{ closed: 1 }, { calm: 1 }, { calm: 1 }], empty: [{ calm: .8, closed: .2 }, { calm: .6, sad: .4 }, { calm: 1 }], shy: [{ smile: .8, closed: .2 }, { sad: .7, smile: .3 }, { calm: .7, smile: .3 }], tired: [{ calm: .6, closed: .4 }, { sad: .6, calm: .4 }, { sad: .6, calm: .4 }], worry: [{ sad: .6, calm: .4 }, { sad: 1 }, { sad: .8, calm: .2 }], tears: [{ smile: .7, sad: .3 }, { sad: 1 }, { smile: .5, calm: .5 }],
};
const ROWS = [[0, 1, 2, 4], [3], [5, 6, 7]], M4 = new THREE.Matrix4(), M5 = new THREE.Matrix4(), [A1, A2, A3, A4, A5] = Array.from({ length: 5 }, () => new THREE.Vector3());          // 目・まゆ・口の行。3 の前半は二重の線(目)、7 の後半は眉間(まゆ)
export class ToonHead {
  // F: 顔, H: 髪, u: 体の材質の値, pal: 色, at: 頭の骨から見た目の中心
  constructor(F, H, u, pal, at, o = {}) {
    this.F = F; const X = F.x, n = X.n * X.rows * 4; this.one = n; this.mix = new Float32Array(n); this.half = new Uint16Array(n); const t = this.tex = new THREE.DataTexture(this.half, X.n, X.rows, THREE.RGBAFormat, THREE.HalfFloatType); t.minFilter = t.magFilter = THREE.LinearFilter;
    const L = this.look = new ToonLook(u, pal, t, new THREE.Vector2(X.n, X.rows)); this.u = L.u; L.u.uBang.value = H.bang; L.u.uSide.value = X.side || 0; if (o.hat) { const [b, c, r] = o.hat; L.u.uHatB.value.set(...b, 1); L.u.uHatC.value.set(...c); L.u.uHatR.value.set(...r); } if (H.tie) H.tie.forEach((q, i) => L.u.uTieC.value[i].set(...q)); if (H.low) L.u.uLow.value.set(...H.low); if (H.tail) { L.u.uTail.value.set(...H.tail.at); this.tl = { at: new THREE.Vector3(...H.tail.at), d: new THREE.Vector3(...H.tail.to).sub(new THREE.Vector3(...H.tail.at)), p: null, v: new THREE.Vector3() }; } const s = SIZE * (o.size || 1); L.u.uS.value = s;
    this.root = new THREE.Group(); this.root.scale.setScalar(s); this.root.position.copy(at); const add = (S, m, q = {}) => { const e = new THREE.Mesh(S.g[0], m); e.userData.g = S.g; Object.assign(e, q); this.root.add(e); return e; };
    const sk = L.skin(), hr = L.hair(); this.face = add(F, sk); this.hair = add(H, hr); this.lines = [add(F, L.skin(true)), add(H, L.hair(true))]; this.browM = add({ g: F.brow }, L.brow(), { renderOrder: 3 }); this.meshes = [this.face, this.hair, this.browM, ...this.lines];
    this.cast = [[F, sk], [H, hr]].map(([S, m]) => { const e = add(S, m); e.geometry = S.g[1]; e.layers.set(1); e.userData.shadowOnly = 1; return e; });          // 影は、面の少ない形で落とす
    this.w = [0, 1, 2].map(() => X.names.map((_, i) => i ? 0 : 1)); this.want = null; this.talk = 0; this.key = ''; this.lv = 0; this.set('neutral', 0, 0, [0, 0], 1);
  }
  // d: 見かけの距離。頭は体より細かく作ってあるので、早めに粗い形へ替える(境目で行き来しないよう、戻るときは少し手前で)
  far(d, k) { const L = this.lv, A = HEAD_AT, lv = d > A[1] * k ? 2 : d > A[0] * k ? 1 : 0; if (lv > L || (lv < L && d < A[L - 1] * k * .9)) this.detail(lv); }
  detail(lv) { if (lv === this.lv) return; this.lv = lv; for (const m of [this.face, this.hair, this.browM, ...this.lines]) m.geometry = m.userData.g[lv]; }
  outline(on) { for (const m of this.lines) m.visible = on; }
  // face: 表情の名前, lid: 閉じぐあい(まばたき), talk: 話す口の開き, gaze: 視線。dt が 0 なら、すぐにその顔にする
  set(face, lid, talk, gaze, dt) {
    const X = this.F.x, N = X.names, G = FACES[face] || FACES.neutral, k = dt ? 1 - Math.exp(-dt * 14) : 1; for (let g = 0; g < 3; g++) for (let i = 0; i < N.length; i++) { const t = G[g][N[i]] || 0, d = t - this.w[g][i]; this.w[g][i] = Math.abs(d) < .004 ? t : this.w[g][i] + d * k; }
    this.u.uLook.value.x = gaze[0] * 9; this.u.uLook.value.y = gaze[1] * 5; const key = this.w.map(a => a.map(v => v.toFixed(3)).join()).join() + lid.toFixed(2) + talk.toFixed(2); if (key === this.key) return; this.key = key;
    const R = X.n * 4, M = this.mix, T = this.F.tab, C = N.indexOf('closed'), K = N.indexOf('talk'), ir = [0, 0, 0, 0]; let jaw = 0; M.fill(0); lid = lid * lid * (3 - 2 * lid); talk = clamp(talk, 0, 1);
    for (let g = 0; g < 3; g++) { const w = this.w[g].slice(), q = g === 0 ? lid : g === 2 ? talk * (1 - .7 * ((w[N.indexOf('surprise')] || 0) + (w[N.indexOf('shout')] || 0))) : lid * .3, j0 = g === 2 ? K : C; let s = 0; for (const v of w) s += v; for (let i = 0; i < w.length; i++) { w[i] = w[i] / s * (1 - q) + (i === j0 ? q : 0); const v = w[i]; if (!v) continue; const o = i * this.one;
      for (const r of ROWS[g]) for (let j = r * R, e = j + R; j < e; j++) { const b = j & 3; if ((r === 3 && b < 2) || (r === 7 && b > 1)) continue; M[j] += T[o + j] * v; }
      const r = g === 0 ? 3 : g === 1 ? 7 : 0; if (r) for (let j = r * R + (g ? 2 : 0), e = r * R + R; j < e; j += 4) { M[j] += T[o + j] * v; M[j + 1] += T[o + j + 1] * v; }
      if (g === 0) for (let c = 0; c < 4; c++) ir[c] += X.iris[i][c] * v; if (g === 2) jaw += X.jaw[i] * v; } }
    M.set(T.subarray(8 * R, this.one), 8 * R); for (let i = 0; i < this.one; i++) this.half[i] = THREE.DataUtils.toHalfFloat(M[i]); this.tex.needsUpdate = true; this.u.uIr.value.set(...ir); this.u.uJaw.value = jaw;
  }
  // 首の下の端を、首の骨に合わせる。neck: 首の骨, rest: 仕立てた時の、首の骨から見た頭
  aim(neck, rest) { this.u.uNeckM.value.copy(M4.copy(this.root.matrixWorld).invert()).multiply(M5.copy(neck.matrixWorld).multiply(rest)); }
  // 結んだ髪の揺れ: 先に一つ重りがあると見て、頭の動きに遅れてついてくる。首や背に入りこむ向きへは、あまり行かない
  sway(dt) {
    const T = this.tl; if (!T || !dt) return; const M = this.root.matrixWorld, L = T.d.length(), a = A1.copy(T.at).applyMatrix4(M), w = A2.copy(T.at).add(T.d).applyMatrix4(M), k = w.distanceTo(a); w.sub(a); w.y -= k * .35; w.setLength(k).add(a); if (!T.p || T.p.distanceTo(w) > k * 3) { T.p = w.clone(); T.v.set(0, 0, 0); }
    const n = Math.min(4, Math.ceil(dt * 60)), h = Math.min(dt, .1) / n; for (let i = 0; i < n; i++) { T.v.addScaledVector(A3.copy(w).sub(T.p), 62 * h).multiplyScalar(Math.exp(-5.2 * h)); T.p.addScaledVector(T.v, h); A3.copy(T.p).sub(a).setLength(k); T.p.copy(a).add(A3); }
    M4.copy(M).invert(); const d = A3.copy(T.p).applyMatrix4(M4).sub(T.at).normalize(), r = A4.copy(T.d).normalize(), c = A5.crossVectors(r, d), s = c.length(), ang = Math.min(.75, Math.atan2(s, r.dot(d))); c.multiplyScalar(ang / Math.max(s, 1e-6)); c.x = Math.max(c.x, -.10 - .0 * L) * 1; this.u.uTailR.value.copy(c);
  }
  dispose() { this.root.removeFromParent(); this.tex.dispose(); for (const m of [...this.meshes]) m.material.dispose(); }
}
