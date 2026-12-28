// 造形済みモデル(.bin)の読み込みと、部品の合体
import * as THREE from 'three';
import { fetchGz } from '../core/util.js';

export async function loadBin(url, onProgress) {
  const buf = await fetchGz(url, onProgress), hl = new DataView(buf).getUint32(0, true), head = JSON.parse(new TextDecoder().decode(new Uint8Array(buf, 4, hl))), o = 4 + hl;
  for (const k in head.meshes) {
    const m = head.meshes[k], a = m.attr, n = m.v, q = new Int16Array(buf, o + a.pos, n * 4), p = new Float32Array(n * 3), s = [0, 1, 2].map(i => (m.max[i] - m.min[i]) / 65534), c = [0, 1, 2].map(i => (m.max[i] + m.min[i]) / 2);
    for (let i = 0; i < n; i++) for (let j = 0; j < 3; j++) p[i * 3 + j] = q[i * 4 + j] * s[j] + c[j];
    m.pos = p; m.nrm = new Int8Array(buf, o + a.nrm, n * 4); m.col = new Uint8Array(buf, o + a.col, n * 4); m.mat = new Uint8Array(buf, o + a.mat, n * 4); if (a.ski !== undefined) { m.ski = new Uint8Array(buf, o + a.ski, n * 4); m.skw = new Uint8Array(buf, o + a.skw, n * 4); }
    if (a.uv !== undefined) { m.uv = new Int16Array(buf, o + a.uv, n * 2); m.tan = new Int8Array(buf, o + a.tan, n * 4); m.out = new Int8Array(buf, o + a.out, n * 4); }
    if (a.uvb !== undefined) m.uvb = new Uint16Array(buf, o + a.uvb, n * 2);
    if (m.meta?.fold && globalThis.createImageBitmap) { const [w, h, at, len, k] = m.meta.fold, pic = await createImageBitmap(new Blob([new Uint8Array(buf, o + at, len)], { type: 'image/webp' }), { colorSpaceConversion: 'none', premultiplyAlpha: 'none' }), t = m.fold = new THREE.Texture(pic, undefined, THREE.ClampToEdgeWrapping, THREE.ClampToEdgeWrapping, THREE.LinearFilter, THREE.LinearMipmapLinearFilter, THREE.RedFormat); t.flipY = false; t.needsUpdate = true; m.foldP = [w, h, k]; }
    if (Array.isArray(m.meta?.tex)) { const [w, h, at] = m.meta.tex, t = m.shade = new THREE.DataTexture(new Uint8Array(buf, o + at, w * h), w, h, THREE.RedFormat); t.minFilter = t.magFilter = THREE.LinearFilter; t.unpackAlignment = 1; t.needsUpdate = true; }
    m.index = m.i32 ? new Uint32Array(buf, o + m.idx, m.i) : new Uint16Array(buf, o + m.idx, m.i); m.name = k;
    // 遠目の形: どの頂点をどこへ寄せるか(tools/bake/lods.py が作る)
    if (a.l1 !== undefined) { const T = m.i32 ? Uint32Array : Uint16Array, A = new T(buf, o + a.l1, n), B = new T(buf, o + a.l2, n); for (let i = 0; i < n; i++) A[i] = i - A[i]; for (let i = 0; i < n; i++) if (A[i] === i) B[i] = i - B[i]; for (let i = 0; i < n; i++) if (A[i] !== i) B[i] = B[A[i]]; m.maps = [A, B]; }
  }
  return head;
}

// 帽子や兜の下の髪を、頭の丸みに押さえる。cut: [高さ, 前後の傾き, ふくらみ, 境目のやわらかさ, 輪だけか] (頭の中心から)。房の重なりの順は変えない
const CR = [0, .024, -.012, .0790, .0965, .0985];
function press(P, i0, n, cut) {
  const [y0, sl, k, soft = .02, ring] = cut, w = k - 1;
  for (let i = i0; i < i0 + n; i++) {
    const x = P[i * 3], y = P[i * 3 + 1], z = P[i * 3 + 2], d = (y - y0 - z * sl) / soft, t = ring ? Math.exp(-d * d) : Math.min(1, Math.max(0, d + .5)); if (t < .004) continue;
    const r = Math.hypot(x / CR[3], (y - CR[1]) / CR[4], (z - CR[2]) / CR[5]); if (r <= 1) continue;
    const f = 1 + ((1 + w * (1 - Math.exp((1 - r) / w))) / r - 1) * t; P[i * 3] = x * f; P[i * 3 + 1] = CR[1] + (y - CR[1]) * f; P[i * 3 + 2] = CR[2] + (z - CR[2]) * f;
  }
}
// 高い襟の服では、うしろの長い髪を襟の内側へ入れる(角度が負なら、襟の外へ流す)。k: [首の軸の奥ゆき, うしろからの角度, 上から順に(高さ, 半径)…] (立ち姿の座標)、H: 頭の中心
function tuckIn(P, i0, n, k, H) {
  const m = k.length / 2, zx = k[0] - H[2], end = k[k.length - 2]; for (let i = i0; i < i0 + n; i++) {
    const x = P[i * 3], y = P[i * 3 + 1] + H[1], z = P[i * 3 + 2] - zx, r = Math.hypot(x, z); if (y > k[2] + .06 || r < .02) continue; const f = Math.min(1, Math.max(0, (Math.abs(k[1]) - Math.atan2(Math.abs(x), -z) * 57.3) / 32)); if (!f) continue;
    if (k[1] < 0) { const R = k[3] - Math.max(0, y - k[2]) * 1.1 + Math.max(0, r - .055) * .4, q = 1 + (Math.max(r, R) / r - 1) * f; P[i * 3] = x * q; P[i * 3 + 2] = zx + z * q; continue; }
    let R = k[3]; if (y > k[2]) R += (y - k[2]) * 1.6; else if (y <= end) R = Math.max(.012, k[k.length - 1] - (end - y) * .22); else for (let j = 2; j < m; j++) { const a = k[j * 2 - 2], b = k[j * 2]; if (y > b) { R = k[j * 2 + 1] + (k[j * 2 - 1] - k[j * 2 + 1]) * (y - b) / (a - b); break; } }
    const c = R * .72, w = R - c; if (r <= c) continue; const q = 1 + ((c + w * (1 - Math.exp((c - r) / w))) / r - 1) * f; P[i * 3] = x * q; P[i * 3 + 2] = zx + z * q;
  }
}
// 部品をまとめて一つの形にする。parts: [mesh | {m, slot(v), mtx, off, cut, tuck}]。chara: 人物の材質で描く(古い部品だけでも)
export function merge(parts, skinned, chara) {
  let n = 0, t = 0; const L = parts.map(p => p.m ? p : { m: p }); for (const { m } of L) { n += m.v; t += m.i; } const far = L.some(l => l.m.maps) && [new Uint32Array(n), new Uint32Array(n)];
  const P = new Float32Array(n * 3), N = new Int8Array(n * 4), C = new Uint8Array(n * 4), M = new Uint8Array(n * 4), I = n > 65535 ? new Uint32Array(t) : new Uint16Array(t), B = skinned && new Uint8Array(n * 4), W = skinned && new Uint8Array(n * 4), rich = chara || L.some(l => l.m.uv), X = rich && new Int16Array(n * 2), T = rich && new Int8Array(n * 4), O = rich && new Int8Array(n * 4), Y = L.some(l => l.m.uvb) && new Uint16Array(n * 2); let v = 0, q = 0; const V = new THREE.Vector3(), nm = new THREE.Matrix3();
  for (const { m, slot, mtx, bone, off, cut, tuck } of L) {
    P.set(m.pos, v * 3); if (cut) press(P, v, m.v, cut); if (tuck) tuckIn(P, v, m.v, tuck, off); if (off) for (let i = v * 3, e = i + m.v * 3; i < e; i += 3) { P[i] += off[0]; P[i + 1] += off[1]; P[i + 2] += off[2]; } N.set(m.nrm, v * 4); C.set(m.col, v * 4); M.set(m.mat, v * 4); if (slot) for (let i = 0; i < m.v; i++) M[(v + i) * 4 + 3] = slot[M[(v + i) * 4 + 3]] ?? M[(v + i) * 4 + 3];
    if (mtx) { nm.getNormalMatrix(mtx); for (let i = 0; i < m.v; i++) { V.fromArray(m.pos, i * 3).applyMatrix4(mtx).toArray(P, (v + i) * 3); V.set(m.nrm[i * 4], m.nrm[i * 4 + 1], m.nrm[i * 4 + 2]).applyMatrix3(nm).normalize().multiplyScalar(127); N[(v + i) * 4] = V.x; N[(v + i) * 4 + 1] = V.y; N[(v + i) * 4 + 2] = V.z; } }
    if (rich) { if (m.uv) { X.set(m.uv, v * 2); T.set(m.tan, v * 4); O.set(m.out, v * 4); } else for (let i = 0; i < m.v; i++) { O[(v + i) * 4] = m.nrm[i * 4]; O[(v + i) * 4 + 1] = m.nrm[i * 4 + 1]; O[(v + i) * 4 + 2] = m.nrm[i * 4 + 2]; O[(v + i) * 4 + 3] = 127; } }
    if (m.uvb) Y.set(m.uvb, v * 2);
    if (skinned) { if (m.ski && bone === undefined) { B.set(m.ski, v * 4); W.set(m.skw, v * 4); } else for (let i = 0; i < m.v; i++) { B[(v + i) * 4] = bone || 0; W[(v + i) * 4] = 255; } }
    if (far) for (let k = 0; k < 2; k++) for (let i = 0; i < m.v; i++) far[k][v + i] = v + (m.maps ? m.maps[k][i] : i); for (let i = 0; i < m.i; i++) I[q + i] = m.index[i] + v; v += m.v; q += m.i;
  }
  const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.BufferAttribute(P, 3)); g.setAttribute('normal', new THREE.BufferAttribute(N, 4, true)); g.setAttribute('aCol', new THREE.BufferAttribute(C, 4, true)); g.setAttribute('aMat', new THREE.BufferAttribute(M, 4, true));
  if (rich) { g.setAttribute('uv', new THREE.BufferAttribute(X, 2, true)); g.setAttribute('aTan', new THREE.BufferAttribute(T, 4, true)); g.setAttribute('aOut', new THREE.BufferAttribute(O, 4, true)); g.setAttribute('aUvB', new THREE.BufferAttribute(Y || new Uint16Array(n * 2), 2, true)); }
  if (skinned) { g.setAttribute('skinIndex', new THREE.BufferAttribute(B, 4)); g.setAttribute('skinWeight', new THREE.BufferAttribute(W, 4, true)); } g.setIndex(new THREE.BufferAttribute(I, 1)); g.computeBoundingSphere(); g.computeBoundingBox(); if (far) g.userData.far = far; return g;
}
export function makeBones(skel) {
  const B = skel.map(([name]) => { const b = new THREE.Bone(); b.name = name; return b; }); skel.forEach(([, p, pos], i) => { if (p >= 0) { const q = skel[p][2]; B[i].position.set(pos[0] - q[0], pos[1] - q[1], pos[2] - q[2]); B[p].add(B[i]); } else B[i].position.fromArray(pos); B[i].userData.rest = B[i].position.clone(); }); return B;
}
