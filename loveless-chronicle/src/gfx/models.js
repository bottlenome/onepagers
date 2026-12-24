// 造形済みモデル(.bin)の読み込みと、部品の合体
import * as THREE from 'three';
import { fetchGz } from '../core/util.js';

export async function loadBin(url, onProgress) {
  const buf = await fetchGz(url, onProgress), hl = new DataView(buf).getUint32(0, true), head = JSON.parse(new TextDecoder().decode(new Uint8Array(buf, 4, hl))), o = 4 + hl;
  for (const k in head.meshes) {
    const m = head.meshes[k], a = m.attr, n = m.v, q = new Int16Array(buf, o + a.pos, n * 4), p = new Float32Array(n * 3), s = [0, 1, 2].map(i => (m.max[i] - m.min[i]) / 65534), c = [0, 1, 2].map(i => (m.max[i] + m.min[i]) / 2);
    for (let i = 0; i < n; i++) for (let j = 0; j < 3; j++) p[i * 3 + j] = q[i * 4 + j] * s[j] + c[j];
    m.pos = p; m.nrm = new Int8Array(buf, o + a.nrm, n * 4); m.col = new Uint8Array(buf, o + a.col, n * 4); m.mat = new Uint8Array(buf, o + a.mat, n * 4); if (a.ski !== undefined) { m.ski = new Uint8Array(buf, o + a.ski, n * 4); m.skw = new Uint8Array(buf, o + a.skw, n * 4); }
    m.index = m.i32 ? new Uint32Array(buf, o + m.idx, m.i) : new Uint16Array(buf, o + m.idx, m.i); m.name = k;
    // 遠目の形: どの頂点をどこへ寄せるか(tools/bake/lods.py が作る)
    if (a.l1 !== undefined) { const T = m.i32 ? Uint32Array : Uint16Array, A = new T(buf, o + a.l1, n), B = new T(buf, o + a.l2, n); for (let i = 0; i < n; i++) A[i] = i - A[i]; for (let i = 0; i < n; i++) if (A[i] === i) B[i] = i - B[i]; for (let i = 0; i < n; i++) if (A[i] !== i) B[i] = B[A[i]]; m.maps = [A, B]; }
  }
  return head;
}

// 部品をまとめて一つの形にする。parts: [mesh | {m, slot(v), mtx}]
export function merge(parts, skinned) {
  let n = 0, t = 0; const L = parts.map(p => p.m ? p : { m: p }); for (const { m } of L) { n += m.v; t += m.i; } const far = L.some(l => l.m.maps) && [new Uint32Array(n), new Uint32Array(n)];
  const P = new Float32Array(n * 3), N = new Int8Array(n * 4), C = new Uint8Array(n * 4), M = new Uint8Array(n * 4), I = n > 65535 ? new Uint32Array(t) : new Uint16Array(t), B = skinned && new Uint8Array(n * 4), W = skinned && new Uint8Array(n * 4); let v = 0, q = 0; const V = new THREE.Vector3(), nm = new THREE.Matrix3();
  for (const { m, slot, mtx, bone } of L) {
    P.set(m.pos, v * 3); N.set(m.nrm, v * 4); C.set(m.col, v * 4); M.set(m.mat, v * 4); if (slot) for (let i = 0; i < m.v; i++) M[(v + i) * 4 + 3] = slot[M[(v + i) * 4 + 3]] ?? M[(v + i) * 4 + 3];
    if (mtx) { nm.getNormalMatrix(mtx); for (let i = 0; i < m.v; i++) { V.fromArray(m.pos, i * 3).applyMatrix4(mtx).toArray(P, (v + i) * 3); V.set(m.nrm[i * 4], m.nrm[i * 4 + 1], m.nrm[i * 4 + 2]).applyMatrix3(nm).normalize().multiplyScalar(127); N[(v + i) * 4] = V.x; N[(v + i) * 4 + 1] = V.y; N[(v + i) * 4 + 2] = V.z; } }
    if (skinned) { if (m.ski && bone === undefined) { B.set(m.ski, v * 4); W.set(m.skw, v * 4); } else for (let i = 0; i < m.v; i++) { B[(v + i) * 4] = bone || 0; W[(v + i) * 4] = 255; } }
    if (far) for (let k = 0; k < 2; k++) for (let i = 0; i < m.v; i++) far[k][v + i] = v + (m.maps ? m.maps[k][i] : i); for (let i = 0; i < m.i; i++) I[q + i] = m.index[i] + v; v += m.v; q += m.i;
  }
  const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.BufferAttribute(P, 3)); g.setAttribute('normal', new THREE.BufferAttribute(N, 4, true)); g.setAttribute('aCol', new THREE.BufferAttribute(C, 4, true)); g.setAttribute('aMat', new THREE.BufferAttribute(M, 4, true));
  if (skinned) { g.setAttribute('skinIndex', new THREE.BufferAttribute(B, 4)); g.setAttribute('skinWeight', new THREE.BufferAttribute(W, 4, true)); } g.setIndex(new THREE.BufferAttribute(I, 1)); g.computeBoundingSphere(); g.computeBoundingBox(); if (far) g.userData.far = far; return g;
}
export function makeBones(skel) {
  const B = skel.map(([name]) => { const b = new THREE.Bone(); b.name = name; return b; }); skel.forEach(([, p, pos], i) => { if (p >= 0) { const q = skel[p][2]; B[i].position.set(pos[0] - q[0], pos[1] - q[1], pos[2] - q[2]); B[p].add(B[i]); } else B[i].position.fromArray(pos); B[i].userData.rest = B[i].position.clone(); }); return B;
}
