// 遠目の形。人や魔物を、離れて見るときと影のときは、面の少ない形で描く。頂点の表は共有し、面の表だけを差しかえる
import * as THREE from 'three';
const MADE = new WeakMap();
// 寄せ先の表(models.js の far)から、面の表を作る。つぶれた面は捨て、最後の頂点は元の材質のものにする(材質は最後の頂点で決まる)
export function coarse(g, k) {
  let L = MADE.get(g); if (!L) MADE.set(g, L = []); if (L[k]) return L[k]; const X = g.userData.idx; let ix = X?.[k]; if (!ix) { ix = sheet(g, k); if (X) X[k] = ix; }
  const r = new THREE.BufferGeometry(); for (const n in g.attributes) r.setAttribute(n, g.attributes[n]); r.setIndex(ix); r.boundingSphere = g.boundingSphere; r.boundingBox = g.boundingBox; r.userData = g.userData; return L[k] = r;
}
function sheet(g, k) {
  const to = g.userData.far[k], I = g.index.array, P = g.attributes.position.array, M = g.attributes.aMat?.array, Q = g.attributes.aLay?.array, out = new I.constructor(I.length); let o = 0;
  const same = (a, b) => a === b || (P[a * 3] === P[b * 3] && P[a * 3 + 1] === P[b * 3 + 1] && P[a * 3 + 2] === P[b * 3 + 2]);
  for (let i = 0; i < I.length; i += 3) { const a = to[I[i]], b = to[I[i + 1]], c = to[I[i + 2]]; if (same(a, b) || same(b, c) || same(a, c)) continue; const q = I[i + 2] * 4, is = M ? v => M[v * 4] === M[q] && M[v * 4 + 3] === M[q + 3] : v => Q[v] === Q[I[i + 2]]; if (is(c) || !(is(a) || is(b))) { out[o++] = a; out[o++] = b; out[o++] = c; } else if (is(a)) { out[o++] = b; out[o++] = c; out[o++] = a; } else { out[o++] = c; out[o++] = a; out[o++] = b; } }
  return new THREE.BufferAttribute(out.slice(0, o), 1);
}
// 体の形の貸し出し。だれも使わなくなった形は、いくつかだけ手もとに残し、古いものから捨てる(遊ぶほどに増えつづけないように)
const SHELF = new Set();
export function lend(map, key, make) { let e = map.get(key); if (!e) { map.set(key, e = { g: make(), map, key, n: 0, t: 0 }); SHELF.add(e); } e.n++; return e; }
export function drop(g) { for (const q of MADE.get(g) || []) if (q) { for (const n in q.attributes) q.deleteAttribute(n); q.setIndex(null); q.dispose(); } MADE.delete(g); }       // 一人ずつ持つ形(顔)の後かたづけ
export function giveBack(e) { if (e && --e.n <= 0) e.t = performance.now(); }
export function tidy(keep = 12, age = 40000) {
  const now = performance.now(), idle = [...SHELF].filter(e => e.n <= 0).sort((a, b) => a.t - b.t); let k = idle.length - keep;
  for (const e of idle) { if (k-- <= 0 || now - e.t < age) break; for (const g of MADE.get(e.g) || []) g?.dispose(); MADE.delete(e.g); e.g.dispose(); e.map.delete(e.key); SHELF.delete(e); }
}
// 画面にいる人と魔物の一覧
export const CROWD = new Set(), LOD = { k: 1 }; const todo = [], AT = [7, 20], NEAR = [4.5, 11];          // 切りかえる距離(m)。人は細かく作ってあるので早めに。どちらも、ずれが画面の一画素ほどになる距離
export class Detail {
  constructor(body) {
    this.body = body; this.at = body.rich && !body.fcfg ? NEAR : AT; const M = this.M = (body.meshes || []).filter(m => m.isSkinnedMesh); this.lv = 0; if (!M.length) return; const g = M[0].geometry; if (!g.boundingSphere) g.computeBoundingSphere(); const s = g.boundingSphere, r = s.radius; this.G = [g, null, null];
    const b = new THREE.Sphere(s.center.clone(), r * 1.35 + .7); for (const m of M) { m.boundingSphere = b; m.frustumCulled = true; } const w = new THREE.Vector3(); body.group.updateMatrixWorld(true); M[0].getWorldScale(w); this.size = Math.min(6, Math.max(.4, r * w.y)); if (g.userData.far) { todo.push(this); CROWD.add(this); }
  }
  // d: 見かけの距離(望遠なら近く数える)。境目で行ったり来たりしないよう、戻るときは少し手前で
  set(d) { const k = LOD.k * this.size; this.body.th?.far(d, k); if (!this.G?.[2]) return; const A = this.at, lv = d > A[1] * k ? 2 : d > A[0] * k ? 1 : 0; if (lv === this.lv || (lv < this.lv && d > A[this.lv - 1] * k * .9)) return; this.lv = lv; for (const m of this.M) m.geometry = this.G[lv]; this.body.group.traverse(o => { if (!o.isMesh || o.isSkinnedMesh) return; const g = o.userData.g0 || o.geometry; if (!g.userData.far) return; o.userData.g0 = g; o.geometry = lv ? coarse(g, lv - 1) : g; }); }
  shadow(on) { const g = this.G[on ? Math.max(1, this.lv) : this.lv]; if (g) this.M[0].geometry = g; }
  dispose() { CROWD.delete(this); const i = todo.indexOf(this); if (i >= 0) todo.splice(i, 1); }
}
// 遠目の形は、ひとコマに一体ずつ用意する(まとめて作ると、つっかえる)
export function detailStep() { const d = todo.shift(); if (d) for (let k = 0; k < 2; k++) d.G[k + 1] = coarse(d.G[0], k); }
export const shadowForms = on => { for (const d of CROWD) d.shadow(on); };
