// 人さし指。手には四本の指をいっしょに曲げる骨(fing)が一つあるだけなので、指さす時に人さし指だけ伸ばせるよう、読みこむ時に関節を三つ足す。
// ふだんは fing とまったく同じに動く(ix = 0)。数字は指の形を作った tools/bake/form.py の handsdf と対(al=手首からの長さ z=親指側 n=手のひら側)
const Q = { A: .92, B: .7864, C: 1.2071, ha: .92, hc: 1.2071, fal: .7864, fay: .7864 }, SIDE = [['L', 1], ['R', -1]], RAD = Math.PI / 180;
const REST = [12, 30, 24], LEN = [.03813, .02465, .02000], Z0 = .0275, TILT = .033;          // 作ったときの曲がり(度)、節の長さ、親指側への寄りと開き
const THUMB = [[.018, .022, .004, .048, .042, .016, .0123], [.048, .042, .016, .076, .049, .029, .0100], [.076, .049, .029, .098, .046, .040, .0080]];
const CHAIN = (() => { let al = .084, z = Z0, n = 0, g = 0; const o = [[al, z, n]]; for (let i = 0; i < 3; i++) { g += REST[i] * RAD; al += Math.cos(g) * LEN[i]; n += Math.sin(g) * LEN[i]; z += TILT * LEN[i]; o.push([al, z, n]); } return o; })();
const ss = (a, b, x) => { x = Math.min(1, Math.max(0, (x - a) / (b - a))); return x * x * (3 - 2 * x); };
const frame = (skel, grip) => { const at = n => skel.find(b => b[0] === n)[2]; return { W: at('handL'), F: at('fingL'), D: grip[1], N: grip[2] }; };
const near = (p, a, b) => { let t = 0, l = 0; for (let i = 0; i < 3; i++) { t += (p[i] - a[i]) * (b[i] - a[i]); l += (b[i] - a[i]) ** 2; } t = Math.min(1, Math.max(0, t / l)); return [Math.hypot(...a.map((v, i) => p[i] - v - (b[i] - v) * t)), t]; };

// 骨の表に、左右の三つの関節を足す。付け根は fing と同じ所に置き、同じ角度なら同じ動きになるようにする
export function addIndex(skel, grip, kind) {
  const q = Q[kind]; if (!q || skel.some(b => b[0] === 'ix1L')) return skel; const { W, F, D, N } = frame(skel, grip), out = skel.slice(), num = n => skel.findIndex(b => b[0] === n);
  for (const [s, m] of SIDE) { let par = num('hand' + s); for (let i = 0; i < 3; i++) { const [al, z, n] = CHAIN[i], p = i ? [0, 1, 2].map(k => W[k] + (D[k] * al + N[k] * n + (k === 2 ? z : 0)) * q) : F; out.push(['ix' + (i + 1) + s, par, [p[0] * m, p[1], p[2]]]); par = out.length - 1; } }
  return out;
}
// fing の重みのうち、人さし指の分を三つの関節へ移す。組み立てた形ごとに一度だけ
export function splitIndex(g, skel, grip, kind) {
  const q = Q[kind], first = skel.findIndex(b => b[0] === 'ix1L'); if (!q || first < 0) return g; const { W, D, N } = frame(skel, grip), P = g.attributes.position.array, B = g.attributes.skinIndex.array, K = g.attributes.skinWeight.array;
  const id = n => skel.findIndex(b => b[0] === n), bone = SIDE.map(([s]) => [id('fing' + s), id('hand' + s)]), [S1, S2] = [LEN[0], LEN[0] + LEN[1]];
  for (let i = 0, v = 0; i < B.length; i += 4, v += 3) {
    const h = P[v] > 0 ? 0 : 1, [fing, hand] = bone[h]; let f = -1, a = -1; for (let k = 0; k < 4; k++) if (K[i + k]) { if (B[i + k] === fing) f = k; else if (B[i + k] === hand) a = k; } if (f < 0 && a < 0) continue;
    const x = Math.abs(P[v]) - W[0], y = P[v + 1] - W[1], z = P[v + 2] - W[2], p = [(x * D[0] + y * D[1] + z * D[2]) / q, z / q, (x * N[0] + y * N[1] + z * N[2]) / q]; if (p[0] < .072 || p[1] < .0184 + .0221 * Math.max(0, p[0] - .084)) continue;
    let d = 9, s = 0, l = 0; for (let k = 0; k < 3; k++) { const [e, t] = near(p, CHAIN[k], CHAIN[k + 1]); if (e < d) { d = e; s = l + t * LEN[k]; } l += LEN[k]; }
    if (f < 0) { if (THUMB.some(t => near(p, t.slice(0, 3), t.slice(3, 6))[0] - t[6] < d - .0084)) continue; const w = Math.round(K[i + a] * ss(.072, .098, p[0])); f = [0, 1, 2, 3].find(k => !K[i + k]); if (!w || f === undefined) continue; K[i + a] -= w; K[i + f] = w; }          // 付け根の親指側は、てのひらに残っていた。指といっしょに動かす
    const n = first + h * 3, w = K[i + f], w3 = Math.round(w * ss(S2 - .005, S2 + .005, s)), w2 = Math.round(w * ss(S1 - .006, S1 + .006, s)) - w3, put = [[n, w - w2 - w3], [n + 1, w2], [n + 2, w3]].filter(e => e[1] > 0); K[i + f] = 0;
    for (const [b, c] of put) { const k = [0, 1, 2, 3].find(k => !K[i + k]); if (k === undefined) { K[i + a] += c; continue; } B[i + k] = b; K[i + k] = c; }
  }
  return g;
}
// 伸ばしきった時に、三つの関節をそれぞれ起こす角度。作ったときの曲がりより少しだけ小さくして、自然な反りを残す
export const STRAIGHT = [7, 25, 19].map(a => a * RAD);
