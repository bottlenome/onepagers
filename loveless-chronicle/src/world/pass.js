// 始まりの5分だけの山道。港町から鉱山の町へ行く道(R4)のうち、谷を抜けて上りになる所を、両側が崖の細い上り坂に掘りなおす
// 地形のファイルは変えない。読みこんだあとの高さを、手直しするだけ。今のゲームは、この手直しを使わない
import { clamp, lerp, sat, sstep, hash2, rng } from '../core/util.js';
const S = 1536, R = 1024, ST = S / R, O = [300, 400], U = [.7348, -.6783], N = [.6783, .7348];
const line = (L, s) => { let i = 0; while (i < L.length - 2 && L[i + 1][0] <= s) i++; const [a, b] = [L[i], L[i + 1]]; return lerp(a[1], b[1], sstep(a[0], b[0], clamp(s, a[0], b[0]))); };
const vn = (x, y, k = 1) => { const i = Math.floor(x), j = Math.floor(y), f = x - i, g = y - j, u = f * f * (3 - 2 * f), v = g * g * (3 - 2 * g), h = (a, b) => hash2(a + 400, b + 400, k); return lerp(lerp(h(i, j), h(i + 1, j), u), lerp(h(i, j + 1), h(i + 1, j + 1), u), v) * 2 - 1; };
// s: 谷の入口から坂の上へ測った道のり(m)。道は s=12〜50 で横へふくらみ、下から関守が見えない
const bend = s => s < 0 ? -.31 * (-s - 6 * (1 - Math.exp(s / 6))) : s > 12 && s < 50 ? 9 * Math.sin((s - 12) / 38 * Math.PI) ** 2 : 0;
const WIDE = [[-60, 8], [-16, 6.5], [-6, 3.1], [3, 3.1], [11, 7.4], [22, 7.4], [30, 5.2], [44, 6.2], [55, 6.4], [62, 3.6], [68, 3.1], [80, 4], [96, 7], [110, 12]];          // s=0 のあたりは、荷車が止まるとふさがる細さ
export const GATE_S = 62;
export const at = (s, w = 0) => [O[0] + U[0] * s + N[0] * (w + bend(s)), O[1] + U[1] * s + N[1] * (w + bend(s))];
export const locate = (x, z) => { const s = (x - O[0]) * U[0] + (z - O[1]) * U[1]; return { s, w: (x - O[0]) * N[0] + (z - O[1]) * N[1] - bend(s) }; };
export const yawAt = s => { const a = at(s - .5), b = at(s + .5); return Math.atan2(b[0] - a[0], b[1] - a[1]); };   // 坂の上を向く
export const half = s => line(WIDE, s);
export function shape(H, A) {
  const h0 = (x, z) => { const u = (x + S / 2) / ST - .5, v = (z + S / 2) / ST - .5, i = u | 0, j = v | 0, f = u - i, g = v - j, q = j * R + i; return lerp(lerp(H[q], H[q + 1], f), lerp(H[q + R], H[q + R + 1], f), g); };
  const end = h0(...at(104)), P = s => { const p = 58 + (s < 40 ? .18 * s : 7.2 + .11 * (s - 40)); return lerp(p, end, sstep(82, 104, s)); };   // 坂のかたむき。関守の手前は、すこしゆるい
  const old = H.slice(), x0 = 215, x1 = 420, z0 = 300, z1 = 475, I = v => Math.round((v + S / 2) / ST - .5);
  for (let j = I(z0); j <= I(z1); j++) for (let i = I(x0); i <= I(x1); i++) {
    const x = (i + .5) * ST - S / 2, z = (j + .5) * ST - S / 2, q = locate(x, z), s = q.s; if (s < -66 || s > 112) continue; const e = .5, k = (bend(s + e) - bend(s - e)), sd = q.w < 0 ? 0 : 1, d = Math.abs(q.w) / Math.hypot(1, k), n = j * R + i;
    const w = half(s) + (1.1 * vn(s / 6.5, sd * 9, 3) + .5 * vn(s / 2.4, sd * 9, 5)) * Math.min(1, half(s) / 7), edge = Math.min(sstep(-66, -48, s), sstep(112, 96, s)), p = P(s), y0 = old[n]; if (d > 60) continue;
    // 谷の入口は両側が低いので、崖を盛る。上のほうは、もとの山を掘る
    const lift = (9.5 + 3.5 * vn(x / 11, z / 11, 7) + 1.4 * vn(x / 4, z / 4, 8)) * sstep(-54, -34, s) * sstep(58, 34, s) * sstep(46, 24, d), top = Math.max(y0, p + lift), over = d - w, st = 2.9 + .9 * vn(s / 9, d / 5, 9);
    let y = over <= 0 ? p + .10 * vn(x / 2.6, z / 2.6, 2) + .32 * sstep(w * .55, w, d) : p + .32 + Math.min(over, 1.4) * 1.55 + Math.max(0, over - 1.4) * st + 1.2 * vn(x / 3.1, z / 3.1, 4) * sat(over / 3) - 1.3 * sat((over - 4) / 1.5) * sat((7 - over) / 1.5);
    if (over > 0) y = Math.min(y, top); const f = edge * (y0 > y || lift > 0 || over <= 0 ? 1 : 0); H[n] = lerp(y0, y, f);
    if (f > 0) { const r = sstep(w - .4, w - 2.6, d) * (.86 + .14 * vn(x / 1.7, z / 1.7, 6)); A[0][n] = lerp(A[0][n], over < .5 ? 255 * r : 0, edge); if (d < w + 14) A[1][n] = 0; A[2][n] = A[2][n] * lerp(1, .55, edge * sat(1 - Math.abs(over - .6) / 3)); }
  }
}
// 崖の下の岩。道の真ん中はあける。崖の足もとをさがして置く(かたむいた面に置くと、岩が宙に浮いて見える)
export function rocks(flora, floor) {
  const r = rng(5), y = (s, w) => floor(...at(s, w)), foot = (s, sd) => { const y0 = y(s, 0); let w = Math.max(1.6, half(s) - 2.2); while (w < half(s) + 3 && y(s, sd * w) - y0 < .42) w += .2; return w; };
  for (let s = -44; s < 78; s += 1.5) for (const sd of [-1, 1]) { if (r() < .4) continue; const S = s + r() * 1.2, w = foot(S, sd) - r() * .5, big = r() < .22, k = big ? 1.0 + r() * .7 : .35 + r() * .5, [x, z] = at(S, sd * (w + (big ? .35 : 0))); flora.add('rock', x, z, k, r(), 0, true, floor(x, z) - k * (big ? .42 : .22)); }
  for (let s = -44; s < 70; s += 1.9) { const sd = r() < .5 ? -1 : 1, [x, z] = at(s, sd * (foot(s, sd) - .5 - r() * 1.4)); flora.add(r() < .6 ? 'tuft' : 'rock', x, z, .16 + r() * .22, r(), 0, false); }
}
