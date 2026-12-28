// 歩き・走り。足が地面をすべらないよう、接地中の足は速さぶんだけ後ろへ送る
import { P, pose, N } from './rig.js';
import { TAU, lerp, sat, sstep, clamp } from '../core/util.js';
const D = Math.PI / 180;
// 周期の遅れ: [割合, z(歩幅の半分を1), y, つま先角]
const SW_W = [[0, -1, 0, 38], [.22, -.78, .085, 48], [.5, .05, .075, 18], [.78, .86, .05, -12], [.92, 1.04, .015, -20], [1, 1, 0, -16]];
const SW_R = [[0, -1, .02, 58], [.20, -1.10, .26, 92], [.48, -.18, .36, 74], [.72, .78, .23, 22], [.90, 1.16, .07, -10], [1, 1, 0, -6]];
function track(K, t, o) { let i = 0; while (i < K.length - 2 && t > K[i + 1][0]) i++; const a = K[i], b = K[i + 1], p = K[Math.max(0, i - 1)], q = K[Math.min(K.length - 1, i + 2)], h = b[0] - a[0], u = (t - a[0]) / h, u2 = u * u, u3 = u2 * u; for (let j = 1; j < 4; j++) { const m0 = (b[j] - p[j]) / Math.max(b[0] - p[0], 1e-3) * h, m1 = (q[j] - a[j]) / Math.max(q[0] - a[0], 1e-3) * h; o[j - 1] = (2 * u3 - 3 * u2 + 1) * a[j] + (u3 - 2 * u2 + u) * m0 + (3 * u2 - 2 * u3) * b[j] + (u3 - u2) * m1; } return o; }
const A = [0, 0, 0], B = [0, 0, 0];
export const cycle = (v, h = 1) => { const s = v / Math.sqrt(h); return (s < 1.4 ? lerp(1.25, 1.06, s / 1.4) : s < 3.2 ? lerp(1.06, .74, (s - 1.4) / 1.8) : s < 5.8 ? lerp(.74, .63, (s - 3.2) / 2.6) : lerp(.63, .54, sat((s - 5.8) / 3))) * Math.sqrt(h); };
// o に歩行姿勢を書く。base: 立ち姿, ph: 0..1, v: 速さ, dir: 進む向き(正面から左回り), k: 上半身を歩きに任せる度合い
export function gait(o, base, ph, v, dir, h, k = 1, lean = 0, bank = 0) {
  const T = cycle(v, h), run = sstep(1.9, 4.0, v), on = sat(v / .7), sp = sstep(6, 9, v), Ls = lerp(lerp(.74, .80, run), .92, sp) * lerp(.35, 1, sat(v / 1.3)), st = Math.min(v * T / h, 99), sf = clamp(Ls / Math.max(st, .01), .18, .62), half = Math.min(Ls, st * sf) / 2, fwd = Math.cos(dir), cs = Math.cos(dir), sn = Math.sin(dir), back = fwd < -.3 ? 1 : 0;
  o.set(base); const zc = lerp(-.02, -.10, run) * fwd;
  for (const s of ['R', 'L']) {
    const i = P['f' + s], side = s === 'L' ? 1 : -1; let q = (ph + (s === 'L' ? .5 : 0)) % 1, z, y, p; if (back) q = 1 - q;
    if (q < sf) { const u = q / sf; z = lerp(half, -half, u); y = 0; p = u < .2 ? lerp(lerp(-16, -6, run), 0, u / .2) : sstep(lerp(.62, .45, run), 1, u) * lerp(38, 56, run); }
    else { const u = (q - sf) / (1 - sf); track(SW_W, u, A); track(SW_R, u, B); z = lerp(A[0], B[0], run) * half; y = lerp(A[1], B[1] * lerp(1, 1.12, sp), run); p = lerp(A[2], B[2], run); }
    z += zc; const lat = Math.abs(sn); y *= lerp(1, .55, lat); p *= lerp(1, .35, lat); if (back) p *= -.35, p = Math.max(-14, p);
    const fx = o[i], fz = o[i + 2]; o[i] = lerp(fx, lerp(.012, -.030, run) * (1 - lat) + z * sn * side + lat * .03, on); o[i + 1] = y * on; o[i + 2] = lerp(fz, z * cs, on); o[i + 3] = lerp(o[i + 3], lerp(7, 3, run) * D, on); o[i + 4] = p * D * on; o[i + 5] = lerp(o[i + 5], 2 * D, on);
  }
  const c1 = Math.cos(TAU * ph), s1 = Math.sin(TAU * ph), c2 = Math.cos(TAU * 2 * (ph - sf * .5)), amp = on * (back ? .6 : 1);
  const hy = lerp(-.022 - .017 * c2 * -1 - .012, -.075 - .040 * c2, run); o[P.h] = lerp(o[P.h], -side0(s1) * lerp(.018, .010, run), on); o[P.h + 1] = lerp(o[P.h + 1], hy - sp * .025, on); o[P.h + 2] = lerp(o[P.h + 2], lerp(.0, .02, run) * fwd, on);
  // 腰のひねりと沈み(右足が前のとき左へ回る)
  const tw = c1 * lerp(7, 11, run) * amp * fwd, roll = s1 * lerp(3.4, 4.6, run) * amp, ln = lerp(3, 11 + sp * 8, run) * fwd * on + lean;
  const aH = P.H, aS = P.s, aC = P.c, aN = P.n, aD = P.d, g = (i, x) => { o[i] = lerp(o[i], x * D, on); };
  g(aH, ln * .55 + 3); g(aH + 1, tw + dir / D * (Math.abs(dir) < 1.9 ? .30 : 0) * lerp(.5, 1, run)); g(aH + 2, roll + bank * .7);
  const kk = on * lerp(.30, 1, k), gg = (i, x) => { o[i] = lerp(o[i], x * D, kk); };
  gg(aS, ln * .22); gg(aS + 1, -tw * .75); gg(aS + 2, -roll * .8 + bank * .2); gg(aC, ln * .16 + 1); gg(aC + 1, -tw * 1.15 - (Math.abs(dir) < 1.9 ? dir / D * .24 : 0)); gg(aC + 2, -roll * .35); gg(aN, -ln * .35 + 2); gg(aN + 1, tw * .5); gg(aN + 2, 0); gg(aD, -ln * .42); gg(aD + 1, tw * .35); gg(aD + 2, -bank * .5);
  if (k > .01) for (const s of ['R', 'L']) {      // 腕の振り(反対の足と同じ向き)
    const i = P[s], w = (s === 'R' ? -c1 : c1) * (back ? .5 : fwd * .6 + .4), sw = lerp(8 + w * 24, 18 + w * 52, run), rc = lerp(.945 - Math.max(0, w) * .05, .60 - w * .03, run), e = k * on; const e2 = s === 'R' ? e : e;
    o[i] = lerp(o[i], sw * D, e2); o[i + 1] = lerp(o[i + 1], lerp(12 - Math.max(0, w) * 6, 17 - Math.max(0, w) * 26, run) * D, e2); o[i + 2] = lerp(o[i + 2], rc, e2); o[i + 3] = lerp(o[i + 3], 0, e2); o[i + 4] = lerp(o[i + 4], run * 3 * D, e2); o[i + 5] = lerp(o[i + 5], w * lerp(3, 9, run) * D, e2);
  }
  return o;
}
const side0 = x => x;
