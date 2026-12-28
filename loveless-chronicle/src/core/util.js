// 数学・乱数・小道具
export const TAU = Math.PI * 2;
export const clamp = (v, a, b) => v < a ? a : v > b ? b : v;
export const sat = v => v < 0 ? 0 : v > 1 ? 1 : v;
export const lerp = (a, b, t) => a + (b - a) * t;
export const sstep = (a, b, x) => { const t = sat((x - a) / (b - a)); return t * t * (3 - 2 * t); };
export const damp = (a, b, k, dt) => lerp(b, a, Math.exp(-k * dt));
export const wrapPi = a => { a = (a + Math.PI) % TAU; if (a < 0) a += TAU; return a - Math.PI; };
export const dampAngle = (a, b, k, dt) => a + wrapPi(b - a) * (1 - Math.exp(-k * dt));
export const hyp = (x, z) => Math.sqrt(x * x + z * z);
export const pick = (arr, r = Math.random()) => arr[Math.min(arr.length - 1, Math.floor(r * arr.length))];
export const randInt = (a, b) => Math.floor(Math.random() * (b - a + 1)) + a;
export const rand = (a, b) => a + Math.random() * (b - a);

// 種つき乱数(配置などを毎回同じにする)
export function rng(seed) {
  let s = seed >>> 0 || 1;
  return () => { s |= 0; s = s + 0x6D2B79F5 | 0; let t = Math.imul(s ^ s >>> 15, 1 | s); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; };
}
export function hash2(x, y, s = 0) {
  let h = Math.imul(x | 0, 374761393) + Math.imul(y | 0, 668265263) + Math.imul(s | 0, 1442695041) | 0;
  h = Math.imul(h ^ h >>> 13, 1274126177); return ((h ^ h >>> 16) >>> 0) / 4294967296;
}

export class Bus {
  constructor() { this.m = new Map(); }
  on(k, f) { (this.m.get(k) || this.m.set(k, new Set()).get(k)).add(f); return () => this.m.get(k)?.delete(f); }
  emit(k, ...a) { const s = this.m.get(k); if (s) for (const f of [...s]) f(...a); }
}

// 折れ線をなめらかな曲線の点列へ(tools/bake/terrain.py の catmull と同じ式)
export function catmull(pts, step = 1.5) {
  const P = [[2 * pts[0][0] - pts[1][0], 2 * pts[0][1] - pts[1][1]], ...pts, [2 * pts.at(-1)[0] - pts.at(-2)[0], 2 * pts.at(-1)[1] - pts.at(-2)[1]]], out = [];
  for (let i = 1; i < P.length - 2; i++) {
    const [p0, p1, p2, p3] = [P[i - 1], P[i], P[i + 1], P[i + 2]], n = Math.max(2, hyp(p2[0] - p1[0], p2[1] - p1[1]) / step | 0);
    for (let k = 0; k < n; k++) {
      const t = k / n, f = a => .5 * (2 * p1[a] + (p2[a] - p0[a]) * t + (2 * p0[a] - 5 * p1[a] + 4 * p2[a] - p3[a]) * t * t + (3 * p1[a] - p0[a] - 3 * p2[a] + p3[a]) * t * t * t);
      out.push([f(0), f(1)]);
    }
  }
  out.push(P.at(-2)); return out;
}

// gzip された素材を読む
export async function fetchGz(url, onProgress) {
  const r = await fetch(url); if (!r.ok) throw new Error(url + ' ' + r.status);
  let buf = new Uint8Array(await r.arrayBuffer());
  if (buf[0] === 0x1f && buf[1] === 0x8b) {  // 配信側が解凍済みのこともある
    const ds = new Response(new Blob([buf]).stream().pipeThrough(new DecompressionStream('gzip')));
    buf = new Uint8Array(await ds.arrayBuffer());
  }
  onProgress?.(url); return buf.buffer;
}
