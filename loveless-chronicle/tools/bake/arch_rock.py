"""岩の造形: ノイズと距離の場から、岩塊・崖・洞窟の面を作る"""
import numpy as np, numba as nb
from arch import *

@nb.njit(cache=True)
def _h(i, j, k):
    n = (i*374761393+j*668265263+k*2147483647) & 0xffffffff; n = ((n ^ (n >> 13))*1274126177) & 0xffffffff; return ((n ^ (n >> 16)) & 0xffff)/65535.
@nb.njit(parallel=True, cache=True)
def _vn(P, f, oc, gain, seed, ridge):
    """値ノイズの重ね合わせ(-1..1 ほど)。ridge=1 で尾根状"""
    o = np.zeros(len(P))
    for q in nb.prange(len(P)):
        a = 1.; s = 0.; fr = f; tot = 0.
        for m in range(oc):
            x, y, z = P[q, 0]*fr+seed*17.3+m*5.1, P[q, 1]*fr+m*3.7, P[q, 2]*fr-seed*9.1+m*7.7; i, j, k = int(np.floor(x)), int(np.floor(y)), int(np.floor(z)); u, v, w = x-i, y-j, z-k; u = u*u*u*(u*(u*6-15)+10); v = v*v*v*(v*(v*6-15)+10); w = w*w*w*(w*(w*6-15)+10); r = 0.
            for d in range(8): di, dj, dk = d & 1, (d >> 1) & 1, d >> 2; r += _h(i+di, j+dj, k+dk)*(u if di else 1-u)*(v if dj else 1-v)*(w if dk else 1-w)
            r = r*2-1
            if ridge: r = 1-2*abs(r)
            s += a*r; tot += a; a *= gain; fr *= 2.03
        o[q] = s/tot
    return o
def fbm(P, f=.2, oc=4, gain=.5, seed=0): return _vn(np.ascontiguousarray(P, float).reshape(-1, 3), f, oc, gain, float(seed), 0)
def ridged(P, f=.2, oc=4, gain=.5, seed=0): return _vn(np.ascontiguousarray(P, float).reshape(-1, 3), f, oc, gain, float(seed), 1)
def field(f, lo, hi, step, chunk=1 << 20):
    """格子の上で f(N×3)→N を評価する"""
    lo, hi = A(lo), A(hi); n = np.ceil((hi-lo)/step).astype(int)+1; ax = [lo[i]+np.arange(n[i])*step for i in range(3)]; out = np.empty(n.prod(), np.float32); X, Y, Z = np.meshgrid(*ax, indexing='ij'); P = np.stack([X.ravel(), Y.ravel(), Z.ravel()], 1)
    for i in range(0, len(P), chunk): out[i:i+chunk] = f(P[i:i+chunk])
    return out.reshape(n), lo
def iso(f, lo, hi, step, tris=0, vol=None, grad=.12, smooth=0):
    """f=0 の面。外(f>0)を向く。頂点・面・法線"""
    from skimage.measure import marching_cubes
    import fast_simplification as fs
    v, o = field(f, lo, hi, step) if vol is None else vol; V, F, _, _ = marching_cubes(v, 0.); V = V*step+o; F = F.astype(np.int64)
    if tris and len(F) > tris: V, F = fs.simplify(V.astype(np.float32), F.astype(np.int32), target_reduction=float(1-tris/len(F)), agg=5); V = V.astype(float); F = F.astype(np.int64)
    ok = (F[:, 0] != F[:, 1]) & (F[:, 1] != F[:, 2]) & (F[:, 0] != F[:, 2]); F = F[ok]; N = np.stack([f(V+e)-f(V-e) for e in np.eye(3)*grad], 1); N /= np.linalg.norm(N, axis=1)[:, None]+1e-9; g = np.cross(V[F[:, 1]]-V[F[:, 0]], V[F[:, 2]]-V[F[:, 0]])
    fl = (g*N[F].sum(1)).sum(1) < 0
    if fl.mean() > .5: F = F[:, ::-1]
    return V, F, N
def tri_uv(V, F, N, us):
    """面の向きごとに貼り分ける uv。頂点を分ける"""
    g = np.cross(V[F[:, 1]]-V[F[:, 0]], V[F[:, 2]]-V[F[:, 0]]); ax = np.argmax(np.abs(g)*[1., 1.15, 1.], 1); key = F*3+ax[:, None]; u, inv = np.unique(key, return_inverse=True); vi, a = u//3, u % 3; P = V[vi]; U = np.where((a == 0)[:, None], P[:, [2, 1]], np.where((a == 1)[:, None], P[:, [0, 2]], P[:, [0, 1]]))*us
    return P, inv.reshape(F.shape), N[vi], U, vi
def blob(b, f, lo, hi, step, tris, paint=STONE, shade=None, lotris=None, grad=.12, wrap=30., cut=None):
    """距離の場の面を b に足す。shade(P,N)→明るさか色。cut(P,N)=1 の面は捨てる"""
    if b.lo: step, tris = step*1.6, (lotris or max(60, tris//8)); tris = tris if not b.far else max(40, tris//3)
    V, F, N = iso(f, lo, hi, step, tris, grad=grad)
    if cut is not None: F = F[~cut(V[F].mean(1), N[F].mean(1))]
    P, F, N, U, vi = tri_uv(V, F, N, paint.us or .5); c = np.round(U.mean(0)/8)*8; U = np.clip(U-c, -wrap, wrap); sh = None if shade is None else np.asarray(shade(P, N)).reshape(len(P), -1); b.emit(P, N, U, F, paint, shade=sh, raw=True, var=0); return V, F
def strata(P, y=.0, k=1., seed=0, f=.55, amp=.35):
    """横に走る地層のでこぼこ"""
    w = fbm(P*[1, .15, 1], .11, 2, seed=seed+3); t = P[:, 1]*f+w*1.4+y; s = t-np.floor(t); return amp*k*(np.minimum(s*1.6, (1-s)*3.2).clip(0, 1)-.5)
def crag(P, d, amp=1., f=.16, seed=0, st=.35):
    """距離 d の面を岩肌にする"""
    return d-amp*(.62*ridged(P, f, 3, seed=seed)+.38*fbm(P, f*3.1, 3, seed=seed+5))-strata(P, amp=st, seed=seed)
