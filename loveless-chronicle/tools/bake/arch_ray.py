"""光線による遮蔽と光の焼き込み(numba)。三角形の木(BVH)を作り、頂点ごとに半球へ光線を飛ばす"""
import numpy as np
from numba import njit, prange

@njit(cache=True)
def _build(C, lo, hi, leaf):
    n = len(C); order = np.arange(n); mx = 2*n + 8
    nlo = np.empty((mx, 3), np.float32); nhi = np.empty((mx, 3), np.float32); a = np.zeros(mx, np.int32); b = np.zeros(mx, np.int32)   # b>0: 葉(個数) b<=0: 枝(右の子)
    st = np.zeros((128, 3), np.int64); sp = 1; st[0] = np.array([0, 0, n]); cnt = 1
    while sp:
        sp -= 1; k, s, e = st[sp]
        l = np.full(3, 1e30); h = np.full(3, -1e30); cl = np.full(3, 1e30); ch = np.full(3, -1e30)
        for i in range(s, e):
            t = order[i]
            for q in range(3):
                l[q] = min(l[q], lo[t, q]); h[q] = max(h[q], hi[t, q]); cl[q] = min(cl[q], C[t, q]); ch[q] = max(ch[q], C[t, q])
        nlo[k] = l.astype(np.float32); nhi[k] = h.astype(np.float32); d = ch - cl; ax = int(np.argmax(d))
        if e - s <= leaf or d[ax] < 1e-7:
            a[k] = s; b[k] = e - s; continue
        # 面積の見積もりで切る所を選ぶ(12分割)
        nb = 12; cn = np.zeros(nb, np.int64); bl = np.full((nb, 3), 1e30); bh = np.full((nb, 3), -1e30); sc = nb/d[ax]*.99999
        for i in range(s, e):
            t = order[i]; q = int((C[t, ax]-cl[ax])*sc); cn[q] += 1
            for r in range(3): bl[q, r] = min(bl[q, r], lo[t, r]); bh[q, r] = max(bh[q, r], hi[t, r])
        best = 1e30; cut = nb//2
        for c in range(1, nb):
            cost = 0.0
            for side in range(2):
                m = 0; ll = np.full(3, 1e30); hh = np.full(3, -1e30)
                for q in (range(0, c) if side == 0 else range(c, nb)):
                    if cn[q]:
                        m += cn[q]
                        for r in range(3): ll[r] = min(ll[r], bl[q, r]); hh[r] = max(hh[r], bh[q, r])
                if m: x = hh - ll; cost += m*(x[0]*x[1]+x[1]*x[2]+x[2]*x[0])
                else: cost += 1e29
            if cost < best: best = cost; cut = c
        i, j = s, e - 1
        while i <= j:
            if int((C[order[i], ax]-cl[ax])*sc) < cut: i += 1
            else: order[i], order[j] = order[j], order[i]; j -= 1
        mid = i
        if mid == s or mid == e: mid = (s+e)//2
        L = cnt; cnt += 2; a[k] = L; b[k] = 0
        st[sp, 0] = L; st[sp, 1] = s; st[sp, 2] = mid; sp += 1; st[sp, 0] = L+1; st[sp, 1] = mid; st[sp, 2] = e; sp += 1
    return order, nlo[:cnt], nhi[:cnt], a[:cnt], b[:cnt]

@njit(cache=True, fastmath=True)
def _hit(o, d, tmax, anyhit, nlo, nhi, a, b, V, E1, E2):
    """最も近い当たり (t, 三角形番号)。無ければ (tmax, -1)"""
    ix = 1.0/(d[0] if abs(d[0]) > 1e-9 else 1e-9); iy = 1.0/(d[1] if abs(d[1]) > 1e-9 else 1e-9); iz = 1.0/(d[2] if abs(d[2]) > 1e-9 else 1e-9)
    st = np.empty(96, np.int32); sp = 1; st[0] = 0; bt = tmax; bi = -1
    while sp:
        sp -= 1; k = st[sp]
        t1 = (nlo[k, 0]-o[0])*ix; t2 = (nhi[k, 0]-o[0])*ix; lo = min(t1, t2); hi = max(t1, t2)
        t1 = (nlo[k, 1]-o[1])*iy; t2 = (nhi[k, 1]-o[1])*iy; lo = max(lo, min(t1, t2)); hi = min(hi, max(t1, t2))
        t1 = (nlo[k, 2]-o[2])*iz; t2 = (nhi[k, 2]-o[2])*iz; lo = max(lo, min(t1, t2)); hi = min(hi, max(t1, t2))
        if hi < max(lo, 0.0) or lo > bt: continue
        if b[k] == 0:
            st[sp] = a[k]; st[sp+1] = a[k]+1; sp += 2; continue
        for i in range(a[k], a[k]+b[k]):
            e1x, e1y, e1z = E1[i, 0], E1[i, 1], E1[i, 2]; e2x, e2y, e2z = E2[i, 0], E2[i, 1], E2[i, 2]
            px = d[1]*e2z-d[2]*e2y; py = d[2]*e2x-d[0]*e2z; pz = d[0]*e2y-d[1]*e2x; det = e1x*px+e1y*py+e1z*pz
            if abs(det) < 1e-12: continue
            inv = 1.0/det; tx = o[0]-V[i, 0]; ty = o[1]-V[i, 1]; tz = o[2]-V[i, 2]; u = (tx*px+ty*py+tz*pz)*inv
            if u < -1e-6 or u > 1.000001: continue
            qx = ty*e1z-tz*e1y; qy = tz*e1x-tx*e1z; qz = tx*e1y-ty*e1x; v = (d[0]*qx+d[1]*qy+d[2]*qz)*inv
            if v < -1e-6 or u+v > 1.000001: continue
            t = (e2x*qx+e2y*qy+e2z*qz)*inv
            if 1e-4 < t < bt:
                bt = t; bi = i
                if anyhit: return bt, bi
    return bt, bi

@njit(cache=True, fastmath=True)
def _frame(n):
    if abs(n[1]) < .9: x = np.array([n[2], 0.0, -n[0]])
    else: x = np.array([0.0, -n[2], n[1]])
    l = np.sqrt(x[0]*x[0]+x[1]*x[1]+x[2]*x[2]); x /= l; y = np.array([n[1]*x[2]-n[2]*x[1], n[2]*x[0]-n[0]*x[2], n[0]*x[1]-n[1]*x[0]]); return x, y

@njit(parallel=True, cache=True, fastmath=True)
def _ao(P, N, D, dist, ground, gk, eps, nlo, nhi, a, b, V, E1, E2):
    m = len(P); out = np.ones(m, np.float32); r = len(D)
    for i in prange(m):
        n = N[i].astype(np.float64); x, y = _frame(n); o = P[i].astype(np.float64) + n*eps; rot = ((i*0.61803398875) % 1.0)*6.2831853; c, s = np.cos(rot), np.sin(rot); occ = 0.0
        for k in range(r):
            dx = D[k, 0]*c - D[k, 1]*s; dy = D[k, 0]*s + D[k, 1]*c; dz = D[k, 2]; d = x*dx + y*dy + n*dz
            t, h = _hit(o, d, dist, False, nlo, nhi, a, b, V, E1, E2); w = 1.0
            if d[1] < -1e-4:
                g = max(0.0, o[1]-ground)/(-d[1])
                if g < t: t = g; h = 0; w = gk
            if h >= 0: f = 1 - t/dist; occ += f*f*w if f > 0 else 0.0
        out[i] = 1 - occ/r
    return out

@njit(parallel=True, cache=True, fastmath=True)
def _light(P, N, LP, LC, LR, samples, eps, wrap, nlo, nhi, a, b, V, E1, E2):
    """点光源。LP:(x,y,z,届く距離) LC:rgb LR:光の大きさ"""
    m = len(P); out = np.zeros((m, 3), np.float32); q = len(LP)
    for i in prange(m):
        n = N[i].astype(np.float64); o = P[i].astype(np.float64) + n*eps
        for l in range(q):
            dx = LP[l, 0]-o[0]; dy = LP[l, 1]-o[1]; dz = LP[l, 2]-o[2]; d2 = dx*dx+dy*dy+dz*dz; R = LP[l, 3]
            if d2 > R*R: continue
            nl = (n[0]*dx+n[1]*dy+n[2]*dz)/np.sqrt(d2+1e-6); nl = (nl+wrap)/(1+wrap)
            if nl <= 0: continue
            at = (1-d2/(R*R))**2/(1+d2*.08)*nl; vis = 0.0
            for s in range(samples):
                u = ((i*0.7548776662+s*.381966+.13*l) % 1.0)*6.2831853; v = ((i*0.5698402910+s*.61803) % 1.0)*2-1; w = np.sqrt(1-v*v); d = np.array([dx+LR[l]*w*np.cos(u), dy+LR[l]*v, dz+LR[l]*w*np.sin(u)]); L = np.sqrt(d[0]*d[0]+d[1]*d[1]+d[2]*d[2]); d /= L
                t, h = _hit(o, d, L-LR[l]*1.5-.02, True, nlo, nhi, a, b, V, E1, E2)
                if h < 0: vis += 1
            vis /= samples
            for c in range(3): out[i, c] += LC[l, c]*at*vis
    return out

@njit(parallel=True, cache=True, fastmath=True)
def _sun(P, N, S, spread, samples, eps, far, nlo, nhi, a, b, V, E1, E2):
    """平行な光が届く割合"""
    m = len(P); out = np.zeros(m, np.float32); x, y = _frame(S)
    for i in prange(m):
        n = N[i].astype(np.float64); nl = n[0]*S[0]+n[1]*S[1]+n[2]*S[2]
        if nl <= 0: continue
        o = P[i].astype(np.float64) + n*eps; vis = 0.0
        for s in range(samples):
            u = ((i*0.7548776662+s*.381966) % 1.0)*6.2831853; r = np.sqrt((i*0.5698402910+(s+.5)/samples) % 1.0)*spread; d = S + x*np.cos(u)*r + y*np.sin(u)*r; d /= np.sqrt(d[0]*d[0]+d[1]*d[1]+d[2]*d[2]); t, h = _hit(o, d, far, True, nlo, nhi, a, b, V, E1, E2)
            if h < 0: vis += 1
        out[i] = nl*vis/samples
    return out

@njit(parallel=True, cache=True, fastmath=True)
def _gather(P, N, D, dist, eps, FC, sky, nlo, nhi, a, b, V, E1, E2):
    """当たった面の明るさ(FC: 面ごとの rgb)を集める。sky: 当たらなかった時の色"""
    m = len(P); out = np.zeros((m, 3), np.float32); r = len(D)
    for i in prange(m):
        n = N[i].astype(np.float64); x, y = _frame(n); o = P[i].astype(np.float64) + n*eps; rot = ((i*0.61803398875) % 1.0)*6.2831853; c, s = np.cos(rot), np.sin(rot); R = 0.0; G = 0.0; B = 0.0
        for k in range(r):
            dx = D[k, 0]*c - D[k, 1]*s; dy = D[k, 0]*s + D[k, 1]*c; d = x*dx + y*dy + n*D[k, 2]; t, h = _hit(o, d, dist, False, nlo, nhi, a, b, V, E1, E2)
            if h >= 0:
                back = (E1[h, 1]*E2[h, 2]-E1[h, 2]*E2[h, 1])*d[0]+(E1[h, 2]*E2[h, 0]-E1[h, 0]*E2[h, 2])*d[1]+(E1[h, 0]*E2[h, 1]-E1[h, 1]*E2[h, 0])*d[2]
                if back < 0: R += FC[h, 0]; G += FC[h, 1]; B += FC[h, 2]
            else: R += sky[0]; G += sky[1]; B += sky[2]
        out[i, 0] = R/r; out[i, 1] = G/r; out[i, 2] = B/r
    return out

@njit(parallel=True, cache=True, fastmath=True)
def _cast(O, D, tmax, nlo, nhi, a, b, V, E1, E2):
    m = len(O); T = np.empty(m, np.float32); H = np.empty(m, np.int32)
    for i in prange(m): T[i], H[i] = _hit(O[i].astype(np.float64), D[i].astype(np.float64), tmax, False, nlo, nhi, a, b, V, E1, E2)
    return T, H

@njit(parallel=True, cache=True, fastmath=True)
def _open(P, N, D, dist, eps, nlo, nhi, a, b, V, E1, E2):          # dist の内に何もない向きの割合
    m = len(P); out = np.zeros(m, np.float32); r = len(D)
    for i in prange(m):
        n = N[i].astype(np.float64); x, y = _frame(n); o = P[i].astype(np.float64) + n*eps; rot = ((i*0.61803398875) % 1.0)*6.2831853; c, s = np.cos(rot), np.sin(rot); k0 = 0
        for k in range(r):
            dx = D[k, 0]*c - D[k, 1]*s; dy = D[k, 0]*s + D[k, 1]*c; t, h = _hit(o, x*dx + y*dy + n*D[k, 2], dist, False, nlo, nhi, a, b, V, E1, E2)
            if h < 0: k0 += 1
        out[i] = k0/r
    return out

@njit(parallel=True, cache=True, fastmath=True)
def _peek(P, N, D, near, far, eps, A, B):          # すぐそば(near)に何もなく、上に重ねた服(B)を far までの内に裏から見上げてもいない向きの割合
    m = len(P); out = np.zeros(m, np.float32); r = len(D); E1, E2 = B[5], B[6]
    for i in prange(m):
        n = N[i].astype(np.float64); x, y = _frame(n); o = P[i].astype(np.float64) + n*eps; rot = ((i*0.61803398875) % 1.0)*6.2831853; c, s = np.cos(rot), np.sin(rot); k0 = 0
        for k in range(r):
            dx = D[k, 0]*c - D[k, 1]*s; dy = D[k, 0]*s + D[k, 1]*c; d = x*dx + y*dy + n*D[k, 2]; t, h = _hit(o, d, near, True, A[0], A[1], A[2], A[3], A[4], A[5], A[6])
            if h >= 0: continue
            t, h = _hit(o, d, far, False, B[0], B[1], B[2], B[3], B[4], E1, E2)
            if h >= 0 and (E1[h, 1]*E2[h, 2]-E1[h, 2]*E2[h, 1])*d[0]+(E1[h, 2]*E2[h, 0]-E1[h, 0]*E2[h, 2])*d[1]+(E1[h, 0]*E2[h, 1]-E1[h, 1]*E2[h, 0])*d[2] > 0: continue
            k0 += 1
        out[i] = k0/r
    return out

def hemi(n):                           # 余弦で重みをつけた半球の向き
    i = np.arange(n) + .5; r = np.sqrt(i/n); t = i*2.399963; return np.stack([r*np.cos(t), r*np.sin(t), np.sqrt(np.maximum(0, 1-i/n))], 1)

class Rays:
    def __init__(s, P, F, leaf=4):
        P = np.asarray(P, np.float32); T = P[np.asarray(F)]; s.empty = len(T) == 0
        if s.empty: T = np.zeros((1, 3, 3), np.float32) - 1e6
        s.order, *nd = _build(T.mean(1).astype(np.float64), T.min(1).astype(np.float64), T.max(1).astype(np.float64), leaf); T = T[s.order]; s.t = (*nd, T[:, 0].copy(), (T[:, 1]-T[:, 0]).copy(), (T[:, 2]-T[:, 0]).copy())
    def ao(s, P, N, dist=2.5, rays=48, ground=-1e9, gk=.6, eps=.012): return _ao(np.asarray(P, np.float32), np.asarray(N, np.float32), hemi(rays), dist, ground, gk, eps, *s.t)
    def open(s, P, N, dist=.03, rays=48, eps=.001): return _open(np.asarray(P, np.float32), np.asarray(N, np.float32), hemi(rays), dist, eps, *s.t)
    def peek(s, over, P, N, near=.03, far=.15, rays=64, eps=.001): return _peek(np.asarray(P, np.float32), np.asarray(N, np.float32), hemi(rays), near, far, eps, s.t, over.t)
    def light(s, P, N, lights, samples=4, eps=.02, wrap=.15):
        """lights: [(x,y,z,r,g,b,届く距離,大きさ)]"""
        L = np.asarray(lights, np.float64).reshape(-1, 8)
        if not len(L): return np.zeros((len(P), 3), np.float32)
        return _light(np.asarray(P, np.float32), np.asarray(N, np.float32), L[:, [0, 1, 2, 6]].copy(), L[:, 3:6].copy(), L[:, 7].copy(), samples, eps, wrap, *s.t)
    def sun(s, P, N, d, spread=.02, samples=6, eps=.02, far=400.): d = np.asarray(d, np.float64); return _sun(np.asarray(P, np.float32), np.asarray(N, np.float32), d/np.linalg.norm(d), spread, samples, eps, far, *s.t)
    def gather(s, P, N, FC, rays=48, dist=60., eps=.02, sky=(0, 0, 0)): return _gather(np.asarray(P, np.float32), np.asarray(N, np.float32), hemi(rays), dist, eps, np.asarray(FC, np.float32)[s.order], np.asarray(sky, np.float64), *s.t)
    def cast(s, O, D, tmax=1e4): T, H = _cast(np.asarray(O, np.float32), np.asarray(D, np.float32), tmax, *s.t); return T, np.where(H >= 0, s.order[np.maximum(H, 0)], -1)
