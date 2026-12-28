"""同じ平面に、同じ向きで重なった面をほどく。
重なったまま描くと、どちらが手前かが画素ごとに入れかわり、ちらつく。書き出す直前に組を探し、下になる側を数ミリだけ奥へ沈める。
上に出すのは、もとから少しでも前にある面。まったく同じ位置なら、小さいほうの面(飾り・敷物・はめこみ)。arch.py の write が呼ぶ"""
import re, numpy as np, numba as nb
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

@nb.njit(cache=True)
def clip(A, B):   # 三角形 A で B を切った残りの面積
    X = np.empty(16); Y = np.empty(16); n = 3; U = np.empty(16); V = np.empty(16)
    for i in range(3): X[i] = B[i, 0]; Y[i] = B[i, 1]
    s = 1. if (A[1, 0]-A[0, 0])*(A[2, 1]-A[0, 1])-(A[1, 1]-A[0, 1])*(A[2, 0]-A[0, 0]) > 0 else -1.
    for e in range(3):
        x0, y0, x1, y1 = A[e, 0], A[e, 1], A[(e+1) % 3, 0], A[(e+1) % 3, 1]; m = 0
        for i in range(n):
            j = (i+1) % n; a = s*((x1-x0)*(Y[i]-y0)-(y1-y0)*(X[i]-x0)); b = s*((x1-x0)*(Y[j]-y0)-(y1-y0)*(X[j]-x0))
            if a >= 0: U[m] = X[i]; V[m] = Y[i]; m += 1
            if (a >= 0) != (b >= 0): t = a/(a-b); U[m] = X[i]+(X[j]-X[i])*t; V[m] = Y[i]+(Y[j]-Y[i])*t; m += 1
        n = m
        if n < 3: return 0.
        for i in range(n): X[i] = U[i]; Y[i] = V[i]
    s = 0.
    for i in range(n): j = (i+1) % n; s += X[i]*Y[j]-X[j]*Y[i]
    return abs(s)/2

@nb.njit(cache=True)
def _pairs(T, N, cells, start, tri, tol, amin, cap, C):
    out = np.empty((cap, 4)); k = 0; A = np.empty((3, 2)); B = np.empty((3, 2))
    for c in range(len(start)-1):
        for i in range(start[c], start[c+1]):
            p = tri[i]; n = N[p]
            for j in range(i+1, start[c+1]):
                q = tri[j]
                if n[0]*N[q, 0]+n[1]*N[q, 1]+n[2]*N[q, 2] < .9995: continue
                mx = 0.; sm = 0.
                for v in range(3): d = (T[q, v, 0]-T[p, 0, 0])*n[0]+(T[q, v, 1]-T[p, 0, 1])*n[1]+(T[q, v, 2]-T[p, 0, 2])*n[2]; mx = max(mx, abs(d)); sm += d/3
                if mx > tol: continue
                ok = True
                for x in range(3):                                   # 重なりの隅が入る升でだけ数える(同じ組を二度数えない)
                    l = max(min(T[p, 0, x], T[p, 1, x], T[p, 2, x]), min(T[q, 0, x], T[q, 1, x], T[q, 2, x])); h = min(max(T[p, 0, x], T[p, 1, x], T[p, 2, x]), max(T[q, 0, x], T[q, 1, x], T[q, 2, x]))
                    if h < l-tol or int(np.floor(l/C)) != cells[c, x]: ok = False; break
                if not ok: continue
                u = T[p, 1]-T[p, 0]; u = u/np.sqrt((u*u).sum()); w = np.cross(n, u)
                for v in range(3): e = T[p, v]-T[p, 0]; A[v, 0] = (e*u).sum(); A[v, 1] = (e*w).sum(); e = T[q, v]-T[p, 0]; B[v, 0] = (e*u).sum(); B[v, 1] = (e*w).sum()
                a = clip(A, B)
                if a > amin and k < cap: out[k, 0] = p; out[k, 1] = q; out[k, 2] = a; out[k, 3] = sm; k += 1
    return out[:k]

def pairs(T, tol=.0026, amin=3e-4, C=.5):
    """重なっている三角形の組 (前, 後, 面積, 後ろの組が前の組より外へ出ている長さ)"""
    n = np.cross(T[:, 1]-T[:, 0], T[:, 2]-T[:, 0]); l = np.linalg.norm(n, axis=1); idx = np.where(l > 2*amin)[0]
    if len(idx) < 2: return np.zeros((0, 4))
    T = T[idx]; N = n[idx]/l[idx, None]; lo = np.floor(T.min(1)/C).astype(int); hi = np.floor(T.max(1)/C).astype(int); one = (hi == lo).all(1); K = [lo[one]]; J = [np.where(one)[0]]
    for i in np.where(~one)[0]:
        g = np.stack(np.meshgrid(*[np.arange(lo[i, x], hi[i, x]+1) for x in range(3)], indexing='ij'), -1).reshape(-1, 3)
        if len(g) > 8: g = g[np.abs(((g+.5)*C-T[i, 0]) @ N[i]) < C*np.abs(N[i]).sum()/2+.01]
        K.append(g); J.append(np.full(len(g), i))
    K = np.concatenate(K); J = np.concatenate(J).astype(np.int64); o = np.lexsort((J, K[:, 2], K[:, 1], K[:, 0])); K = K[o]; J = J[o]; st = np.where(np.r_[True, (np.diff(K, axis=0) != 0).any(1)])[0]
    r = _pairs(T, N, K[st], np.r_[st, len(K)], J, tol, amin, 3000000, C); r[:, 0] = idx[r[:, 0].astype(int)]; r[:, 1] = idx[r[:, 1].astype(int)]; return r

def _patches(T, M):
    """辺を分けあう、同じ平面・同じ材質の三角形をひとまとまりにする"""
    n = np.cross(T[:, 1]-T[:, 0], T[:, 2]-T[:, 0]); l = np.linalg.norm(n, axis=1)+1e-12; N = n/l[:, None]; Q = np.round(T*2000).astype(np.int64); H = Q[..., 0]*73856093 ^ Q[..., 1]*19349663 ^ Q[..., 2]*83492791; k = len(T)
    a, b = np.concatenate([H[:, [0, 1]], H[:, [1, 2]], H[:, [2, 0]]]).T; E = np.minimum(a, b)*1000003 ^ np.maximum(a, b); I = np.tile(np.arange(k), 3); o = np.argsort(E, kind='stable'); E = E[o]; I = I[o]; A, B = [], []
    for s in (1, 2, 3): g = E[s:] == E[:-s]; A.append(I[s:][g]); B.append(I[:-s][g])
    A = np.concatenate(A); B = np.concatenate(B); g = ((N[A]*N[B]).sum(1) > .9995) & (M[A] == M[B]); A = A[g]; B = B[g]; _, lab = connected_components(coo_matrix((np.ones(len(A)), (A, B)), (k, k)), False); return N, l/2, lab

def settle(meshes, say=''):
    """meshes の P を書きかえて返す。内部の区画(c…)は同じ座標なので、まとめて調べる"""
    G = {}
    for k, m in meshes.items():
        if len(m['F']) and not re.search(r'_leaf$|^shaft|^lake', k): G.setdefault('c' if re.fullmatch(r'c-?\d+', k) else k, []).append(k)
    tot = [0., 0.]; out = dict(meshes)
    for g, ks in G.items():
        gap = .02 if g.endswith('__lo') else .004; P = [np.array(meshes[k]['P'], float) for k in ks]; off = np.r_[0, np.cumsum([len(p) for p in P])]; F = np.concatenate([np.asarray(meshes[k]['F'])+o for k, o in zip(ks, off)]); P = np.concatenate(P); M = np.concatenate([meshes[k]['M'][:, 0] for k in ks])[F[:, 0]]
        for it in range(4):
            T = P[F]; r = pairs(T, .0026 if it == 0 else .0012)
            if not len(r): break
            if it == 0: tot[0] += r[:, 2].sum()
            N, A, lab = _patches(T, M); S = np.bincount(lab, A); p = r[:, 0].astype(int); q = r[:, 1].astype(int); d = r[:, 3]; lp, lq = lab[p], lab[q]; top = np.where(d > 2e-4, 1, np.where(d < -2e-4, 0, np.where(S[lq] <= S[lp], 1, 0)))
            W = np.where(top == 1, lq, lp); L = np.where(top == 1, lp, lq); same = W == L; lv = np.zeros(len(S), int); W, L = W[~same], L[~same]
            for _ in range(5): new = lv.copy(); np.maximum.at(new, L, np.minimum(lv[W]+1, 5)); lv = new                 # 三枚重なりは、下ほど深く
            t = lv[lab].astype(float); one = np.where(top == 1, p, q)[same]; t[one] = np.maximum(t[one], 1); mv = np.where(t > 0)[0]; D = -N[mv]*(t[mv]*gap)[:, None]; done = np.zeros(len(P), bool)
            for c in range(3): v = F[mv, c]; u, i = np.unique(v, return_index=True); i = i[~done[u]]; u = v[i]; P[u] += D[i]; done[u] = True
        T = P[F]; r = pairs(T, .0012); tot[1] += r[:, 2].sum() if len(r) else 0
        for k, a, b in zip(ks, off[:-1], off[1:]): out[k] = {**meshes[k], 'P': P[a:b]}
    if tot[0] > .05: print(f'  {say} 重なった面 {tot[0]:.1f}m2 → {tot[1]:.2f}m2', flush=True)
    return out
