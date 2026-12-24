"""裏が見えてしまう面を直す。ゲームの建物は表の面しか描かないので、外から裏が見える面は透けて消える(薄い板の裏・向きをまちがえた面)。
人の立てる所から見た光線で調べ、表がどこからも見えない面は裏返し、両側から見える面には裏側を足す。遮蔽を測る前(pack の中)に呼ぶ"""
import numpy as np
from numba import njit, prange
from arch_ray import Rays, _hit, _frame, hemi

@njit(cache=True, fastmath=True)
def _hitf(o, d, tmax, nlo, nhi, a, b, V, E1, E2):
    """表を向けた面だけを相手にした、最も近い当たり"""
    ix = 1.0/(d[0] if abs(d[0]) > 1e-9 else 1e-9); iy = 1.0/(d[1] if abs(d[1]) > 1e-9 else 1e-9); iz = 1.0/(d[2] if abs(d[2]) > 1e-9 else 1e-9); st = np.empty(96, np.int32); sp = 1; st[0] = 0; bt = tmax
    while sp:
        sp -= 1; k = st[sp]
        t1 = (nlo[k, 0]-o[0])*ix; t2 = (nhi[k, 0]-o[0])*ix; lo = min(t1, t2); hi = max(t1, t2); t1 = (nlo[k, 1]-o[1])*iy; t2 = (nhi[k, 1]-o[1])*iy; lo = max(lo, min(t1, t2)); hi = min(hi, max(t1, t2)); t1 = (nlo[k, 2]-o[2])*iz; t2 = (nhi[k, 2]-o[2])*iz; lo = max(lo, min(t1, t2)); hi = min(hi, max(t1, t2))
        if hi < max(lo, 0.0) or lo > bt: continue
        if b[k] == 0: st[sp] = a[k]; st[sp+1] = a[k]+1; sp += 2; continue
        for i in range(a[k], a[k]+b[k]):
            e1x, e1y, e1z = E1[i, 0], E1[i, 1], E1[i, 2]; e2x, e2y, e2z = E2[i, 0], E2[i, 1], E2[i, 2]; px = d[1]*e2z-d[2]*e2y; py = d[2]*e2x-d[0]*e2z; pz = d[0]*e2y-d[1]*e2x; det = e1x*px+e1y*py+e1z*pz
            if det < 1e-12: continue
            inv = 1.0/det; tx = o[0]-V[i, 0]; ty = o[1]-V[i, 1]; tz = o[2]-V[i, 2]; u = (tx*px+ty*py+tz*pz)*inv
            if u < -1e-6 or u > 1.000001: continue
            qx = ty*e1z-tz*e1y; qy = tz*e1x-tx*e1z; qz = tx*e1y-ty*e1x; v = (d[0]*qx+d[1]*qy+d[2]*qz)*inv
            if v < -1e-6 or u+v > 1.000001: continue
            t = (e2x*qx+e2y*qy+e2z*qz)*inv
            if 1e-5 < t < bt: bt = t
    return bt

@njit(cache=True, fastmath=True)
def _eye(o, d, t, L0, gx, gz, gc, ly, acc, nlo, nhi, a, b, V, E1, E2):
    """o から d へ t まで何にも当たらない。その途中に、人の目(カメラ)がありうるか"""
    hl = np.sqrt(d[0]*d[0]+d[2]*d[2]); s0 = .3; s1 = min(t-.12, 90.0); lo = L0+.85; hi = L0+4.0; nl = len(ly)
    if d[1] < -1e-6: s1 = min(s1, (o[1]-lo)/(-d[1]))
    elif o[1] < lo:
        if d[1] < 1e-6: return False
        s0 = max(s0, (lo-o[1])/d[1])
    k = d[1]-.35*hl; h = hi-o[1]
    if k > 1e-6:
        if h < 0: return False
        s1 = min(s1, h/k)
    elif h < 0:
        if k > -1e-6: return False
        s0 = max(s0, h/k)
    if s1 < s0: return False
    for q in range(7):
        s = s0+(s1-s0)*(q/6.0)**1.6; px = o[0]+d[0]*s; py = o[1]+d[1]*s; pz = o[2]+d[2]*s; i = int(np.floor((px-gx)/gc)); j = int(np.floor((pz-gz)/gc))
        if i < 0 or j < 0 or i >= acc.shape[2] or j >= acc.shape[1] or py > ly[nl-1]+.6: return True
        l = 0
        while l < nl-1 and abs(ly[l+1]-py) < abs(ly[l]-py): l += 1
        if not acc[l, j, i]: continue
        e = np.array([gx+(i+.5)*gc-px, ly[l]-py, gz+(j+.5)*gc-pz]); w = np.sqrt(e[0]*e[0]+e[1]*e[1]+e[2]*e[2])
        if w < 1e-4: return True
        _, z = _hit(np.array([px, py, pz]), e/w, w, True, nlo, nhi, a, b, V, E1, E2)
        if z < 0: return True
    return False

@njit(parallel=True, cache=True, fastmath=True)
def _seen(P, N, D, gap, eps, L0, gx, gz, gc, ly, acc, nlo, nhi, a, b, V, E1, E2):
    """点ごとに [裏が見えて、しかもすぐ後ろに表の面が無い向きの割合, 表が見える向きの割合]"""
    m = len(P); out = np.zeros((m, 2), np.float32); r = len(D)
    for i in prange(m):
        for side in range(2):
            n = N[i].astype(np.float64)*(-1.0 if side == 0 else 1.0); x, y = _frame(n); o = P[i].astype(np.float64)+n*eps; rot = ((i*0.61803398875) % 1.0)*6.2831853; c, s = np.cos(rot), np.sin(rot); k1 = 0
            for k in range(r):
                dx = D[k, 0]*c-D[k, 1]*s; dy = D[k, 0]*s+D[k, 1]*c; d = x*dx+y*dy+n*D[k, 2]; t, h = _hit(o, d, 90.0, False, nlo, nhi, a, b, V, E1, E2)
                if t < .3 or not _eye(o, d, t, L0, gx, gz, gc, ly, acc, nlo, nhi, a, b, V, E1, E2): continue
                if side == 0 and _hitf(o, -d, gap, nlo, nhi, a, b, V, E1, E2) < gap: continue
                k1 += 1
            out[i, side] = k1/r
    return out

def reach(R, lo, hi, low=0.):
    """外から人の目が届く升目 [段, z, x]。幅 48cm より狭いすき間(煙突・屋根のすき間)は、カメラが通らないとみなす。low: まわりの地面の低い所"""
    c = float(np.clip(max(hi[0]-lo[0], hi[2]-lo[2])/60, .27, 1.4)); m = c*3; gx, gz = lo[0]-m, lo[2]-m; w, h = int(np.ceil((hi[0]+m-gx)/c)), int(np.ceil((hi[2]+m-gz)/c)); top = max(hi[1]-low, 1.)+.3; ly = [1.]
    while ly[-1] < top: ly.append(ly[-1]+.7+.10*(ly[-1]-1))
    ly = low+np.array(ly); n = len(ly); X, Z = np.meshgrid(gx+(np.arange(w)+.5)*c, gz+(np.arange(h)+.5)*c); q = w*h; free = []
    for dx, dz in ((1, 0), (0, 1)):
        ok = np.ones((n, q), bool)
        for l in range(n):
            for ex, ey in ((0, 0), (-.24, .14), (.24, -.14), (-.24, -.14), (.24, .14)): O = np.stack([X.ravel()+dz*ex, np.full(q, ly[l]+ey), Z.ravel()+dx*ex], 1); ok[l] &= R.cast(O, np.tile([float(dx), 0., float(dz)], (q, 1)), c)[1] < 0
        free.append(ok.reshape(n, h, w))
    up = np.ones((n-1, q), bool)
    for l in range(n-1):
        for ex, ez in ((0, 0), (.24, .24), (-.24, -.24), (.24, -.24), (-.24, .24)): up[l] &= R.cast(np.stack([X.ravel()+ex, np.full(q, ly[l]), Z.ravel()+ez], 1), np.tile([0., 1., 0.], (q, 1)), ly[l+1]-ly[l])[1] < 0
    up = up.reshape(n-1, h, w); fx, fz = free; a = np.zeros((n, h, w), bool); a[:, 0] = a[:, -1] = True; a[:, :, 0] = a[:, :, -1] = True; a[-1] = True
    while True:
        b = a.copy(); b[:, :, 1:] |= a[:, :, :-1] & fx[:, :, :-1]; b[:, :, :-1] |= a[:, :, 1:] & fx[:, :, :-1]; b[:, 1:] |= a[:, :-1] & fz[:, :-1]; b[:, :-1] |= a[:, 1:] & fz[:, :-1]; b[1:] |= a[:-1] & up; b[:-1] |= a[1:] & up
        if (b == a).all(): break
        a = b
    return gx, gz, c, ly, a.astype(np.uint8)

def judge(P, F, low=0., gap=.4, rays=40):
    """三角形ごとの (裏が見えて困る割合, 表が見える割合)"""
    R = Rays(P, F); T = P[F]; n = np.cross(T[:, 1]-T[:, 0], T[:, 2]-T[:, 0]); ar = np.linalg.norm(n, axis=1); n = n/(ar[:, None]+1e-12); lo, hi = T.min((0, 1)), T.max((0, 1)); gx, gz, c, ly, A = reach(R, lo, hi, low); e = np.maximum.reduce([np.linalg.norm(T[:, i]-T[:, i-1], axis=1) for i in range(3)]); m = len(F); Q = [T.mean(1)]; I = [np.arange(m)]; big = np.where(e > .9)[0]
    for i in range(3): w = np.full(3, .14); w[i] = .72; Q.append(np.einsum('i,kij->kj', w, T[big])); I.append(big)
    Q = np.concatenate(Q); I = np.concatenate(I); o = _seen(np.asarray(Q, np.float32), np.asarray(n[I], np.float32), hemi(rays), gap, .004, float(low), gx, gz, c, ly, A, *R.t); bad = np.zeros(m); see = np.zeros(m); np.maximum.at(bad, I, o[:, 0]); np.maximum.at(see, I, o[:, 1]); k = ar > 1e-9; return bad*k, see*k

def mend(m, low=0., need=.045, gap=.4, say=None):
    """面データ m(P N F …)を直して返す"""
    P, F = m['P'], m['F']
    if not len(F): return m
    bad, see = judge(P, F, low, gap); b = bad >= need; flip = b & (see <= 0); dup = b & ~flip
    if say is not None: say.append((int(flip.sum()), int(dup.sum()), len(F)))
    if not b.any(): return m
    G = F[b]; v, inv = np.unique(G, return_inverse=True); inv = inv.reshape(G.shape); keep = F[~flip]; o = {k: np.concatenate([q, -q[v] if k == 'N' else q[v]]) for k, q in m.items() if k != 'F'}; F2 = np.concatenate([keep, inv[:, ::-1]+len(P)]); u, j = np.unique(F2, return_inverse=True); return {**{k: q[u] for k, q in o.items()}, 'F': j.reshape(F2.shape)}
