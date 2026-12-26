"""石畳と敷石。町ごとに地形へ沿わせて作り、40m の区画に分ける。町の灯りも焼き込む"""
from arch_site import *
from scipy.spatial import Voronoi
CELL = 40.
FLAG = Paint(ROC, '#b9ad99', var=.10, hue=.03, us=.55); SLATE = Paint(ROC, '#8d8a8c', var=.10, hue=.03, us=.55); COBBLE = Paint(STN, '#b3a99b', var=.02, us=.42)

def disc(x, z, r, soft=1.5): return lambda X, Z: 1-sstep(r-soft, r+soft, np.hypot(X-x, Z-z))
def ring(x, z, r0, r1, soft=.4): return lambda X, Z: (1-sstep(r1-soft, r1+soft, np.hypot(X-x, Z-z)))*sstep(r0-soft, r0+soft, np.hypot(X-x, Z-z))
def lane(pts, w, soft=.8):
    """折れ線の道。w=半幅(数か点ごと)"""
    P = A(pts); W = np.full(len(P), float(w)) if np.isscalar(w) else A(w)
    def f(X, Z):
        o = np.zeros(np.shape(X))
        for i in range(len(P)-1):
            d = P[i+1]-P[i]; t = np.clip(((X-P[i, 0])*d[0]+(Z-P[i, 1])*d[1])/(d @ d), 0, 1); o = np.maximum(o, 1-sstep(-soft, soft, np.hypot(X-P[i, 0]-t*d[0], Z-P[i, 1]-t*d[1])-(W[i]+(W[i+1]-W[i])*t)))
        return o
    return f
def rect(cx, cz, hx, hz, a=0., soft=.3):
    c, s = np.cos(np.radians(a)), np.sin(np.radians(a)); return lambda X, Z: (1-sstep(-soft, soft, np.abs((X-cx)*c-(Z-cz)*s)-hx))*(1-sstep(-soft, soft, np.abs((X-cx)*s+(Z-cz)*c)-hz))
def union(*f): return lambda X, Z: np.max([g(X, Z) for g in f], 0)
def minus(f, *g): return lambda X, Z: f(X, Z)*(1-np.max([q(X, Z) for q in g], 0))

def _cells(size, box, seed, jit, aniso):
    r = np.random.default_rng(seed); x0, z0, x1, z1 = box; dx, dz = size*aniso, size*.87/aniso; nx, nz = int((x1-x0)/dx)+3, int((z1-z0)/dz)+3; i, j = np.meshgrid(np.arange(nx), np.arange(nz)); p = np.stack([x0-dx+(i+.5*(j % 2))*dx, z0-dz+j*dz], -1).reshape(-1, 2)+r.uniform(-.5, .5, (nx*nz, 2))*size*jit; v = Voronoi(p)
    for k, c in zip(p, (v.regions[q] for q in v.point_region)):
        if len(c) < 3 or -1 in c: continue
        yield k, v.vertices[c]
def flags(site, region, box, size=.9, paint=FLAG, seed=3, gap=.05, h=.05, jit=.6, aniso=1.12, fade=1., low=None, block=None, name='pv', turf=0.):
    """不揃いの敷石を地形に沿わせて敷く。region(x,z)=0〜1(世界座標)。block(x,z): 真の所は敷かない"""
    r = np.random.default_rng(seed+5); out = {}
    for c, P in _cells(size, box, seed, jit, aniso):
        m = P.mean(0)
        if float(region(m[0], m[1])) < r.uniform(.02, fade) or (block is not None and block(m[0], m[1])): continue
        a = np.arctan2(P[:, 1]-m[1], P[:, 0]-m[0]); P = P[np.argsort(-a)]; R = np.linalg.norm(P-m, axis=1).mean()
        if R < size*.22: continue
        q = P[np.linalg.norm(P-np.roll(P, 1, 0), axis=1) > size*.12]                   # 短すぎる辺をまとめる
        if len(q) >= 4: P = q
        out.setdefault((int(np.floor(m[0]/CELL)), int(np.floor(m[1]/CELL))), []).append((m, m+(P-m)*(1-gap/R), R))
    for (i, j), L in out.items():
        ox, oz = (i+.5)*CELL, (j+.5)*CELL; oy = G(ox, oz); V = []; N = []; U = []; F = []; C = []; A_ = []
        for m, P, R in L:
            n = len(P); b = len(V); d = unit(P-m); t = r.normal(0, .012, 2); hh = h*r.uniform(.7, 1.25); I = m+(P-m)*(1-min(.35, .055/R)); gy = G(I[:, 0], I[:, 1])-oy; y1 = gy+hh+((I-m) @ t); y0 = G(P[:, 0], P[:, 1])-oy-.03; col = paint.col*(1+r.uniform(-paint.var, paint.var))*(1+r.uniform(-paint.hue, paint.hue, 3)); uo = r.uniform(0, 1, 2)
            col = col*(1-turf*r.uniform()) + turf*0
            for k in range(n): V.append((I[k, 0]-ox, y1[k], I[k, 1]-oz)); N.append(unit((d[k, 0]*.16-t[0], 1, d[k, 1]*.16-t[1]))); U.append((I[k]-m)*paint.us+uo); C.append(col); A_.append(1.)
            for k in range(n): V.append((P[k, 0]-ox, y0[k], P[k, 1]-oz)); N.append(unit((d[k, 0], .75, d[k, 1]))); U.append((P[k]-m)*paint.us+uo); C.append(col*.62); A_.append(.45)
            F += [(b, b+k, b+k+1) for k in range(1, n-1)] + [q for k in range(n) for q in ((b+k, b+n+k, b+n+(k+1) % n), (b+k, b+n+(k+1) % n, b+(k+1) % n))]
        _put(site, f'{site.id}_{name}{i}_{j}', (ox, oy, oz), V, N, U, F, C, A_, paint, low)
def drape(site, region, box, paint=COBBLE, name='st', h=.035, step=1.5, low=None, thr=.5, tint=None, kerb=.24):
    """地形の三角形とぴったり同じ割り方の敷物。石畳の質感を貼る。縁は region の線で切り、縁石を並べる(kerb=幅)"""
    S = 768; x0, z0, x1, z1 = box; i0, i1 = int(np.floor((x0+S)/1.5-.5)), int(np.ceil((x1+S)/1.5-.5)); j0, j1 = int(np.floor((z0+S)/1.5-.5)), int(np.ceil((z1+S)/1.5-.5)); X = -S+(np.arange(i0, i1+1)+.5)*1.5; Z = -S+(np.arange(j0, j1+1)+.5)*1.5; XX, ZZ = np.meshgrid(X, Z); W = region(XX, ZZ)-thr; W = np.where(np.abs(W) < 1e-3, 1e-3, W); H = G(XX, ZZ); out = {}
    ce = np.max([W[:-1, :-1], W[1:, :-1], W[:-1, 1:], W[1:, 1:]], 0)
    for j, i in zip(*np.where(ce > 0)): out.setdefault((int(np.floor((X[i]+.75)/CELL)), int(np.floor((Z[j]+.75)/CELL))), []).append((i, j))
    for (ci, cj), L in out.items():
        ox, oz = (ci+.5)*CELL, (cj+.5)*CELL; oy = G(ox, oz); idx = {}; V = []; N = []; U = []; F = []; C = []; A_ = []
        def add(key, x, y, z, w):
            if key not in idx: idx[key] = len(V); V.append((x-ox, y-oy+h, z-oz)); N.append(G.normal(x, z)); U.append(((x-ox)*paint.us, (z-oz)*paint.us)); n = _bump(A([[x*.21, 0, z*.21]]))[0]; C.append(paint.col*(1+.09*n)*(tint(x, z) if tint else 1)); A_.append(.74+.26*float(np.clip(w*3, 0, 1)))
            return idx[key]
        def corner(a): return add(a, X[a[0]], H[a[1], a[0]], Z[a[1]], W[a[1], a[0]])
        def cross(a, b):
            if a > b: a, b = b, a
            wa, wb = W[a[1], a[0]], W[b[1], b[0]]; t = wa/(wa-wb); f = lambda p, q: p+(q-p)*t; return add((a, b), f(X[a[0]], X[b[0]]), f(H[a[1], a[0]], H[b[1], b[0]]), f(Z[a[1]], Z[b[1]]), 0)
        E = []
        for i, j in L:
            a, b, c, d = (i, j), (i+1, j), (i, j+1), (i+1, j+1)
            for T in ((a, c, b), (b, c, d)):
                q = []; e = []
                for k in range(3):
                    p, n = T[k], T[(k+1) % 3]; wp, wn = W[p[1], p[0]] > 0, W[n[1], n[0]] > 0
                    if wp: q.append(corner(p))
                    if wp != wn: v = cross(p, n); q.append(v); e.append((v, wp))
                F += [(q[0], q[k], q[k+1]) for k in range(1, len(q)-1)]
                if len(e) == 2: E.append((e[0][0], e[1][0]) if e[0][1] else (e[1][0], e[0][0]))
        if kerb:
            for k, (p, q) in enumerate(E):                                     # 縁石: 内側から外へ
                P, Q = A(V[p]), A(V[q]); d = Q-P; l = np.hypot(d[0], d[2])
                if l < .08: continue
                o = A([-d[2], 0, d[0]])/l; mid = (P+Q)/2; g = float(region(ox+mid[0]+o[0]*.3, oz+mid[2]+o[2]*.3)-thr); o = -o if g > 0 else o; m = max(1, int(round(l/.55))); up = A([0, .055, 0]); col0 = paint.col*1.05
                for r in range(m):
                    a_, b_ = P+d*(r+.03)/m, P+d*(r+.97)/m; w = kerb*(1+.25*np.sin(k*7.1+r*3.3)); cl = col0*(1+.10*np.sin(k*3.7+r*5.1)); n0 = len(V); v = [a_+up, b_+up, b_+o*w+up*.7, a_+o*w+up*.7, b_+o*(w+.03)-up*2, a_+o*(w+.03)-up*2]
                    for e, y in enumerate(v): V.append(tuple(y)); N.append((0, 1, 0) if e < 2 else tuple(unit(o*.5+A([0, 1, 0]))) if e < 4 else tuple(unit(o+A([0, .5, 0])))); U.append((float(e in (1, 2, 4))*.3+k*.37, (e > 1)*.2+r*.21)); C.append(cl*(1 if e < 4 else .6)); A_.append(1. if e < 4 else .5)
                    F += [(n0, n0+1, n0+2), (n0, n0+2, n0+3), (n0+3, n0+2, n0+4), (n0+3, n0+4, n0+5)]
        _put(site, f'{site.id}_{name}{ci}_{cj}', (ox, oy, oz), V, N, U, F, C, A_, paint, low, flat=1)
from arch import _bump
def _put(site, name, o, V, N, U, F, C, A_, paint, low, flat=2):
    V, N, U, F, C, A_ = A(V), A(N), A(U), np.array(F, int), A(C), A(A_); fn = np.cross(V[F[:, 1]]-V[F[:, 0]], V[F[:, 2]]-V[F[:, 0]]); fl = (fn*(N[F].sum(1))).sum(1) < 0; F[fl] = F[fl][:, ::-1]; M = np.tile([paint.surf, 0, paint.gloss*255, 0], (len(V), 1)).astype(float); body = dict(P=V, N=N, C=C, M=M, U=U, F=F, A=A_, G=np.zeros(len(V)))
    lo = None
    if low is not None:                      # 遠景: 3m 角の粗い敷物
        ox, oy, oz = o; ce = V[F].mean(1); key = {}; ar = np.abs(fn[:, 1])/2
        for c, a in zip(ce, ar): k = (int(np.floor(c[0]/3)), int(np.floor(c[2]/3))); key[k] = key.get(k, 0)+a
        idx = {}; P2 = []; F2 = []
        def v(i, j):
            if (i, j) not in idx: idx[(i, j)] = len(P2); P2.append((i*3., G(ox+i*3., oz+j*3.)-oy+.16, j*3.))
            return idx[(i, j)]
        for (i, j), a in key.items():
            if a > 4.2: q = [v(i, j), v(i, j+1), v(i+1, j+1), v(i+1, j)]; F2 += [(q[0], q[1], q[2]), (q[0], q[2], q[3])]
        if F2: n = len(P2); lo = dict(P=A(P2), N=np.tile([0, 1., 0], (n, 1)), C=np.tile(paint.col*low, (n, 1)), M=np.tile([paint.surf, 0, 10, 0], (n, 1)).astype(float), U=A(P2)[:, [0, 2]]*paint.us, F=np.array(F2), A=np.ones(n), G=np.zeros(n))
    LOCAL[name] = (body, lo); MESH[name] = (_none, dict(seed=0, pal={}, warp=None, rays=0, lm=0, lo=lo is not None, aod=1, leaf_lo=False, meta={}, flat=flat)); site.place.append(dict(m=name, p=[r3(o[0]), r3(o[1]), r3(o[2])], r=0)); site.local.append((name, o))
def _none(b): pass
def bake_glow(site):
    """敷石に町じゅうの灯りの輪を焼き込む"""
    L = []
    for q in site.place:
        if q['m'] in LOCAL: continue
        for l in info(q['m'])['lights']:
            if l[7]: p = site.at(q, l[:3]); L.append((*p, l[4], l[5]))
    if not L: return
    L = A(L)
    for name, o in site.local:
        body = LOCAL[name][0]; P = body['P']+A(o); g = np.zeros(len(P))
        for x, y, z, k, rg in L:
            d = P-[x, y, z]; l2 = (d*d).sum(1); a = np.clip(1-l2/(rg*rg), 0, 1)**2; nl = np.clip(((-d*body['N']).sum(1)/np.sqrt(l2+1e-4)+.25)/1.25, 0, 1); g += k*a*nl/(1+l2*.08)
        body['G'] = np.clip(g*.62, 0, 1)

def ground(site, name, pts, fn, cell=CELL, lo=False, rays=0, seed=5, flat=1):
    """地面の起伏に合わせて作る形。pts=中心線 [(x,z),…]。fn(b, 区間の点列) は世界座標で描く。40m の区画に分ける"""
    P = A(pts); out = {}
    for i in range(len(P)-1): m = (P[i]+P[i+1])/2; out.setdefault((int(np.floor(m[0]/cell)), int(np.floor(m[1]/cell))), []).append((P[i], P[i+1]))
    for (i, j), L in out.items():
        ox, oz = (i+.5)*cell, (j+.5)*cell; oy = G(ox, oz); r = []
        for lod in ((0, 1) if lo else (0,)):
            b = K(seed+i*7+j, lo=lod); b.M = np.eye(4); b.M[:3, 3] = (-ox, -oy, -oz); fn(b, L); r.append(b.pack(rays=rays)[0])
        n = f'{site.id}_{name}{i}_{j}'; LOCAL[n] = (r[0], r[1] if lo else None); MESH[n] = (_none, dict(seed=0, pal={}, warp=None, rays=0, lm=0, lo=lo, aod=1, leaf_lo=False, meta={}, flat=flat)); site.place.append(dict(m=n, p=[r3(ox), r3(oy), r3(oz)], r=0))
def curve(pts, step=1.):
    """なめらかな曲線にして等間隔に刻む"""
    P = A(pts); Q = [P[0]]
    for i in range(len(P)-1):
        p0, p1, p2, p3 = P[max(0, i-1)], P[i], P[i+1], P[min(len(P)-1, i+2)]; n = 12
        for k in range(1, n+1): t = k/n; Q.append(.5*((2*p1)+(-p0+p2)*t+(2*p0-5*p1+4*p2-p3)*t*t+(-p0+3*p1-3*p2+p3)*t**3))
    Q = A(Q); s = np.concatenate([[0], np.cumsum(np.linalg.norm(np.diff(Q, axis=0), axis=1))]); n = max(1, int(round(s[-1]/step))); u = np.linspace(0, s[-1], n+1); return np.stack([np.interp(u, s, Q[:, k]) for k in range(Q.shape[1])], 1)
def track(site, pts, gauge=.84, name='rail', y=None):
    """トロッコの軌道"""
    from arch import DARKWOOD, IRON, TIMB
    H = y or (lambda x, z: float(G(x, z)))
    def fn(b, L):
        for a, c in L:
            m = (a+c)/2; d = unit(c-a); n = A([d[1], -d[0]]); w = gauge/2; ya, yc = [max(H(*(p+n*w)), H(*(p-n*w)), H(*p)) for p in (a, c)]; ym = (ya+yc)/2
            b.beam((m[0]-n[0]*(w+.28), ym+.02, m[1]-n[1]*(w+.28)), (m[0]+n[0]*(w+.28), ym+.02, m[1]+n[1]*(w+.28)), .20, .13, TIMB.dim(b.u(.8, 1.05)), r=0, skip='y-')
            for q in (-1, 1): b.beam((*(a+n*w*q)[:1], ya+.13, (a+n*w*q)[1]), (*(c+n*w*q)[:1], yc+.13, (c+n*w*q)[1]), .06, .10, IRON, r=0, skip='y-')
    ground(site, name, curve(pts, .62), fn)
