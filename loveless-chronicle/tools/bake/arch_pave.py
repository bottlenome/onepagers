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
def drape(site, region, box, paint=COBBLE, name='st', h=.035, step=1.5, low=None, thr=.5, tint=None):
    """地形の三角形とぴったり同じ割り方の敷物。石畳の質感を貼る"""
    S = 768; x0, z0, x1, z1 = box; i0, i1 = int(np.floor((x0+S)/1.5-.5)), int(np.ceil((x1+S)/1.5-.5)); j0, j1 = int(np.floor((z0+S)/1.5-.5)), int(np.ceil((z1+S)/1.5-.5)); X = -S+(np.arange(i0, i1+1)+.5)*1.5; Z = -S+(np.arange(j0, j1+1)+.5)*1.5; XX, ZZ = np.meshgrid(X, Z); W = region(XX, ZZ); H = G(XX, ZZ); r = np.random.default_rng(7); out = {}
    ce = (W[:-1, :-1]+W[1:, :-1]+W[:-1, 1:]+W[1:, 1:])/4
    for j, i in zip(*np.where(ce > thr)): out.setdefault((int(np.floor((X[i]+.75)/CELL)), int(np.floor((Z[j]+.75)/CELL))), []).append((i, j))
    for (ci, cj), L in out.items():
        ox, oz = (ci+.5)*CELL, (cj+.5)*CELL; oy = G(ox, oz); idx = {}; V = []; N = []; U = []; F = []; C = []; A_ = []
        def v(i, j):
            if (i, j) not in idx:
                idx[(i, j)] = len(V); x, z = X[i], Z[j]; V.append((x-ox, H[j, i]-oy+h, z-oz)); N.append(G.normal(x, z)); U.append(((x-ox)*paint.us, (z-oz)*paint.us)); n = _bump(A([[x*.21, 0, z*.21]]))[0]; C.append(paint.col*(1+.09*n)*(tint(x, z) if tint else 1)); A_.append(.72+.28*float(np.clip(W[j, i]*1.3, 0, 1)))
            return idx[(i, j)]
        for i, j in L: a, b, c, d = v(i, j), v(i+1, j), v(i, j+1), v(i+1, j+1); F += [(a, c, b), (b, c, d)]
        _put(site, f'{site.id}_{name}{ci}_{cj}', (ox, oy, oz), V, N, U, F, C, A_, paint, low)
from arch import _bump
def _put(site, name, o, V, N, U, F, C, A_, paint, low):
    V, N, U, F, C, A_ = A(V), A(N), A(U), np.array(F, int), A(C), A(A_); fn = np.cross(V[F[:, 1]]-V[F[:, 0]], V[F[:, 2]]-V[F[:, 0]]); fl = fn[:, 1] < 0; F[fl] = F[fl][:, ::-1]; M = np.tile([paint.surf, 0, paint.gloss*255, 0], (len(V), 1)).astype(float); body = dict(P=V, N=N, C=C, M=M, U=U, F=F, A=A_, G=np.zeros(len(V)))
    lo = None
    if low is not None:                      # 遠景: 3m 角の粗い敷物
        ox, oy, oz = o; ce = V[F].mean(1); key = {}; ar = np.abs(fn[:, 1])/2
        for c, a in zip(ce, ar): k = (int(np.floor(c[0]/3)), int(np.floor(c[2]/3))); key[k] = key.get(k, 0)+a
        idx = {}; P2 = []; F2 = []
        def v(i, j):
            if (i, j) not in idx: idx[(i, j)] = len(P2); P2.append((i*3., G(ox+i*3., oz+j*3.)-oy+.07, j*3.))
            return idx[(i, j)]
        for (i, j), a in key.items():
            if a > 4.2: q = [v(i, j), v(i, j+1), v(i+1, j+1), v(i+1, j)]; F2 += [(q[0], q[1], q[2]), (q[0], q[2], q[3])]
        if F2: n = len(P2); lo = dict(P=A(P2), N=np.tile([0, 1., 0], (n, 1)), C=np.tile(paint.col*low, (n, 1)), M=np.tile([paint.surf, 0, 10, 0], (n, 1)).astype(float), U=A(P2)[:, [0, 2]]*paint.us, F=np.array(F2), A=np.ones(n), G=np.zeros(n))
    LOCAL[name] = (body, lo); MESH[name] = (_none, dict(seed=0, pal={}, warp=None, rays=0, lm=0, lo=lo is not None, aod=1, leaf_lo=False, meta={})); site.place.append(dict(m=name, p=[r3(o[0]), r3(o[1]), r3(o[2])], r=0)); site.local.append((name, o))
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
