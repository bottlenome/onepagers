"""人の手で建てた内部の部品: 壁と戸口、とがり天井、色硝子、敷石、柱、燭台、本棚、肖像"""
from arch import *
from arch_in import *
from arch_props import *
from arch_shop import *
from arch_mark import ogive, rose, balustrade

ASHI = Paint(STN, '#b9ae9e', var=.03, hue=.012, us=.42); TRI = Paint(ROC, '#d8ccb6', var=.05, us=.7); MARB = Paint(ROC, '#e6dccb', gloss=.45, var=.04, us=.5); MARD = Paint(ROC, '#8f93a8', gloss=.45, var=.04, us=.5)
VELV = Paint(CLO, '#8f2c35', var=.03, us=1.2); LILV = Paint(CLO, '#7d66b0', var=.03, us=1.); CAME = Paint(MET, '#2b2a34', gloss=.4, var=.04); WAX = Paint(NON, '#f1e6cc', var=.03)

# ---------- 弧と戸口 ----------
def curve(w, h, kind='ogive', n=6):
    """戸口や窓の上の弧。左の肩から右の肩へ"""
    if kind == 'flat': return A([(-w/2, h), (w/2, h)])
    if kind == 'round': r = w/2; t = np.linspace(np.pi, 0, 2*n+1); return np.stack([r*np.cos(t), h-r+r*np.sin(t)], 1)
    r = w*1.05; ys = h-np.sqrt(max(r*r-(r-w/2)**2, 1e-6)); a = np.linspace(0, np.arccos((r-w/2)/r), n+1); L = np.stack([-w/2+r-r*np.cos(a), ys+r*np.sin(a)], 1); return np.concatenate([L, L[::-1][1:]*[-1, 1]])
def top_at(C, x): return np.interp(x, C[:, 0], C[:, 1])
def opening(b, x, y, w, h, depth, wall, stone, kind='ogive', frame=.26, proud=.10, n=6):
    """壁にあけた四角い穴の上を弧にして、内側の面とふちの石をつける(壁面 z=0、奥は -depth)"""
    C = curve(w, h, kind, n); m = len(C); N = np.tile([0, 0, 1.], (m*2, 1))
    with b.at(x, y, 0):
        if kind != 'flat':
            P = np.concatenate([np.c_[C, np.zeros(m)], np.c_[C[:, 0], np.full(m, h), np.zeros(m)]]); F = [q for i in range(m-1) for q in ((i, i+1, m+i+1), (i, m+i+1, m+i))]; b.emit(P, N, P[:, :2]+[x, y], F, wall, var=0)
        O = np.concatenate([[(-w/2, 0)], C, [(w/2, 0)]]) if C[0, 1] > .02 else C; k = len(O); t = np.gradient(O, axis=0); nn = np.stack([t[:, 1], -t[:, 0]], 1); nn /= np.linalg.norm(nn, axis=1)[:, None]+1e-9
        if depth:
            if O[0, 1] < .02 and O[1, 1]-O[0, 1] > 1.6: O2 = np.concatenate([O[:1], (O[:1]+O[1:2])/2, O[1:-1], (O[-1:]+O[-2:-1])/2, O[-1:]]); n2 = np.concatenate([nn[:1], nn[:1], nn[1:-1], nn[-1:], nn[-1:]])
            else: O2, n2 = O, nn
            zz = np.linspace(0, depth, max(2, int(np.ceil(depth/1.3))+1)); ku = np.r_[0, np.cumsum(np.hypot(*np.diff(O2, axis=0).T))]; b.grid(np.stack([np.c_[O2, np.full(len(O2), -q)] for q in zz]), stone, N=np.tile(np.c_[n2, np.zeros(len(O2))], (len(zz), 1, 1)), uv=np.stack([np.stack([ku, np.full(len(O2), q)], 1) for q in zz]))
        if frame:
            q = lambda o, z: np.c_[O-nn*o, np.full(k, z)]; b.grid([q(0, -.05), q(0, proud), q(frame*.45, proud*1.5), q(frame, proud*.8), q(frame, -.02)], stone, crease=30)
            kind == 'ogive' and w > 1.6 and b.on((0, h+.02, proud), 'box', (0, 0, 0), (.34, .46, .22), stone, r=.05)
def cells(w, h, C, nx, ny):
    """色硝子の升目。上の弧で切る。[(i, j, 四隅)]"""
    X = np.linspace(-w/2, w/2, nx+1); Y = np.linspace(0, h, ny+1); T = top_at(C, X); o = []
    for i in range(nx):
        for j in range(ny):
            a, c = X[i], X[i+1]; y0 = Y[j]; q = [(a, min(y0, T[i])), (c, min(y0, T[i+1])), (c, min(Y[j+1], T[i+1])), (a, min(Y[j+1], T[i]))]
            if max(q[2][1]-q[1][1], q[3][1]-q[0][1]) > .02: o.append((i, j, A(q)))
    return o
STAIN = {'y': '#f6dca0', 'm': '#d9bfe0', 'h': '#b27aae', 'o': '#e8a968', 'n': '#8d93b4', 'w': '#f7efdf', 'l': '#b79adf', 'v': '#8f6fc8', 'b': '#6f9fd8', 'i': '#3f5f9f', 'g': '#f2c862', 'r': '#e0644a', 't': '#7fc8c0'}
def stain_a(i, j, nx, ny):
    """王の間の窓: ふちは藤と藍、中に金と朱の花の紋"""
    if i in (0, nx-1): return 'v' if j % 3 else 'g'
    if j == 0 or j >= ny-1: return 'i'
    u = i-(nx-1)/2; k = j % 5; d = abs(u)+abs(k-2)
    return 'r' if d <= .6 else 'g' if d <= 1.6 else ('l' if (i+j) % 2 else 'w') if d <= 2.6 else ('b' if (i+j) % 2 else 'w')
def glass(b, w, h, nx=6, ny=14, pat=stain_a, kind='ogive', em=.95, z=0., lead=.016, stone=None, miss=0.):
    """色硝子(鉛の桟つき)。gl=1 で光を焼く時は素通しになる"""
    C = curve(w, h, kind); L = cells(w, h, C, nx, ny); G = {}
    for i, j, q in L: (miss and b.u() < miss) or G.setdefault(pat(i, j, nx, ny), []).append(q)
    O = np.concatenate([[(-w/2, 0)], C, [(w/2, 0)]]); m = len(O); miss or b.emit(np.c_[O, np.full(m, z-.02)], np.tile([0, 0, 1.], (m, 1)), O, [(0, i+1, i) for i in range(1, m-1)], CAME.but(slot=GLOW, em=0.), var=0)
    for k, Q in G.items():
        for q in Q: c = q.mean(0); s = 1-2*lead/max(np.ptp(q, axis=0).min(), .05); p = c+(q-c)*max(s, .6); b.emit(np.c_[p, np.full(4, z)], np.tile([0, 0, 1.], (4, 1)), p, [(0, 1, 2), (0, 2, 3)], Paint(NON, STAIN[k], slot=GLOW, em=em, var=.07), shade=1.)
    if stone: b.beam((0, 0, z+.05), (0, h-.05, z+.05), .11, .14, stone, r=.02); [b.beam((-w/2, y, z+.04), (w/2, y, z+.04), .07, .10, stone, r=0) for y in np.arange(1, 4)*h/4.6]

def stain_old(i, j, nx, ny):
    """古城の窓: 色のさめた蜂蜜色に、ヒースの花の紋"""
    if i in (0, nx-1): return 'h' if j % 2 else 'm'
    u = i-(nx-1)/2; d = abs(u)+abs(j-ny*.56); return 'h' if d < .9 else 'o' if d < 1.9 else 'm' if d < 2.9 else ('w' if (i+j) % 3 else 'y')
def stain_dim(i, j, nx, ny): return 'n' if (i*3+j) % 4 else 'm'
class Sun:
    """窓から差す日。窓の色硝子の色が、床や壁に落ちる"""
    def __init__(s, d, col, spread=.012): s.d = unit(A(d)); s.col = slin(hexc(col)) if isinstance(col, str) else A(col); s.spread = spread; s.W = []
    def window(s, o, u, w, h, nx, ny, pat, kind='ogive'):
        """o: 窓の下の真ん中(世界), u: 窓の右向き(世界)"""
        s.W.append((A(o, ), A(u), w, h, nx, ny, pat, curve(w, h, kind)))
    def __call__(s, P):
        c = np.tile(s.col, (len(P), 1)); done = np.zeros(len(P), bool)
        for o, u, w, h, nx, ny, pat, C in s.W:
            n = np.cross(u, [0, 1., 0]); k = n @ s.d
            if abs(k) < 1e-6: continue
            t = ((o-P) @ n)/k; Q = P+s.d*t[:, None]-o; x = Q @ u; y = Q[:, 1]; m = (t > 0) & (np.abs(x) < w/2) & (y > 0) & (y < h) & ~done
            if not m.any(): continue
            i = np.clip(((x[m]+w/2)/w*nx).astype(int), 0, nx-1); j = np.clip((y[m]/h*ny).astype(int), 0, ny-1); T = {(a, e): slin(hexc(STAIN[pat(a, e, nx, ny)])) for a in range(nx) for e in range(ny)}; K = A([T[(a, e)] for a, e in zip(i, j)]); c[m] = s.col*(np.clip(K.mean(1, keepdims=True)*.85+(K-K.mean(1, keepdims=True))*1.75, .02, 2)); done |= m
        return c

# ---------- 天井 ----------
def prof(t, c=.45): t = np.minimum(np.abs(t), 1); return np.sqrt(np.maximum((1+c)**2-(t+c)**2, 0)/(1+2*c))
def vault(b, x0, x1, z0, z1, ys, rise, paint, rib=None, n=(8, 8), r=.10, boss=None, both=True):
    """交差とがり天井 ひと間"""
    cx, cz, hx, hz = (x0+x1)/2, (z0+z1)/2, (x1-x0)/2, (z1-z0)/2; f = lambda u, v: ys+rise*np.maximum(prof(u), prof(v)); u = np.linspace(-1, 1, n[0]+1); v = np.linspace(-1, 1, n[1]+1); U, V = np.meshgrid(u, v, indexing='ij'); e = .02; N = np.stack([(f(U+e, V)-f(U-e, V))/(2*e*hx), -np.ones_like(U), (f(U, V+e)-f(U, V-e))/(2*e*hz)], -1); N /= np.linalg.norm(N, axis=2, keepdims=True); P = np.stack([cx+U*hx, f(U, V), cz+V*hz], -1); uv = np.stack([U*hx, V*hz], -1); b.grid(P, paint, N=N, uv=uv)
    if rib is None: return
    t = np.linspace(-1, 1, 11)
    for s in (1, -1): b.tube([(cx+q*hx, ys+rise*prof(q)-.03, cz+s*q*hz) for q in t], r, rib, seg=5, cap=False)
    if boss: b.lathe([(0, ys+rise-.36), (.22, ys+rise-.32), (.30, ys+rise-.18), (.16, ys+rise-.02)], boss, seg=10, c=(cx, 0, cz))
def rib(b, a, c, ys, rise, w, h, paint, n=12):
    """二点を結ぶとがり弧の太い肋(a,c は (x,z))"""
    t = np.linspace(-1, 1, n+1); P = [((a[0]+c[0])/2+(c[0]-a[0])/2*q, ys+rise*prof(q)-h*.5, (a[1]+c[1])/2+(c[1]-a[1])/2*q) for q in t]; d = unit(A([c[0]-a[0], 0, c[1]-a[1]])); s = A([d[2], 0, -d[0]]); P = A(P); T = np.gradient(P, axis=0); T /= np.linalg.norm(T, axis=1)[:, None]; dn = np.cross(T, s); dn = np.where(dn[:, 1:2] > 0, -dn, dn); G = np.stack([P-s*w/2-dn*h, P-s*w/2+dn*h*.35, P-s*w*.28+dn*h*.6, P+s*w*.28+dn*h*.6, P+s*w/2+dn*h*.35, P+s*w/2-dn*h]); b.grid(G, paint, crease=30, flip=bool((np.cross(G[1, 1]-G[1, 0], G[2, 0]-G[1, 0]) @ (dn[0]-s*.3)) < 0))
def pier(b, h, r=.44, paint=TRI, cap=TRI, post=True, seg=12, n=4):
    """束ね柱"""
    b.lathe([(r*1.75, 0), (r*1.75, .30), (r*1.45, .42), (r*1.45, .62), (r*1.18, .76)], cap, seg=8, sharp=30, start=np.pi/8); t = np.arange(seg*2)/(seg*2)*TAU; q = r*(.88+.34*np.abs(np.cos(t*n/2))**.7); m = max(2, int((h-1.4)/1.5)+1); b.grid(np.stack([np.stack([q*np.cos(t), np.full(len(t), y), q*np.sin(t)], 1) for y in np.linspace(.7, h-.65, m)]), paint, closed=True, flip=True)
    b.lathe([(r*1.2, h-.80), (r*1.32, h-.72), (r*1.15, h-.62), (r*1.35, h-.35), (r*1.75, h-.12), (r*1.75, h)], cap, seg=8, sharp=35, start=np.pi/8); post and b.post(0, 0, r*1.5, -1, h)

# ---------- 床 ----------
def tilefloor(b, box, y, size, paints, pat=lambda i, j: (i+j) % 2, sub=1, gap=.011, inside=None, seed=3, var=.07, under=None, skip=None):
    """敷石。1枚ずつ別の四角なので、模様のふちがにじまない。sub: 1枚をさらに割る数(光の細かさ)"""
    x0, z0, x1, z1 = box; g = np.random.default_rng(seed); nx, nz = max(1, int(round((x1-x0)/size))), max(1, int(round((z1-z0)/size))); sx, sz = (x1-x0)/nx, (z1-z0)/nz; I, J = np.meshgrid(np.arange(nx), np.arange(nz), indexing='ij'); cx, cz = x0+(I+.5)*sx, z0+(J+.5)*sz; m = np.ones(I.shape, bool) if inside is None else inside(cx, cz); m &= ~skip(cx, cz) if skip is not None else True; K_ = np.vectorize(pat)(I, J); f = y if callable(y) else (lambda X, Z: np.full(np.shape(X), float(y)))
    u = np.linspace(-.5, .5, sub+1); U, V = np.meshgrid(u, u, indexing='ij'); U, V = U.ravel(), V.ravel(); k = sub+1; q = [(i*k+j, i*k+j+1, (i+1)*k+j+1, (i+1)*k+j) for i in range(sub) for j in range(sub)]; Fq = A([t for a in q for t in ((a[0], a[1], a[2]), (a[0], a[2], a[3]))]).astype(int); blk = (cx//20).astype(int)*512+(cz//20).astype(int)
    for c, p in enumerate(paints):
        for e in np.unique(blk[m]):
            s = m & (K_ == c) & (blk == e); n = int(s.sum())
            if not n: continue
            X = cx[s][:, None]+U*(sx-2*gap); Z = cz[s][:, None]+V*(sz-2*gap); Y = f(X, Z); P = np.stack([X, Y, Z], -1).reshape(-1, 3); sh = np.repeat(1+g.uniform(-var, var, n), k*k); b.emit(P, np.tile([0, 1., 0], (len(P), 1)), np.stack([X, Z], -1).reshape(-1, 2)+np.repeat(g.uniform(0, 3, (n, 2)).round(1), k*k, 0)*0, (Fq[None]+np.arange(n)[:, None, None]*k*k).reshape(-1, 3), p, shade=np.repeat(sh[:, None], 3, 1), var=0)
    if under is not False and not callable(y):
        n = (max(1, int((x1-x0)/4)), max(1, int((z1-z0)/4)))
        u = under or Paint(ROC, '#5f584f', var=.02)
        if inside is None: b.quad((x0, y-.014, z1), (x1, y-.014, z1), (x1, y-.014, z0), (x0, y-.014, z0), u, n=n)
        else:
            for i in range(n[0]):
                for j in range(n[1]):
                    a0, a1, c0, c1 = [q0+(q1-q0)*k/m for q0, q1, k, m in ((x0, x1, i, n[0]), (x0, x1, i+1, n[0]), (z0, z1, j, n[1]), (z0, z1, j+1, n[1]))]
                    if inside(A([a0, a1, a0, a1, (a0+a1)/2]), A([c0, c0, c1, c1, (c0+c1)/2])).any(): b.quad((a0, y-.014, c1), (a1, y-.014, c1), (a1, y-.014, c0), (a0, y-.014, c0), u)
def runner(b, path, hw=1.6, cols=(VELV, GOLD.but(gloss=.4, surf=CLO), VELV.dim(.8)), step=.4, lift=.016):
    """階段にも沿う敷物。path=[(z,y),…] は x=0 の線"""
    Q = [A(path[0])]
    for a, c in zip(path[:-1], path[1:]): n = max(1, int(np.ceil(np.hypot(c[0]-a[0], c[1]-a[1])/step))); Q += [A(a)+(A(c)-A(a))*i/n for i in range(1, n+1)]
    Q = A(Q); T = np.gradient(Q, axis=0); nrm = np.stack([-T[:, 1], T[:, 0]], 1); nrm /= np.linalg.norm(nrm, axis=1)[:, None]+1e-9; nrm = np.where(nrm[:, 1:2] < 0, -nrm, nrm); Q = Q+nrm*lift
    for x0, x1, p, n in ((-hw, -hw+.12, cols[2], 1), (-hw+.12, -hw+.30, cols[1], 1), (-hw+.30, hw-.30, cols[0], 7), (hw-.30, hw-.12, cols[1], 1), (hw-.12, hw, cols[2], 1)):
        X = np.linspace(x0, x1, n+1); P = np.stack([np.stack([X, np.full(n+1, q[1]), np.full(n+1, q[0])], 1) for q in Q]); s = np.r_[0, np.cumsum(np.hypot(*np.diff(Q, axis=0).T))]; b.grid(P, p, N=np.stack([np.tile([0, m[1], m[0]], (n+1, 1)) for m in nrm]), uv=np.stack([np.stack([X, np.full(n+1, q % 20)], 1) for q in s]), var=.01)

def strip(b, x0, x1, pts, paint, step=1.3, ends=.03):
    """壁に沿う長い縁取り。pts=[(y,z),…] は断面(下から)。細かく割るので光の濃淡がきれいにのる"""
    x0 += ends; x1 -= ends; n = max(1, int(np.ceil((x1-x0)/step))); X = np.linspace(x0, x1, n+1); Q = A(pts); b.grid(np.stack([np.stack([X, np.full(n+1, y), np.full(n+1, z)], 1) for y, z in Q]), paint, crease=30, uv=np.stack([np.stack([X, np.full(n+1, v)], 1) for v in np.r_[0, np.cumsum(np.hypot(*np.diff(Q, axis=0).T))]]))
BASEP = [(.0, .13), (.25, .13), (.50, .13), (.52, .16), (.60, .16), (.64, .06), (.66, .0)]; CROWNP = [(-.40, .0), (-.36, .06), (-.24, .09), (-.18, .18), (-.02, .22), (0., .22)]
# ---------- 部屋 ----------
class Hall:
    """部屋を足していく。間取り(I.plan)は角ばった形(hard)"""
    def __init__(s, I, wall=ASHI, trim=TRI, step=1.5): s.I = I; s.b = I.b; s.wall = wall; s.trim = trim; s.step = step; s.R = {}; s.D = {}; s.C = {}; s.sky = set()
    def rect(s, id, x0, z0, x1, z1, y=0., h=8., lv=None, foe=True):
        """間取りだけ先に登録する"""
        s.R[id] = (x0, z0, x1, z1, y, h); s.I.plan.room((x0+x1)/2, (z0+z1)/2, (x1-x0)/2, y, h, rz=(z1-z0)/2, sq=.01)
        if lv: s.I.room(id, (x0+x1)/2, (z0+z1)/2, max(x1-x0, z1-z0)/2, lv, foe)
        return s
    def disc(s, id, x, z, r, y=0., h=9., lv=None, foe=True):
        s.R[id] = (x-r, z-r, x+r, z+r, y, h); s.I.plan.room(x, z, r, y, h)
        if lv: s.I.room(id, x, z, r, lv, foe)
        return s
    def gap(s, x0, z0, x1, z1, y=0., h=3.): s.I.plan.room((x0+x1)/2, (z0+z1)/2, (x1-x0)/2, y, h, rz=(z1-z0)/2, sq=.01); return s
    def door(s, a, sd, c, w, h, c2=None, kind='ogive', sill=None):
        """部屋 a の面 sd と、向こうの部屋 c2 を戸口でつなぐ。c は壁に沿った世界座標。壁の厚みは二つの部屋のすき間"""
        A_, B_ = s.R[a], s.R[c2]; op = dict(n='s', s='n', e='w', w='e')[sd]; k = dict(n=1, s=3, w=0, e=2); p, q = A_[k[sd]], B_[k[op]]; t = abs(p-q); lo, hi = min(p, q)-.3, max(p, q)+.3; y = A_[4]
        s.gap(*((c-w/2, lo, c+w/2, hi) if sd in 'ns' else (lo, c-w/2, hi, c+w/2)), y, h); s.D.setdefault(a, []).append((sd, c, w, h, t, kind)); s.D.setdefault(c2, []).append((op, c, w, h, 0, kind))
        x0, z0, x1, z1 = (c-w/2, min(p, q), c+w/2, max(p, q)) if sd in 'ns' else (min(p, q), c-w/2, max(p, q), c+w/2); s.b.quad((x0, y, z1), (x1, y, z1), (x1, y, z0), (x0, y, z0), sill or s.trim, n=(max(1, int((x1-x0)/.8)), max(1, int((z1-z0)/.8)))); return s
    def ceil(s, k=.9):
        """カメラのための天井の高さ"""
        def f(X, Z, D, Y, H):
            o = Y+H-k
            for id, (x0, z0, x1, z1, y, h) in s.R.items(): m = (X > x0-.3) & (X < x1+.3) & (Z > z0-.3) & (Z < z1+.3); o = np.where(m, 999. if id in s.sky else y+s.C.get(id, h-k), o)
            return o
        s.I.ceilf = f; return s
    def vaults(s, id, xs, zs, ys, rises, paint, rib_=None, pr=.40, n=(8, 8), arch_=.5, piers=True, boss=None, lid=True, pierp=None, skip=()):
        """升目にとがり天井をかけ、内側の交点に柱を立てる。rises は x の間ごと"""
        b = s.b; x0, z0, x1, z1, y, h = s.R[id]; rib_ = rib_ or s.trim
        for i in range(len(xs)-1):
            for j in range(len(zs)-1):
                if (i, j) not in skip: vault(b, xs[i], xs[i+1], zs[j], zs[j+1], y+ys, rises[i], paint, rib_, n, .09, boss)
        for i in range(len(xs)):
            for j in range(len(zs)-1):
                if 0 < i < len(xs)-1: rib(b, (xs[i], zs[j]), (xs[i], zs[j+1]), y+ys, max(rises[i-1], rises[i])*.94, arch_, .26, rib_, 10)
        for j in range(1, len(zs)-1):
            for i in range(len(xs)-1): rib(b, (xs[i], zs[j]), (xs[i+1], zs[j]), y+ys, rises[i], arch_, .26, rib_, 12)
            for i in range(1, len(xs)-1): piers and b.on((xs[i], y, zs[j]), pier, ys+.02, pr, pierp or rib_, rib_)
            for q, x in ((1, xs[0]), (-1, xs[-1])): b.lathe([(0, y+ys-.75), (.12, y+ys-.6), (.30, y+ys-.12), (.34, y+ys+.02)], rib_, seg=8, sharp=30, c=(x+q*.02, 0, zs[j]))
        lid and b.quad((x0, y+h, z0), (x1, y+h, z0), (x1, y+h, z1), (x0, y+h, z1), Paint(PLA, '#5a544c'), n=(4, 4))
    def floor(s, id, size, paints, pat=lambda i, j: (i+j) % 2, sub=2, **k): x0, z0, x1, z1, y, h = s.R[id]; tilefloor(s.b, (x0, z0, x1, z1), y, size, paints, pat, sub, **k); return s
    def barrel(s, id, ys, rise, paint, axis='z', n=(12, 8), rib_=None, every=0., w=.5, lid=True):
        """長い丸天井(とがり)。lid: 上のふた(外から屋根が見える部屋では要らない)"""
        b = s.b; x0, z0, x1, z1, y, h = s.R[id]; u = np.linspace(-1, 1, n[0]+1); a, c = ((x0+x1)/2, (x1-x0)/2) if axis == 'z' else ((z0+z1)/2, (z1-z0)/2); L0, L1 = (z0, z1) if axis == 'z' else (x0, x1); V = np.linspace(L0, L1, n[1]+1); H_ = y+ys+rise*prof(u); g = lambda v: np.stack([a+u*c, H_, np.full(len(u), v)], 1) if axis == 'z' else np.stack([np.full(len(u), v), H_, a+u*c], 1); P = np.stack([g(v) for v in V]); d = (rise*(prof(u+.02)-prof(u-.02))/(.04*c)); N = np.stack([d, -np.ones_like(d), np.zeros_like(d)], 1) if axis == 'z' else np.stack([np.zeros_like(d), -np.ones_like(d), d], 1); N /= np.linalg.norm(N, axis=1)[:, None]; b.grid(P, paint, N=np.tile(N, (len(V), 1, 1)))
        lid and b.quad((x0, y+h, z0), (x1, y+h, z0), (x1, y+h, z1), (x0, y+h, z1), Paint(PLA, '#5a544c'), n=(2, 2))
        if every: [rib(b, *(((x0, q), (x1, q)) if axis == 'z' else ((q, z0), (q, z1))), y+ys, rise, w, .24, rib_ or s.trim, 12) for q in np.linspace(L0, L1, max(2, int(round((L1-L0)/every))+1))[1:-1]]
    def beams(s, id, y, paint=None, axis='x', every=2.6, w=.34, h=.42, deck=None):
        """平らな板天井と太い梁"""
        b = s.b; x0, z0, x1, z1, yy, H_ = s.R[id]; p = paint or DARKWOOD; y += yy; L0, L1 = (z0, z1) if axis == 'x' else (x0, x1); b.quad((x0, y, z0), (x1, y, z0), (x1, y, z1), (x0, y, z1), deck or PLANK.dim(.62), n=(max(2, int((x1-x0)/2)), max(2, int((z1-z0)/2)))); n = max(1, int(round((L1-L0)/every)))
        for i in range(n+1): q = L0+(L1-L0)*i/n; b.beam(*(((x0, y-h/2, q), (x1, y-h/2, q)) if axis == 'x' else ((q, y-h/2, z0), (q, y-h/2, z1))), w, h, p, r=.03, seg=10)
    def frame(s, id, sd):
        x0, z0, x1, z1, y, h = s.R[id]; cx, cz = (x0+x1)/2, (z0+z1)/2
        return {'n': ((cx, y, z0, 0), x1-x0, lambda c: c-cx), 's': ((cx, y, z1, np.pi), x1-x0, lambda c: cx-c), 'w': ((x0, y, cz, np.pi/2), z1-z0, lambda c: cz-c), 'e': ((x1, y, cz, -np.pi/2), z1-z0, lambda c: c-cz)}[sd]
    def walls(s, id, doors=(), wins=(), wall=None, trim=None, sides='nswe', h=None, base=True, top=None, step=None, crown=True):
        """doors: (面, 中心の世界座標, 幅, 高さ, 奥行, 形) / wins: (面, 中心, 窓台の高さ, 幅, 高さ, 奥行, 形, 中に置く関数)"""
        b = s.b; wall = (wall or s.wall).but(var=0, hue=0); trim = trim or s.trim; H = h or s.R[id][5]; doors = list(doors)+s.D.get(id, [])
        for sd in sides:
            at, L, loc = s.frame(id, sd); D = [(loc(d[1]), 0., *d[2:]) for d in doors if d[0] == sd]; W = [(loc(w[1]), *w[2:]) for w in wins if w[0] == sd]; hs = [(x-w/2, y, x+w/2, y+hh) for x, y, w, hh, *_ in D+W]
            with b.at(*at):
                b.panel(L, H, hs, wall, y0=0., step=step or s.step, depth=0)
                for x, y, w, hh, dep, kind, *f in D+W:
                    opening(b, x, y, w, hh, dep, wall, trim, kind, frame=min(.34, .12+w*.07))
                    if f and f[0]:
                        with b.at(x, y, -dep*.62): f[0](b, w, hh)
                    if y > .3: b.box((x, y-.09, .06), (w+.5, .18, .34), trim, r=.03)
                if base:
                    e = [-L/2]+[q for x, y, w, hh, *_ in sorted(D+[q for q in W if q[1] < .62], key=lambda q: q[0]) for q in (x-w/2-.25, x+w/2+.25)]+[L/2]          # 床まで開いた口では腰の飾りを切る
                    for a, c in zip(e[::2], e[1::2]): c-a > .1 and strip(b, a, c, BASEP, trim)
                if crown: strip(b, -L/2, L/2, [(H+y, z) for y, z in CROWNP], trim)
    def ring(s, id, n=24, doors=(), wins=(), wall=None, trim=None, h=None, base=True, step=None, off=0., crown=True):
        """円い部屋の壁。doors: (角度°, 幅, 高さ, 奥行, 形) 角度 0 は +z、90 は +x。角度は面の真ん中に合わせること"""
        b = s.b; wall = (wall or s.wall).but(var=0, hue=0); trim = trim or s.trim; x0, z0, x1, z1, y, H = s.R[id]; H = h or H; cx, cz, r = (x0+x1)/2, (z0+z1)/2, (x1-x0)/2; L = 2*r*np.tan(np.pi/n); doors = list(doors)+[({'s': 0, 'e': 90, 'n': 180, 'w': 270}[d[0]], *d[2:]) for d in s.D.get(id, [])]
        for i in range(n):
            a = off+i*360/n; near = lambda d: abs((d[0]-a+180) % 360-180) < 180/n-.01; D = [(0., 0., *d[1:]) for d in doors if near(d)]; W = [(0., *w[1:]) for w in wins if near(w)]; t = np.radians(a)
            with b.at(cx+r*np.sin(t), y, cz+r*np.cos(t), t+np.pi):
                b.panel(L, H, [(x-w/2, yy, x+w/2, yy+hh) for x, yy, w, hh, *_ in D+W], wall, y0=0., step=step or s.step, depth=0)
                for x, yy, w, hh, dep, kind, *f in D+W:
                    opening(b, x, yy, w, hh, dep, wall, trim, kind, frame=min(.34, .12+w*.07))
                    if f and f[0]:
                        with b.at(x, yy, -dep*.62): f[0](b, w, hh)
                    if yy > .3: b.box((x, yy-.09, .06), (w+.5, .18, .34), trim, r=.03)
                if base and not D and not any(q[1] < .62 for q in W): strip(b, -L/2, L/2, BASEP, trim, 1.6, -.02)
                if crown: strip(b, -L/2, L/2, [(H+y, z) for y, z in CROWNP], trim, 1.6, -.02)
    def steps(s, x0, z0, x1, z1, axis, ya, yb, n, paint=None, seg=8, sides=True):
        """段。axis='z': z0→z1 で ya→yb、'x': x0→x1"""
        b = s.b; paint = paint or s.trim; L = (z1-z0) if axis == 'z' else (x1-x0); lo, hi = min(L, 0), max(L, 0)
        def f(x, z, y):
            t = (z-z0)/(z1-z0) if axis == 'z' else (x-x0)/(x1-x0); o = (np.minimum(x0, x1)-.01 <= x) & (x <= np.maximum(x0, x1)+.01) & (np.minimum(z0, z1)-.01 <= z) & (z <= np.maximum(z0, z1)+.01); return np.where(o, ya+(yb-ya)*np.clip(np.floor(t*n+1), 0, n)/n, y)
        s.I.tops.append(f); d = (yb-ya)/n; w = abs(x1-x0) if axis == 'z' else abs(z1-z0); a = (0. if L < 0 else np.pi) if axis == 'z' else (np.pi/2 if L < 0 else -np.pi/2)
        with b.at((x0+x1)/2 if axis == 'z' else x0, ya, z0 if axis == 'z' else (z0+z1)/2, a):          # 局所では -z へ進む
            T = abs(L)/n
            for i in range(n):
                y = d*(i+1); z = -T*i
                if d > 0: b.quad((-w/2, y-d, z), (w/2, y-d, z), (w/2, y, z), (-w/2, y, z), paint.dim(.82), n=(seg, 1)); b.quad((-w/2, y, z+.03), (w/2, y, z+.03), (w/2, y, z-T), (-w/2, y, z-T), paint, n=(seg, 1)); b.quad((-w/2, y-.05, z+.03), (w/2, y-.05, z+.03), (w/2, y, z+.03), (-w/2, y, z+.03), paint, n=(seg, 1))
                else: b.quad((-w/2, y, z), (w/2, y, z), (w/2, y, z-T-.03), (-w/2, y, z-T-.03), paint, n=(seg, 1)); b.quad((w/2, y, z), (-w/2, y, z), (-w/2, y-d, z), (w/2, y-d, z), paint.dim(.82), n=(seg, 1))

# ---------- 灯り ----------
def candles(b, n, r, y, h=.17, flame=True):
    for i in range(n):
        a = i/n*TAU; x, z = r*np.cos(a), r*np.sin(a); b.lathe([(0, y-.03), (.055, y-.03), (.045, y), (.026, y+.01), (.024, y+h), (0, y+h)], WAX, seg=5, c=(x, 0, z)); flame and b.lathe([(0, y+h), (.018, y+h+.035), (0, y+h+.10)], FLAME, seg=4, c=(x, 0, z))
def chandelier(b, r=1.1, n=10, drop=3., k=2.2, rng=14., dyn=True, two=False, paint=None):
    """鎖でさげた輪の燭台。原点は輪の高さ、drop: 天井まで"""
    m = paint or IRON; b.tube([(r*np.cos(t), 0, r*np.sin(t)) for t in np.arange(20)/20*TAU], .045, m, seg=5, closed=True); [b.tube([(r*np.cos(t), .02, r*np.sin(t)), (.04*np.cos(t), .95, .04*np.sin(t))], .018, m, seg=4) for t in np.arange(4)/4*TAU+.4]; b.lathe([(0, .82), (.10, .9), (.06, 1.02), (0, 1.05)], GOLD, seg=8); b.tube([(0, 1.0, 0), (0, drop, 0)], .02, m, seg=4); candles(b, n, r, .06)
    if two: b.tube([(r*.5*np.cos(t), .52, r*.5*np.sin(t)) for t in np.arange(14)/14*TAU], .035, m, seg=4, closed=True); candles(b, max(4, n//2), r*.5, .58)
    b.light(0, .45, 0, '#ffbd6e', k, rng, 1, 0 if dyn else 2)
def candelabra(b, h=1.75, n=5, k=1.8, rng=9., dyn=True, m=GOLD, post=True):
    """床に立つ燭台"""
    b.lathe([(.24, 0), (.24, .04), (.10, .10), (.035, .18), (.03, h*.45), (.06, h*.48), (.03, h*.52), (.025, h-.10), (.06, h-.04), (0, h)], m, seg=9); [b.tube([(0, h*.72, 0), (.16*np.cos(t), h*.70, .16*np.sin(t)), (.30*np.cos(t), h*.86, .30*np.sin(t)), (.30*np.cos(t), h-.03, .30*np.sin(t))], .016, m, seg=4) for t in np.arange(n)/n*TAU]; candles(b, n, .30, h); candles(b, 1, 0., h+.06); b.light(0, h+.35, 0, '#ffbd6e', k, rng, 1, 0 if dyn else 2); post and b.post(0, 0, .22, 0, h)
def sconce(b, k=1.4, rng=8., dyn=False, m=IRON):
    """壁の燭台(壁面 z=0)"""
    b.box((0, 0, .02), (.16, .42, .05), m, r=.02); [b.tube([(0, -.05, .04), (q*.10, -.12, .14), (q*.17, .02, .20)], .014, m, seg=4) for q in (-1, 1)]; [b.on((q*.17, 0, .20), candles, 1, 0., .06) for q in (-1, 1)]; b.light(0, .35, .34, '#ffb765', k, rng, 1, 0 if dyn else 2)
def drape(b, w, h, paint=VELV, folds=9, amp=.10, z=.0, gather=.0, n=None, hem=GOLD, flap=0.):
    """壁にさげた厚い布(上端 y=0 から -h)。gather: 中ほどを外へ寄せる量"""
    n = n or folds*4; t = np.linspace(-1, 1, n+1); v = np.linspace(0, 1, 9); P = np.stack([np.stack([t*w/2*(1-.0*q)+gather*np.sin(q*np.pi)*np.sign(gather or 1), np.full(n+1, -h*q), z+amp*(.5+.5*q)*np.cos(t*folds*np.pi)+amp*1.2], 1) for q in v]); b.grid(P, paint, flip=True); hem and b.grid(np.stack([P[-1]+[0, .22, .012], P[-1]+[0, 0, .012]]), hem, flip=True)

# ---------- 肖像 ----------
def poly(b, pts, col, z, sm=1, em=0.): b.prism(smooth(pts) if sm else A(pts), z-.004, z, Paint(NON, col, var=0, em=em), r=0)
def smooth(P, n=4):
    """角をまるめた閉じた線(Chaikin)"""
    P = A(P)
    for _ in range(n-1): Q = np.roll(P, -1, 0); P = np.stack([P*.75+Q*.25, P*.25+Q*.75], 1).reshape(-1, 2)
    return P
def oval(x, y, rx, ry, n=20, rot=0.): t = np.arange(n)/n*TAU; X, Y = rx*np.cos(t), ry*np.sin(t); c, s = np.cos(rot), np.sin(rot); return np.stack([x+X*c-Y*s, y+X*s+Y*c], 1)
def frame_(b, w, h, t=.24, m=GOLD):
    """彫りのある金の額(中心が原点)"""
    for sx, sy, L, a in ((0, h/2+t/2, w+t*2, 0), (0, -h/2-t/2, w+t*2, 0), (-w/2-t/2, 0, h, np.pi/2), (w/2+t/2, 0, h, np.pi/2)):
        with b.at(sx, sy, 0, 0, 0, a): b.box((0, 0, .05), (L, t, .14), m, r=.03); b.box((0, 0, .13), (L-.04, t*.42, .06), m.dim(1.1), r=.02)
    for sx in (-1, 1):
        for sy in (-1, 1): b.on((sx*(w/2+t/2), sy*(h/2+t/2), .12), 'ball', (0, 0, 0), (t*.62, t*.62, .10), m, sub=1)
    b.on((0, h/2+t*.9, .14), 'icon', 'crown_' if False else 'star', .34, m, .05)
def lady(b, kind='queen', face=True):
    """婦人の肖像(幅 2 × 高さ 2.8、中心が原点、面 z=0)。queen: 妃(顔は別の形で) lila: 苗木を抱いた人"""
    Z = [.004]
    def L(pts, col, sm=1, em=0.): Z[0] += .0035; poly(b, pts, col, Z[0], sm, em)
    q = kind == 'queen'; b.quad((-1, -1.4, .002), (1, -1.4, .002), (1, 1.4, .002), (-1, 1.4, .002), Paint(PAP, '#4a3c46' if q else '#6f7f74', var=0), n=(5, 7), shade=None)
    if q:      # 窓辺、薄明かりの町
        L([(-.92, -.1), (-.25, -.1), (-.25, 1.25), (-.92, 1.25)], '#caa98f', 0); L([(-.88, -.05), (-.29, -.05), (-.29, .35), (-.88, .28)], '#8d8fb0', 0); [L([(x, -.05), (x+.12, -.05), (x+.12, h), (x+.06, h+.10), (x, h)], '#6a6d92', 0) for x, h in ((-.86, .22), (-.70, .34), (-.54, .20), (-.42, .30))]; L([(-.60, -.1), (-.57, -.1), (-.57, 1.25), (-.60, 1.25)], '#5c4636', 0); L([(-.92, .55), (-.25, .55), (-.25, .58), (-.92, .58)], '#5c4636', 0); L([(.55, -1.4), (1, -1.4), (1, 1.4), (.72, 1.4), (.62, .4)], '#7a2f3a')
        L(oval(.10, .52, .40, .50), '#5a3a2c'); L(oval(.10, .92, .26, .20), '#66432f'); L([(-.95, -1.4), (-.62, -.55), (-.42, -.18), (-.18, .02), (.38, .02), (.62, -.18), (.82, -.60), (.98, -1.4)], '#8d74bd'); L([(-.30, .02), (-.10, -.36), (.10, -.44), (.32, -.36), (.50, .02), (.10, -.10)], '#f0dfe0'); L([(-.02, .30), (.22, .30), (.25, -.02), (.10, -.24), (-.06, -.02)], '#f1d4c2'); L([(-.40, -.30), (-.22, -.52), (-.02, -1.4), (-.30, -1.4)], '#a48bd0'); L([(.60, -.30), (.42, -.52), (.24, -1.4), (.52, -1.4)], '#775fa6'); L([(-.02, -.44), (.10, -.58), (.22, -.44), (.10, -.36)], '#e2b65c'); L(oval(.10, -.26, .045, .045, 10), '#d8563f')
        L([(-.34, -1.02), (-.02, -1.10), (.30, -1.04), (.28, -.90), (.02, -.92), (-.30, -.88)], '#f1d4c2'); [L(oval(x, y, .07, .07, 9), c) for x, y, c in ((-.10, -.80, '#f4efe4'), (.02, -.74, '#f4efe4'), (.12, -.82, '#ead9ef'), (.0, -.86, '#f7e7a8'))]; L([(-.18, .86), (-.10, .98), (.0, .92), (.10, 1.06), (.20, .92), (.30, .98), (.38, .86), (.10, .80)], '#e2b65c'); L(oval(.10, .99, .03, .03, 8), '#d8563f')
        L(oval(.10, .47, .225, .295), '#f3e2d4' if face else '#fbf7ee')
    else:      # 丘と海の光の中、苗木を抱く。となりに背の高い騎士の影
        L([(-1, .1), (1, .1), (1, 1.4), (-1, 1.4)], '#cfd7cf', 0); L([(-1, -.12), (1, .02), (1, .26), (-1, .24)], '#8fb0b8', 0); L([(-1, -1.4), (1, -1.4), (1, -.2), (.2, .0), (-1, -.3)], '#7f9266'); L([(.46, -1.4), (1., -1.4), (1., .42), (.88, .62), (.60, .62), (.48, .40)], '#5d6488'); L(oval(.74, .88, .165, .215), '#dcc3b4'); L([(.55, .92), (.60, 1.12), (.78, 1.17), (.93, 1.05), (.93, .86), (.86, 1.0), (.66, 1.0)], '#6d5a86'); L([(.52, .40), (.96, .40), (.96, .50), (.52, .50)], '#aab0bc')
        L([(-.62, .75), (-.56, 1.02), (-.18, 1.16), (.16, 1.0), (.22, .60), (.30, -.10), (.20, -.62), (-.10, -.30), (-.40, -.30), (-.72, -.66), (-.76, -.05)], '#b294da'); L([(-.86, -1.4), (-.66, -.50), (-.44, -.16), (.0, -.16), (.24, -.50), (.42, -1.4)], '#f3ecdf'); L([(-.52, -.18), (-.22, -.42), (.08, -.18), (.0, -.08), (-.44, -.08)], '#c9b2e6'); L([(-.32, .20), (-.12, .20), (-.10, -.10), (-.22, -.24), (-.34, -.10)], '#f6dccd'); L(oval(-.22, .46, .245, .30), '#fbe2d6')
        L([(-.50, .52), (-.47, .86), (-.22, .92), (.03, .86), (.07, .52), (-.02, .70), (-.16, .74), (-.30, .66), (-.42, .72)], '#c3a9e6'); [L(oval(x, y, .055, .055, 8), '#fdf6ff') for x, y in ((.02, .78), (.08, .70), (.10, .82))]; L([(-.24, -1.2), (-.20, -1.2), (-.19, -.5), (-.23, -.5)], '#7a5a44', 0); [L(oval(x, y, .10, .055, 9, r), '#7fa05a') for x, y, r in ((-.33, -.62, .5), (-.10, -.56, -.5), (-.30, -.42, .7), (-.12, -.36, -.6), (-.21, -.28, 1.5))]; L([(-.46, -1.28), (.02, -1.28), (-.04, -.98), (-.40, -.98)], '#b9694a', 0); L([(-.52, -.92), (-.36, -1.0), (-.30, -.86), (-.46, -.78)], '#fbe2d6'); L([(.04, -.92), (-.12, -1.0), (-.16, -.86), (-.0, -.78)], '#fbe2d6')
        x0, y0 = -.22, .46; [L(oval(x0+s*.095, y0-.005, .038, .050, 12), '#6a4f9c') for s in (-1, 1)]; [L(oval(x0+s*.095+.012, y0+.016, .012, .014, 7), '#ffffff') for s in (-1, 1)]; [L([(x0+s*.05, y0+.052), (x0+s*.14, y0+.050), (x0+s*.145, y0+.036), (x0+s*.05, y0+.042)], '#5a4468', 0) for s in (-1, 1)]; [L([(x0+s*.05, y0+.112), (x0+s*.14, y0+.110), (x0+s*.13, y0+.122), (x0+s*.06, y0+.124)], '#a68cc8', 0) for s in (-1, 1)]; L([(x0-.05, y0-.115), (x0, y0-.128), (x0+.05, y0-.115), (x0, y0-.142)], '#c96a62'); [L(oval(x0+s*.135, y0-.065, .035, .020, 9), '#f6c3b6') for s in (-1, 1)]
    return Z[0]
def queenface(b):
    """妃の顔(笑っている)。portrait(1) で現れる。中心は顔の真ん中"""
    Z = [.0]
    def L(pts, col, sm=1): Z[0] += .003; poly(b, pts, col, Z[0], sm)
    L(oval(0, 0, .225, .295), '#f3d9c8'); [L([(s*.035, .05), (s*.085, .075), (s*.135, .05), (s*.13, .036), (s*.085, .058), (s*.04, .038)], '#4a3028') for s in (-1, 1)]; [L([(s*.04, .128), (s*.09, .148), (s*.14, .124), (s*.138, .112), (s*.09, .134), (s*.042, .116)], '#6a4636') for s in (-1, 1)]; L([(-.012, -.03), (.016, -.03), (.012, -.05), (-.006, -.05)], '#e0b8a4', 0); L([(-.075, -.115), (0, -.15), (.075, -.115), (.0, -.185)], '#c65a50'); L([(-.055, -.122), (.055, -.122), (.0, -.146)], '#fbf3ea', 0); [L(oval(s*.145, -.055, .042, .026, 9), '#eeb4a2') for s in (-1, 1)]; L([(-.22, .06), (-.20, .24), (-.05, .305), (.12, .30), (.21, .20), (.225, .04), (.16, .20), (.02, .235), (-.12, .20)], '#5a3a2c')

# ---------- 家具 ----------
def bookcase(b, w=2.2, h=3.2, d=.42, fill=.9, paint=None, ladder_=False, wall=True, seed=0):
    p = paint or DARKWOOD; b.box((0, h/2, -.0+.02), (w, h, .04), p.dim(.6), r=0, skip='z-'); [b.box((s*(w/2-.04), h/2, d/2), (.08, h, d), p, r=.015, skip='z- y-') for s in (-1, 1)]; b.box((0, h+.05, d/2), (w+.14, .12, d+.12), p, r=.03); b.box((0, .07, d/2), (w, .14, d), p, r=.015); n = int((h-.2)/.42); C = ['#7a2f3a', '#35507a', '#4f6b52', '#8a6a44', '#5a4468', '#a8784a', '#c9b48a', '#3c3a4c']
    for i in range(n):
        y = .16+i*.42; b.box((0, y, d/2), (w-.1, .035, d-.04), p, r=0, skip='z- x+ x-'); x = -w/2+.1; B = []
        while x < w/2-.16: t = min(b.u(.12, .34), w/2-.09-x); B.append((x, t, b.u(.24, .35) if b.u() < fill else 0)); x += t
        for j, (x, t, hh) in enumerate(B):
            if not hh: continue
            l, q = (B[j-1][2] if j else 0), (B[j+1][2] if j+1 < len(B) else 0); b.box((x+t/2, y+.02+hh/2, d*.52), (t-.008, hh, d*.62), Paint(PAP, b.pick(C), var=.12), r=0, skip='z- y-'+(' x-' if l > hh-.03 else '')+(' x+' if q > hh-.03 else '')); b.u() < .4 and b.box((x+t/2, y+.02+hh*.78, d*.84), (t-.008, .022, .012), GOLD, r=0, skip='z- x+ x- y+ y-')
    if ladder_: b.on((w*.2, 0, d+.55, 0, -.16), ladder, h+.3)
    wall and b.wall(0, d/2, w/2, d/2+.03, 0, 0, h)
def chair_(b, h=1.25, seat=VELV, wood=DARKWOOD, w=.52, fallen=False, wall=True):
    """背の高い椅子。座は .45"""
    [b.beam((x*w/2, 0, z*.24), (x*w/2*.96, .43 if z > 0 else h, z*.24*(1 if z > 0 else 1.15)), .06, .06, wood, r=.01) for x in (-1, 1) for z in (-1, 1)]; b.box((0, .43, 0), (w+.04, .07, .54), wood, r=.015); b.box((0, .475, .01), (w-.05, .05, .47), seat, r=.02); b.box((0, h*.72, -.265), (w-.06, h*.42, .035), seat, r=.015); b.prism([(-w/2-.02, h-.06), (w/2+.02, h-.06), (w*.30, h+.06), (0, h+.12), (-w*.30, h+.06)], -.32, -.25, wood, r=.01); wall and b.wall(0, 0, w/2, .27, 0, 0, .5)
def armorstand(b, h=1.85, m=None):
    """飾り鎧(台つき)"""
    m = m or Paint(MET, '#8d95a6', gloss=.75, var=.05); b.box((0, .09, 0), (.72, .18, .72), TRI, r=.03); s = h/1.85
    with b.at(0, .18, 0, sc=s): [b.lathe([(.085, 0), (.10, .10), (.075, .42), (.095, .50), (.12, .80), (0, .82)], m, seg=8, c=(q*.13, 0, 0)) for q in (-1, 1)]; b.lathe([(.17, .74), (.24, .84), (.19, 1.02), (.24, 1.22), (.21, 1.36), (.08, 1.44), (0, 1.45)], m, seg=10, sq=.72); [b.ball((q*.27, 1.32, 0), (.13, .11, .13), m, sub=1) for q in (-1, 1)]; [b.tube([(q*.29, 1.27, 0), (q*.33, 1.02, .03), (q*.22, .84, .16)], [.06, .05, .045], m, seg=6) for q in (-1, 1)]; b.lathe([(.10, 1.44), (.125, 1.56), (.11, 1.68), (.05, 1.76), (0, 1.77)], m, seg=9); b.box((0, 1.60, .10), (.17, .025, .06), Paint(NON, '#15131c'), r=0); b.tube([(0, 1.76, 0), (0, 1.86, -.06), (0, 1.80, -.18)], [.02, .04, .01], VELV, seg=5); b.on((.0, .0, .24), lambda b: b.on((0, 1.02, 0, 0, np.pi), sword, .98))
    b.wall(0, 0, .36, .36, 0, 0, h)
def rubble(b, r=1.4, n=9, paint=ASHI, s=.5):
    """くずれた石"""
    for i in range(n): a = b.u(0, TAU); q = r*np.sqrt(b.u()); k = b.u(.5, 1.2)*s; b.box((q*np.cos(a), k*.22, q*np.sin(a)), (k*1.3, k*.7, k*.9), paint.but(surf=ROC, us=.7), r=.05, rot=ry(b.u(0, 3)) @ rx(b.u(-.4, .4)), jit=.03)
def deadvine(b, x0, y0, x1, y1, n=22, z=.05, seed=0): b.ivy(x0, y0, x1, y1, n, col='#7a6a4c', z=z, dead=True)

# ---------- 古い城の物 ----------
def arcwall(b, L, H, n, w, h, t, wall, stone, kind='ogive', cap=True, hi=None):
    """列柱の壁(局所 x に沿う、厚み t)。n 個の弧の口をあける。当たりは柱の所だけ"""
    P = L/n; hi = hi or H; xs = [-L/2+P*(i+.5) for i in range(n)]
    for sd in (0, 1):
        with b.at(0, 0, 0, sd*np.pi):
            with b.at(0, 0, t/2): b.panel(L, H, [(x-w/2, 0, x+w/2, h) for x in xs], wall, y0=0, step=1.8, depth=0); [opening(b, x, 0, w, h, t if sd == 0 else 0, wall, stone, kind, frame=.20, proud=.07) for x in xs]
    for i in range(n+1): x = -L/2+P*i; k = (P-w)/2 if i in (0, n) else (P-w); b.wall(min(max(x, -L/2+k/2), L/2-k/2), 0, k/2+.05, t/2+.08, 0, 0, H); b.box((min(max(x, -L/2+k/2), L/2-k/2), .16, 0), (k+.16, .5, t+.22), stone, r=.03, skip='y-'); b.box((min(max(x, -L/2+k/2), L/2-k/2), h*.60, 0), (k+.12, .16, t+.16), stone, r=.03)
    cap and [b.box((-L/2+P*(i+.5), H+.08, 0), (P, .22, t+.24), stone, r=.02, skip='x+ x-') for i in range(n)]
def deadtree(b, h=6.5, seed=1, r0=.42, lean=.25, paint=None, tint='#6c5a4c'):
    """葉のない木。ねじれた幹と細かい枝"""
    from arch_mark import limb
    g = np.random.default_rng(seed); p = paint or Paint(BAR, tint, var=.05, us=.6); e = []
    def grow(P, d, L, r, k):
        Q = [P]; q = A(P)
        for i in range(3): d = unit(A(d)+g.normal(0, .30, 3)+[0, .10, 0]); q = q+d*L/3; Q.append(q)
        limb(b, Q, r, r*.55, max(4, 8-k*2), p); e.append(Q[-1])
        if k < 3:
            for i in range(2 if k else 3): f = unit(d+g.normal(0, .75, 3)*[1, .45, 1]); grow(Q[-1] if i == 0 else Q[2], f, L*g.uniform(.58, .78), r*.52, k+1)
    grow((0, -.3, 0), (lean, 1, g.uniform(-.2, .2)), h*.48, r0, 0)
    for a in np.arange(5)/5*TAU+g.uniform(0, 1): limb(b, [(0, .35, 0), (r0*1.6*np.cos(a), .12, r0*1.6*np.sin(a)), (r0*3.4*np.cos(a), -.15, r0*3.4*np.sin(a))], r0*.55, .06, 5, p)
    b.post(0, 0, r0*1.25, 0, 3); return e
def drygrass(b, pts, col='#a8925c', s=.62):
    """枯れ草の株 pts=[(x,y,z),…]"""
    for x, y, z in pts:
        a = b.u(0, np.pi)
        for k in range(2): b.card((x, y+s*.42, z), (np.cos(a+k*1.6), .15, np.sin(a+k*1.6)), s*b.u(.9, 1.5), s*b.u(.8, 1.3), 3, A(hexc(col))*b.u(.75, 1.15), sway=.25, ao=.8)
def heatherbush(b, x, y, z, r=.5, col='#b07ab0'): b.bush(x, y, z, r, '#7d8a5a', flower=col, n=int(30*r+8), h=.75)
def crest(b, s=1., paint=GOLD, back=None):
    """古い騎士団の紋: 剣のまわりに十の点(十の誓約)"""
    if back: b.prism(oval(0, 0, s*.62, s*.62, 24), 0, .05, back, r=.02)
    b.on((0, -s*.40, .08), sword, s*.80, s*.075, paint, paint); [b.prism(oval(s*.48*np.sin(t), s*.48*np.cos(t), s*.045, s*.045, 6), .05, .085, paint, r=0) for t in (np.arange(10)+.5)/10*TAU]
    for q in (-1, 1): b.tube([(q*s*.05, -s*.28, .07), (q*s*.26, -s*.18, .07), (q*s*.34, s*.06, .07), (q*s*.24, s*.26, .07)], [s*.02, s*.024, s*.02, s*.008], paint, seg=4)
def tapestry(b, w, h, col, emb=None, band='#c9b48a', torn=.0, seed=1):
    """壁にさがる古い織物(上端が原点)。裾はちぎれている"""
    g = np.random.default_rng(seed); n = 10; t = np.linspace(-1, 1, n+1); L = h*(1-torn*g.uniform(0, 1, n+1)); v = np.linspace(0, 1, 7); wob = .05*np.cos(t*7+seed); P = np.stack([np.stack([t*w/2*(1-.03*q), -L*q, .05+wob*q+.02*np.sin(q*5+t*3)], 1) for q in v]); c = Paint(CLO, col, var=.03, us=.9); b.grid(P, c, flip=True, both=True)
    for q in (-1, 1): m = np.abs(t-q*.86) < .2; Q = P[:, m]+[0, 0, .012]; Q.shape[1] > 1 and b.grid(Q, Paint(CLO, band, var=.03), flip=True)
    b.tube([(-w/2-.12, .03, .06), (w/2+.12, .03, .06)], .035, IRON, seg=5)
    if emb: b.on((0, -h*.42, .11), crest, w*.62, Paint(CLO, band, var=.04))
def bookspill(b, n=14, r=.9):
    """床にこぼれた本"""
    for i in range(n): a = b.u(0, TAU); q = r*np.sqrt(b.u()); b.on((q*np.cos(a), .03+b.u(0, .07), q*np.sin(a), b.u(0, 3), b.u(-.3, .3)), 'box', (0, 0, 0), (b.u(.18, .27), b.u(.035, .06), b.u(.22, .32)), Paint(LEA, b.pick(['#7b3a34', '#35507a', '#5b6b3f', '#6a4a7a', '#8a6a3a', '#c9b48a']), var=.1, us=2), r=.008)
def openbook(b, s=.32):
    for q in (-1, 1): b.grid([[(q*x*s, .02+.10*s*np.sin(x*2.4)*1.6, z*s*1.25) for z in (.5, -.5)] for x in (0, .3, .65, 1.)], Paint(PAP, '#f1e6cc'), flip=q > 0); b.box((q*s*.5, .012, 0), (s, .02, s*1.32), Paint(LEA, '#6a3b34'), r=0)
def fireplace(b, w=3.6, h=3.0, stone=TRI, d=.9, lit=False):
    """大きな暖炉(壁面 z=0)"""
    k = .55; [b.box((q*(w/2-k/2), h*.5, d/2), (k, h, d), stone, r=.05, skip='z- y-') for q in (-1, 1)]; [b.lathe([(.20, 0), (.20, .2), (.14, .3), (.14, h-.5), (.24, h-.15), (.24, h)], stone, seg=10, c=(q*(w/2-k/2), 0, d+.08)) for q in (-1, 1)]; b.box((0, h+.12, d*.55), (w+.7, .30, d*1.35), stone, r=.05, skip='z-'); b.grid([[(-w/2, h+.25, d*1.05), (w/2, h+.25, d*1.05)], [(-w*.30, h+2.2, .32), (w*.30, h+2.2, .32)], [(-w*.26, h+4.2, .2), (w*.26, h+4.2, .2)]], stone.dim(.94), crease=30); [b.grid([[(q*w/2, h+.25, d*1.05), (q*w/2, h+.25, 0)], [(q*w*.30, h+2.2, .32), (q*w*.30, h+2.2, 0)], [(q*w*.26, h+4.2, .2), (q*w*.26, h+4.2, 0)]], stone.dim(.94), flip=q < 0) for q in (-1, 1)]
    b.quad((-w/2+k, 0, .06), (w/2-k, 0, .06), (w/2-k, h, .06), (-w/2+k, h, .06), Paint(ROC, '#2b2526')); b.box((0, .05, d*.7), (w-k*2, .10, d*1.5), stone.dim(.6), r=.02); [b.tube([(x-.5, .22+.05*i, .5+.1*i), (x+.45, .24+.09*i, .55)], .085, Paint(BAR, '#3c302c'), seg=6) for i, x in enumerate((-.15, .1, .0))]; b.on((0, h+1.35, d*.62+.02), crest, 1.2, stone.dim(1.1), stone.dim(.8)); b.wall(0, d/2, w/2, d/2+.1, 0, 0, h)
def statue_knight(b, S, base=1.3): from arch_castle import knight; b.lathe([(1.15, 0), (1.15, .25), (.95, .38), (.92, base-.2), (1.08, base-.08), (1.08, base)], S, seg=8, sharp=30, start=np.pi/8); b.on((0, base, 0), knight, S); b.post(0, 0, 1.1, 0, 3)
