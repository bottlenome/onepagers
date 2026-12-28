"""古城の外観: 跳ね橋、双子の門塔、折れた高い塔、屋根のない大広間、枯れ蔦とヒース"""
from arch_shop import *
from arch_house import *
from arch_mark import *
from arch_hall import curve, opening, crest, deadvine, heatherbush, statue_knight, drygrass
from arch_castle import column
from arch_site import mesh
OS = Paint(STN, '#a09699', var=.03, hue=.015, us=.36, dirt=.6); OSR = Paint(ROC, '#948b92', var=.07, us=.6, dirt=.2); OT = Paint(ROC, '#c6bcb2', var=.05, hue=.015, us=.6, dirt=.25); OIN = Paint(STN, '#7a7078', var=.04, us=.36, dirt=.3); OWD = Paint(WOOD, '#5a463c', var=.08, us=1.1); OSL = Paint(TIL, '#4d5670', var=.06, us=.6)

# ---------- くずれた石積み ----------
def _sub(a, c):
    """区間の集まり a から c を引く"""
    out = []
    for x0, x1 in a:
        seg = [(x0, x1)]
        for y0, y1 in c: seg = [q for s0, s1 in seg for q in (((s0, s1),) if y1 <= s0 or y0 >= s1 else ((s0, y0), (y1, s1))) if q[1]-q[0] > .03]
        out += seg
    return out
def profile(pts, seed=0, jit=.26, dx=.12, merlon=None):
    """上端の形 pts=[(x, 高さ)] から、その高さに石が残っている区間を返す関数を作る。merlon=[(x0, x1, 高さ)] は残っている狭間の歯"""
    X = A([p[0] for p in pts], ); Hh = A([p[1] for p in pts]); xs = np.arange(X[0], X[-1]+dx*.5, dx); xs[-1] = X[-1]; hs = np.interp(xs, X, Hh)
    def f(y, j):
        m = hs > y; e = np.flatnonzero(np.diff(np.r_[0, m.astype(int), 0])); out = []; g = np.random.default_rng((seed, j))
        for a, c in zip(e[::2], e[1::2]):
            p, q = xs[a], xs[c-1]; p += 0 if a == 0 else g.uniform(-jit, jit); q += 0 if c == len(xs) else g.uniform(-jit, jit); q-p > .15 and out.append((max(p, X[0]), min(q, X[-1])))
        for x0, x1, h in merlon or ():
            k = np.interp((x0+x1)/2, X, Hh); y > k-.05 and y < k+h and not any(p < x1 and q > x0 for p, q in out) and out.append((x0, x1))
        return sorted(out)
    return f
def courses(b, y0, y1, spans, t, paint=OS, holes=(), M=None, at=None, h=.64, mx=2.7, inner=None, top=None, loop=0., N=4, frame=.24, stone=OT, seg=None, cuts=()):
    """石の段を積んだ壁。spans(y, 段)=残っている区間。holes=[(x, y, 幅, 丈, 形)]。M(x, y, d) は壁の座標→立体(d=0 表 1 裏)。loop=一周の長さ(円い塔)"""
    M = M or (lambda x, y, d: np.stack([x, y, -d*t], -1)); at = at or (lambda x: b.at(x, 0, 0)); inner = inner or paint; top = top or OSR
    if b.lo: h = max(h*3.2, 2.); mx = max(mx*2, 5.) if not loop else loop/8; N = 5
    if loop:                                                         # どの段も同じ多角形に載せる。段ごとに刻みが違うと、段の境にすき間があいて向こうが見える
        M0 = M; M = lambda x, y, d: (lambda i, u: M0(i*mx, y, d)*(1-u)+M0((i+1)*mx, y, d)*u)(np.floor(x/mx+1e-7), (x/mx-np.floor(x/mx+1e-7))[:, None])
    def cut(p, q):                                                    # 区間 p〜q を面に割る
        if not loop: return np.linspace(p, q, max(1, int(np.ceil((q-p)/mx-.02)))+1)
        g = np.arange(np.ceil(p/mx+.02), np.floor(q/mx-.02)+1)*mx; return np.r_[p, g, q]
    H_ = [(x-w/2, x+w/2, y, y+hh) for x, y, w, hh, *_ in holes]; n = max(1, int(round((y1-y0)/h))); Y = list(np.linspace(y0, y1, n+1)); C = sorted({round(float(v), 4) for q in H_ for v in q[2:]} | set(cuts)); C = [c for c in C if y0+.05 < c < y1-.05]
    Y = [v for i, v in enumerate(Y) if i in (0, n) or not any(abs(v-c) < h*.45 for c in C)]+C; Y = sorted(Y); n = len(Y)-1; S = []
    for j in range(n): ym = (Y[j]+Y[j+1])/2; S.append(_sub([q for q in spans(ym, j) if q[1]-q[0] > .1], [(p, q) for p, q, a, c in H_ if a < ym < c]))
    Fq, Bq, Tq = [], [], []; j = 0
    while j < n:
        k = j+1
        while k < n and k-j < N and len(S[k]) == len(S[j]) and np.allclose(S[k], S[j], atol=.02) and Y[k+1]-Y[j] < (3.2 if not b.lo else 99): k += 1
        ya, yb = Y[j], Y[k]
        for p, q in S[j]:
            xs = cut(p, q); yo = ya-(.03 if j else 0)                 # 下の段へ少し重ねる
            for u, v in zip(xs[:-1], xs[1:]): Fq.append(((u, yo, 0), (v, yo, 0), (v, yb, 0), (u, yb, 0))); Bq.append(((v, yo, 1), (u, yo, 1), (u, yb, 1), (v, yb, 1)))
            if not (loop and p < .05): Tq.append(((p, ya, 1), (p, ya, 0), (p, yb, 0), (p, yb, 1)))
            if not (loop and q > loop-.05): Tq.append(((q, ya, 0), (q, ya, 1), (q, yb, 1), (q, yb, 0)))
        for yy, L, up in ((yb, _sub(S[k-1], S[k] if k < n else []), 1), (ya, _sub(S[j], S[j-1]) if j else [], 0)):
            for p, q in L:
                xs = cut(p, q)
                for u, v in zip(xs[:-1], xs[1:]): Tq.append(((u, yy, 0), (v, yy, 0), (v, yy, 1), (u, yy, 1)) if up else ((u, yy, 1), (v, yy, 1), (v, yy, 0), (u, yy, 0)))
        j = k
    e = 1e-3
    for Q, p_, kind in ((Fq, paint, 0), (Bq, inner, 1), (Tq, top, 2)):
        if not Q: continue
        Q = A(Q).reshape(-1, 3); P = M(Q[:, 0], Q[:, 1], Q[:, 2]); n4 = len(Q)//4; F = [(4*i+a, 4*i+c, 4*i+d) for i in range(n4) for a, c, d in ((0, 1, 2), (0, 2, 3))]
        if kind < 2: G = M0 if loop else M; P0 = G(Q[:, 0], Q[:, 1], Q[:, 2]); N_ = np.cross(G(Q[:, 0]+e, Q[:, 1], Q[:, 2])-P0, G(Q[:, 0], Q[:, 1]+e, Q[:, 2])-P0); N_ = unit(N_)*(1 if kind == 0 else -1); U_ = Q[:, :2]
        else: R = P.reshape(-1, 4, 3); N_ = np.repeat(unit(np.cross(R[:, 1]-R[:, 0], R[:, 3]-R[:, 0])), 4, 0); U_ = np.c_[Q[:, 0]+Q[:, 2]*t, Q[:, 1]+Q[:, 2]*t]
        b.emit(P, N_, U_, F, p_, var=0)
    for x, y, w, hh, *kd in holes:
        kd = kd[0] if kd else 'ogive'
        if kd == 'flat' and b.lo or frame == 0: continue
        with at(x):
            for sd in (0, 1):
                if sd and b.lo: continue
                with (b.at(0, 0, 0) if sd == 0 else b.at(0, 0, -t, np.pi)): opening(b, 0, y, w, hh, t if sd == 0 else 0, paint if sd == 0 else inner, stone, kd, frame=0 if b.lo else frame, proud=.07, n=2 if b.lo else 5)
VINE = Paint(BAR, '#5b4a3e', var=.08, us=1.5)
def vine(b, x0, y0, x1, y1, n=22, z=.05):
    """枯れた蔦。幹のような太い蔓が壁(xy 面)をのぼって枝わかれし、色あせた葉が少しだけ残る"""
    if b.lo: deadvine(b, x0, y0, x1, y1, max(6, n//3), z); return
    g = np.random.default_rng(int(abs(x0*31+y1*17+n)*10) % 99991); k = max(2, n//9); tips = []
    for i in range(k):
        x = lerp(x0, x1, (i+g.uniform(.2, .8))/k); H = lerp(y0, y1, g.uniform(.55, 1.)); m = max(4, int((H-y0)/1.3)); P = [A([x, y0, z*.6])]; a = g.uniform(-.3, .3)
        for j in range(m): a = np.clip(a+g.uniform(-.5, .5), -.8, .8)*.9; st = (H-y0)/m; P.append(P[-1]+[np.sin(a)*st*.8, st*g.uniform(.8, 1.1), 0])
        w = .085*g.uniform(.7, 1.2); b.tube(P, list(np.linspace(w, w*.22, len(P))), VINE, seg=4)
        for j in range(1, len(P)-1):
            for q in range(2 if g.uniform() < .6 else 1):
                d = g.choice([-1, 1]); L = g.uniform(.6, 1.7); e = P[j]+[d*L, L*g.uniform(.2, .9), .02]; mid = (P[j]+e)/2+[0, .18*L, .02]; b.tube([P[j], mid, e], [w*.4, w*.3, w*.12], VINE, seg=3); tips += [mid, e]
            tips.append(P[j])
        tips.append(P[-1])
    for i in range(int(n*1.5)): t = tips[g.integers(len(tips))]+[g.normal(0, .22), g.normal(-.05, .25), z*.5+g.uniform(0, .05)]; q = g.uniform(.42, .85); b.card(tuple(t), (g.uniform(-.4, .4), g.uniform(-.1, .4), 1), q, q, 4, A(hexc(['#8d7148', '#7a5c40', '#9c8250', '#6e5340'][g.integers(4)]))*g.uniform(.85, 1.15), roll=g.uniform(-3, 3), ao=.8, sway=.10)
def round_(r, t, a0=0.):
    """円い塔の座標。x=周の長さ(a0 から右まわりに見て増える)"""
    return (lambda x, y, d: np.stack([(r-d*t)*np.sin(x/r+a0), y, (r-d*t)*np.cos(x/r+a0)], -1)), TAU*r
def tower_(b, x, z, r, y0, pts, t=1.0, a0=0., holes=(), seed=1, merlon=(), bands=(), h=.64, jit=.3, solid=True, vines=(), batter=.0):
    """くずれた円い塔。pts=[(角度の割合0..1, 高さ)] a0 が継ぎ目(いちばん低い所をここへ)"""
    L = TAU*r; M, _ = round_(r, t, a0); y1 = max(p[1] for p in pts)+max([m[2] for m in merlon] or [0]); hh = [(u*L, y, w, q, *k) for u, y, w, q, *k in holes]
    with b.at(x, 0, z):
        courses(b, y0, y1, profile([(u*L, v) for u, v in pts], seed, jit, merlon=[(u*L-w/2, u*L+w/2, q) for u, w, q in merlon]), t, holes=hh, M=M, at=lambda q: b.at(r*np.sin(q/r+a0)*.995, 0, r*np.cos(q/r+a0)*.995, q/r+a0), h=h, mx=L/26, loop=L, inner=OIN, frame=.17)
        if not b.lo: b.lathe([(r+.42, y0), (r+.30, y0+2.2), (r+.02, y0+3.6)], OS, seg=22)
        for q in bands: b.lathe([(r-.05, q-.20), (r+.15, q-.13), (r+.18, q+.10), (r-.05, q+.18)], OT, seg=20) if not b.lo else None
        for u, ya, yb, n in vines: b.on((r*np.sin(u*TAU+a0), 0, r*np.cos(u*TAU+a0), u*TAU+a0), vine, -1.5, ya, 1.5, yb, n, .05)
        if solid: b.post(0, 0, r+.15, y0, y1)
def ribarch(b, w, y0, h, z, s=.62, k0=0., k1=1., paint=OT):
    """大広間をまたぐ石の弧。k0..k1 だけ残っている"""
    C = curve(w, h, 'ogive', 7 if not b.lo else 3); C = np.concatenate([[(-w/2, 0)], C, [(w/2, 0)]]); d = np.r_[0, np.cumsum(np.hypot(*np.diff(C, axis=0).T))]; d /= d[-1]; t = np.linspace(k0, k1, 19 if not b.lo else 8); c = np.stack([np.interp(t, d, C[:, i]) for i in (0, 1)], 1); T = unit(np.gradient(c, axis=0)); n = np.stack([-T[:, 1], T[:, 0]], 1); q = lambda o, zz: np.c_[c+n*o, np.full(len(c), z+zz)]+[0, y0, 0]
    b.grid([q(.0, s*.5), q(s*1.1, s*.5), q(s*1.1, -s*.5), q(0, -s*.5), q(0, s*.5)], paint, both=True, crease=30)
    for e in ((0, 0),) if k0 > .02 else (): pass
def slits(xs, y, w=.34, h=1.9): return [(x, y, w, h, 'flat') for x in xs]
def chain(b, a, c, sag=.4, w=.09, paint=IRON):
    a, c = A(a), A(c); n = max(2, int(np.linalg.norm(c-a)/.42)); t = np.linspace(0, 1, n+1)[:, None]; P = a+(c-a)*t-[0, 1, 0]*(4*sag*t*(1-t))
    if b.lo: b.tube(P[::max(1, n//2)], .07, paint, seg=3); return
    for i in range(n): b.beam(P[i], P[i+1], w*(1.5 if i % 2 else .5), w*(.5 if i % 2 else 1.5), paint, r=0)
def slates(b, p, q, r_, s, holes=0., paint=OSL):
    """板石の屋根の面(四隅、軒の左右→棟)。holes: はがれた割合"""
    p, q, r_, s = A(p), A(q), A(r_), A(s); n = (9, 11) if not b.lo else (3, 3); g = b.r; N = unit(np.cross(q-p, s-p)); P = []; F = []; U = []
    for j in range(n[1]):
        for i in range(n[0]):
            u0, u1, v0, v1 = i/n[0], (i+1)/n[0], j/n[1], (j+1.12)/n[1]; hol = np.sin(u0*7+j*.7)*.5+np.sin(j*1.3+u0*3)*.5
            if hol > 1-holes*2 or (holes and g.uniform() < holes*.25): continue
            k = len(P); l = lambda u, v: (p*(1-u)+q*u)*(1-v)+(s*(1-u)+r_*u)*v; e = .05+g.uniform(0, .05); P += [l(u0+.004, v0)+N*e, l(u1-.004, v0)+N*e, l(u1-.004, min(v1, 1))+N*.02, l(u0+.004, min(v1, 1))+N*.02]; F += [(k, k+1, k+2), (k, k+2, k+3)]; U += [(u0*3, v0*3), (u1*3, v0*3), (u1*3, v1*3), (u0*3, v1*3)]
    if P: b.emit(P, np.tile(N, (len(P), 1)), U, F, paint, shade=np.repeat(g.uniform(.82, 1.08, len(P)//4), 4)[:, None]); b.emit(A(P)-N*.05, np.tile(-N, (len(P), 1)), U, F, OWD.dim(.6), var=0)

W_ = dict(H=20, wob=.05, flare=.03, w=16, sag=.0, eave=12)
@mesh('cg_gate', low=-1.4, lm=170, rays=34, aod=4.5)
def _(b):
    """門。両わきの塔のうち北の塔は上が崩れている"""
    b.tiny = .5 if b.lo else 0; G_ = 13.4; W = 5.2; mer = lambda xs, h=1.25: [(x-.48, x+.48, h) for x in xs]
    with b.at(0, 0, .9):
        courses(b, -5, G_+1.3, profile([(-W, G_-.7), (-3.4, G_-.2), (-3.0, G_), (W, G_)], 5, .2, merlon=mer((-2.2, -.75, 2.2, 3.7))), 2.3, holes=[(0, 0, 4.4, 5.9), (-2.75, 8.6, .55, 2.2), (2.75, 8.6, .55, 2.2)], frame=.42)
        if not b.lo:
            for i in range(9): x = -4+i; b.box((x, G_-1.55, .22), (.30, .62, .56), OT, r=.04, top=(1., 1.3)); 
            b.box((0, G_-1.12, .26), (9.2, .26, .62), OT, r=.03); b.box((0, 6.95, .10), (6.4, .24, .30), OT, r=.03)
            b.prism([(1.35*np.cos(a), 9.35+1.35*np.sin(a)) for a in np.arange(16)/16*TAU], 0, .16, OT, r=.04); b.on((0, 9.35, .15), crest, 2.0, Paint(MET, '#c79a52', gloss=.7, var=.05), Paint(PLA, '#3c4a6b', var=.05)); b.quad((-4.6, 0, -2.3), (4.6, 0, -2.3), (4.6, 0, 0), (-4.6, 0, 0), OT)
    for q in (-1, 1): b.quad(*[(q*2.2, y, z) for y, z in ((0, .9), (0, -1.4), (6, -1.4), (6, .9))][::q], OIN) if False else None
    # 扉と落とし格子
    C = curve(4.4, 5.9, 'ogive', 6 if not b.lo else 2); D = np.concatenate([[(-2.2, 0)], C, [(2.2, 0)]]); b.prism(D[::-1], -1.10, -.92, OWD, back=True)
    if not b.lo:
        for q in (-1, 1):
            for y in (.7, 2.3, 3.9): b.box((q*1.12, y, -.90), (2.0, .17, .05), IRON, r=.01); [b.ball((q*(1.12+k*.42), y, -.87), .045, IRON, sub=1) for k in (-2, -1, 0, 1, 2)]
            [b.box((q*(.26+k*.47), 2.4, -.915), (.035, 4.8, .03), OWD.dim(.5), r=0) for k in range(4)]; b.lathe([(.17, 0), (.21, .03), (.17, .06), (.13, .03), (.17, 0)], IRON, seg=10, c=(0, 0, 0)) if False else b.torus((q*.38, 1.25, -.86), .15, .026, IRON) if hasattr(b, 'torus') else b.box((q*.38, 1.22, -.86), (.07, .30, .06), IRON, r=.02)
        b.box((0, 2.75, -.90), (.09, 5.5, .06), OWD.dim(.6), r=0); b.on((0, 3.1, -.86), crest, .9, GOLD.dim(.8), Paint(PLA, '#3c4a6b', var=.05))
        for i in range(7): x = -1.95+i*.65; b.box((x, 5.1, .28), (.10, 1.9, .10), IRON, r=.01); b.box((x, 4.05, .28), (.10, .28, .10), IRON, r=0, top=(.1, .1), rot=rx(np.pi))
        for y in (4.45, 5.05, 5.6): b.box((0, y, .28), (4.2, .09, .07), IRON, r=.01)
    b.floor(0, 1.7, 2.25, 3.2, 0); b.wall(0, -1.25, 2.4, .35, 0, -5, 8); [b.wall(q*3.75, -.25, 1.55, 1.2, 0, -5, G_) for q in (-1, 1)]
    b.box((0, -2.2, 3.0), (5.4, 4.4, 4.0), OS, r=0 if b.lo else .05, skip='y- z-'); not b.lo and b.box((0, -.10, 3.0), (5.8, .22, 4.3), OT, r=.03, skip='z-')
    tower_(b, 8.6, -.4, 4.5, -5, [(0, 18.2), (1, 18.2)], 1.05, a0=np.pi, seed=3, merlon=[(i/12+.02, 1.3, 1.35) for i in (1, 2, 3, 5, 6, 7, 8, 10)], bands=(8.2, 16.6), holes=[(.5, 4.2, .42, 2.2, 'flat'), (.40, 10.4, .8, 2.4), (.62, 11.2, .8, 2.4)], vines=((.44, -3.2, 14, 46), (.6, -3.2, 8, 24)))
    tower_(b, -8.6, -.4, 4.5, -5, [(0, 7.2), (.10, 8.2), (.22, 11.5), (.34, 14.4), (.48, 15.6), (.60, 13.2), (.74, 10.4), (.88, 8.6), (1, 7.2)], 1.05, a0=np.pi+.7, seed=4, bands=(8.2,) if False else (), holes=[(.36, 4.2, .42, 2.2, 'flat'), (.42, 9.4, .8, 2.4)], vines=((.30, -3.2, 11, 36), (.52, -3.2, 8, 18)))
    b.banner(6.1, 12.4, 1.5, 4.8, Paint(CLO, '#35507a', var=.05), 3.95, amp=.12) if not b.lo else b.quad((5.4, 7.6, 3.98), (6.8, 7.6, 3.98), (6.8, 12.3, 3.98), (5.4, 12.3, 3.98), Paint(CLO, '#35507a'))
    if not b.lo: b.on((-10.2, -2.2, 5.6), rubble_, 2.2, 13, .9); b.on((12.0, -2.2, 5.2), rubble_, 1.4, 6, .7)
def rubble_(b, r=1.6, n=9, s=.7, paint=OSR):
    for i in range(n): a = b.u(0, TAU); q = r*np.sqrt(b.u()); k = b.u(.55, 1.25)*s; b.box((q*np.cos(a), k*.22+max(0, .5-q/r*.5)*s, q*np.sin(a)), (k*1.35, k*.72, k*.95), paint, r=.05, rot=ry(b.u(0, 3)) @ rx(b.u(-.4, .4)), jit=.03)
@mesh('cg_wing_r', low=-1.4, lm=170, rays=30, aod=4.)
def _(b):
    """南の城壁と、円錐の屋根が半分残る角の塔"""
    b.ground = -1.5; b.tiny = .5 if b.lo else 0; X0, X1 = 12.4, 33.5; H = 9.4;
    with b.at(0, 0, -.9):
        courses(b, -5, H+1.25, profile([(X0, H), (24.5, H), (25.5, H-1.0), (27.4, H-1.6), (29, H-.4), (X1, H)], 11, .25, merlon=[(x-.62, x+.62, 1.2) for x in np.arange(X0+1.2, 24, 2.1)]+[(30.3, 31.5, 1.2)]), 1.5, holes=slits((16.2, 21.4, 28.6), 3.2, .36, 2.0), frame=0)
        for x in (18.9, 25.6): b.prism([(-1.6, -5), (1.3, -5), (.15, 5.6), (0, 5.6), (0, 6.0), (-1.6, 6.0)], x-.7, x+.7, OS, back=True) if False else b.box((x, .2, .65), (1.5, 10.4, 1.4), OS, r=.04 if not b.lo else 0, top=(1, .5), skip='y-')
        if not b.lo: vine(b, 13.5, -1.5, 18, 8.0, 40, .06); vine(b, 21.5, -1.5, 25, 6, 22, .06); b.box(((X0+24)/2, H-.35, .10), (24-X0, .22, .34), OT, r=.03)
        b.wall((X0+X1)/2, -.75, (X1-X0)/2, .85, 0, -6, H)
    tower_(b, 36.2, -2.0, 3.9, -5, [(0, 12.6), (1, 12.6)], .9, a0=np.pi, seed=7, holes=[(.42, 7.6, .8, 2.3), (.60, 7.6, .8, 2.3), (.52, 2.4, .4, 2.0, 'flat')], bands=(11.9,), vines=((.5, -2.6, 8, 26),))
    with b.at(36.2, 0, -2.0):                                     # 円錐の屋根。片側は骨だけ
        R, T, n = 4.6, 8.2, 12; p = lambda a, k: (R*(1-k)*np.sin(a), 12.5+T*k, R*(1-k)*np.cos(a))
        for i in range(n):
            a, c = i/n*TAU, (i+1)/n*TAU; k1 = [1, 1, 1, .8, .45, .25, .3, .62, .9, 1, 1, 1][i]
            if b.lo: b.emit([p(a, 0), p(c, 0), p(c, k1*.99), p(a, k1*.99)], np.tile([np.sin((a+c)/2), .6, np.cos((a+c)/2)], (4, 1)), [(0, 0), (2, 0), (1, 5), (0, 5)], [(0, 1, 2), (0, 2, 3)], OSL)
            else: slates(b, p(a, 0), p(c, 0), p(c, k1*.98), p(a, k1*.98), .0 if k1 > .85 else .12); b.beam(p(a, .0), p(a, .97), .15, .18, OWD)
        b.lathe([(4.1, 12.3), (4.7, 12.42), (4.7, 12.6), (4.0, 12.6)], OT, seg=20 if not b.lo else 8)
@mesh('cg_wing_l', low=-1.4, lm=170, rays=30, aod=4.)
def _(b):
    """北の城壁。大きく崩れ、角の塔も根もとしか残っていない"""
    b.ground = -1.5; b.tiny = .5 if b.lo else 0; H = 9.4; X0, X1 = -31, -12.4
    with b.at(0, 0, -.9):
        courses(b, -5, H+1.25, profile([(X0, 2.6), (-29, 3.4), (-26.6, 1.2), (-25, -1.4), (-23, -1.9), (-21.4, .6), (-20, 4.6), (-18.6, 7.2), (-17, H-.5), (-16, H), (X1, H)], 21, .42, merlon=[(-14.6, -13.4, 1.2)]), 1.5, holes=slits((-15.4,), 3.2, .36, 2.0), frame=0)
        b.box((-17.4, -.6, .65), (1.5, 8.8, 1.4), OS, r=.04 if not b.lo else 0, top=(1, .5), skip='y-'); [b.wall((p+q)/2, -.75, (q-p)/2, .85, 0, -6, h) for p, q, h in ((-21.2, X1, H), (X0, -26.6, 3))]
        if not b.lo: vine(b, -20, -1.6, -13.5, 7.5, 46, .06)
    tower_(b, -33.8, -2.0, 4.0, -5, [(0, 1.0), (.2, 2.4), (.4, 5.6), (.5, 7.8), (.6, 6.4), (.8, 2.8), (1, 1.0)], .95, a0=-.5, seed=9, holes=[(.5, 2.6, .4, 2.0, 'flat')])
    if not b.lo: b.on((-24.2, -2.1, 1.6), rubble_, 3.2, 20, 1.0); b.on((-23.6, -2.1, -4.2), rubble_, 3.0, 16, 1.0); b.on((-29.6, -2.1, 3.2), rubble_, 1.9, 9, .8)
@mesh('cg_hall', low=-1.4, lm=170, rays=30, aod=4.5)
def _(b):
    """屋根を失った大広間。破風の三つの窓から空が見える"""
    b.ground = -1.5; b.tiny = .5 if b.lo else 0; W = 8.6; Z = -20.; L = 25.
    with b.at(0, 0, Z):
        courses(b, -4, 28, profile([(-W, 7.4), (-7.2, 8.6), (-6.4, 12.2), (-5.0, 13.4), (-4.4, 17.0), (-2.6, 18.6), (-1.7, 23.2), (-.7, 25.0), (0, 27.2), (.9, 26.0), (W, 15.4)], 31, .34), 1.3, holes=[(-2.9, 5.2, 1.75, 9.2), (0, 5.2, 2.0, 12.2), (2.9, 5.2, 1.75, 9.2), (6.1, 6.8, 1.1, 4.4)], frame=.24)
        if not b.lo:
            for x, hh in ((-2.9, 9.2), (0, 12.2), (2.9, 9.2)): b.box((x, 5.2+hh*.42, -.6), (.13, hh*.84, .16), OT, r=.02); b.box((x, 5.2+hh*.40, -.6), (1.7, .11, .14), OT, r=.02)
            b.beam((.9, 26.2, -.65), (W+.4, 15.4, -.65), .36, 1.6, OT, r=.03); vine(b, 4.4, -2, 8.4, 12, 40, .06); vine(b, -8.4, -2, -4.6, 9, 30, .06)
        b.wall(0, -.65, W, .75, 0, -5, 16)
    for q in (-1, 1):                                             # 側壁
        with b.at(q*W, 0, Z-L/2, q*np.pi/2):
            s = lambda u: u*q; P = [(-12.4, 14.6), (-7, 14.6), (-6, 13.2), (0, 13.6), (3, 12.0), (6.4, 9.0), (9, 9.6), (12.4, 6.0)] if q > 0 else [(-12.4, 5.2), (-9, 8.2), (-5, 7.4), (-2, 11.8), (3, 13.9), (12.4, 14.4)]
            courses(b, -4, 15, profile(P, 33+q, .34), 1.2, holes=[(x, 3.4, 1.9, 7.2) for x in (-9.6, -4.8, 0, 4.8, 9.6) if np.interp(x, [p[0] for p in P], [p[1] for p in P]) > 11.2]+[(x, 3.4, 1.9, 3.0, 'flat') for x in (-9.6, -4.8, 0, 4.8, 9.6) if 7 < np.interp(x, [p[0] for p in P], [p[1] for p in P]) <= 11.2], frame=.2)
            for x in (-7.2, -2.4, 2.4, 7.2): b.box((x, 1.6, .6), (1.1, 11.2, 1.3), OS, r=.04 if not b.lo else 0, top=(1, .4), skip='y-')
            b.wall(0, -.6, 12.4, .7, 0, -5, 9)
    ribarch(b, 15.6, 9.0, 12.4, Z-7.4, .75); ribarch(b, 15.6, 9.0, 12.4, Z-14.4, .75, .0, .40); ribarch(b, 15.6, 9.0, 12.4, Z-14.4, .75, .86, 1.)
@mesh('cg_tower', low=-1.4, lm=260, rays=30, aod=4.5)
def _(b):
    """折れた高い塔。裂けめから螺旋の階段と、落ちた床の梁が見える"""
    b.ground = -1.5; b.tiny = .5 if b.lo else 0; r = 5.4; a0 = .46
    with b.at(-15.6, 0, -23.5):
        tower_(b, 0, 0, r, -4, [(0, 16.0), (.05, 17.5), (.10, 23.5), (.17, 25.6), (.24, 31.4), (.33, 33.2), (.40, 38.2), (.47, 41.6), (.54, 40.2), (.60, 35.0), (.68, 33.6), (.75, 28.4), (.83, 26.6), (.90, 20.6), (.96, 18.2), (1, 16.0)], 1.15, a0=a0, seed=13, jit=.42, merlon=[(.44, 1.3, 1.5)],
               holes=[(u, y, .95, 2.9) for u, y in ((.10, 5.4), (.90, 8.6), (.14, 14.6), (.86, 13.8), (.28, 20), (.72, 22), (.5, 27), (.40, 23), (.60, 29.5))], bands=(4.4, 12.6), vines=((.06, -1, 15, 44), (.9, -1, 9, 20)))
        ri = r-1.15
        if b.lo: b.lathe([(ri, 18.2), (0, 18.2)], OIN, seg=8); return
        for i in range(70):                                      # 階段
            a = a0+.35+i*.205; y = 8.0+i*.37; T = ((a-a0) % TAU)/TAU
            if y > 17.5+18*np.sin(T*np.pi)**1.2 or i % 17 == 11: continue
            b.on((0, y, 0, a), lambda b: b.box((0, 0, ri-1.05), (.98, .26, 2.1), OT, r=.02, jit=.015))
        for y, k in ((19.2, .62), (27.4, .42)):                    # 落ちた床
            for i in range(7): x = -3.6+i*1.2; w = np.sqrt(max(ri**2-x*x, .1)); b.beam((x, y, -w-.2), (x+b.u(-.1, .1), y+b.u(-.2, .05), -w+2*w*k*b.u(.75, 1.15)), .26, .32, OWD)
            b.prism([(ri*np.cos(t), ri*np.sin(t)) for t in np.linspace(np.pi, TAU, 9)]+[(ri*.7, 1.0), (.8, .4), (-1.0, 1.5), (-ri*.6, .6)], 0, .12, OWD.dim(1.15)) if False else [b.box((0, y+.22, -ri+.7+j*.42), (np.sqrt(max(ri**2-(ri-.7-j*.42)**2, .2))*2*b.u(.8, .98), .07, .38), OWD.dim(b.u(.9, 1.2)), r=0) for j in range(int(ri*2*k/.42))]
        b.beam((-1.2, 40.2, -4.4), (-2.2, 47.0, -4.7), .13, .13, OWD); b.on((-2.15, 46.6, -4.7, .35), lambda b: b.banner(1.1, 0, 2.2, 1.3, Paint(CLO, '#35507a', var=.05), 0, amp=.35))
@mesh('cg_keep', low=-1.4, lm=170, rays=30, aod=4.5)
def _(b):
    """四角い天守。屋根は二面だけ残る"""
    b.ground = -1.5; b.tiny = .5 if b.lo else 0; W = 10.6; H = 22.; X, Z = 17.6, -21.
    with b.at(X, 0, Z):
        for i, a in enumerate(np.arange(4)*np.pi/2):
            with b.at(0, 0, 0, a):
                with b.at(0, 0, W/2):
                    P = {0: [(-W/2, H), (2.2, H), (3.0, H-1.4), (4.4, H-3.6), (W/2, H-5.4)], 1: [(-W/2, H-5.4), (-3.4, H-4.2), (-2.2, H-1.2), (-1, H), (W/2, H)]}.get(i, [(-W/2, H), (W/2, H)]); hl = [(x, y, .95, 2.9) for x, y in (((-2.6, 13.6), (1.8, 13.6), (-.6, 6.2)) if i == 0 else ((-1.6, 13.6), (2.2, 8.4)))]; courses(b, -4, H, profile(P, 41+i, .3), 1.2, holes=hl, frame=.2)
                    if not b.lo: [b.box((q*(W/2-.4), (H-7)/2-2, .08), (.9, H-3, .2), OT, r=.02, skip='z- y-') for q in (-1, 1)]; [b.box((0, y, .10), (W+.3, .26, .34), OT, r=.03) for y in (4.6, 11.8)]
        b.wall(0, 0, W/2, W/2, 0, -5, H); T = H+9.4; c = W/2+.45; E = [(-c, H, c), (c, H, c), (c, H, -c), (-c, H, -c)]
        for i in (0, 1, 2, 3):
            p, q = E[i], E[(i+1) % 4]; top = (0, T, 0); m = lambda p, k: tuple(lerp(A(p), A(top), k))
            if i in (2, 3): b.lo and b.emit([p, q, top], np.tile(unit([(p[0]+q[0]), c, (p[2]+q[2])]), (3, 1)), [(0, 0), (6, 0), (3, 6)], [(0, 1, 2)], OSL) or (not b.lo and slates(b, p, q, m(q, .985), m(p, .985), .07))
            elif i == 0: (slates(b, p, tuple(lerp(A(p), A(q), .62)), m(tuple(lerp(A(p), A(q), .62)), .55), m(p, .72), .16) if not b.lo else b.quad(p, tuple(lerp(A(p), A(q), .6)), m(tuple(lerp(A(p), A(q), .6)), .5), m(p, .7), OSL, both=True))
            if not b.lo: [b.beam(tuple(lerp(A(p), A(q), k)), m(tuple(lerp(A(p), A(q), k)), 1-abs(k-.5)*.02 if k in (0,) else .985), .16, .2, OWD) for k in ((0, .2, .4, .6, .8) if not (i == 1) else (0, .22, .7, .85))]
        if not b.lo: b.on((W/2+1.8, -2.1, W/2+1.2), rubble_, 2.6, 16, 1.0); b.on((0, 0, W/2), vine, -4.6, -2, -.5, 10, 40, .06)
def _zq(z, d=0): return [0, 0, z]
def wayh(z): return -.0 if z < 19 else lerp(0., -7.05, np.clip((z-19)/23., 0, 1))
@mesh('cg_way', low=-7.8, lm=170, rays=34, aod=4.)
def _(b):
    """跳ね橋と、谷をのぼる石の道"""
    b.ground = -6.0; b.tiny = .4 if b.lo else 0; g = np.random.default_rng(4)
    if b.lo: b.box((0, -.12, 10.1), (4.6, .24, 10.6), OWD, r=0)
    else:
        z = 4.75
        while z < 15.3: w = g.uniform(.34, .50); b.box((g.uniform(-.05, .05), -.06+g.uniform(-.015, .015), z+w/2), (4.7+g.uniform(-.12, .12), .12, w-.035), OWD.dim(g.uniform(.85, 1.25)), r=.012, skip='y-'); z += w
        for x in (-1.9, 0, 1.9): b.box((x, -.30, 10.05), (.26, .34, 10.8), OWD.dim(.8), r=.02)
        for z_ in (6.2, 10, 14): b.box((0, .015, z_), (4.72, .03, .12), IRON, r=0); [b.ball((q*2.1, .04, z_), .06, IRON, sub=1) for q in (-1, 1)]
    chain(b, (2.75, 7.9, 1.0), (2.2, .12, 14.4), .55); chain(b, (-2.75, 7.9, 1.0), (-3.0, 1.6, 1.35), .0); chain(b, (-2.2, .10, 14.4), (-2.7, .06, 11.6), -.02); not b.lo and [b.box((q*2.75, 7.95, 1.0), (.5, .5, .5), IRON, r=.04) for q in (-1, 1)]
    b.floor(0, 10., 2.45, 5.6, 0); [b.wall(q*2.42, 9.6, .10, 5.3, 0, -.6, 1.0) for q in (-1, 1)]
    Z = [15, 19, 22.8, 26.6, 30.4, 34.2, 38, 42]; W = 3.2                                  # 石の道
    for i in range(len(Z)-1):
        a, c = Z[i], Z[i+1]; ya, yc = wayh(a), wayh(c); b.quad((-W, ya, a), (-W, yc, c), (W, yc, c), (W, ya, a), OT.dim(.82), n=(2, 2) if not b.lo else (1, 1)); [b.quad(*[(q*(W+k), y, z) for y, z, k in ((-10, a, .5), (-10, c, .5), (yc, c, 0), (ya, a, 0))][::q], OS, n=(1, 2) if not b.lo else (1, 1)) for q in (1, -1)] if True else None
        b.floor(0, (a+c)/2, W, (c-a)/2+.02, ya, yc)
        if not b.lo: [b.box((0, lerp(ya, yc, k)+.03, lerp(a, c, k)), (W*2-.5, .12, .26), OT, r=.02, jit=.01) for k in (0, .5)]
    b.quad((-W-.5, -10, 15), (W+.5, -10, 15), (W, 0, 15), (-W, 0, 15), OS) ; b.quad((W+.5, -10, 15), (-W-.5, -10, 15), (-W, 0, 15), (W, 0, 15), OS)
    if not b.lo:                                                    # 敷石の目
        for i in range(34):
            z0 = 15.2+i*.78; z1 = z0+.74; n = 6; o = (i % 2)*.4
            for j in range(n+1):
                x0 = max(-W+.42, -W+.42+(j-.5+o)*1.02); x1 = min(W-.42, x0+.98)
                if x1-x0 < .25 or g.uniform() < .10: continue
                e = .05+g.uniform(0, .03); b.quad((x0, wayh(z0)+e, z0), (x0, wayh(z1)+e, z1), (x1, wayh(z1)+e, z1), (x1, wayh(z0)+e, z0), OT.dim(g.uniform(.78, 1.05)))
    for q, P in ((1, [(15, 1.0), (20, 1.0), (21, .3), (22.5, -.6), (24, .9), (31, .95), (32, .2), (33.5, .85), (41, .9)]), (-1, [(15, 1.0), (27, .95), (28, .1), (31.5, -.5), (33, .8), (41, .9)])):
        X = A([p[0] for p in P]); Hh = A([p[1] for p in P]); xs = np.arange(15, 41.01, 1.04 if not b.lo else 5.2)
        for u, v in zip(xs[:-1], xs[1:]):
            h = float(np.interp((u+v)/2, X, Hh))
            if h < .15: continue
            y = wayh((u+v)/2); s = (wayh(v)-wayh(u))/(v-u); h_ = h if h > .7 else h*.7
            b.box((q*(W-.22), y+h_/2-.2, (u+v)/2), (.46, h_+.4, v-u+.01), OS, r=0 if b.lo else .02, skip='y-', rot=rx(-np.arctan(s))); not b.lo and h > .7 and b.box((q*(W-.22), y+h_+.05, (u+v)/2), (.60, .15, v-u-.02), OT, r=.03, rot=rx(-np.arctan(s)))
        b.wall(q*(W-.15), 28, .28, 13, 0, -10, 1.1) if False else [b.wall(q*(W-.2), (u+v)/2, .26, (v-u)/2+.05, 0, wayh(v)-3, wayh(u)+1.0) for u, v in zip(Z[:-1], Z[1:])]
@mesh('cg_knight', rays=30, aod=2.)
def _(b): statue_knight(b, OT, 1.5)
@mesh('cg_stump', rays=30, aod=2.)
def _(b):
    """台座から折れて倒れた像"""
    b.lathe([(1.15, -.4), (1.15, .25), (.95, .38), (.92, 1.3), (1.08, 1.42), (1.08, 1.5)], OT, seg=8, sharp=30, start=np.pi/8); b.lathe([(1.08, 1.5), (0, 1.5)], OSR, seg=8, start=np.pi/8); [b.box((q*.22, 1.72, .05), (.24, .5, .34), OT, r=.05, top=(.7, .7)) for q in (-1, 1)]; b.post(0, 0, 1.1, -1, 1.6)
    b.lathe([(.0, 0), (.30, .05), (.36, .5), (.40, 1.0), (.30, 1.35), (.12, 1.5), (.0, 1.5)], OT, seg=9, c=(0, 0, 0)) if False else None; not b.lo and b.on((1.9, -.1, .9), rubble_, .9, 6, .6, OT)
@mesh('cg_rubble', rays=26, aod=1.6)
def _(b): rubble_(b, 1.9, 12 if not b.lo else 5, .85); b.post(0, 0, 1.2, -1, .7)
@mesh('cg_block', rays=26, aod=1.6)
def _(b):
    """落ちた壁のかたまり"""
    with b.at(0, -.3, 0, .2, .22, .30): courses(b, 0, 2.6, profile([(-1.7, 1.2), (-.9, 2.3), (.4, 2.5), (1.2, 1.6), (1.7, .8)], 3, .3), 1.1, h=.5)
    b.post(0, 0, 1.4, -1, 1.8)
@mesh('cg_heath', rays=22, aod=1.)
def _(b):
    """ヒースのひとむら(半径 1.7m)"""
    g = np.random.default_rng(8)
    for i in range(8 if not b.lo else 4): a = i*2.4; q = 1.5*np.sqrt((i+.3)/8); heatherbush(b, q*np.cos(a), .05, q*np.sin(a), g.uniform(.38, .62)*(1 if not b.lo else 1.5), ['#b57ab5', '#c48bc0', '#9d6bb0'][i % 3])
@mesh('cg_heath2', rays=22, aod=1.)
def _(b):
    g = np.random.default_rng(9)
    for i in range(5 if not b.lo else 3): a = i*2.4+1; q = 1.2*np.sqrt((i+.3)/5); heatherbush(b, q*np.cos(a), .05, q*np.sin(a), g.uniform(.34, .55)*(1 if not b.lo else 1.5), ['#c993c4', '#d9b3d6', '#b57ab5'][i % 3])
    if not b.lo: drygrass(b, [(g.uniform(-1.4, 1.4), 0, g.uniform(-1.4, 1.4)) for _ in range(5)])
