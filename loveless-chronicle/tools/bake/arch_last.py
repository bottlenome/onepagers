"""最後の街: 灰白の石の柱廊、薄紫の浅い寄棟、蝋燭の窓。半分は「書きかけ」――輪郭の線だけの白い家"""
from arch_shop import *
from arch_house import *
from arch_mark import *
from arch_ink import *
from arch_port import cornice
from arch_site import mesh
from arch_hall import curve, opening, candles
S_ = Paint(STN, '#85807a', slot=1, var=.03, hue=.010, us=.40, dirt=.5); SP = Paint(PLA, '#8b867f', slot=1, var=.02, us=.5, dirt=.45); TL = Paint(ROC, '#ddd5c6', var=.04, hue=.012, us=.6, dirt=.25); TLD = TL.dim(.80)
P_L = {1: '#d6cabb', 2: '#8b7084', 3: '#5f5560', 4: '#8f7cb0'}; SHG_ = Paint(WOOD, '#6f7f80', var=.06, us=1.3); SHV = Paint(WOOD, '#7c6a86', var=.06, us=1.3); DW = Paint(WOOD, '#5d4a50', var=.08); BRZ = Paint(MET, '#9a7a48', gloss=.75, var=.05)
BLK = Paint(PLA, '#ffffff', slot=15, var=0, us=.3); INKL = Paint(NON, '#5a5274', var=0); INKF = Paint(NON, '#9a93b0', var=0)
FLS = ['#f4efe4', '#b79adf']

# ---------- 部品 ----------
def arcs(b, L, H, Q, t, wall, stone, kind='round', base=True, solid=True, y=0.):
    """弧の口が並ぶ壁(局所 x に沿い、外面は z=+t/2)。Q=[(x, 幅, 高さ)]。当たりは柱の所だけ"""
    Q = sorted(Q); ho = [(x-w/2, 0, x+w/2, h) for x, w, h in Q]; E = [-L/2]+[v for x, w, h in Q for v in (x-w/2, x+w/2)]+[L/2]; pier = [((E[i]+E[i+1])/2, (E[i+1]-E[i])/2) for i in range(0, len(E), 2) if E[i+1]-E[i] > .02]
    if b.far:                                                    # 遠景: 平らな壁に、暗い弧の形だけ
        with b.at(0, y, t/2): b.quad((-L/2, 0, 0), (L/2, 0, 0), (L/2, H, 0), (-L/2, H, 0), wall); [b.prism(np.concatenate([[(x-w/2, 0)], curve(w, h, 'round', 2)+[x, 0], [(x+w/2, 0)]])[::-1] if curve(w, h, 'round', 2)[0, 0] < 0 else np.concatenate([[(x+w/2, 0)], curve(w, h, 'round', 2)+[x, 0], [(x-w/2, 0)]]), .0, .03, wall.dim(.42), r=0) for x, w, h in Q]
        return
    for q in (-1, 1): b.quad(*[(q*L/2, y+v, u*q) for u, v in ((t/2, 0), (-t/2, 0), (-t/2, H), (t/2, H))], wall)          # 両端の小口
    for sd in (0, 1):
        with b.at(0, y, 0, sd*np.pi):
            with b.at(0, 0, t/2):
                q = [(x if sd == 0 else -x, w, h) for x, w, h in Q]; b.panel(L, H, [(x-w/2, 0, x+w/2, h) for x, w, h in q], wall, y0=0, step=1.7, depth=0)
                for x, w, h in q: opening(b, x, 0, w, h, t if sd == 0 else 0, wall, stone, kind, frame=0 if b.lo else .19, proud=.06, n=3 if b.lo else 6)
    for x, hx in pier:
        if solid: b.wall(x, 0, hx+.04, t/2+.06, 0, y-1, y+H)
        if b.lo or not base: continue
        b.box((x, y+.15, 0), (hx*2+.16, .52, t+.20), stone, r=.03, skip='y-'); hs = min(h-w/2 for _, w, h in Q)-.06; b.box((x, y+hs, 0), (hx*2+.14, .16, t+.18), stone, r=.03)
def shutwin(x, w=.86, h=1.75, y=.62, sh=SHG_, **k): return win(x, w, h, y=y, arch=False, shutters=sh, cross=(1, 3), surround=TL, **k)
def ink(b, p, q, over=.32, w=.036, paint=INKL):
    """少し行きすぎる下書きの線"""
    if b.far:
        if paint is INKF or np.linalg.norm(A(q)-A(p)) < 3: return
        w = .085
    elif not b.lo: w *= .68
    p, q = A(p), A(q); d = unit(q-p); b.thin = True; b.beam(p-d*over*b.u(.3, 1), q+d*over*b.u(.3, 1), w, w, paint, r=0); b.thin = False
def inkbox(b, W, D, y0, y1, cz=0., over=.4, dbl=True):
    e = .03; X, Z = W/2+e, D/2+e
    for x in (-X, X):
        for z in (-Z, Z): ink(b, (x, y0, cz+z), (x, y1, cz+z), over)
    for y in (y0+.02, y1):
        for s in (-1, 1): ink(b, (-X, y, cz+s*Z), (X, y, cz+s*Z), over); ink(b, (s*X, y, cz-Z), (s*X, y, cz+Z), over)
    if dbl and not b.lo:
        for s in (-1, 1): ink(b, (s*X, y0, cz+Z), (s*X+b.u(-.14, .14), y1, cz+Z), over*1.6, .020, INKF)
        ink(b, (-X, y1-.10, cz+Z), (X, y1+.12, cz+Z), over*2.2, .020, INKF)
def hiproof(b, W, D, y, h, hip, ox=.5, oz=.5, paint=None, z=0., ridge='x'):
    with b.at(0, 0, z, 0 if ridge == 'x' else np.pi/2): b.gable(*((W, D) if ridge == 'x' else (D, W)), y, h, ox=ox, oz=oz, kind='tile', paint=paint, hip=hip, rafters=False, tw=.54, te=.54, trim=DW, moss=0)
def plainroof(b, W, D, y, h, hip, o=.5, ridge='x', draw=.35):
    """線だけの屋根。面は白、軒に近い数段だけ瓦の線がある"""
    a = 0 if ridge == 'x' else np.pi/2; L, S = (W, D) if ridge == 'x' else (D, W); X, Z = L/2+o, S/2+o; k = h/(S/2); ye = y-o*k; yr = y+h; R = max(.05, X-hip-o)
    with b.at(yaw=a):
        for q in (-1, 1): b.quad((-X*q, ye, Z*q), (X*q, ye, Z*q), (R*q, yr, 0), (-R*q, yr, 0), BLK, n=(4, 3)); b.quad((X*q, ye, Z*q), (X*q, ye, -Z*q), (R*q, yr, 0), (R*q, yr, 0), BLK, n=(2, 2))
        b.quad((-X, ye-.02, -Z), (X, ye-.02, -Z), (X, ye-.02, Z), (-X, ye-.02, Z), BLK.dim(.8)); b.box((0, ye-.06, 0), (2*X, .10, 2*Z), BLK, r=0, skip='y+ y-')
        for s in (-1, 1):
            ink(b, (-X, ye+.02, s*Z), (X, ye+.02, s*Z), .5); ink(b, (s*X, ye+.02, -Z), (s*X, ye+.02, Z), .5)
            for q in (-1, 1): ink(b, (s*X, ye+.02, q*Z), (s*R, yr+.02, 0), .45)
        ink(b, (-R, yr+.02, 0), (R, yr+.02, 0), .9)
        if not b.lo and draw:
            for q in (-1, 1):
                for i in range(1, 5):
                    t = i*.11; w = X-(X-R)*t; x1 = lerp(-w, w, b.u(draw*.7, draw*1.5)); y_ = ye+(yr-ye)*t+.03; z_ = Z*(1-t); ink(b, (-w*q, y_, q*z_), (x1*q, y_, q*z_), 0, .024, INKF); m = int((x1+w)/.52)
                    for j in range(m): x = -w+.26+(j+.5*(i % 2))*.52; b.u() < .86 and ink(b, (x*q, y_, q*z_), (x*q, y_-(yr-ye)*.10, q*(z_+Z*.10)), 0, .018, INKF)
def lhouse(b, W, D, n, hs, front, ups, rh=2.4, hip=2.4, ridge='x', base=.24, dep=2.3, aw=.78, back=True, kind='round', shop=None, solid=True):
    """一階が柱廊の家。front: 廊の奥の壁の開口、ups[(階, 面)]: 二階から上の開口。軒の高さを返す"""
    F = D/2; h0 = hs[0]; t = .54; P = W/n; Q = [(-W/2+P*(i+.5), P-aw, h0-.55) for i in range(n)]; zb = F-dep
    b.box((0, base-.75, F-dep/2+.12), (W+.35, 1.5, dep+.55), TL, r=.04, skip='y-'); b.floor(0, F-dep/2+.12, W/2+.17, dep/2+.27, base)
    with b.at(0, 0, F-t/2): arcs(b, W, h0, Q, t, S_, TL, kind, y=base, solid=solid)
    with b.at(0, 0, -dep/2):                                     # 奥の部屋
        y, _, _ = block(b, W, D-dep, [h0], {(0, 'f'): front if not b.far else (), **{(0, s): ups.get((0, s), ()) for s in 'lrb'}}, base=base, style='none', corners=False, wall=SP, low=SP, frame=DW, solid=False)
    if solid: b.wall(0, -dep/2, W/2, (D-dep)/2, 0, -1.4, base+h0)
    for s in (-1, 1):                                            # 廊の両端も弧で抜ける
        with b.at(s*(W/2-.21), 0, F-dep/2-.14, s*np.pi/2): arcs(b, dep-.26, h0, [(0, dep-.95, h0-.75)], .40, S_, TL, kind, y=base, base=False, solid=False)
    if not b.far: b.quad((-W/2, base+h0-.06, zb), (W/2, base+h0-.06, zb), (W/2, base+h0-.06, F), (-W/2, base+h0-.06, F), DW.dim(.75), n=(3, 1), var=0)
    if not b.lo: [b.box((lerp(-W/2+.3, W/2-.3, i/(n*2)), base+h0-.15, F-dep/2), (.14, .18, dep-.3), DW, r=.015, skip='y+ z- z+') for i in range(n*2+1)]
    if len(hs) > 1: y, _, _ = block(b, W, D, hs[1:], {(i-1, s): v for (i, s), v in ups.items() if i > 0}, y=base+h0, style='none', corners=False, wall=S_, frame=TL, solid=False, plinth=False)
    if solid: b.wall(0, 0, W/2, D/2, 0, base+h0-.15, y)
    yy = base
    for i, h in enumerate(hs): yy += h; cornice(b, W, D, yy-(.04 if i == len(hs)-1 else 0), *((.26, .18) if i == len(hs)-1 else (.17, .10)))
    if not b.lo: b.quoins(W, D, base+h0+.1, y-.1, paint=TL, h=.55)
    if rh: hiproof(b, W, D, y+.05, rh, hip, ridge=ridge)
    if solid and rh: b.wall(0, 0, W/2*.7, D/2*.7, 0, y, y+rh*.7)
    return y
def blankhouse(b, W, D, n, hs, rh=2.4, hip=2.4, ridge='x', dep=2.3, aw=.78, wins=(), base=.24, roof=True):
    """書きかけの家。のっぺりした白い壁に、輪郭の線。wins: 途中まで引かれた窓 [(x, y, w, h, 進み 0..1)]"""
    F = D/2; h0 = hs[0]; H = sum(hs); t = .54; P = W/n if n else W; y1 = base+H
    b.box((0, base-.75, 0), (W+.35, 1.5, D+.3), BLK, r=0, skip='y-'); b.box((0, base+h0+(H-h0)/2, 0), (W, H-h0, D), BLK, r=0, skip='y-') if H > h0 else None
    if n:
        Q = [(-W/2+P*(i+.5), P-aw, h0-.55) for i in range(n)]; b.floor(0, F-dep/2+.12, W/2+.17, dep/2+.1, base); b.box((0, base+h0/2, -dep/2), (W, h0, D-dep), BLK, r=0, skip='y- y+'); b.wall(0, -dep/2, W/2, (D-dep)/2, 0, -1.4, base+h0)
        with b.at(0, 0, F-t/2): arcs(b, W, h0, Q, t, BLK, BLK, y=base, base=False)
        b.quad((-W/2, base+h0-.02, F-dep), (W/2, base+h0-.02, F-dep), (W/2, base+h0-.02, F), (-W/2, base+h0-.02, F), BLK.dim(.7), n=(3, 1))
        for x, w, h in Q:
            C = curve(w, h, 'round', 6); C = np.concatenate([[(-w/2, 0)], C, [(w/2, 0)]]); [b.beam((x+p[0], base+p[1], F+.02), (x+q[0], base+q[1], F+.02), .036, .036, INKL, r=0) for p, q in zip(C[:-1], C[1:]) if np.hypot(*(q-p)) > .02 and not b.lo]
    else: b.box((0, base+h0/2, 0), (W, h0, D), BLK, r=0, skip='y- y+'); b.wall(0, 0, W/2, D/2, 0, -1.4, base+h0)
    b.wall(0, 0, W/2, D/2, 0, base+h0-.15, y1); inkbox(b, W, D, base, y1)
    if len(hs) > 1: ink(b, (-W/2, base+h0, F+.03), (W/2, base+h0, F+.03), .5)
    if not b.lo:
        for x, y, w, h, k in wins:                               # 途中まで
            L = [((x-w/2, y), (x-w/2, y+h)), ((x-w/2, y+h), (x+w/2, y+h)), ((x+w/2, y+h), (x+w/2, y)), ((x+w/2, y), (x-w/2, y)), ((x, y+h), (x, y)), ((x-w/2, y+h*.5), (x+w/2, y+h*.5))]
            for i, (p, q) in enumerate(L): i < k*6 and ink(b, (*p, F+.03), (*q, F+.03), .16, .030)
        ink(b, (-W/2-1.4, base+h0+1.0, F+.05), (W/2+1.0, base+h0+1.05, F+.05), 0, .016, INKF); ink(b, (.1, base, F+.05), (.1, y1+.8, F+.05), 0, .016, INKF)
    if roof: plainroof(b, W, D, y1+.02, rh, hip, ridge=ridge); b.wall(0, 0, W/2*.7, D/2*.7, 0, y1, y1+rh*.7)
    return y1
def undraw(b, f):
    """作った形の一部を「まだ描かれていない」白にもどす。f(中心の点)→真の所が白い"""
    out = []
    for P, N, C, M, U, F, E in b.buf:
        k = f(P[F].mean(1));
        for sel, white in ((~k, False), (k, True)):
            G_ = F[sel]
            if not len(G_): continue
            u, inv = np.unique(G_, return_inverse=True); C2, M2 = C[u].copy(), M[u].copy()
            if white: C2[:] = 1.; M2[:, 0] = PLA; M2[:, 1:3] = 0; M2[:, 3] = 15
            out.append((P[u], N[u], C2, M2, U[u], inv.reshape(G_.shape), E[u]))
    b.buf[:] = out; b.leaf[:] = [l for l in b.leaf if not f(A(l[0]).mean(0)[None])[0]]
def ledge(b, x, z, y, n=4, r=.16, light=True): b.on((x, y, z), candles, n, r, 0., .16); light and b.light(x, y+.35, z, '#ffb765', 1.1, 6, 1)
def candlestand(b, h=1.35):
    b.lathe([(.20, 0), (.18, .04), (.05, .10), (.03, .3), (.03, h-.1), (.16, h-.03), (.19, h), (0, h)], IRON, seg=8); candles(b, 5, .13, h, .14)

W1 = dict(H=11, wob=.03, flare=.02, w=9, sag=.07, eave=7)
# ---------- 家 ----------
@mesh('ls_house_a', pal=P_L, warp=W1, rays=38, aod=3.)
def _(b): houseA(b)
def houseA(b):
    y = lhouse(b, 9.6, 8.2, 3, [3.75, 3.1], [door(-2.9, 1.2, 2.4, arch=True, stone=TL, paint=DW, step=False), win(0, 1.3, 1.6, y=.9, cross=(1, 2), surround=TL, lit=True), win(3.0, 1.1, 1.6, y=.9, cross=(1, 2), surround=TL)],
        {(1, 'f'): [shutwin(x, sh=SHG_, box=FLS if i == 1 else None, lit=i != 2) for i, x in enumerate((-3.5, -1.2, 1.2, 3.5))], (1, 'l'): [shutwin(0)], (1, 'r'): [shutwin(-1.5), shutwin(1.5)], (0, 'b'): [win(-2, .9, 1.2), win(2, .9, 1.2)], (1, 'b'): [win(-2, .9, 1.3), win(2, .9, 1.3)]}, 2.5, 2.8)
    b.chimney(-2.9, -1.6, y+.9, y+3.0, .62, .62, paint=S_); b.on((3.2, .24, 2.6), candlestand); b.light(3.2, 1.9, 2.6, '#ffb765', 1.4, 8, 1); b.on((.2, .24, 2.15), bench, 1.6, .4, .42, False, DW)
@mesh('ls_house_b', pal={**P_L, 1: '#cfc4c0', 2: '#7f6b86'}, warp=dict(H=14, wob=.03, flare=.02, w=6, sag=.05, eave=9), rays=38, aod=3.)
def _(b):
    """細長い三階。屋上に小さな望楼"""
    W, D = 6.6, 8.0; y = lhouse(b, W, D, 2, [3.7, 2.9, 2.6], [door(1.5, 1.15, 2.35, arch=True, stone=TL, paint=SHV, step=False), win(-1.4, 1.2, 1.5, y=.9, cross=(1, 2), surround=TL, lit=True)],
        {(1, 'f'): [shutwin(-1.7, sh=SHV, lit=True), gap(1.45, 1.1, 2.2, .1)], (2, 'f'): [shutwin(-1.7, .8, 1.4, .6, SHV), shutwin(1.45, .8, 1.4, .6, SHV, lit=True)], (1, 'l'): [shutwin(.5, sh=SHV)], (2, 'r'): [shutwin(-.5, .8, 1.4, .6, SHV)], (0, 'b'): [win(0, .9, 1.2)], (2, 'b'): [win(0, .9, 1.2)]}, 1.9, 2.3)
    with b.at(0, 0, D/2):                                         # 露台の戸
        b.quad((.9, 4.04, -.12), (2.0, 4.04, -.12), (2.0, 6.24, -.12), (.9, 6.24, -.12), GLASS); [b.box((v, 5.14, -.06), (.06, 2.2, .06), SHV, r=.01) for v in (.94, 1.45, 1.96)]; b.box((1.45, 3.98, .42), (1.9, .16, .95), TL, r=.03); [b.on((q, 3.9, .1), 'box', (0, -.12, .22), (.16, .3, .5), TL, r=.03) for q in (.75, 2.15)]
        if not b.lo: balustrade(b, (.55, 4.06, .80), (2.35, 4.06, .80), TL, .85); ledge(b, 1.0, .5, 4.07, 3)
    with b.at(0, y+1.0, -.6): b.box((0, .8, 0), (3.0, 2.4, 3.0), SP, r=0, skip='y- y+'); [b.on((0, 0, 0, a), lambda b: [lancet(b, q*.66, .85, .62, 1.0, TL, z=1.5, em=.9, sill=False, mull=False) for q in (-1, 1)]) for a in np.arange(4)*np.pi/2]; hiproof(b, 3.0, 3.0, 2.0, 1.15, 1.7, .35, .35)
@mesh('ls_house_c', pal={**P_L, 1: '#dccfb8', 2: '#8f6f74'}, warp=dict(H=11, wob=.03, flare=.02, w=13, sag=.10, eave=7.5), rays=38, aod=3.)
def _(b): houseC(b)
def houseC(b):
    """間口の広い館。まん中に小さな破風と、針のない時計"""
    W, D = 12.8, 8.4; y = lhouse(b, W, D, 4, [3.8, 3.2], [win(-4.7, 1.2, 1.6, y=.9, cross=(1, 2), surround=TL), door(-1.6, 1.4, 2.55, arch=True, stone=TL, paint=SHG_, step=False), win(1.6, 1.2, 1.6, y=.9, cross=(1, 2), surround=TL, lit=True), win(4.7, 1.2, 1.6, y=.9, cross=(1, 2), surround=TL, lit=True)],
        {(1, 'f'): [shutwin(x, lit=i in (1, 4)) for i, x in enumerate((-5.2, -3.2, 3.2, 5.2))]+[win(x, .8, 2.0, y=.4, cross=(1, 3), surround=TL, lit=True) for x in (-1.1, 0, 1.1)], (1, 'l'): [shutwin(-1.4), shutwin(1.4)], (1, 'r'): [shutwin(-1.4), shutwin(1.4)], (0, 'b'): [win(-3.5, .9, 1.2), win(0, .9, 1.2), win(3.5, .9, 1.2)], (1, 'b'): [win(-3.5, .9, 1.3), win(3.5, .9, 1.3)]}, 2.5, 3.2)
    with b.at(0, 0, D/2):
        b.prism([(-2.3, y-.1), (2.3, y-.1), (2.3, y+.7), (0, y+2.5), (-2.3, y+.7)], -.5, .16, S_, back=True); [b.beam((q*2.45, y+.62, -.15), (0, y+2.62, -.15), .30, .20, TL, r=.03) for q in (-1, 1)]; b.on((0, y+.98, .17), noclock, .62)
        b.box((0, 4.02, .45), (4.2, .18, 1.0), TL, r=.03); [b.box((q, 3.82, .30), (.2, .3, .55), TL, r=.03) for q in (-1.8, -.6, .6, 1.8)]; not b.lo and (balustrade(b, (-2.0, 4.1, .82), (2.0, 4.1, .82), TL, .85), ledge(b, -1.6, .5, 4.12, 3), ledge(b, 1.55, .5, 4.12, 4, light=False))
    b.chimney(-4.6, -1.8, y+.9, y+3.1, .7, .7, paint=S_); b.chimney(4.4, -1.8, y+.9, y+2.9, .7, .7, paint=S_); b.on((4.6, .24, 2.4), bench, 1.7, .4, .42, False, DW); b.on((-3.1, .24, 2.7), candlestand); b.light(-3.1, 1.9, 2.7, '#ffb765', 1.4, 8, 1)
def noclock(b, r=.6):
    """針のない時計"""
    b.lathe([(r+.12, 0), (r+.12, .10), (r, .12), (r, .06), (0, .06)], TL, seg=20 if not b.lo else 10, sharp=30) if False else b.on((0, 0, 0, 0, np.pi/2), lambda b: b.lathe([(r+.13, -.05), (r+.13, .10), (r+.02, .13), (r, .07), (0, .07)], TL, seg=20 if not b.lo else 10, sharp=30))
    b.on((0, 0, .075, 0, np.pi/2), lambda b: b.lathe([(r*.97, .0), (r*.97, .012), (0, .012)], Paint(PLA, '#f2ead9', var=0), seg=20 if not b.lo else 10));
    if not b.lo: [b.on((0, 0, .095, 0, 0, a), 'box', (0, r*.80, 0), (.035 if i % 3 else .06, r*.18, .012), INK, r=0) for i, a in enumerate(np.arange(12)/12*TAU)]; b.ball((0, 0, .10), .04, BRZ, sub=1)
@mesh('ls_house_d', pal={**P_L, 1: '#d8cdc6', 2: '#806a80'}, warp=dict(H=8, wob=.04, flare=.03, w=8, sag=.08, eave=4), rays=38, aod=3.)
def _(b):
    """平屋に近い小さな家。前庭に向いた二つの弧"""
    W, D = 7.4, 7.0; y = lhouse(b, W, D, 2, [3.5, 1.5], [door(-1.8, 1.15, 2.35, arch=True, stone=TL, paint=SHV, step=False), win(1.7, 1.3, 1.5, y=.9, cross=(1, 2), surround=TL, lit=True)], {(1, 'f'): [win(x, .8, .8, y=.35, cross=(1, 1), surround=TL, lit=x > 0) for x in (-2.4, 0, 2.4)], (1, 'l'): [win(0, .8, .8, y=.35)], (0, 'r'): [win(-1, .9, 1.3)], (0, 'b'): [win(0, .9, 1.2)]}, 2.2, 2.4)
    b.chimney(2.2, -1.2, y+.8, y+2.7, .6, .6, paint=S_); b.on((3.0, .24, 2.2), pot, .24, .42, CLAY, '#f4efe4'); b.on((-.2, .24, 1.9), candlestand, 1.2); b.light(-.2, 1.7, 1.9, '#ffb765', 1.3, 7, 1)
@mesh('ls_half_a', pal=P_L, warp=W1, rays=38, aod=3.)
def _(b):
    """右半分がまだ描かれていない家"""
    houseA(b); w = lambda P: P[:, 0] > .5+.9*np.sin(P[:, 1]*1.1)+.5*np.sin(P[:, 1]*2.7+1)+.4*np.sin(P[:, 2]*1.7); undraw(b, w); edge_ink(b, 9.6, 8.2, 7.1, 1)
@mesh('ls_half_c', pal={**P_L, 1: '#dccfb8', 2: '#8f6f74'}, warp=dict(H=11, wob=.03, flare=.02, w=13, sag=.10, eave=7.5), rays=38, aod=3.)
def _(b):
    """上から消えかけている館"""
    houseC(b); w = lambda P: P[:, 1] > 4.6-P[:, 0]*.42+.7*np.sin(P[:, 0]*1.3)+.35*np.sin(P[:, 0]*3.1+P[:, 2]); undraw(b, w); edge_ink(b, 12.8, 8.4, 7.25, 1)
def edge_ink(b, W, D, y, s):
    X, Z = W/2+.24, D/2+.24
    if b.far: return
    ink(b, (s*(X-.2), .3, Z-.2), (s*(X-.2), y+.3, Z-.2), .7); ink(b, (0, y+.02, Z), (s*X, y+.02, Z), .8); ink(b, (s*X, y+.02, Z), (s*X, y+.02, -Z), .8); ink(b, (s*(X-.2), .3, -Z+.2), (s*(X-.2), y+.3, -Z+.2), .7)
@mesh('ls_blank_a', pal=P_L, warp=W1, rays=36, aod=3.)
def _(b): blankhouse(b, 9.6, 8.2, 3, [3.75, 3.1], 2.5, 2.8, wins=[(-3.4, 4.7, .9, 1.7, 1.), (-1.1, 4.7, .9, 1.7, .7), (1.2, 4.7, .9, 1.7, .35)])
@mesh('ls_blank_b', pal=P_L, warp=dict(H=14, wob=.03, flare=.02, w=6, sag=.05, eave=9), rays=36, aod=3.)
def _(b): blankhouse(b, 6.6, 7.6, 2, [3.7, 2.9, 2.6], 2.0, 2.3, wins=[(-1.7, 4.6, .85, 1.7, 1.), (1.5, 4.6, .85, 1.7, .5), (-1.7, 7.5, .8, 1.4, .35)])
@mesh('ls_blank_c', pal=P_L, warp=dict(H=9, wob=.03, flare=.02, w=11, sag=.08, eave=6), rays=36, aod=3.)
def _(b): blankhouse(b, 11.4, 7.8, 0, [3.4, 2.9], 2.4, 3.0, wins=[(-3.6, 1.2, 1.1, 1.6, .5), (3.2, 4.2, .9, 1.7, .7)])
@mesh('ls_blank_d', pal=P_L, warp=dict(H=8, wob=.03, flare=.02, w=7, sag=.06, eave=4), rays=36, aod=3.)
def _(b):
    """屋根もまだない、箱のままの家"""
    y = blankhouse(b, 7.4, 6.8, 2, [3.5, 1.4], 2.2, 2.4, roof=False, wins=[(-2.2, 4.2, .8, .8, 1.)]); [ink(b, (sx*3.7, y, sz*3.4), (sx*1.2, y+2.2, 0), .6) for sx in (-1, 1) for sz in (-1, 1)]; ink(b, (-1.2, y+2.2, 0), (1.2, y+2.2, 0), 1.)
# ---------- 宿と店 ----------
@mesh('ls_inn', pal={**P_L, 1: '#dfd2ba', 2: '#8a6a78', 4: '#8f7cb0'}, warp=dict(H=12, wob=.03, flare=.02, w=13, sag=.10, eave=9), rays=40, aod=3.)
def _(b):
    """ハンナの宿。廊の奥に開いた帳場、二階は露台、窓はどれも灯っている"""
    W, D = 13.2, 9.0; F = D/2; zb = F-2.6
    y = lhouse(b, W, D, 4, [3.9, 3.0, 2.0], [gap(-1.65, 3.0, 2.75), door(1.75, 1.3, 2.45, arch=True, stone=TL, paint=SHV, step=False, lit=True), win(5.0, 1.3, 1.6, y=.9, cross=(1, 2), surround=TL, lit=True), win(-5.0, 1.3, 1.6, y=.9, cross=(1, 2), surround=TL, lit=True)],
        {(1, 'f'): [shutwin(x, sh=SHV, lit=True, box=FLS if i in (0, 5) else None) for i, x in enumerate((-5.4, -3.2, -1.1, 1.1, 3.2, 5.4))], (2, 'f'): [win(x, .8, 1.0, y=.45, cross=(1, 2), surround=TL, lit=True) for x in (-5.4, -3.2, -1.1, 1.1, 3.2, 5.4)], (1, 'l'): [shutwin(-1.6, sh=SHV, lit=True), shutwin(1.6, sh=SHV, lit=True)], (1, 'r'): [shutwin(-1.6, sh=SHV, lit=True), shutwin(1.6, sh=SHV, lit=True)], (0, 'b'): [win(-3.5, .9, 1.2), win(3.5, .9, 1.2)], (1, 'b'): [win(-3.5, .9, 1.3), win(0, .9, 1.3), win(3.5, .9, 1.3)]}, 2.6, 3.4, dep=2.6, solid=False)
    with b.at(0, 0, zb):
        stall(b, -3.12, -.18, .24, 2.75, 2.0, goods=('mix', 'jar', 'potion'), wall=SP, front=[candle, books, candle], cz=.98, porch=True); b.on((-3.9, .24, .55), 'box', (0, .55, 0), (.75, 1.1, .5), DW, r=.03); b.on((-3.9, 1.34, .55), cloths, 3); b.on((3.4, .24, .35), bench, 1.7, .4, .42, True, DW); b.wall(3.4, .35, .85, .22, 0, 0, .7); b.wall(-3.9, .55, .4, .28, 0, 0, 1.3)
    with b.at(0, 0, F):
        b.on((3.3, 3.55, .30), 'sign', 'bed', .85); b.box((0, 4.10, .46), (W-1.6, .18, 1.05), TL, r=.03); [b.box((q, 3.88, .32), (.22, .32, .6), TL, r=.03) for q in np.linspace(-5.4, 5.4, 7)]
        if not b.lo: balustrade(b, (-W/2+1.0, 4.18, .84), (W/2-1.0, 4.18, .84), TL, .85); [ledge(b, x, .55, 4.2, 4, light=i % 2 == 0) for i, x in enumerate((-4.3, -1.9, .3, 2.4, 4.4))]
        for x in (-6.1, 6.1): b.on((x, .24, -.95), pot, .28, .5, CLAY, '#f4efe4')
        b.banner(-5.2, 3.95, .85, 1.7, CLOTH, .12, icon='moon', icol=GOLD)
    b.chimney(-4.8, -2.0, y+.9, y+3.2, .8, .8, paint=S_); b.chimney(5.0, -2.0, y+.9, y+3.0, .8, .8, paint=S_)
    solidbox(b, W, D-2.6, .24+3.9, -3.12, -.18, 2.0, zc=-1.3); b.wall(0, 0, W/2, D/2, 0, 4.0, y)
    P = W/4
    for i in range(5): b.wall(min(max(-W/2+P*i, -W/2+.2), W/2-.2), F-.27, .44, .33, 0, -1, 4)
def lshop(b, W, D, hs, sx, sign, goods, front, extra, sh, upw, warp_=None, cx=0., cw=2.9):
    """柱廊の店。まん中の広い弧の奥が売り場"""
    F = D/2; dep = 2.3; zb = F-dep; x0, x1 = cx-cw/2, cx+cw/2; o = [gap(cx, cw, 2.7)]; o += [door(x, 1.1, 2.35, arch=True, stone=TL, paint=sh, step=False) for x in (sx,)]
    y = lhouse(b, W, D, 2 if W < 7.4 else 3, hs, o, upw, 2.3, 2.5, solid=False)
    with b.at(0, 0, zb): stall(b, x0+.02, x1-.02, .24, 2.7, 2.0, goods=goods, wall=SP, front=front, cz=1.3, porch=True, hang=extra)
    n = 2 if W < 7.4 else 3; P = W/n
    for i in range(n+1): b.wall(min(max(-W/2+P*i, -W/2+.2), W/2-.2), F-.27, .43, .33, 0, -1, 4)
    solidbox(b, W, D-dep, .24+hs[0], x0+.02, x1-.02, 2.0, zc=-dep/2); b.wall(0, 0, W/2, D/2, 0, .1+hs[0], y); b.on((sx, 3.35, F+.26), 'sign', sign, .8); return y
@mesh('ls_weapon', pal={**P_L, 2: '#756678', 4: '#6d5a78'}, warp=W1, rays=40, aod=3.)
def _(b):
    def arms_(b, x0, x1, yt, dep):
        for i, x in enumerate(np.linspace(x0+.4, x1-.4, 5)): b.on((x, 1.55+.1*(i % 2), -dep+.10, 0, 0, np.pi if i % 2 == 0 else 0), sword, 1.05, .07)
    y = lshop(b, 9.3, 7.8, [3.7, 2.8], -3.15, 'swords', (), [lambda b: b.on((0, .03, 0, .4, np.pi/2), sword, .85), lambda b: b.on((0, .03, 0, -.4, np.pi/2), sword, .7)], arms_, DW, {(1, 'f'): [shutwin(-3.1, sh=DW, lit=True), shutwin(0, sh=DW), shutwin(3.1, sh=DW, lit=True)], (1, 'l'): [shutwin(0, sh=DW)], (1, 'r'): [shutwin(0, sh=DW)], (0, 'b'): [win(0, .9, 1.2)], (1, 'b'): [win(0, .9, 1.2)]})
    b.on((3.5, .24, 2.1), rack, 1.5, 'sword', 5, DW); b.wall(3.5, 2.1, .8, .25, 0, 0, 1.1); b.chimney(2.6, -1.4, y+.8, y+3.2, .8, .8, paint=S_)
@mesh('ls_armor', pal={**P_L, 1: '#d2c6bc', 2: '#86707a', 4: '#8f7cb0'}, warp=W1, rays=40, aod=3., seed=71)
def _(b):
    y = lshop(b, 9.3, 7.8, [3.7, 2.8], 3.15, 'shield', ('cloth',), [lambda b: cloths(b, 4), lambda b: g_helm(b, 0)], lambda b, x0, x1, yt, dep: b.on((x1-.55, .24, -dep+.45), armor, '#9aa0b0', GOLD, True, '#8f7cb0'), SHG_, {(1, 'f'): [shutwin(-3.1), shutwin(0, lit=True), shutwin(3.1)], (1, 'l'): [shutwin(0)], (1, 'r'): [shutwin(0, lit=True)], (0, 'b'): [win(0, .9, 1.2)], (1, 'b'): [win(0, .9, 1.2)]})
    b.on((-3.4, .24, 2.0, .3), armor, '#8d95a6', GOLD, True, '#35507a'); b.post(-3.4, 2.0, .35, 0, 1.8); b.chimney(-2.8, -1.4, y+.8, y+2.8, .62, .62, paint=S_)
@mesh('ls_item', pal={**P_L, 1: '#ded4c0', 2: '#7d6f8c', 4: '#a894cf'}, warp=dict(H=11, wob=.03, flare=.02, w=7, sag=.06, eave=7), rays=40, aod=3., seed=72)
def _(b):
    y = lshop(b, 8.7, 7.4, [3.7, 2.7], -2.95, 'bottle', ('potion', 'jar', 'potion', 'potion'), [lambda b: bottle(b, .26, '#8f7cb0'), lambda b: bottle(b, .2, '#e2b65c'), candle, lambda b: bottle(b, .24, '#6fa79b')], None, SHV, {(1, 'f'): [shutwin(-2.9, sh=SHV, lit=True), shutwin(0, sh=SHV, lit=True), shutwin(2.9, sh=SHV)], (1, 'l'): [shutwin(0, sh=SHV)], (1, 'r'): [shutwin(0, sh=SHV)], (0, 'b'): [win(0, .9, 1.2)], (1, 'b'): [win(0, .9, 1.2)]})
    for i, x in enumerate((2.6, 3.1, 3.6)): b.on((x, .24, 1.8), pot, .17+.03*(i % 2), .3, CLAY, FLS[i % 2])
    b.chimney(2.4, -1.2, y+.8, y+2.8, .62, .62, paint=S_)
# ---------- 鐘楼 ----------
@mesh('ls_bell', pal={**P_L, 1: '#ddd2c2'}, lm=170, rays=34, aod=4.)
def _(b):
    """鐘楼。尖った屋根は、線でしか描かれていない"""
    W, H = 5.0, 19.5; b.tiny = .5 if b.lo else 0
    b.box((0, -.2, 0), (W+1.5, 2.2, W+1.5), TL, r=0 if b.lo else .06, skip='y-'); b.box((0, 1.25, 0), (W+.9, .8, W+.9), S_, r=0 if b.lo else .05, skip='y-'); b.box((0, 1.7, 0), (W+1.05, .16, W+1.05), TL, r=0 if b.lo else .03)
    for a in np.arange(4)*np.pi/2:
        with b.at(0, 0, 0, a):
            with b.at(0, 0, W/2):
                b.panel(W, H, [], S_, y0=1.5, step=2.2); [b.box((q*(W/2-.42), 1.5+(H-1.5)/2, .06), (.84, H-1.5, .16), TL, r=0 if b.lo else .02, skip='z- y-') for q in (-1, 1)]
                for y in (6.2, 11.0, 15.4): b.box((0, y, .06), (W+.22, .24, .26), TL, r=0 if b.lo else .03, skip='z-')
                [lancet(b, 0, y, .62, 1.7, TL, z=.02, em=.8, mull=False, sill=False) for y in (7.6, 12.1)]
                if not b.lo:                                      # 盲アーチの帯
                    for i in range(5): x = (i-2)*.70; C = curve(.56, .62, 'round', 4); O = np.concatenate([C, C[::-1]*[1.22, 1.0]+[0, .10]]); b.on((x, 17.9, .03), 'prism', O[::-1], 0, .10, TL, r=0); b.box((x-.35, 17.95, .07), (.10, .5, .12), TL, r=0); i == 4 and b.box((x+.35, 17.95, .07), (.10, .5, .12), TL, r=0)
                b.box((0, H, .10), (W+.7, .40, .5), TL, r=0 if b.lo else .04, skip='z-')
            with b.at(0, H+.2, W/2-.34): arcs(b, W-.02, 4.6, [(0, 2.7, 3.9)], .62, S_, TL, solid=False, base=False) if not b.lo else (b.panel(W, 4.6, [(-1.35, 0, 1.35, 3.2)], S_, y0=0, depth=.6))
            with b.at(0, H+4.7, W/2): b.box((0, 0, .06), (W+.6, .36, .5), TL, r=0 if b.lo else .04, skip='z-')
    with b.at(0, 0, W/2): b.on((0, 14.0, .10), noclock, .92); b.on((0, 1.7, .02), portal_, 1.25, 2.6)
    b.quad((-W/2, H+.18, W/2), (W/2, H+.18, W/2), (W/2, H+.18, -W/2), (-W/2, H+.18, -W/2), S_.dim(.8)); b.quad((-W/2, H+4.55, -W/2), (W/2, H+4.55, -W/2), (W/2, H+4.55, W/2), (-W/2, H+4.55, W/2), DW)
    with b.at(0, H+1.1, 0): b.lathe([(1.02, .0), (.98, .10), (.80, .38), (.66, .95), (.56, 1.40), (.34, 1.72), (.0, 1.80)], BRZ, seg=18 if not b.lo else 8, sharp=60); b.lathe([(.92, .02), (.60, .9), (0, 1.4)][::-1], BRZ.dim(.5), seg=12 if not b.lo else 6); b.beam((-1.9, 2.05, 0), (1.9, 2.05, 0), .28, .30, DW); b.box((0, 1.88, 0), (.3, .3, .3), IRON, r=.02); b.tube([(0, 1.2, 0), (.05, -.05, 0)], .04, IRON, seg=5); b.ball((.05, -.12, 0), .16, IRON, sub=1)
    y = H+4.9; X = W/2+.32; T = y+7.6; L = INKL                       # 描きかけの尖り屋根
    for i, (sx, sz) in enumerate(((-1, -1), (1, -1), (1, 1), (-1, 1))): ink(b, (sx*X, y, sz*X), (0, T, 0), 1.0, .07 if b.lo else .05, L); sx2, sz2 = ((-1, -1), (1, -1), (1, 1), (-1, 1))[(i+1) % 4]; ink(b, (sx*X, y, sz*X), (sx2*X, y, sz2*X), .7, .07 if b.lo else .05, L); [ink(b, (sx*X*(1-t), y+(T-y)*t, sz*X*(1-t)), (sx2*X*(1-t), y+(T-y)*t, sz2*X*(1-t)), .3, .035, INKF) for t in (.22, .45, .68)] if not b.lo else None
    ink(b, (0, T-.4, 0), (0, T+1.6, 0), 0, .05, L);
    if not b.lo: [ink(b, (a*.35, T+1.2, 0), (-a*.35, T+1.2, 0), 0, .04, L) for a in (1,)]; [ink(b, (np.cos(t)*.32, T+.75+.32*np.sin(t), 0), (np.cos(t+.8)*.32, T+.75+.32*np.sin(t+.8), 0), 0, .03, L) for t in np.arange(8)*.785]
    for k, (sx, sz) in enumerate(((0, 1), (1, 0))):                    # 二面だけ、裾の瓦がある
        c = A([sx, 0, sz]); t_ = A([sz, 0, -sx]); f = lambda u, v: tuple(c*X*(1-v*.985)+t_*u*X*(1-v)+[0, y+(T-y)*v, 0]); p = [f(-1, 0), f(1, 0), f(.8, .30), f(-1, .42 if k == 0 else .26)]; b.tiles(*p, ROOF, tw=.5, te=.5, th=.05, shape='round', moss=0) if not b.lo else b.quad(*p, ROOF)
    b.wall(0, 0, W/2+.75, W/2+.75, 0, -1, 1.0); b.wall(0, 0, W/2+.5, W/2+.5, 0, -1, H); b.light(0, H+2.6, 0, '#ffb765', 1.8, 12, 1)
    if not b.lo:                                                    # 足もとの蝋燭
        for x, z in ((-1.9, 3.0), (1.8, 3.05), (-2.6, 2.95), (2.6, 2.9)): b.on((x, .92, z), candles, 5, .24, 0, .2)
        b.light(0, 1.7, 3.6, '#ffb765', 1.8, 9, 1)
def portal_(b, w, h): C = curve(w, h, 'round', 6); b.prism(np.concatenate([[(-w/2, 0)], C, [(w/2, 0)]])[::-1], .02, .05, DW); O = np.concatenate([[(-w/2, 0)], C, [(w/2, 0)]]); k = len(O); q = lambda s_, z: np.c_[O*s_, np.full(k, z)]; b.grid([q([1., 1.], .02), q([1., 1.], .16), q([1.3, 1.12], .14), q([1.3, 1.12], .0)], TL, crease=30)
# ---------- 高台 ----------
@mesh('ls_terrace', pal=P_L, rays=36, aod=3.5)
def _(b):
    """街と塔を見わたす高台。前(+z)に弧のならぶ擁壁、横に石段"""
    W, D, H = 13.4, 9.2, 6.2; F = D/2; n = 4; P = W/n; dep = 1.5
    with b.at(0, 0, F-.3): arcs(b, W, H-.5, [(-W/2+P*(i+.5), P-1.05, 4.3) for i in range(n)], .6, S_, TL, base=not b.lo)
    b.box((0, (H-.5)/2-1, -dep/2-.0), (W-.02, H-.5+2, D-dep-.04), S_, r=0, skip='y- y+' if not b.lo else 'y-'); b.box((0, H-.25, 0), (W+.4, .5, D+.4), TL, r=.05); b.box((0, H-.62, 0), (W+.22, .26, D+.22), TLD, r=.03)
    b.floor(0, 0, W/2+.1, D/2+.1, H); b.wall(0, -.05, W/2+.05, D/2+.02, 0, -3, H-.6)
    if not b.lo:                                                    # 敷石
        g = b.r; nx, nz = 9, 6
        for i in range(nx):
            for j in range(nz): b.quad(*[(-W/2+.1+(i+a)*(W-.2)/nx+(.03 if a == 0 else -.03), H+.012, -D/2+.1+(j+c)*(D-.2)/nz+(.03 if c == 0 else -.03)) for a, c in ((0, 1), (1, 1), (1, 0), (0, 0))], S_.dim(g.uniform(.90, 1.06)))
        b.quad((-W/2, H+.004, F), (W/2, H+.004, F), (W/2, H+.004, -F), (-W/2, H+.004, -F), TLD.dim(.82))
        for i in range(n):                                        # 壁のくぼみに、蝋燭の棚
            x = -W/2+P*(i+.5); b.box((x, .72, F-1.05), (P-1.3, .16, .62), TL, r=.03); b.box((x, .35, F-1.1), (P-1.6, .7, .45), S_, r=.02, skip='y-'); [b.on((x+q*.42, .81, F-1.0), candles, 4, .22, 0, .22) for q in (-1, 0, 1)]; i in (0, 2) and b.light(x, 1.7, F-.5, '#ffb765', 1.9, 9, 1)
    b.box((0, -.4, F-.75), (W-.4, 1.1, 1.5), TL, r=.04, skip='y-')
    y = H; balustrade(b, (-W/2+.3, y, F-.25), (W/2-.3, y, F-.25), TL, 1.0); b.wall(0, F-.25, W/2, .22, 0, y-.5, y+1.1); balustrade(b, (W/2-.25, y, F-.3), (W/2-.25, y, -F+.3), TL, 1.0); b.wall(W/2-.25, 0, .22, D/2, 0, y-.5, y+1.1)
    balustrade(b, (-W/2+.25, y, F-.3), (-W/2+.25, y, 1.4), TL, 1.0); b.wall(-W/2+.25, F/2+.7, .22, F/2-.7, 0, y-.5, y+1.1); balustrade(b, (-W/2+.25, y, -F+.25), (W/2-.3, y, -F+.25), TL, 1.0); b.wall(0, -F+.25, W/2, .22, 0, y-.5, y+1.1)
    for x, z in ((-W/2+.25, F-.25), (W/2-.25, F-.25), (0, F-.25), (W/2-.25, -F+.25)): b.box((x, y+.62, z), (.52, 1.24, .52), TL, r=.04); b.on((x, y+1.24, z), candles, 4, .13, 0, .2) if not b.lo else None
    b.light(-W/2+.4, y+1.7, F-.5, '#ffb765', 1.7, 9, 1); b.light(W/2-.4, y+1.7, F-.5, '#ffb765', 1.7, 9, 1)
    # 石段: 西(-x)側を、うしろ(-z)から上がってくる
    m = 26 if not b.lo else 6; w = 2.8; x = -W/2-w/2-.1; z0, z1 = -F-8.6, -.9; yb = .4
    for i in range(m): z = lerp(z0, z1, (i+.5)/m); h = lerp(yb, H, (i+1)/m); b.box((x, h-.9, z), (w, 1.8, (z1-z0)/m+.03), TL if i % 2 else S_, r=.02 if not b.lo else 0, skip='y- z+')
    b.box((x, H/2-1, .35), (w+.1, H+2, 2.7), S_, r=0, skip='y-'); b.box((x, H-.1, .35), (w+.3, .24, 2.8), TL, r=.03); b.floor(x, .3, w/2+.3, 1.4, H); b.floor(x, (z0+z1)/2, w/2, (z1-z0)/2+.05, yb, H)
    for q in (-1, 1):                                             # 石段の両わきの壁(広い面なので石積みの目を使う)
        X0, X1 = x+q*(w/2+.12)-.12, x+q*(w/2+.12)+.12
        for X, sg in ((X0, -1), (X1, 1)): p = [(X, -2, z0), (X, -2, z1), (X, H+.35, z1), (X, yb+.35, z0)]; b.quad(*(p if sg < 0 else p[::-1]), S_, n=(5, 3) if not b.lo else (1, 1))
        b.beam((x+q*(w/2+.12), yb+.40, z0-.06), (x+q*(w/2+.12), H+.40, z1+.06), .34, .13, TL, r=0 if b.lo else .02); b.box((x+q*(w/2+.12), yb/2-.55, z0-.16), (.36, 2.1+yb, .34), TL, r=0 if b.lo else .03, skip='y-')
    [b.wall(x+q*(w/2+.12), (z0+z1)/2, .16, (z1-z0)/2, 0, -2, H+.3) for q in (-1, 1)]; b.wall(x-w/2-.1, .35, .2, 1.4, 0, -2, H+1); b.wall(x, 1.75, w/2+.1, .2, 0, -2, H+1); balustrade(b, (x-w/2, y, -.8), (x-w/2, y, 1.6), TL, 1.0); balustrade(b, (x-w/2, y, 1.6), (x+w/2, y, 1.6), TL, 1.0)
    b.on((3.6, H, -2.9), bench, 1.8, .42, .44, False, TL)
# ---------- 小さな物 ----------
@mesh('ls_bench', rays=30, aod=1.6)
def _(b):
    """待つ人の腰かけ。石の板と、待つあいだに溶けた蝋燭"""
    b.box((0, .37, 0), (1.9, .12, .52), TL, r=.03, jit=.008); [b.box((x, .15, 0), (.24, .36, .42), S_.but(slot=0, col=hexc('#b9aea2')), r=.03, skip='y-') for x in (-.68, .68)]; b.box((0, .78, -.27), (1.9, .52, .10), TL, r=.03, jit=.008); [b.box((x, .5, -.27), (.12, .4, .09), TLD, r=.02) for x in (-.7, .7)]
    if not b.lo: b.on((.78, .43, .06), candles, 3, .09, 0, .12); b.on((.92, 0, .42), candles, 4, .15, 0, .10)
    b.wall(0, -.05, .95, .26, 0, 0, .9); b.light(.8, .8, .2, '#ffb765', 1.0, 5.5, 1)
@mesh('ls_lamp', rays=26, aod=1.6)
def _(b):
    """蝋燭の灯をたくさん抱いた柱"""
    b.lathe([(.36, -.4), (.36, .22), (.24, .30), (.14, .44), (.075, .62), (.06, 2.35), (.10, 2.40), (.05, 2.46)], IRON, seg=8, sharp=30); b.lathe([(.05, 2.44), (.46, 2.58), (.50, 2.66), (.44, 2.66), (.1, 2.60)], IRON, seg=12);
    if not b.lo: b.on((0, 2.62, 0), candles, 7, .36, 0, .24)
    else: b.lathe([(.3, 2.64), (.2, 2.95), (0, 3.0)], Paint(NON, '#ffcf8a', slot=NIGHT, em=.8), seg=6)
    b.post(0, 0, .26, -1, 2.4); b.light(0, 3.0, 0, '#ffb765', 1.9, 10, 1)
@mesh('ls_fountain', rays=36, aod=2.4)
def _(b):
    """涸れた噴水。水のかわりに蝋燭。まん中に、手をかざして道を見る人の像"""
    b.lathe([(4.2, -.4), (4.2, .10), (3.9, .12), (3.9, .30), (3.6, .32), (3.6, .62), (3.75, .68), (3.75, .80), (3.2, .80), (3.2, .34), (0, .30)], TL, seg=28 if not b.lo else 12, sharp=25); b.lathe([(1.15, .3), (1.05, .62), (.62, .80), (.52, 1.5), (.72, 1.72), (.72, 1.86), (0, 1.86)], S_.but(slot=0, col=hexc('#c9bfb2')), seg=8, sharp=30)
    b.on((0, 1.86, 0), waiting, TL); b.post(0, 0, 3.75, -1, .8); b.post(0, 0, .8, 0, 4)
    g = np.random.default_rng(6)
    if not b.lo: [b.on((q*np.cos(a), .33, q*np.sin(a)), candles, int(g.integers(3, 6)), .22, 0, .26) for q, a in [(g.uniform(1.4, 2.9), g.uniform(0, TAU)) for _ in range(17)]]
    b.light(1.8, 1.5, 1.2, '#ffb765', 2.0, 10, 1); b.light(-1.7, 1.5, -1.2, '#ffb765', 2.0, 10, 1)
def waiting(b, S):
    """長い外套の人。右手を額にかざしている"""
    b.lathe([(.44, 0), (.40, .3), (.30, .85), (.24, 1.18), (.29, 1.42), (.25, 1.60), (.10, 1.70), (.08, 1.78)], S, seg=10 if not b.lo else 6, sq=.8); b.ball((0, 1.92, .02), (.135, .165, .15), S, sub=1 if b.lo else 2); b.ball((0, 1.96, -.05), (.155, .16, .15), S, sub=1)
    if b.lo: return
    b.tube([(.25, 1.50, 0), (.44, 1.34, .14), (.30, 1.72, .24), (.10, 2.0, .20)], [.075, .06, .05, .045], S, seg=6); b.box((.02, 2.02, .20), (.20, .03, .10), S, r=.01, rot=ry(.2)); b.tube([(-.25, 1.50, 0), (-.33, 1.15, .05), (-.24, .92, .20)], [.075, .06, .05], S, seg=6); b.ball((-.22, .90, .22), .06, S, sub=1)
    for i in range(5): a = .5+i*.55; b.tube([(.36*np.cos(a), .02, .33*np.sin(a)), (.24*np.cos(a), .8, .2*np.sin(a))], [.05, .03], S, seg=4)
@mesh('ls_colon', pal=P_L, rays=34, aod=2.4)
def _(b):
    """独りで立つ柱廊(9m)。右の柱はまだ線だけ"""
    W = 9.0; n = 3
    for i in range(n+1):
        x = -W/2+i*W/n
        if i < 3: b.lathe([(.42, -.6), (.42, .20), (.33, .26), (.33, .36), (.25, .42), (.22, 3.0), (.26, 3.06), (.36, 3.24), (.40, 3.36), (0, 3.36)], TL, seg=12 if not b.lo else 6, sharp=30, c=(x, 0, 0)); b.post(x, 0, .34, -1, 3.4)
        else: [ink(b, (x+q, 0, 0), (x+q*.9, 3.36, 0), .4) for q in (-.26, .26)]; ink(b, (x-.4, 3.36, 0), (x+.4, 3.36, 0), .2)
    b.box((-W/6, 3.62, 0), (W*2/3+.8, .50, .66), S_, r=.04); b.box((-W/6, 3.94, 0), (W*2/3+1.0, .16, .86), TL, r=.03)
    if not b.lo: [ink(b, (W/6+.4, y, z), (W/2+.4, y, z), .5) for y in (3.38, 3.86) for z in (.30, -.30)]; b.on((-W/2+1.5, 0, .1), candles, 5, .22, 0, .2); b.box((-.05, .30, .02), (.9, .6, .7), TL, r=.06, rot=rz(.12)); b.box((W/2-1.1, .10, .4), (.6, .4, .5), S_, r=.06, rot=ry(.5))
@mesh('ls_gate', pal=P_L, rays=34, aod=3.)
def _(b):
    """街の門。左右の柱に灯、上に街の名(もう読めない)"""
    w = 6.4; S = S_
    for q in (-1, 1):
        x = q*(w/2+.95); b.box((x, 2.6, 0), (1.9, 6.2, 1.7), S, r=.05, skip='y-'); b.box((x, .25, 0), (2.3, 1.1, 2.1), TL, r=.05, skip='y-'); b.box((x, 4.55, 0), (2.15, .26, 1.95), TL, r=.04); b.box((x, 5.8, 0), (2.3, .3, 2.1), TL, r=.04); b.wall(x, 0, 1.1, 1.0, 0, -1, 6)
        b.lathe([(.55, 5.95), (.62, 6.1), (.30, 6.4), (.42, 6.9), (.36, 7.3), (0, 7.5)], TL, seg=10 if not b.lo else 6, c=(x, 0, 0)); not b.lo and (b.on((x, .82, 1.18), candles, 5, .3, 0, .2), b.on((q*(w/2-.05), 2.5, 0, -q*np.pi/2), 'lantern', 0, 0, 0, .4, '#ffbf6e', 1.9, 9))
    C = curve(w, 5.3, 'round', 10); C = C[C[:, 1] > 3.]; O = np.concatenate([C*[1.0, 1.0], [(-w/2-.2, 5.9), (w/2+.2, 5.9)] if C[0, 0] > 0 else [(w/2+.2, 5.9), (-w/2-.2, 5.9)]]); k = len(C)
    for z, s in ((.55, 1), (-.55, -1)): P = np.concatenate([np.c_[C, np.full(k, z)], np.c_[C[:, 0]*1.02, np.full(k, 5.9), np.full(k, z)]]); b.emit(P, np.tile([0, 0, s], (2*k, 1)), P[:, :2], [f for i in range(k-1) for f in ((i, i+1, k+i+1), (i, k+i+1, k+i))], S, var=0)
    b.grid([np.c_[C, np.full(k, .55)], np.c_[C, np.full(k, -.55)]], TL, both=True); b.box((0, 6.0, 0), (w+1.4, .28, 1.5), TL, r=.04); b.prism([(-w/2+.4, 6.1), (w/2-.4, 6.1), (0, 7.5)], -.4, .4, S, back=True)
    if not b.lo:
        for i in range(6): x = -1.5+i*.6; [b.beam((x+p[0]*.4-.2, 6.22+p[1]*.5, .43), (x+q[0]*.4-.2, 6.22+q[1]*.5, .43), .04, .03, INKL if i < 4 else INKF, r=0) for s in GLY[(i*3) % 14][:3] for p, q in ((s[0], s[1]),)]
        b.lathe([(.95, 0), (.95, .08), (0, .08)], TL, seg=4, c=(0, 0, 0)) if False else None
@mesh('ls_candles', rays=26, aod=1.2, lo=False)
def _(b): g = np.random.default_rng(3); [b.on((x, 0, z), candles, 5, .2, 0, h) for x, z, h in ((0, 0, .26), (.42, .16, .16), (-.38, .20, .12), (.1, .46, .10))]; b.light(0, .6, .1, '#ffb765', 1.2, 6, 1)
@mesh('ls_wall', pal=P_L, rays=28, aod=1.6)
def _(b):
    """低い石垣(3m)"""
    b.box((1.5, .30, 0), (3.02, 1.4, .46), S_, r=.03, skip='y- x- x+', jit=.01); b.box((1.5, 1.04, 0), (3.04, .14, .62), TL, r=.03, skip='x- x+'); b.wall(1.5, 0, 1.5, .28, 0, 0, 1.1)
@mesh('ls_wallb', rays=24, aod=1.6)
def _(b):
    """線だけの石垣(3m)"""
    b.box((1.5, .30, 0), (3.0, 1.4, .40), BLK, r=0, skip='y- x- x+'); [ink(b, (0, y, .22), (3, y, .22), .2, .03) for y in (.04, 1.0)]; ink(b, (0, 1.0, -.22), (3, 1.0, -.22), .2, .03); b.wall(1.5, 0, 1.5, .26, 0, 0, 1.0)
