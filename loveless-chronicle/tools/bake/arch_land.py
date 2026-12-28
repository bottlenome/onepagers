"""町の外の小さな場所: 畑・隊商・リラの丘・橋"""
from arch_shop import *
from arch_house import *
from arch_site import mesh
CANV = Paint(CLO, '#efe4cc', slot=4, var=.03, us=1.2, dirt=.4)

# ---------- 畑 ----------
@mesh('fm_barn', pal={1: '#c98a6a', 2: '#b8613f', 3: '#7a5a46', 4: '#d8563f'}, warp=dict(H=8.6, eave=4.2, w=8, flare=.02, wob=.05, sag=.26, lean=(.004, 0)), rays=40)
def _(b):
    """納屋。大戸は +z。板張りの壁、腰折れの茅屋根"""
    W, D, H = 7.4, 10., 4.1; pk = Paint(WOOD, '#a8634a', var=.09, us=1.); b.base(W, D, .35)
    for a, L, off in ((0, W, D/2), (np.pi, W, D/2), (np.pi/2, D, W/2), (-np.pi/2, D, W/2)):
        with b.at(yaw=a):
            with b.at(0, 0, off):
                hole = [(-1.55, .1, 1.55, 3.5)] if a == 0 else [b.window(-2.2, 1.6, .8, .9), b.window(2.2, 1.6, .8, .9)] if L > 9 else []
                b.panel(L, H, hole, pk, y0=.1); n = int(L/.42)
                for i in range(n):
                    x = -L/2+(i+.5)*L/n
                    if any(h[0]-.1 < x < h[2]+.1 for h in hole) or b.lo: continue
                    b.box((x, H/2+.1, .03), (.09, H-.1, .05), pk.dim(b.u(.9, 1.1)), r=0, skip='z- y-')
                b.timber((-L/2, H-.1), (L/2, H-.1), .22, TIMB, z=.10); b.timber((-L/2, .28), (L/2, .28), .20, TIMB, z=.10)
    b.corner(W, D, .1, H, .28)
    # 腰折れ屋根
    prof = [(W/2+.55, H-.45), (W/2-.75, H+2.0), (0, H+3.6)]
    for q in (-1, 1):
        for k in range(2): (x0, y0), (x1, y1) = prof[k], prof[k+1]; pts = [(q*x0, y0+.1, D/2+.5), (q*x0, y0+.1, -D/2-.5), (q*x1, y1+.1, -D/2-.5), (q*x1, y1+.1, D/2+.5)]; pts = pts if q > 0 else [pts[1], pts[0], pts[3], pts[2]]; b.tiles(*pts, ROOF, tw=.5, te=.55, shape='rect', moss=.2); lo = [(p[0]-q*.05, p[1]-.16, p[2]) for p in pts]; b.quad(lo[1], lo[0], lo[3], lo[2], TIMB.dim(.55), var=0)
        for z in (D/2+.45, -D/2-.45):
            for k in range(2): b.beam((q*prof[k][0], prof[k][1], z), (q*prof[k+1][0], prof[k+1][1], z), .10, .26, TIMB, r=.02)
    for z in (D/2, -D/2):
        P = A([(-W/2, H-.05), (W/2, H-.05), (W/2-.72, H+1.9), (0, H+3.45), (-W/2+.72, H+1.9)]); b.prism(P, z-.08 if z > 0 else z, z if z > 0 else z+.08, pk, back=True)
    b.ridge((0, H+3.68, D/2+.5), (0, H+3.68, -D/2-.5)); b.wall(0, 0, W/2, D/2-.9, 0, -1, H+2); b.wall(-W/4-.9, D/2-.5, W/4-.9, .5, 0, -1, H+2); b.wall(W/4+.9, D/2-.5, W/4-.9, .5, 0, -1, H+2); b.wall(0, D/2-1.2, 1.6, .25, 0, -1, H)
    with b.at(0, 0, D/2):
        b.quad((-1.55, .1, -.9), (1.55, .1, -.9), (1.55, 3.5, -.9), (-1.55, 3.5, -.9), INK.but(col='#3a2c26')); 
        for q in (-1, 1):                                    # 開いた大戸
            with b.at(q*1.6, 0, .12, -q*.5): 
                for i in range(5): b.box((q*(.16+i*.32), 1.85, 0), (.305, 3.3, .06), Paint(WOOD, '#b8785a', var=.08), r=.012, grain='y')
                for y in (.5, 3.1): b.box((q*.8, y, .05), (1.6, .16, .05), CREAM.but(surf=WOOD), r=.01, grain='x')
                b.beam((q*.08, .55, .05), (q*1.55, 3.05, .05), .14, .05, CREAM.but(surf=WOOD), r=.01)
        for i in range(9 if not b.lo else 0): b.ball((b.u(-1.1, 1.1), .35+b.u(0, 1.3)*(1-i/12), -.55+b.u(-.1, .3)), (.5, .34, .42), HAY, rough=.25)
        b.on((0, H+1.0, .02), lambda b: [b.box((0, .75, .01), (1.2, 1.5, .05), DARKWOOD, r=0), b.box((0, 1.62, .5), (.16, .18, 1.5), TIMB, r=.02), b.tube([(0, 1.55, 1.1), (0, .4, 1.1)], .015, ROPE, seg=3), b.ball((0, .1, 1.1), (.34, .30, .30), HAY, rough=.2)]); b.lantern(2.3, 2.6, .05, k=1.7)
@mesh('fm_wheat', rays=24, aod=1.2, leaf_lo=True)
def _(b):
    """麦 4×4m"""
    n = 13 if not b.lo else 4; k = 1 if not b.lo else 2.6
    for i in range(n):
        for j in range(n if not b.lo else 3): x, z = (i+.5)/n*4-2+b.u(-.12, .12), (j+.5)/(n if not b.lo else 3)*4-2+b.u(-.12, .12); a = b.u(0, np.pi); h = b.u(.92, 1.22); b.card((x, -.04, z), (np.sin(a), .25, np.cos(a)), .55*k, h, 3, b.pick(['#d9b14e', '#e4c064', '#cfa443']), anchor=0., sway=.55, ao=1.)
@mesh('fm_rows', rays=30, aod=1.2)
def _(b):
    """畝 6×4m。菜っ葉と南瓜"""
    for j in range(4):
        z = -1.5+j*1.0; P = [[(x, .20*np.exp(-((zz)/.26)**2)-.03+.02*np.sin(x*5+j)*(abs(zz) < .3), z+zz) for x in np.linspace(-3, 3, 9 if not b.lo else 2)] for zz in (-.48, -.26, -.10, .10, .26, .48)]; b.grid(P, SOIL, flip=False)
        if b.lo: continue
        for i in range(9):
            x = -2.7+i*.68+b.u(-.06, .06); y = .17
            if j % 2 == 0:
                for q in range(5): a = q*1.257+b.u(); b.card((x+.10*np.cos(a), y+.10, z+.10*np.sin(a)), (np.cos(a), .9, np.sin(a)), .34, .34, 1, b.pick(['#7fa85a', '#93b866', '#6a964e']), roll=b.u(0, 6), sway=.1)
                b.ball((x, y+.07, z), .10, Paint(GRS, '#a9c978', us=3.), sub=1)
            elif i % 2 == 0: r = b.u(.13, .22); b.ball((x, y+r*.7, z), (r, r*.78, r), Paint(LEA, '#dd8538', gloss=.3, us=2.), sub=1); b.tube([(x, y+r*1.35, z), (x+.03, y+r*1.7, z)], .02, Paint(BAR, '#6d7a45'), seg=4)
            else: [b.card((x+b.u(-.2, .2), y+.10, z+b.u(-.15, .15)), (b.u(-.4, .4), 1, b.u(-.4, .4)), .4, .4, 1, '#6a964e', roll=b.u(0, 6), sway=.1) for _ in range(3)]
@mesh('fm_scare', pal={4: '#5a7cab'}, rays=30)
def _(b):
    """かかし"""
    b.tube([(0, -.2, 0), (0, 2.0, 0)], .045, OAK, seg=6); b.tube([(-.85, 1.48, 0), (.85, 1.52, 0)], .035, OAK, seg=6); b.ball((0, 2.05, 0), (.21, .24, .20), Paint(CLO, '#e6d3a4', us=3.), sub=1); b.lathe([(.44, 2.17), (.30, 2.23), (.20, 2.30), (.15, 2.52), (0, 2.58)], THATCH, seg=12); b.lathe([(.205, 2.27), (.20, 2.33)], Paint(CLO, '#c9553d'), seg=12)
    for q in (-1, 1): P = [[(q*(.08+.72*t), 1.60-.02*k-(.05+.30*t)*(j/3), .10*np.cos(j/3*np.pi)*1) for t in (0, .5, 1)] for j, k in ((0, 0), (1, 1), (2, 2), (3, 3))]; b.grid(P, CLOTH, both=True, flap=np.array([[0, .15, .4]]*4))
    b.grid([[(.30*np.sin(a)*(1+.25*t), 1.66-.85*t, .20*np.cos(a)*(1+.25*t)) for a in np.arange(9)/8*TAU] for t in (0, .4, .8, 1)], CLOTH, both=True, flap=np.array([[0]*9, [.05]*9, [.18]*9, [.3]*9])); [b.box((q*.07, 2.08, .185), (.035, .05, .02), INK, r=0) for q in (-1, 1)]
    for q in (-1, 1): [b.card((q*.88, 1.47, 0), (b.u(-1, 1), .3, 1), .34, .34, 3, '#d9b862', roll=b.u(0, 6)) for _ in range(3)]
    b.post(0, 0, .15, 0, 2)
@mesh('fm_hive', lo=False, pal={1: '#f1e4c9', 2: '#5a7cab'})
def _(b):
    for x in (-.45, .45): [b.box((x+sx*.18, .16, sz*.18), (.05, .34, .05), OAK, r=0) for sx in (-1, 1) for sz in (-1, 1)]; [b.box((x, .46+k*.25, 0), (.50, .24, .50), Paint(WOOD, '#f1e4c9' if k else '#cfe0e0', var=.05), r=.02) for k in range(2)]; b.box((x, .87, 0), (.58, .07, .58), Paint(WOOD, '#5a7cab'), r=.02); b.box((x, .40, .26), (.22, .03, .05), INK, r=0)
    b.wall(0, 0, .75, .3, 0, 0, .9)

# ---------- 隊商 ----------
def wagon(b, load=True, canvas=True):
    """幌馬車。前は +z"""
    for z, r in ((-1.25, .62), (1.2, .52)):
        for q in (-1, 1): b.on((q*.98, r, z, np.pi/2), wheel, r)
        b.tube([(-1.0, r, z), (1.0, r, z)], .05, DARKWOOD, seg=5)
    b.box((0, .86, 0), (1.62, .12, 3.5), PLANK, r=.02, grain='z')
    for q in (-1, 1):
        for k in range(3): b.box((q*(.82+.04*k), 1.04+k*.2, 0), (.05, .185, 3.5), Paint(WOOD, '#b8785a', slot=3, var=.08), r=.012, grain='z')
        for z in (-1.6, -.55, .55, 1.6): b.box((q*.92, 1.15, z), (.06, .75, .09), DARKWOOD, r=.012)
    for z in (-1.75, 1.75): b.box((0, 1.12, z), (1.64, .42, .05), Paint(WOOD, '#b8785a', slot=3, var=.08), r=.012, grain='x')
    b.box((0, 1.32, 1.95), (1.4, .06, .42), PLANK, r=.015); b.beam((0, .62, 1.4), (0, .30, 4.2), .10, .10, DARKWOOD, r=.02)
    if canvas:
        L = np.linspace(-1.95, 1.85, 9); th = np.linspace(-.06, 1.06, 11)*np.pi
        G_ = [[(-.98*np.cos(t)*(1.06-.03*(i % 2)), 1.50+(1.28-.06*(i % 2))*np.sin(max(0, min(t, np.pi)))*1.0-(.12 if t < 0 or t > np.pi else 0), z) for t in th] for i, z in enumerate(L)]; b.grid(G_, CANV, both=True, flip=False, shade=[[1.0-.07*(i % 2)]*11 for i in range(9)])
        for i in (0, 4, 8): b.tube([(-.99*np.cos(t)*1.05, 1.50+1.29*np.sin(t), L[i]) for t in np.linspace(0, np.pi, 11)], .03, OAK, seg=4)
        b.box((0, 1.65, -1.9), (.02, .02, .02), INK, r=0)
        for i in range(2): b.on((0, 2.05, L[8]+.03), 'icon', 'coin', .4, GOLD) if i == 0 else None
    if load: b.on((-.35, .92, -.9), sack); b.on((.4, .92, -1.0, .4), crate, .6, .5, .5); b.on((.35, .92, .3), barrel); b.on((-.3, .92, .4), sack)
@mesh('cp_wagon', pal={3: '#b8785a', 4: '#efe0c0'}, rays=40)
def _(b): wagon(b); b.wall(0, -.05, 1.12, 1.95, 0, -.5, 3.0); b.wall(0, 2.9, .12, 1.1, 0, -.3, .8)
@mesh('cp_wagon2', pal={3: '#5f7f92', 4: '#e9d6ce'}, rays=40, seed=77)
def _(b): wagon(b); b.wall(0, -.05, 1.12, 1.95, 0, -.5, 3.0); b.wall(0, 2.9, .12, 1.1, 0, -.3, .8)
@mesh('cp_wagon_down', pal={3: '#8a6748', 4: '#e4d8c0'}, rays=40)
def _(b):
    """横倒しの幌馬車"""
    with b.at(.55, .98, 0, .05, 0, np.pi/2*1.02): wagon(b, load=False)
    b.on((-1.7, .0, 1.0, .5), crate, .6, .5, .5); b.on((-2.2, .05, -.6), sack); b.on((-1.5, .18, -1.5, .4, 1.4), barrel); heapfruit(b, -1.2, .06, .2); b.on((-2.6, .30, 2.4, .3, 1.45), wheel, .55); b.wall(-.6, 0, 1.55, 2.0, 0, -.5, 2.0)
def heapfruit(b, x, y, z): [b.ball((x+b.u(-.7, .7), y+.02, z+b.u(-.7, .7)), .055, Paint(LEA, b.pick(['#c9553d', '#dd9a38', '#8fae52']), gloss=.4), sub=0) for _ in range(11 if not b.lo else 0)]
@mesh('cp_tent', pal={4: '#b8674a'}, rays=40)
def _(b):
    """三角の天幕"""
    W, L, H = 1.7, 2.6, 2.1; G_ = [[(-W+2*W*u, (H-.10*np.sin(v*np.pi))*(1-abs(2*u-1)**1.05)+.03, -L/2+L*v) for v in (0, .25, .5, .75, 1)] for u in (0, .17, .34, .5, .66, .83, 1)]; b.grid(G_, CANV.but(slot=4), both=True, flip=True); b.tube([(0, 0, L/2), (0, H+.2, L/2)], .04, OAK, seg=5); b.tube([(0, 0, -L/2), (0, H+.2, -L/2)], .04, OAK, seg=5)
    for q in (-1, 1):
        for z in (-1, 1): b.tube([(q*W, .04, z*L/2), (q*(W+.6), -.02, z*(L/2+.2))], .012, ROPE, seg=3)
    b.quad((-W*.9, .02, -L/2+.1), (W*.9, .02, -L/2+.1), (0, H*.92, -L/2+.1), (0, H*.92, -L/2+.1), CANV.dim(.8), both=True); b.box((0, .07, -.1), (1.1, .12, 2.0), Paint(CLO, '#7a8fae', us=2.), r=.04); b.box((0, .17, -.85), (.7, .12, .35), CREAM, r=.05); b.wall(0, 0, 1.4, 1.3, 0, 0, 1.6)

# ---------- リラの丘 ----------
@mesh('li_pedestal', rays=48, aod=2.)
def _(b):
    """石像の台座。上面 .62m"""
    T = Paint(ROC, '#cfc6b6', var=.05, us=.7, dirt=.5)
    for k, (r, y0, y1) in enumerate(((1.75, -.5, .14), (1.35, .1, .30))): b.lathe([(r+.02, y0), (r+.02, y1-.04), (r, y1), (0, y1)], T.dim(.92+.05*k), seg=8, sharp=20, start=TAU/16)
    b.lathe([(.98, .28), (.92, .34), (.86, .50), (.94, .56), (.94, .62), (0, .62)], T, seg=8, sharp=20, start=TAU/16); b.floor(0, 0, 1.55, 1.55, .14); b.floor(0, 0, .62, .62, .62)
    b.on((0, .42, .82), lambda b: (b.box((0, 0, 0), (.62, .18, .05), BRASS, r=.01), [b.box((0, .04-.04*i, .03), (.40-.1*(i % 2), .012, .01), INK, r=0) for i in range(3)]))
    for i in range(14): a = b.u(0, TAU); q = b.u(1.2, 2.3); b.card((q*np.cos(a), .16 if q < 1.6 else .03, q*np.sin(a)), (0, 1, .05), .34, .34, 2, '#b79adf', roll=b.u(0, 6), sway=0)
    b.wall(0, 0, .85, .85, np.pi/8, 0, .62); b.wall(0, 0, .85, .85, -np.pi/8, 0, .62)
@mesh('li_step', lo=False)
def _(b): b.rock((0, .03, 0), (1.0, .22, .75), STONE)

# ---------- 橋 ----------
RB = Paint(STN, '#cfc3b0', var=.05, us=.42, dirt=.3); RT = Paint(ROC, '#d3c8b6', var=.05, us=.6)
def stonebridge(b, L, ya, yb, hump, W, arches, water, lamps=True):
    """石橋。z 方向に L、手前(-z)の高さ ya、奥 yb。原点の高さは 0"""
    n = 28 if not b.lo else 8; Y = lambda z: ya+(yb-ya)*(z/L+.5)+hump*np.cos(z/L*np.pi); zs = np.linspace(-L/2, L/2, n+1); hw = W/2
    m = len(arches); sp = [(c, r) for c, r in arches]
    def under(z):
        for c, r in sp:
            if abs(z-c) < r: return max(water-.6, Y(c)-.75-r*1.02+np.sqrt(r*r-(z-c)**2)*1.02)
        return water-3.
    zz = np.unique(np.concatenate([zs]+[c+r*np.cos(np.linspace(0, np.pi, 11 if not b.lo else 5)) for c, r in sp]+[[c+q*(r+.001)] for c, r in sp for q in (-1, 1)])); zz = zz[(zz >= -L/2) & (zz <= L/2)]
    top = A([(0, Y(z), z) for z in zz]); bot = A([(0, under(z), z) for z in zz])
    for q in (-1, 1): b.grid([[(q*hw, p[1], p[2]) for p in bot], [(q*hw, p[1], p[2]) for p in top]], RB, flip=q > 0, uv=[[(p[2]*RB.us, p[1]*RB.us) for p in bot], [(p[2]*RB.us, p[1]*RB.us) for p in top]], raw=True, N=[[(q, 0, 0)]*len(zz)]*2)
    b.grid([[(x, p[1]+.03*(1-(x/hw)**2), p[2]) for p in top] for x in (-hw, -hw/2, 0, hw/2, hw)], Paint(STN, '#bdb1a0', us=.5, var=.02), flip=False, uv=[[(p[2]*.5, x*.5) for p in top] for x in (-hw, -hw/2, 0, hw/2, hw)], raw=True)
    for c, r in sp:                                            # 迫石と内側
        th = np.linspace(0, np.pi, 13 if not b.lo else 5); yc = Y(c)-.75-r*1.02
        b.grid([[(x, yc+r*1.02*np.sin(t), c+r*np.cos(t)) for t in th] for x in (-hw, hw)], RB.dim(.75), flip=True)
        if not b.lo:
            for q in (-1, 1):
                for i in range(13): t0, t1 = np.pi*i/13+.02, np.pi*(i+1)/13-.02; R0, R1 = r-.02, r+.42+.08*(i % 2); f = lambda R, t: (c+R*np.cos(t), yc+R*1.02*np.sin(t)); b.on((q*hw, 0, 0, np.pi/2), lambda b: b.prism([(-f(R0, t0)[0], f(R0, t0)[1]), (-f(R0, t1)[0], f(R0, t1)[1]), (-f(R1, t1)[0], f(R1, t1)[1]), (-f(R1, t0)[0], f(R1, t0)[1])], -.05 if q > 0 else -.08, .08 if q > 0 else .05, RT, r=.02, back=True))
    for c, r in [(a[0]+a[1]+(b_[0]-b_[1]-a[0]-a[1])/2, 0) for a, b_ in zip(sp[1:], sp[:-1])] if m > 1 else []:       # 水切り
        for q in (-1, 1): b.lathe([(1.0, water-3), (1.0, Y(c)-1.6), (.5, Y(c)-1.0), (0, Y(c)-.9)], RB, seg=8, c=(q*(hw+.2), 0, c)); b.post(q*(hw+.2), c, 1.0, water-3, Y(c)-1.2)
    k = max(3, int(L/2.2)) if not b.lo else 6                          # 欄干
    for q in (-1, 1):
        for i in range(k): z0, z1 = -L/2+L*i/k, -L/2+L*(i+1)/k; b.beam((q*(hw-.18), Y(z0)+.42, z0+.02), (q*(hw-.18), Y(z1)+.42, z1-.02), .36, .84, RB, r=.05 if not b.lo else 0, skip='y- y+' if b.lo else ''); b.beam((q*(hw-.18), Y(z0)+.90, z0), (q*(hw-.18), Y(z1)+.90, z1), .48, .16, RT, r=.03 if not b.lo else 0); b.wall(q*(hw-.18), (z0+z1)/2, .2, L/k/2+.05, 0, -6, Y((z0+z1)/2)+1.0)
        for z in (-L/2, L/2): b.box((q*(hw-.12), Y(z)+.3, z), (.8, 2.2, .8), RB, r=.05); b.box((q*(hw-.12), Y(z)+1.48, z), (.96, .2, .96), RT, r=.04); b.ball((q*(hw-.12), Y(z)+1.78, z), .28, RT, sub=1); b.wall(q*(hw-.12), z, .42, .42, 0, -3, Y(z)+1.6)
        if lamps: b.box((q*(hw-.18), Y(0)+1.6, 0), (.14, 1.6, .14), DARKWOOD, r=.02); b.on((q*(hw-.18), Y(0)+2.5, 0), 'lantern', 0, 0, 0, arm=0, post=True, size=1.5, k=2., rng=10)
    f = 6
    for i in range(f): z0, z1 = -L/2-(.6 if i == 0 else 0)+L*i/f*(1 if i else 1), -L/2+L*(i+1)/f+(.6 if i == f-1 else 0); b.floor(0, (z0+z1)/2, hw-.2, (z1-z0)/2, Y(max(z0, -L/2))+.02, Y(min(z1, L/2))+.02)
def woodbridge(b, L, ya, yb, hump, W, piers, water):
    """木の橋。石の橋脚に太い桁"""
    Y = lambda z: ya+(yb-ya)*(z/L+.5)+hump*np.cos(z/L*np.pi); hw = W/2; n = int(L/.30) if not b.lo else 10
    for i in range(n): z = -L/2+L*(i+.5)/n; b.box((b.u(-.03, .03), Y(z)-.05, z), (W+b.u(-.05, .12), .10, L/n-.018), PLANK.dim(b.u(.88, 1.06)), r=0, grain='x', skip='y-' if not b.lo else '')
    pts = [-L/2]+list(piers)+[L/2]
    for q in (-1, 0, 1):
        for z0, z1 in zip(pts[:-1], pts[1:]): m = 4 if not b.lo else 1; [b.beam((q*(hw-.3), Y(z0+(z1-z0)*i/m)-.28, z0+(z1-z0)*i/m), (q*(hw-.3), Y(z0+(z1-z0)*(i+1)/m)-.28, z0+(z1-z0)*(i+1)/m), .26, .36, TIMB, r=0) for i in range(m)]
    for z in piers:
        b.box((0, (Y(z)-.9+water-3)/2, z), (W-.2, Y(z)-.9-water+3, 1.3), RB, r=.08, top=(.9, .8)); b.box((0, Y(z)-.80, z), (W+.1, .24, 1.2), RT, r=.04)
        for q in (-1, 1): [b.beam((q*(hw-.3), Y(z)-1.0, z+s2*.4), (q*(hw-.3), Y(z+s2*2.2)-.42, z+s2*2.2), .18, .2, TIMB, r=.02) for s2 in (-1, 1)]
    k = max(4, int(L/2.6)); ps = [(-L/2+L*i/k) for i in range(k+1)]
    for q in (-1, 1):
        for i, z in enumerate(ps): b.box((q*(hw-.05), Y(z)+.35, z), (.17, 1.65, .17), TIMB, r=.025 if not b.lo else 0, jit=.01); 
        for i in range(k):
            z0, z1 = ps[i], ps[i+1]; b.beam((q*(hw-.05), Y(z0)+1.08, z0), (q*(hw-.05), Y(z1)+1.08, z1), .13, .13, TIMB, r=.02 if not b.lo else 0); b.beam((q*(hw-.05), Y(z0)+.58, z0), (q*(hw-.05), Y(z1)+.58, z1), .08, .12, TIMB, r=0)
            if not b.lo and i % 2: b.tube([(q*(hw+.02), Y(z0)+1.05, z0), (q*(hw+.08), Y((z0+z1)/2)+.72, (z0+z1)/2), (q*(hw+.02), Y(z1)+1.05, z1)], .018, ROPE, seg=4)
            b.wall(q*(hw-.05), (z0+z1)/2, .1, (z1-z0)/2+.05, 0, -6, Y((z0+z1)/2)+1.15)
        for z in (-L/2, L/2, *(piers if len(piers) > 1 else [])): b.box((q*(hw-.05), Y(z)+1.0, z), (.22, 3.0, .22), TIMB, r=.03); b.on((q*(hw-.05), Y(z)+2.3, z, q*-np.pi/2), 'lantern', 0, 0, .1, arm=.36, size=1.3, k=1.9, rng=10) if z in (-L/2, L/2) or q > 0 else None; b.post(q*(hw-.05), z, .15, -5, Y(z)+2.5)
    for i in range(6): z0, z1 = -L/2+L*i/6-(.7 if i == 0 else 0), -L/2+L*(i+1)/6+(.7 if i == 5 else 0); b.floor(0, (z0+z1)/2, hw-.1, (z1-z0)/2, Y(max(z0, -L/2)), Y(min(z1, L/2)))
# 原点の高さ = 橋ごとの基準。値は地形の断面(道と川の交わる所)から
@mesh('br_1', low=-3.6, rays=36, aod=3., lm=170, pal={3: '#8a6448'})
def _(b): stonebridge(b, 40, 6.85-5, 5.2-5, 1.7, 6.4, [(-10.6, 4.3), (0, 5.2), (10.6, 4.3)], 3.45-5)
@mesh('br_3', low=-4, rays=36, aod=3., lm=170, pal={3: '#8a6448'})
def _(b): stonebridge(b, 27, 17.7-17, 17.15-17, 1.0, 6.2, [(-5.2, 4.2), (5.2, 4.2)], 15-17)
@mesh('br_5', low=-3.4, rays=36, aod=3., lm=170, pal={3: '#8a6448'})
def _(b): woodbridge(b, 62, 32.2-32, 33.5-32, .7, 5.0, [-18.5, -6, 6.5, 19], 29.5-32)
