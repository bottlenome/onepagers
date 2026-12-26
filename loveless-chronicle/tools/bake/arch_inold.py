"""古城(oldcastle)。深層は arch_indeep.py。

古城の中は、いつまでも同じ日の夕方。ヒースが「まだ、一日だ」と言うとおり、低い西日が百年うごかない。"""
from arch_hall import *
import arch_castle
from arch_castle import planter
from arch_mark import hallroof, rtower, spire, limb

OLDW = Paint(STN, '#a99c92', var=.03, hue=.012, us=.40); OLDT = Paint(ROC, '#c2b4a2', var=.05, us=.7); OLDV = Paint(PLA, '#b7a899', var=.03, us=.35); FLA = Paint(ROC, '#a89a8b', var=.05, us=.6); FLB = Paint(ROC, '#857a7a', var=.05, us=.6)
OAKD = Paint(WOOD, '#6d4f3a', var=.10); BLUE = '#46587c'; HEA = '#86618f'; DUSTY = Paint(MET, '#6d6c76', gloss=.45, var=.06)
def ghostlight(b, k=1.0, rng=8., col='#c9a6ff', dyn=False): b.lathe([(.10, 0), (.13, .04), (.05, .10), (.04, .22), (.11, .30), (.10, .34), (0, .30)], IRON, seg=8); b.lathe([(0, .34), (.045, .42), (.03, .56), (0, .70)], Paint(NON, col, slot=FIRE, em=.8), seg=6); b.light(0, .6, 0, col, k, rng, 1, 0 if dyn else 2)
def highchair(b, S=OLDT, seat='#46587c', h=2.5, n=0):
    """円卓の椅子(石)。背に紋。座は .45"""
    b.box((0, .20, 0), (.86, .40, .80), S, r=.04, skip='y-'); b.box((0, .43, .03), (.74, .06, .66), Paint(CLO, seat), r=.02); [b.box((q*.45, .55, .02), (.13, .44, .78), S, r=.04, skip='y-') for q in (-1, 1)]; [b.ball((q*.45, .82, .40), .085, S, sub=1) for q in (-1, 1)]; b.prism(ogive(1.02, h, 5), -.50, -.34, S, r=.03, back=True); b.on((0, h*.62, -.33), 'icon', ('sword', 'book', 'moon', 'swords', 'star', 'shield')[n], .42, GOLD.dim(.8), .035); b.wall(0, -.05, .52, .46, 0, 0, h)
def rtable(b, half, S=OLDT, r=3.3, t=.30):
    """割れた円卓の半分。half=±1"""
    g = np.random.default_rng(7); n = 13; a = np.linspace(-np.pi/2, np.pi/2, n) if half > 0 else np.linspace(np.pi/2, np.pi*1.5, n); arc = np.stack([r*np.cos(a), r*np.sin(a)], 1); y = np.linspace(r*.96, -r*.96, 9)[1:-1]; j = g.uniform(-.28, .28, len(y)); crack = np.stack([j+half*.05, y], 1) if half > 0 else np.stack([j-.05, y], 1)[::-1]
    P = np.concatenate([arc, crack])
    with b.at(0, 0, 0, 0, -np.pi/2): b.prism(P[::1] if half > 0 else P, 0, t, S, r=.03, back=True); Q = arc*.93; Q2 = arc*.86; b.grid([np.c_[Q, np.full(n, t+.012)], np.c_[Q2, np.full(n, t+.012)]], GOLD.dim(.75), flip=True); [b.on((r*.72*np.cos(q), r*.72*np.sin(q), t+.01, 0, 0, q-np.pi/2), 'icon', ic, .55, GOLD.dim(.8), .02) for q, ic in (((.0, 'shield'), (.95, 'book'), (-.95, 'sword')) if half > 0 else ((np.pi, 'star'), (np.pi+.95, 'moon'), (np.pi-.95, 'swords')))]
def harp(b, h=2.1, m=GOLD):
    b.box((0, .10, 0), (.9, .20, .46), m, r=.04); b.tube([(-.34, .2, 0), (-.40, h*.6, 0), (-.30, h, 0)], [.07, .06, .07], m, seg=8); b.tube([(-.30, h, 0), (.02, h*.93, 0), (.22, h*.80, 0), (.62, h*.88, 0)], [.07, .05, .05, .07], m, seg=7); b.tube([(-.30, .25, 0), (.20, h*.42, 0), (.62, h*.88, 0)], [.10, .12, .07], DARKWOOD, seg=8)
    for i in range(12): t = (i+.8)/13; x0 = lerp(-.24, .56, t); b.tube([(x0, .28+t*(h*.60), 0), (x0-.02, h*(.97-.35*np.sin(t*np.pi)*.35-.08*t), 0)], .006, BRASS, seg=3, cap=False)
def brokenlight(b, r=2.1, m=None):
    """床に落ちた大きな燭台の輪(二段、傾いている)"""
    m = m or GOLD.dim(.8); b.tube([(r*np.cos(t), 0, r*np.sin(t)) for t in np.arange(26)/26*TAU], .07, m, seg=6, closed=True); b.tube([(r*.55*np.cos(t), .75, r*.55*np.sin(t)) for t in np.arange(18)/18*TAU], .05, m, seg=5, closed=True); [b.tube([(r*np.cos(t), .02, r*np.sin(t)), (r*.55*np.cos(t), .75, r*.55*np.sin(t)), (.05*np.cos(t), 1.6, .05*np.sin(t))], .03, m, seg=4) for t in np.arange(6)/6*TAU]; candles(b, 12, r, .08, flame=False); b.lathe([(0, 1.4), (.16, 1.55), (.08, 1.8), (0, 1.86)], m, seg=8)

def oldcastle():
    I = Inner('oldcastle', Plan(hard=True), seed=33, cell=.3, open=True); I.clear = I.bare = True; I.under = -.30; I.rays = 32; b = I.b; H = Hall(I, wall=OLDW, trim=OLDT, step=1.6); g = np.random.default_rng(12)
    H.rect('foyer', -9, 0, 9, 24, 0, 11.6, 21, False).rect('library', -33, -2, -11, 24, 0, 11.2, 22, False).rect('dining', 11, -2, 31, 24, 0, 9.4, 22).rect('court', -16, -40, 16, -4, 0, 9.4, 23).rect('ball', -15, -74, 15, -43, 0, 14.2, 24).disc('round', 0, -99, 22, 0, 11., 25, False); H.sky = {'court'}; H.C = dict(library=9.4, round=15., ball=12.4, dining=7.3)
    H.door('foyer', 'w', 13, 3.4, 5., 'library').door('foyer', 'e', 13, 3.4, 5., 'dining').door('foyer', 'n', 0, 4.6, 5.5, 'court').door('court', 'n', 0, 4.6, 5.5, 'ball').door('ball', 'n', 0, 4.4, 6.4, 'round')
    # 止まった夕日(西南西、低い)
    sun = Sun((-.72, .37, .58), '#ffbe78'); sun.col = sun.col*4.8; I.sun = [(sun.d, sun, .012)]; I.sky = tuple(slin(hexc('#b4aacc'))*2.7); I.bounce = 1.22
    def gl(k=1., miss=.2, pat=stain_old, nx=5, ny=13): return lambda b, w, h: glass(b, w, h, nx, ny, pat, em=.62*k, stone=OLDT, miss=miss)
    def swin(sd, c, y, w, h, x=None, miss=.2, lit=True, d=.6):       # 日の入る窓
        if lit: o, u = {'w': ((x-.36, y, c), (0, 0, -1)), 's': ((c, y, x+.36), (-1, 0, 0))}[sd]; sun.window(o, u, w, h, 5, 13, stain_old)
        return (sd, c, y, w, h, d, 'ogive', gl(1. if lit else .34, miss, stain_old if lit else stain_dim))
    pat3 = lambda i, j: (i*7+j*13+(i*j) % 5) % 3; FL = (FLA, FLB, FLA.dim(1.08))
    def dust(x0, z0, x1, z1, n, s=.34):                                # 欠けた石くず
        for _ in range(n): k = g.uniform(.4, 1)*s; b.rock((g.uniform(x0, x1), .04, g.uniform(z0, z1)), (k, k*.55, k*.8), OLDT, sub=1)

    # ===== 玄関の広間 =====
    F = lambda i, j: 2 if i in (7, 8) else pat3(i, j) % 2
    H.floor('foyer', 1.12, (FLA, FLB, Paint(ROC, '#9c8b84', var=.04)), F); wins = [swin('s', q*6.4, 4.2, 1.9, 5.2, 24) for q in (-1, 1)]+[('w', 4.2, 4.0, 1.9, 5.0, .6, 'ogive', gl(.34, .1, stain_dim)), ('e', 4.2, 4.0, 1.9, 5.0, .6, 'ogive', gl(.34, .1, stain_dim)), ('w', 20.6, 4.0, 1.9, 5.0, .6, 'ogive', gl(.34, .1, stain_dim)), ('e', 20.6, 4.0, 1.9, 5.0, .6, 'ogive', gl(.34, .1, stain_dim))]
    def halfdoor(b, w, h):                                            # 片側だけ開いたまま動かない大扉。すき間から夕日
        C = curve(w, h); T = lambda x: float(top_at(C, x))
        with b.at(0, 0, -.1):
            for i in range(5): x = w*(i+.5)/10; b.box((x, T(x)/2-.05, 0), (w/10-.02, max(T(x)-.08, .2), .12), Paint(WOOD, '#5b4232', var=.12), r=.015)
            [b.box((w*.25, y, .08), (w*.46, .16, .05), IRON, r=.01) for y in (1., 2.6, 4.2)]
        with b.at(-w/2, 0, -.1, -1.1):
            for i in range(5): x = w*(i+.5)/10; b.box((x, T(w/2-x)/2-.05, 0), (w/10-.02, max(T(w/2-x)-.08, .2), .12), Paint(WOOD, '#5b4232', var=.12), r=.015)
            [b.box((w*.25, y, .08), (w*.46, .16, .05), IRON, r=.01) for y in (1., 2.6)]
        b.quad((w/2+2, .0, -7), (-w/2-2, .0, -7), (-w/2-2, .0, .2), (w/2+2, .0, .2), FLA) if False else b.quad((-w/2, 0, .4), (w/2, 0, .4), (w/2, 0, -2.4), (-w/2, 0, -2.4), FLA, n=(3, 3))
    H.walls('foyer', [('s', 0, 4.4, 6.8, .8, 'ogive', halfdoor)], wins, crown=False); xs = [-9, -4.4, 4.4, 9]; zs = [0, 6, 12, 18, 24]; gone = {(0, 0), (1, 0)}
    H.vaults('foyer', xs, zs, 6.9, [3.2, 4.4, 3.2], OLDV, OLDT, .42, (6, 6), lid=False, skip=gone, boss=OLDT)
    for x0, x1, z0, z1 in ((4.4, 9, 0, 24), (-9, 4.4, 6, 24)): b.quad((x0, 11.6, z0), (x1, 11.6, z0), (x1, 11.6, z1), (x0, 11.6, z1), Paint(PLA, '#5a4f4c'), n=(3, 6))
    I.on(-6.4, 3.0, 20, rubble, 2.1, 15, OLDT, .8); I.on(-3.2, 1.6, 60, rubble, 1.0, 6, OLDT, .5); b.wall(-6.7, 2.7, 1.6, 1.7, 0, 0, 1.2); I.on(-5.4, 4.4, 0, heatherbush, 0, .1, 0, .55); I.on(-7.6, 4.9, 0, heatherbush, 0, .1, 0, .45); I.on(-4.9, 2.7, 0, heatherbush, 0, .25, 0, .4)
    for q, z, s_ in ((-1, 9, 1), (1, 9, 2), (1, 17, 3)): b.on((q*8.96, 7.3, z, -q*np.pi/2), tapestry, 2.4, 4.6, BLUE if s_ != 2 else '#6d4a5c', True, '#b9a478', .35, s_)
    for q, z in ((-1, 6), (-1, 18), (1, 18), (1, 6)): I.on(q*7.9, z, -q*90, armorstand, 1.95, DUSTY) if (q, z) != (-1, 6) else None
    b.on((0, 0, 24-1.6), lambda b: None); [I.on(q*3.2, 21.6, 0, candelabra, 1.8, 5, 1.5, 8., True, IRON) for q in (-1, 1)]; I.on(6.9, 21.4, 200, chair_, 1.3, Paint(CLO, '#5f4d70'), OAKD); dust(-8, 1, 8, 23, 14)
    runner(b, [(20.5, 0), (1.0, 0)], 1.5, (Paint(CLO, '#6d3a48', var=.05, us=1.2), Paint(CLO, '#a48a58', var=.05), Paint(CLO, '#553040', var=.05)))

    # ===== 図書室 =====
    LX, LZ0, LZ1 = -22., -2., 24.; H.floor('library', 1.1, (Paint(WOOD, '#7a5a42', var=.10, us=.5), Paint(WOOD, '#6b4d39', var=.10, us=.5)), lambda i, j: (i//2+j) % 2, sub=2, var=.10)
    wins = [swin('w', z, 3.7, 2.2, 5.0, -33, m) for z, m in ((3.6, .55), (8.4, .2), (13.2, .3), (18.0, .15), (22.0, .35))]+[swin('s', x, 3.7, 2.2, 5.0, 24, .25) for x in (-28.6, -22, -15.4)]; H.walls('library', (), wins, crown=False); H.barrel('library', 7.5, 3.4, Paint(WOOD, '#8a6a50', var=.07, us=.5), 'z', (12, 12), OAKD, 4.33, .46)
    CS = Paint(WOOD, '#6a4a36', var=.08)
    def stack(b, L=5.4, h=4.0):                                        # 両面の本棚
        n = 2
        for sd in (0, 1):
            with b.at(0, 0, 0, sd*np.pi): [b.on((-L/2+L*(i+.5)/n, 0, .02), bookcase, L/n-.02, h, .44, .86, CS, False, False) for i in range(n)]
        for q in (-1, 1): b.box((q*(L/2+.03), h/2, 0), (.10, h+.1, .98), CS, r=.02, skip='y-'); b.on((q*(L/2+.09), h*.72, 0, q*np.pi/2), 'icon', 'book', .4, GOLD.dim(.8), .03)
        b.wall(0, 0, L/2+.1, .5, 0, 0, h)
    for q in (-1, 1):
        for z, k in ((5.6, 0), (8.9, 1), (17.2, 2), (20.6, 3)):
            if (q, k) == (1, 3): continue                               # 一つは倒れかけて、となりに寄りかかる
            I.on(LX+q*5.7, z, 0, stack)
    with b.at(LX+5.7, 0, 20.9, 0, -.40): stack(b)
    I.on(LX+5.4, 22.7, 0, bookspill, 30, 1.6); I.on(LX+2.5, 19.4, 0, bookspill, 12, .8); I.on(LX-3.0, 6.9, 0, bookspill, 10, .7); I.on(LX+3.2, 15.2, 0, bookspill, 8, .6)
    for i in range(3): I.on(-31.9+i*2.3, LZ0+.05, 0, bookcase, 2.24, 5.2, .5, .9, CS); I.on(-12.1-i*2.3, LZ0+.05, 0, bookcase, 2.24, 5.2, .5, .9, CS)
    for i in range(4): I.on(-11.05, 1.2+i*2.3+.2, -90, bookcase, 2.24, 5.2, .5, .85, CS); I.on(-11.05, 16.6+i*2.05, -90, bookcase, 2.0, 5.2, .5, .85, CS)
    I.on(-28.6, .4, 0, ladder, 5.2) if False else b.on((-29.2, 0, -1.0, 0, -.16), ladder, 5.0, .5); b.on((-12.6, 0, 6.6, -np.pi/2, -.16), ladder, 5.0, .5)
    with b.at(LX, 2.62, LZ0+.05): lady(b, 'lila'); frame_(b, 2., 2.8, .26, GOLD.dim(.92)); b.box((0, -1.98, .06), (1.5, .26, .07), GOLD.dim(.8), r=.02); b.on((0, 1.95, .1), crest, .6, GOLD.dim(.85)); [b.on((q*1.85, -.5, 0), sconce, .6, 6., False, GOLD.dim(.8)) for q in (-1, 1)]
    b.on((LX, 5.3, LZ0+.03), lambda b: (b.prism(ogive(4.2, 5.2, 6)-[0, 4.7], -.02, .02, Paint(PLA, '#7d6a6c', var=.02), r=0),)); [I.on(LX+q*2.7, -.95, 0, candelabra, 1.7, 5, .9, 7., True, GOLD.dim(.85)) for q in (-1, 1)]; I.light(LX, 4.7, .6, '#ffe6c4', .4, 6, dyn=False)
    I.on(LX, -1.45, 0, lambda b: [b.on((x, 0, 0), pot, .13, .26, CLAY, c) for x, c in ((-.75, '#b07ab0'), (.75, '#cdb4e6'))])
    for x, z, yw in ((LX-6.4, 13.0, 90), (LX+5.6, 11.3, 0)): I.on(x, z, yw, table, 2.2, 1.1, .78, OAKD); I.on(x, z, yw, lambda b: (b.on((.5, .79, .1, .3), openbook), b.on((-.55, .79, -.1), books, 5, .26), b.on((-.1, .79, .25), books, 2, .24), candles(b, 1, 0, .82, .14), b.wall(0, 0, 1.1, .55, 0, 0, .8))); b.light(x, 1.4, z, '#ffbd6e', .9, 6, 1)
    I.on(LX-6.4, 11.9, 10, chair_, 1.25, Paint(CLO, '#5f4d70'), OAKD); I.on(LX+5.4, 12.3, 170, chair_, 1.25, Paint(CLO, '#5f4d70'), OAKD); b.on((LX+3.4, .30, 13.4, 1.0, np.pi/2), chair_, 1.25, Paint(CLO, '#5f4d70'), OAKD, wall=False)
    for x, z in ((LX, 12.8), (LX, 20.)): b.on((x, 6.4, z), chandelier, 1.0, 8, 4.2, 0.0, 1., False, False, IRON) if False else None
    runner(b, [(22.5, 0), (2.2, 0)], .0) if False else b.on((LX, .012, 11.8), lambda b: b.grid([[(x, 0, z) for z in np.linspace(-9.6, 9.6, 14)] for x in (-1.5, -1.2, -.4, .4, 1.2, 1.5)], Paint(CLO, '#76507a', var=.05, us=1.1))); dust(-32, 0, -12, 23, 8, .2)

    # ===== 食堂 =====
    H.floor('dining', 1.1, FL, pat3); wins = [swin('s', x, 3.4, 2.2, 4.6, 24, .3) for x in (14.4, 21, 27.6)]+[('e', z, 3.4, 2.0, 4.2, .6, 'ogive', gl(.30, .15, stain_dim)) for z in (2.2, 19.6)]+[('n', 21, 3.4, 2.4, 4.4, .6, 'ogive', gl(.30, .3, stain_dim))]; H.walls('dining', (), wins, crown=False); H.beams('dining', 7.7, OAKD, 'x', 3.25, .40, .50); b.quad((11, 9.4, -2), (31, 9.4, -2), (31, 9.4, 24), (11, 9.4, 24), Paint(PLA, '#5a4f4c'), n=(3, 3))
    for z in np.arange(-2, 24.1, 6.5)[1:-1]: [b.beam((21+q*9.95, 4.6, z), (21+q*7.4, 7.2, z), .30, .34, OAKD, r=.03) for q in (-1, 1)]
    I.on(30.95, 11, -90, fireplace, 4.2, 3.2, OLDT, 1.1); TX = 20.4
    def longtable(b, L, w=1.9):
        n = 5; [b.box((-w/2+w*(i+.5)/n, .80, 0), (w/n-.015, .09, L), OAKD, r=.02, grain='z') for i in range(n)]; [b.box((0, .40, z), (w*.62, .74, .22), OAKD, r=.03) for z in np.linspace(-L/2+.8, L/2-.8, max(2, int(L/3)))]; b.wall(0, 0, w/2, L/2, 0, 0, .85)
    I.on(TX, 13.4, 0, longtable, 11.); b.on((TX+.1, -.02, 4.4, .10, .16), longtable, 5.0); b.on((TX, .855, 12.6), lambda b: b.grid([[(x, -.002 if abs(x) < 1 else -.42-.1*np.sin(z*3), z) for z in np.linspace(-4.5, 4.2, 16)] for x in (-1.0, -.96, -.5, .5, .96, 1.0)], Paint(CLO, '#d8c9b2', var=.05), flip=True, both=True))
    for i, z in enumerate(np.linspace(8.8, 18.2, 6)):
        for q in (-1, 1):
            k = (i*2+(q > 0)) % 7
            if k in (2, 5): b.on((TX+q*(2.6+.2*i % .7), .30, z+.3, g.uniform(0, 6), np.pi/2), chair_, 1.3, Paint(CLO, '#6d3a48'), OAKD, wall=False)
            else: I.on(TX+q*1.55, z, -q*90+g.uniform(-14, 14), chair_, 1.3, Paint(CLO, '#6d3a48'), OAKD)
            b.on((TX+q*.62, .86, z), lambda b: (plate(b), b.on((.24, 0, .1), goblet_)))
    for z in (10.5, 14.2, 17.0): b.on((TX, .86, z), candelabra, .55, 3, 1.3, 7., z == 14.2, GOLD.dim(.8), False)
    b.on((TX+4.6, .32, 17.6, .4, .32, .12), brokenlight, 1.35, IRON); b.wall(TX+4.6, 17.6, 1.1, 1.1, .4, 0, 1.); b.on((TX, 6.4, 6.4), chandelier, 1.35, 10, 1.1, .0, 1., False, True, IRON) if False else b.tube([(TX+3.6, 7.6, 16.8), (TX+3.62, 5.4, 16.82)], .025, IRON, seg=4)
    for q, z, s_ in ((1, 6.0, 5), (1, 15.7, 6)): b.on((30.95, 6.6, z, -np.pi/2), tapestry, 2.2, 4.0, '#6d4a5c' if s_ == 5 else BLUE, True, '#b9a478', .3, s_)
    b.on((11.05, 6.9, 5.4, np.pi/2), tapestry, 3.4, 4.2, '#54647e', True, '#b9a478', .2, 8); b.on((11.05, 6.9, 19.6, np.pi/2), tapestry, 3.0, 4.2, '#6d4a5c', True, '#b9a478', .4, 9); I.put('barrels', 13.0, .2, 20); I.put('crates', 28.6, -.4, -20); I.on(16.0, -1.3, 0, bench, 2.6, .5, .46, False, OAKD); dust(12, -1, 30, 23, 12, .24); I.chest(29.2, 1.2, -90)

    # ===== 枯れた中庭 =====
    CX0, CZ0, CX1, CZ1 = -16., -40., 16., -4.; IN = 3.7; H.walls('court', (), [('w', z, 3.1, 1.5, 2.6, .4, 'ogive', gl(.30, .3, stain_dim, 3, 7)) for z in (-31, -22, -13)]+[('e', z, 3.1, 1.5, 2.6, .4, 'ogive', gl(.45, .3, stain_old, 3, 7)) for z in (-31, -22, -13)], crown=True)
    tilefloor(b, (CX0, CZ1-IN, CX1, CZ1), 0, 1.15, FL, pat3, 2, seed=11); tilefloor(b, (CX0, CZ0, CX1, CZ0+IN), 0, 1.15, FL, pat3, 2, seed=12); [tilefloor(b, (x0, CZ0+IN, x0+IN, CZ1-IN), 0, 1.15, FL, pat3, 2, seed=13) for x0 in (CX0, CX1-IN)]
    gx0, gz0, gx1, gz1 = CX0+IN, CZ0+IN, CX1-IN, CZ1-IN; cx, cz = 0., -22.; hum = lambda x, z: .10*np.sin(x*.5+1)*np.cos(z*.42)+.05*np.sin(x*1.3+z*1.1); inn = lambda x, z: sstep(0, 1.6, np.minimum(np.minimum(x-gx0, gx1-x), np.minimum(z-gz0, gz1-z))); I.tops.append(lambda x, z, y: np.where((x > gx0) & (x < gx1) & (z > gz0) & (z < gz1), y+hum(x, z)*inn(x, z)-.02, y))
    nx, nz = 26, 30; X, Z = np.meshgrid(np.linspace(gx0, gx1, nx+1), np.linspace(gz0, gz1, nz+1), indexing='ij'); Y = hum(X, Z)*inn(X, Z)-.02; pth = np.minimum(np.abs(X)-1.6, np.abs(np.hypot(X-cx, Z-cz)-5.2)-1.3); mixk = sstep(-.3, .9, pth+.7*np.sin(X*1.7+Z)*.5)[..., None]; colr = lerp(A(hexc('#a3917c')), A(hexc('#8d8455')), mixk); b.grid(np.stack([X, Y, Z], -1), Paint(ROC, '#ffffff', var=.05, us=.4), shade=colr)
    for sd, L, nn in (('n', gx1-gx0, 5), ('s', gx1-gx0, 5), ('w', gz1-gz0, 6), ('e', gz1-gz0, 6)):
        p = {'n': (0, 0, gz0, 0), 's': (0, 0, gz1, np.pi), 'w': (gx0, 0, (gz0+gz1)/2, np.pi/2), 'e': (gx1, 0, (gz0+gz1)/2, -np.pi/2)}[sd]
        with b.at(*p): arcwall(b, L, 4.5, nn, L/nn-1.15, 3.7, .62, OLDW, OLDT)
    for x in (gx0, gx1):                                               # 四つ角の柱
        for z in (gz0, gz1): b.box((x, 2.25, z), (.84, 4.5, .84), OLDW, r=.05, skip='y- y+'); [b.box((x, y, z), (q, h, q), OLDT, r=.03, skip='y-' if y < 1 else '') for y, q, h in ((.18, 1.10, .56), (2.22, .98, .18), (4.58, 1.02, .24))]; b.wall(x, z, .5, .5, 0, 0, 4.5)
    ROOF = Paint(TIL, '#5e6478', var=.06, us=.5)
    def lean(a, c, n):                                                # 回廊の片流れ屋根(下からは板)
        a, c = A(a), A(c); d = unit(c-a); o = np.array([-d[2], 0, d[0]])
        P0, P1 = a-o*.45*0, c; hi, lo = 6.0, 4.62; Q = [[tuple(a+(c-a)*t+o*q+[0, y, 0]) for t in np.linspace(0, 1, n+1)] for q, y in ((0, hi), (IN*.5, (hi+lo)/2+.06), (IN+.55, lo-.12))]; b.grid(Q, ROOF, flip=True); b.grid([[tuple(A(p)-[0, .16, 0]) for p in r] for r in Q], PLANK.dim(.5)); [b.beam(tuple(a+(c-a)*t+[0, hi-.24, 0]), tuple(a+(c-a)*t+o*(IN+.3)+[0, lo-.24, 0]), .14, .18, OAKD, r=0) for t in np.linspace(.04, .96, n+1)]
    lean((CX0, 0, CZ0), (CX1, 0, CZ0), 10); lean((CX1, 0, CZ1), (CX0, 0, CZ1), 10); lean((CX0, 0, CZ1), (CX0, 0, -26), 6) if False else lean((CX0, 0, CZ1), (CX0, 0, CZ0), 10); lean((CX1, 0, CZ0), (CX1, 0, CZ1), 10)
    I.on(cx, cz, 20, lambda b: (b.lathe([(3.15, -.05), (3.15, .52), (3.05, .62), (2.75, .62), (2.70, .54), (2.70, .10), (0, .10)], OLDT, seg=12, sharp=30), b.on((0, .1, 0), statue_knight, OLDT.dim(1.02), 1.5), b.post(0, 0, 3.15, 0, .7), [b.rock((1.9*np.cos(t), .12, 1.9*np.sin(t)), (.5, .3, .4), OLDT, sub=1) for t in (.3, 1.4, 3.3, 4.6)]))
    for x, z, h, sd, l in ((8.2, -31.2, 8.4, 3, -.2), (-8.4, -30.4, 6.6, 8, .22), (8.6, -12.4, 6.0, 14, -.3), (-8.0, -12.0, 7.2, 21, .28)): I.on(x, z, 0, deadtree, h, sd, .34+.02*h, l)
    pts = [(x, float(I.y(x, z)), z) for x, z in zip(g.uniform(gx0+.5, gx1-.5, 260), g.uniform(gz0+.5, gz1-.5, 260)) if abs(x) > 1.9 and not 3.4 < np.hypot(x-cx, z-cz) < 6.6 and np.hypot(x-cx, z-cz) > 3.4]; drygrass(b, pts)
    HF = [(-9.6, -24.5), (9.8, -23.2), (6.6, -34.0), (-6.2, -15.0)]
    for i, (x, z) in enumerate(HF): I.flower(x, z); [I.on(x+g.uniform(-1.3, 1.3)*1.2, z+g.uniform(-1.3, 1.3)*1.2, 0, heatherbush, 0, .05, 0, g.uniform(.28, .48)) for _ in range(5)]
    for x, z in ((11.0, -8.9), (-11.0, -35.2), (11.2, -34.8)): I.on(x, z, 0, rubble, 1.1, 7, OLDT, .45)
    for x, yw in ((-10.8, 0), (10.8, 0)): I.on(x, CZ0+.75, yw, bench, 2.0, .46, .44, False, OLDT); b.wall(x, CZ0+.75, 1.0, .26, 0, 0, .5)
    for q in (-1, 1):
        with b.at(q*(gx1-.1)*0+q*15.95, 0, -27.2, -q*np.pi/2): deadvine(b, -3.5, .2, 3.5, 8.8, 40)
        with b.at(q*8., 0, CZ0+.05): deadvine(b, -4, 4.6, 4, 9.2, 26)
    for sd, a in (('n', 0), ('s', np.pi), ('e', -np.pi/2), ('w', np.pi/2)):                              # 胸壁
        L = 32 if sd in 'ns' else 36; n = int(L/1.7)
        with b.at(*{'n': (0, 9.4, CZ0), 's': (0, 9.4, CZ1), 'e': (CX1, 9.4, -22), 'w': (CX0, 9.4, -22)}[sd], a): [b.box((-L/2+L*(i+.5)/n, .42, -.3), (L/n*.58, .84, .5), OLDW, r=.04, skip='y-') for i in range(n) if (i*7+len(sd)*3) % 9 not in (2, 5)]; b.quad((-L/2, 0, 0), (L/2, 0, 0), (L/2, 0, -1.0), (-L/2, 0, -1.0), OLDT, n=(8, 1))
    # 庭から見た広間の外: 西の半分がくずれた破風と、残った屋根
    with b.at(0, 0, -.04, np.pi): b.prism([(-q[0], q[1]) for q in ((-9.6, 8.8), (9.6, 8.8), (9.6, 12.0), (5.2, 14.52), (4.3, 14.5), (4.2, 13.7), (3.1, 13.6), (3.0, 12.7), (1.4, 12.6), (1.3, 12.0), (-1.9, 11.9), (-2.0, 11.5), (-5.0, 11.5), (-5.1, 12.1), (-6.9, 12.2), (-7.0, 11.6), (-8.6, 11.6), (-8.7, 12.2), (-9.6, 12.2))], 0, .6, OLDW, r=0, back=True)
    b.on((0, 0, 15.6), hallroof, 18.4, 17.6, 12.1, 5.4, Paint(TIL, '#565d74', var=.06, us=.35), .5, OLDT)
    for x, w, y, h in ((-22, 22.8, 11.4, 6.2), (21, 20.8, 9.7, 5.4)):          # 図書室と食堂の屋根
        b.on((x, 0, 11), hallroof, w, 26.4, y, h, Paint(TIL, '#565d74', var=.06, us=.35), .5, OLDT)
        with b.at(x, 0, -2.16, np.pi): b.panel(w, y+h, [], OLDW, y0=8.6, step=1.8, top=lambda u, w=w, y=y, h=h: y+h*(1-abs(u)/(w/2))-.12); b.beam((-w/2-.3, y-.1, .2), (0, y+h+.1, .2), .42, .3, OLDT, r=.03); b.beam((w/2+.3, y-.1, .2), (0, y+h+.1, .2), .42, .3, OLDT, r=.03)
    with b.at(0, 0, 6.75, np.pi): b.prism([(-9.4, 11.7), (9.4, 11.7), (9.4, 12.0), (0, 17.3), (-9.4, 12.0)], 0, .1, PLANK.dim(.6), r=0, back=True); [b.beam((q*x, 12.1+5.3*(1-x/9.4)-.25, -.6), (q*x, 12.1+5.3*(1-x/9.4)-.25, .5+.35*((x*7) % 2)), .24, .28, OAKD, r=.02) for q in (-1, 1) for x in (1.6, 4.2, 6.8, 8.9)]
    # 壁の向こうに見える塔と大屋根
    b.on((0, 0, -58.5, 0), hallroof, 30, 31, 12.6, 8.5, Paint(TIL, '#565d74', var=.06, us=.35), .6, OLDT); b.on((0, 0, -42.88), lambda b: b.prism([(-15.4, 9.0), (15.4, 9.0), (15.4, 12.5), (0, 21.0), (-15.4, 12.5)], -.1, 0., OLDW, r=0)); b.on((0, 14.6, -42.83), rose, 0, 0, 1.7, OLDT, .05, .4)
    rtower(b, 21.5, -41.5, 3.6, 0, 17.5, OLDW, 9.5, 'spire', [(-120, 12.5, .8, 2.2), (-60, 8.8, .8, 2.2)], (10, 16.6), seg=16, wall=False, paint=Paint(TIL, '#565d74', var=.06, us=.5), trim=OLDT)
    b.on((-21.5, 0, -40.8), lambda b: (b.grid([[(3.9*np.cos(t)*k, y+(2.6*np.sin(t*2+.6)+1.1*np.sin(t*5) if j == 4 else 0), 3.9*np.sin(t)*k) for t in np.arange(20)/20*TAU] for j, (y, k) in enumerate(((0, 1.06), (5, 1.02), (10, 1.), (14, 1.), (17.5, 1.)))], OLDW, closed=True, both=True, flip=True), b.lathe([(3.85, 9.8), (4.12, 9.9), (4.12, 10.3), (3.85, 10.4)], OLDT, seg=20), [b.box((3.9*np.cos(t)*1.0, y, 3.9*np.sin(t)*1.0), (.3, .5, .7), OLDW, r=.04, rot=ry(-t)) for t, y in ((.8, 20.2), (1.2, 20.4), (3.6, 19.9))]))
    rtower(b, 20.6, -3.4, 2.7, 0, 13.0, OLDW, 7.5, 'spire', [(-90, 9.8, .7, 1.9)], (12.2,), seg=14, wall=False, paint=Paint(TIL, '#565d74', var=.06, us=.5), trim=OLDT); I.chest(-10.4, -37.8, 20)

    # ===== 舞踏の間 =====
    BZ0, BZ1 = -74., -43.; BC = (BZ0+BZ1)/2; W1, W2, W3 = Paint(WOOD, '#a27a52', gloss=.4, var=.08, us=.6), Paint(WOOD, '#6d4c38', gloss=.4, var=.08, us=.6), Paint(WOOD, '#c79e6a', gloss=.4, var=.08, us=.6); sz = 30/28.
    def parq(i, j): x, z = (i-13.5), (j-14.5); r = np.hypot(x, z); a = np.arctan2(z, x); s8 = np.cos(a*8); return 2 if 10.6 < r < 11.8 else 1 if r < 10.6 and r > 3+4.2*(s8*.5+.5)+1.0 and (i+j) % 2 else 2 if r < 3+4.2*(s8*.5+.5) and (int(r) % 3) else 1 if r < 2 else (i+j) % 2
    tilefloor(b, (-15, BZ0, 15, BZ1), 0, sz, (W1, W2, W3), parq, sub=2, seed=16, var=.09)
    wins = [swin('w', z, 2.2, 2.6, 6.6, -15, m, True) for z, m in ((-70.2, .2), (-64.35, .35), (-58.5, .15), (-52.65, .5), (-46.8, .25))]+[('e', z, 2.2, 2.6, 6.6, .6, 'ogive', gl(.34, .2, stain_dim)) for z in (-70.2, -64.35, -58.5, -52.65, -46.8)]
    H.walls('ball', (), wins, wall=Paint(PLA, '#a8959a', var=.03, us=.4), crown=True, h=8.6); H.barrel('ball', 8.6, 4.6, Paint(PLA, '#9f8f98', var=.02, us=.3), 'z', (14, 10), GOLD.dim(.72), 5.17, .44, lid=False)
    for z0 in (BZ0, BZ1): sg = 1 if z0 == BZ0 else -1; u = np.linspace(-1, 1, 15); b.grid([[(q*15, 8.5, z0) for q in u], [(q*15, 8.6+4.6*prof(q), z0) for q in u]], Paint(PLA, '#a8959a', var=.03, us=.4), flip=sg < 0)
    MIR = Paint(MET, '#8e93ae', gloss=.95, var=.01)
    for z in (-67.3, -61.45, -55.6, -49.75):
        for q in (-1, 1):
            with b.at(q*14.97, 0, z, -q*np.pi/2):                       # ひびの入った姿見と金の柱形
                O = ogive(1.7, 5.4, 6)+[0, .9]; b.prism(O, 0, .03, MIR); m = np.concatenate([O, O[:1]]); b.tube([(x, y, .05) for x, y in m], .075, GOLD.dim(.85), seg=5, cap=False); [b.tube([(.2+.0*i, 3.2, .035), (.2+.5*np.cos(a), 3.2+.7*np.sin(a), .035), (.2+.9*np.cos(a+.2), 3.2+1.4*np.sin(a+.2), .035)], .006, INK, seg=3, cap=False) for i, a in enumerate((.4, 1.7, 2.9, 4.1, 5.4)) if (z+q) % 2 > .7]; b.box((0, .45, .10), (1.9, .5, .2), GOLD.dim(.6), r=.03)
    for z in (-70.2, -64.35, -58.5, -52.65, -46.8):
        for q in (-1, 1):
            for e in (-1, 1): b.on((q*14.9, 8.3, z+e*1.55, -q*np.pi/2), drape, .85, 8.1-(.9 if (z*3+e+q) % 3 > 1.8 else .1), Paint(CLO, '#7c4a62', var=.04, us=1.), 3, .07, 0., 0., 9, None)
    b.on((3.6, .25, -60.2, .3, .16, .10), brokenlight, 2.3); b.wall(3.6, -60.2, 1.5, 1.5, .3, 0, .9); b.tube([(3.0, 13.0, -59.4), (3.05, 8.2, -59.5), (3.2, 7.6, -59.6)], .035, GOLD.dim(.7), seg=5); I.on(4.5, -58.1, 0, rubble, .7, 5, OLDV, .22)
    b.on((-9.6, 0, -71.6), lambda b: (b.box((0, .14, 0), (8.4, .28, 4.0), Paint(WOOD, '#7a5a42', var=.08), r=.03, skip='y-'), b.on((-1.6, .28, -.4, .5), harp), b.on((1.5, .28, -.3, -.5), chair_, 1.1, Paint(CLO, '#7c4a62'), OAKD), b.on((2.8, .56, .7, 1.2, np.pi/2), chair_, 1.1, Paint(CLO, '#7c4a62'), OAKD, wall=False), [b.on((x, .28, z, y), lambda b: (b.tube([(0, 0, 0), (0, 1.1, 0)], .02, BRASS, seg=4), b.box((0, 1.2, .02), (.46, .34, .02), DARKWOOD, r=.0, rot=rx(-.3)), b.on((0, 1.2, .05, 0, -.3), 'box', (0, 0, 0), (.36, .26, .01), Paint(PAP, '#eadfc8'), r=0))) for x, z, y in ((.4, .9, .1), (-.4, 1.1, -.3))])); b.wall(-9.6, -71.6, 4.2, 2.0, 0, 0, .6)
    for i in range(9): x, z = g.uniform(-9, 11), g.uniform(-70, -47); b.on((x, .02, z, g.uniform(0, 3)), 'box', (0, 0, 0), (.30, .008, .22), Paint(PAP, '#eadfc8', var=.06), r=0) if abs(x) > 1.5 else None
    for x, z in ((12.9, -45.2), (-12.9, -45.2), (12.9, -72.0)): I.on(x, z, 0, candelabra, 1.9, 7, 0., 1., False, GOLD.dim(.7))
    I.chest(12.6, -69.6, -120); dust(-14, -73, 14, -44, 8, .2); I.on(1.8, -45.4, 0, ghostlight, .9, 8., '#c9a6ff', True); I.on(-1.8*1.6, -72.6, 0, ghostlight, .9, 8., '#c9a6ff', True); I.on(1.8*1.6, -72.6, 0, ghostlight, .9, 8., '#c9a6ff', True)

    # ===== 円卓の間 =====
    RX, RZ, RR = 0., -99., 22.; TZ = -107.6; N = 24; DR = 7.4; DYs = .32
    I.tops.append(lambda x, z, y: np.where(np.hypot(x-RX, z-TZ) < DR, DYs, np.where(np.hypot(x-RX, z-TZ) < DR+.7, DYs/2, y)))
    def rp(i, j): x, z = i-19.5, j-19.5; r = np.hypot(x, z); return 2 if 8.2 < r < 9.6 or r < 1.5 else 1 if r < 8.2 and (int(np.floor((np.arctan2(z, x)/TAU*10) % 10)) % 2) else pat3(i, j) % 2
    tilefloor(b, (-22.4, -121.4, 22.4, -76.6), 0, 1.12, (FLA, FLB, Paint(ROC, '#9c8a72', var=.05)), rp, sub=2, seed=18, inside=lambda x, z: (np.hypot(x-RX, z-RZ) < 23.2) & (np.hypot(x-RX, z-TZ) > DR-1.2))
    w12 = [30., 60., 120., 150., 210., 240., 270., 300., 330.]; WY, WW, WH = 3.4, 2.5, 6.2; wn = []
    for a in w12:
        t = np.radians(a); n_ = A([-np.sin(t), 0, -np.cos(t)]); litw = -(n_ @ sun.d) > .12; p = A([RX+RR*np.sin(t), 0, RZ+RR*np.cos(t)]); u = np.cross([0, 1., 0], n_)
        if litw: sun.window(tuple(p-n_*.36+[0, WY, 0]), tuple(u), WW, WH, 5, 13, stain_old)
        wn.append((a, WY, WW, WH, .6, 'ogive', gl(1. if litw else .34, (.5 if int(a) in (270, 300) else .2), stain_old if litw else stain_dim)))
    def stairhole(b, w, h):                                           # 壁の奥へ下りる階段。横の壁は開口の縁より少し外に置く(同じ面に重ねると、ちらつく)
        W = w/2+.03; h += .7                                          # 天井は縁より高く。同じ高さだと、見上げたとき縁の先から外が見える
        with b.at(0, 0, .5):
            S = OLDT.dim(.95); [b.box((0, -.10-.24*i, -.35-.42*i), (2*W, .24, .46), S, r=.03, skip='y- z-') for i in range(11)]; [b.quad(*[(q*W, y, z) for y, z in (((h, -.36), (-3.4, -.36), (-3.4, -5.2), (h, -5.2)) if q < 0 else ((-3.4, -.36), (h, -.36), (h, -5.2), (-3.4, -5.2)))], OLDW.dim(.8), n=(5, 6)) for q in (-1, 1)]; b.quad((-W, -3.4, -5.2), (W, -3.4, -5.2), (W, h, -5.2), (-W, h, -5.2), Paint(ROC, '#1c1826')); b.quad((-W, h, -.36), (W, h, -.36), (W, h*.25, -5.2), (-W, h*.25, -5.2), OLDW.dim(.6), n=(2, 4)); b.light(0, -1.2, -4.2, '#b79adf', 2.6, 6, 1, 2); b.light(0, .7, -2.0, '#a98fd8', .8, 4, 1, 2)
    HW, HH = 2.7, 4.0; H.ring('round', N, [(180, HW, HH, .5, 'ogive', stairhole)], wn, crown=True)
    # 屋根: 半球を肋で受け、西の一角がくずれている
    ys, rise, m = 11., 6.6, 48; el = np.linspace(0, np.pi/2*.84, 8); hole = lambda i, k: (k >= 3 and 33 <= i <= 38) or (k >= 5 and 31 <= i <= 40); th = lambda i: np.radians(i*360/m); PT = lambda i, k: (RX+22.2*np.cos(el[k])*np.sin(th(i)), ys+rise*np.sin(el[k])/np.sin(el[-1]), RZ+22.2*np.cos(el[k])*np.cos(th(i))); dm = Paint(PLA, '#9d8f92', var=.03, us=.3)
    for i in range(m):
        for k in range(7):
            if not hole(i, k): b.quad(PT(i+1, k), PT(i, k), PT(i, k+1), PT(i+1, k+1), dm, shade=None)
    TH = .26; PO = lambda i, k: tuple(A(PT(i, k))+TH*unit(A([np.cos(el[k])*np.sin(th(i)), 1.3*np.sin(el[k]), np.cos(el[k])*np.cos(th(i))]))); gone_ = lambda i, k: 0 <= k < 7 and hole(i % m, k); tl = Paint(TIL, '#5e6478', var=.06, us=.5)
    for i in range(m):                                                 # 屋根の外側と、割れ口の厚み。外側が無いと、肋の上が日に当たって、内側の縁に白い粒がならぶ
        for k in range(7):
            if hole(i, k): continue
            b.quad(PO(i, k), PO(i+1, k), PO(i+1, k+1), PO(i, k+1), tl)
            for go, p, q in ((gone_(i-1, k), (i, k), (i, k+1)), (gone_(i+1, k), (i+1, k+1), (i+1, k)), (gone_(i, k-1), (i+1, k), (i, k)), (gone_(i, k+1), (i, k+1), (i+1, k+1))):
                if go: b.quad(PT(*p), PO(*p), PO(*q), PT(*q), OLDT)
    for i in range(2, m, 4):
        t = th(i); kk = [k for k in range(8) if not (hole(i % m, min(k, 6)))]; b.tube([tuple(A(PT(i, k))+[0, -.12, 0]) for k in kk], .24, OLDT, seg=6); b.on((RX+21.75*np.sin(t), 0, RZ+21.75*np.cos(t), t+np.pi), pier, 11.0, .34, OLDT, OLDT, True, 8, 4)
    rO = 22.2*np.cos(el[-1]); b.lathe([(rO+.3, ys+rise+.6), (rO-.35, ys+rise+.5), (rO-.35, ys+rise-.45), (rO+.1, ys+rise-.4)], OLDT, seg=32, c=(RX, 0, RZ)); b.lathe([(rO, ys+rise+.5), (rO*.6, ys+rise+2.2), (0, ys+rise+3.0)], dm, seg=24, c=(RX, 0, RZ)) if False else None
    for r_, y_ in ((DR, DYs), (DR+.7, DYs/2)): b.lathe([(r_, y_-DYs/2-.02), (r_, y_), (r_-.72 if r_ > DR else 0, y_)], FLA.dim(1.05), seg=48, c=(RX, 0, TZ)) if r_ > DR else b.lathe([(r_, y_-DYs/2-.02), (r_, y_), (r_-.5, y_)], OLDT, seg=48, c=(RX, 0, TZ))
    tilefloor(b, (-7.4, TZ-7.4, 7.4, TZ+7.4), DYs+.002, .82, (FLA.dim(1.05), FLB.dim(1.05)), sub=2, seed=19, inside=lambda x, z: np.hypot(x-RX, z-TZ) < DR-.35, under=False); b.lathe([(DR-.4, DYs-.012), (0, DYs-.012)], FLB.dim(.8), seg=32, c=(RX, 0, TZ))
    with b.at(RX, DYs, TZ):
        b.lathe([(1.25, 0), (1.25, .18), (.95, .30), (.85, .74), (1.05, .86)], OLDT, seg=12, sharp=30); b.on((.12, .84, 0, 0, 0, -.02), rtable, 1); b.on((-1.35, .52, .1, 0, .0, .30), rtable, -1); b.post(0, 0, 3.3, 0, 1.); b.wall(-2.6, 0, 1.7, 2.7, 0, 0, 1.); I.on(RX-3.6, TZ+2.8, 0, rubble, .8, 6, OLDT, .3)
        cs = [('chair1', 200), ('chair2', 245), ('chair3', 290), ('chair4', 70), ('chair5', 115), ('chair6', 160)]
        for i, (nm, a) in enumerate(cs):
            t = np.radians(a); x, z = 4.75*np.sin(t), 4.75*np.cos(t); yaw = a+180
            b.on((x, 0, z, np.radians(yaw)), highchair, OLDT if i < 5 else OLDT.dim(1.08), [BLUE, '#8a4a4a', '#5c4b78', '#4f6a58', '#a8823f', '#c9b9dc'][i], 2.6, i); I.spot(nm, RX+x+.55*np.sin(np.radians(yaw)), TZ+z+.55*np.cos(np.radians(yaw)), yaw)
    for i, a in enumerate(np.arange(10)*36.+18):                       # 十の誓約を刻んだ石。円い列に並ぶ
        t = np.radians(a); x, z = RX+8.9*np.sin(t), RZ+3.0+8.9*np.cos(t)
        if np.hypot(x-RX, z-TZ) < DR+1.6: continue
        b.on((x, .0, z, t), lambda b: (b.lathe([(.52, -.03), (.52, .035), (.46, .05), (0, .05)], OLDT.dim(.85), seg=14), b.lathe([(.38, .052), (.33, .056)], Paint(NON, '#c9a6ff', slot=GLOW, em=.35), seg=14), b.on((0, .052, 0, 0, -np.pi/2), 'icon', ('shield', 'star', 'moon', 'sword', 'book', 'key', 'ring', 'leaf', 'bell' if False else 'star', 'crown' if False else 'shield')[i], .40, GOLD.dim(.8), .006)))
    for a in (90,): t = np.radians(a); b.on((RX+21.86*np.sin(t), 9.2, RZ+21.86*np.cos(t), t+np.pi), tapestry, 3.2, 6.2, BLUE if a % 60 else '#6d4a5c', True, '#b9a478', .3, int(a))
    for a in (60, 120, 240, 300): t = np.radians(a); I.on(RX+19.9*np.sin(t), RZ+19.9*np.cos(t), a+180, armorstand, 2.05, DUSTY)
    for x, z, k, dy in ((-3.6, TZ-5.4, 1.5, True), (3.6, TZ-5.4, 1.5, True), (-6.4, TZ+5.6, 1.6, True), (6.4, TZ+5.6, 1.6, True)): I.on(x, z, 0, candelabra, 1.85, 7, k, 9., dy, IRON)
    I.on(-15.5, -106.0, 30, rubble, 2.4, 16, OLDT, .9); b.wall(-15.9, -106.2, 1.9, 1.8, .5, 0, 1.); I.on(-13.0, -104.2, 0, heatherbush, 0, .05, 0, .5); I.on(-16.6, -103.2, 0, heatherbush, 0, .05, 0, .42); dust(-14, -114, 14, -82, 14, .26)
    slab = lambda k: k.on((RX, 0, RZ-RR+.02), lambda k: (k.prism(np.concatenate([[(-HW/2-.02, -.05)], curve(HW+.04, HH+.02), [(HW/2+.02, -.05)]])[::-1], -.24, .0, OLDW.dim(1.06), r=.04), k.on((0, 2.1, .0), crest, 1.7, OLDT.dim(1.1), OLDT.dim(.86)))); I.states = [('off_slab', slab)]; I.extra['slide'] = {'off_slab': [0, -4.3, 0]}

    # ===== 立ち位置 =====
    I.spot('entry', 0, 20.6, 180); I.spot('exit', 0, 22.6, 0); I.spot('portrait', LX, LZ0+.95, 0); I.spot('library_c', LX+1.5, 1.9, 194); I.spot('boss', 0, -98.4, 0); I.spot('boss_c', 0, -88.4, 180); I.spot('hidden', 0, RZ-RR+2.0, 0)
    # ===== 光の筋 =====
    def beam_(p, w, h, u, L, c, nm, k=.05):
        o = A(p); u = A(u, ); d = -sun.d
        def f(q, o=o, u=u):
            for s_ in (1., .55): q.grid([[tuple(o+d*t+A([0, 1, 0])*np.sin(a)*h*.46*s_+u*np.cos(a)*w*.46*s_) for a in np.arange(12)/12*TAU] for t in np.linspace(0, L, 9)], Paint(NON, c, var=0), closed=True)
        I.shafts.append((nm, f, lambda P: k*sstep(-.3, 2.4, P[:, 1])*sstep(L+.5, L*.35, (P-o) @ d)))
    for i, z in enumerate((3.6, 8.4, 13.2, 18.0, 22.0)): beam_((-32.9, 6.0, z), 2.2, 5., (0, 0, 1), 15, '#ffd29a', f'l{i}', .045)
    for i, x in enumerate((-28.6, -22, -15.4)): beam_((x, 6.0, 23.9), 2.2, 5., (1, 0, 0), 15, '#ffd29a', f'ls{i}', .04)
    for i, x in enumerate((14.4, 21, 27.6)): beam_((x, 5.6, 23.9), 2.2, 4.6, (1, 0, 0), 14, '#ffd29a', f'd{i}', .045)
    for i, x in enumerate((-6.4, 6.4)): beam_((x, 6.6, 23.9), 1.9, 5.2, (1, 0, 0), 16, '#ffd29a', f'f{i}', .045)
    for i, z in enumerate((-70.2, -64.35, -58.5, -52.65, -46.8)): beam_((-14.9, 5.4, z), 2.6, 6.6, (0, 0, 1), 16, '#ffcf9a', f'b{i}', .05)
    for i, a in enumerate((270, 300, 330)): t = np.radians(a); beam_((RX+21.8*np.sin(t), 6.6, RZ+21.8*np.cos(t)), 2.5, 6.2, (np.cos(t), 0, -np.sin(t)), 19, '#ffcf9a', f'r{i}', .055)
    beam_((-6.5, 11.5, 3.0), 4.6, 5.0, (0, 0, 1), 11, '#e8c8c8', 'hole', .03)
    H.ceil(); I.zones = [dict(x=0, z=-22, r=16, f=9, air=dict(up='#b9a9c6', dn='#a88874', amb=.22, fog='#d79a7c', d=.005, sky='#6f77a8'))]
    I.air = dict(up='#a395bb', dn='#8a7068', amb=.19, body=1.8, fog='#a57866', d=.0055, max=.62, key='#ffd9a8', keyk=.62, keyd=[-.45, .80, .36], shadow=.62, sky='#6b70a0', glow='#ff9a54', glowk=.9, cloud='#ffc6a0', cloud2='#8b7a9c', far=130); I.pal = {1: '#c9b9a4', 2: '#5e6478', 3: '#6d4f3a', 4: '#6d4a5c'}
    return I.finish((-35, -123, 33, 26), 16.)
def goblet_(b): b.lathe([(.05, 0), (.015, .02), (.013, .09), (.045, .13), (.05, .19), (.043, .19), (0, .13)], GOLD.dim(.8), seg=8)
