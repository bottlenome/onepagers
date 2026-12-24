"""古城・深層(deep): 円卓の奥の隠し階段の、さらに下。

地下の回廊 → 名を納めた堂 → 四つの小部屋 → 五人の焚き火の跡。
ここにだけ、遠い昔の「小さな画面の中の世界」の面影が、升目のモザイクになって残っている。"""
from arch_hall import *
from arch_pixel import *
from arch_ink import put_strokes, GLY
from arch_root import root, carve

DW = Paint(STN, '#85849c', var=.03, hue=.012, us=.40); DT = Paint(ROC, '#aaa6b8', var=.05, us=.7); DV = Paint(PLA, '#76769a', var=.03, us=.35); FA = Paint(ROC, '#918ea2', var=.05, us=.6); FB = Paint(ROC, '#737189', var=.05, us=.6); FG = Paint(ROC, '#a98f66', var=.06, us=.6)
LILA = '#b79adf'; GHOST = '#cdbaff'; WARM = '#ffbd6e'; MOON = '#cfd8ff'; STEM = Paint(LEA, '#5c7d4c', var=.06)

# ---------- 小さな物 ----------
def ghost(b, k=1., rng=7., col=GHOST, dyn=False, s=1.):
    """紫の火の、鉄の皿"""
    b.lathe([(.09*s, 0), (.12*s, .03*s), (.045*s, .09*s), (.04*s, .20*s), (.12*s, .28*s), (.10*s, .32*s), (0, .28*s)], IRON, seg=7); b.lathe([(0, .30*s), (.05*s, .40*s), (.03*s, .54*s), (0, .70*s)], Paint(NON, col, slot=FIRE, em=.75), seg=5); k and b.light(0, .62*s, .06, col, k, rng, 1, 0 if dyn else 2)
def zinnia(b, x, y, z, h=.34, col='#dd5a4a', r=.075):
    """百日草: 段になった花びら、黄色のまんなか、向かいあう葉"""
    a = b.u(0, TAU); tx, tz = .05*np.cos(a), .05*np.sin(a); b.tube([(x, y, z), (x+tx*.4, y+h*.5, z+tz*.4), (x+tx, y+h, z+tz)], .008, STEM, seg=3, cap=False)
    with b.at(x+tx, y+h, z+tz, a, -np.pi/2+.35):
        for q, n, zz, f in ((r, 10, 0., .86), (r*.72, 9, .014, 1.), (r*.44, 7, .028, 1.12)): t = np.arange(n*2)/(n*2)*TAU+zz*30; rr = np.where(np.arange(n*2) % 2, q*.74, q); b.prism(np.stack([rr*np.cos(t), rr*np.sin(t)], 1), zz, zz+.012, Paint(CLO, col, var=.05).dim(f), r=0)
        b.prism(oval(0, 0, r*.20, r*.20, 6), .03, .05, Paint(NON, '#f4c95a', em=.05), r=0)
    for q in (0, np.pi): b.card((x+tx*.4+.06*np.cos(a+q), y+h*.48, z+tz*.4+.06*np.sin(a+q)), (0, 1, .2), .13, .10, 6, A(hexc('#6d8f58')), sway=.1)
def zinnias(b, n, r, seed=0, cols=('#dd5a4a', '#e58a4c', '#e6a0b4', '#f0d27a', '#c76bb0')):
    g = np.random.default_rng(seed)
    for i in range(n): a = g.uniform(0, TAU); q = r*np.sqrt(g.uniform()); zinnia(b, q*np.cos(a), 0, q*np.sin(a), g.uniform(.22, .44), cols[int(g.integers(len(cols)))], g.uniform(.06, .085))
def floorpix(b, art, px, em=0., seed=1, **k):
    """床に寝かせた升目の絵。局所 -z が絵の上"""
    n = len(rows(art[1]))
    with b.at(0, .012, n*px/2, 0, -np.pi/2): pixels(b, art, px, 0., em=em, seed=seed, **k)
def bar(n, k): return [('#'*k+'-'*(n-k))]*2
def namebox(b, text, icon, bars, px=.108, em=.2):
    """名前の窓: 名、棒の目盛り、しるしの絵"""
    ex = [(icon[1], icon[0], 22.0, 4)]
    for i, (n, k, c) in enumerate(bars): ex.append((bar(n, k), {'#': c, '-': '#4a4560'}, -28+n/2, 7.0-3.4*i))
    window_(b, text, px, 64, 24, ex, em=em)
def urn(b, col='#9c93a8', s=1.): b.lathe([(.07*s, 0), (.13*s, .04*s), (.17*s, .17*s), (.13*s, .31*s), (.07*s, .35*s), (.10*s, .39*s), (0, .42*s)], Paint(PLA, col, gloss=.25, var=.08), seg=7)
def loculi(b, nx, ny, w, h, seed=0, lit=.10):
    """名を納めた棚(壁面 z=0、下のまんなかが原点)。一つずつに、だれかの小さな物"""
    g = np.random.default_rng(seed); D = .46; cw, ch = w/nx, h/ny; S = DT.dim(.90); nm = []
    for j in range(ny+1): b.box((0, j*ch, D/2), (w+.10, .12, D), S, r=0, skip='z- x- x+' if j < ny else 'z-')
    for i in range(nx+1): b.box((-w/2+i*cw, h/2, D/2-.012), (.10, h, D-.024), S, r=0, skip='z- y+ y-')
    b.box((0, h+.15, D/2+.02), (w+.34, .18, D+.10), DT, r=.03, skip='z-'); b.wall(0, D/2, w/2, D/2, 0, 0, h)
    for i in range(nx):
        for j in range(ny):
            x = -w/2+(i+.5)*cw; y = j*ch+.06; u = g.uniform(); z = D*.55
            if u < .30: b.on((x+g.uniform(-.06, .06), y, z), urn, ['#a79bb4', '#8d93a8', '#b3988a', '#c0b6a2'][int(g.integers(4))], g.uniform(.95, 1.35))
            elif u < .44: s = g.uniform(.24, .34); b.box((x, y+s*.35, z), (s*1.3, s*.7, s*.9), Paint(WOOD, '#7d6152', var=.12), r=0, skip='y- z-'); b.box((x, y+s*.35, z), (.05, s*.71, s*.92), Paint(CLO, ['#a8485a', '#7f6bb0', '#c9a45c', '#5f7fa8'][int(g.integers(4))]), r=0, skip='y- z-')
            elif u < .44+lit: b.on((x, y, z), ghost, 0, 1, WARM if g.uniform() < .5 else GHOST, False, .72)
            elif u < .66: b.lathe([(.05, 0), (.045, .05+.10*g.uniform()), (0, .12)], WAX.dim(.8), seg=5, c=(x-.08, y, z)); b.lathe([(.045, 0), (.04, .16), (0, .17)], WAX.dim(.85), seg=5, c=(x+.09, y, z-.04))
            elif u < .78: [b.box((x+g.uniform(-.03, .03), y+.015+.03*k, z), (.26, .022, .19), Paint(PAP, '#cdbfa8', var=.10), r=0, skip='y- z-') for k in range(int(g.integers(2, 5)))]
            b.quad((x-.17, y-.105, D+.004), (x+.17, y-.105, D+.004), (x+.17, y-.012, D+.004), (x-.17, y-.012, D+.004), Paint(MET, '#a58c5e', gloss=.5, var=.12)); nm.append((x, y-.058))
    P, F = [], []
    for x, y in nm:                                                    # 名札の、読めない字
        for k in range(3):
            for s_ in GLY[g.integers(len(GLY))][:3]: m = len(P); P += [(x-.12+.085*k+q[0]*.07, y+(q[1]-.5)*.065, D+.008) for q in s_]; F += [(m, m+1, m+2), (m, m+2, m+3)]
    b.emit(P, np.tile([0, 0, 1.], (len(P), 1)), A(P)[:, :2], F, Paint(NON, '#3a2f3c', var=0), var=0)
def effigy(b, seed=0):
    """眠る人をのせた石の棺(頭が -z)"""
    S = Paint(ROC, '#c3bdcc', var=.04, us=.6, gloss=.25); b.box((0, .12, 0), (1.40, .24, 2.7), DT, r=.05, skip='y-'); b.box((0, .52, 0), (1.12, .58, 2.40), DW, r=.03, skip='y- y+'); b.box((0, .87, 0), (1.32, .16, 2.60), DT, r=.05)
    for q in (-1, 1): [b.on((q*.565, .53, z, q*np.pi/2), 'icon', ic, .30, GOLD.dim(.65), .02) for z, ic in ((-.72, 'star'), (0, 'shield'), (.72, 'star'))]
    y = .95; b.box((0, y+.07, -.86), (.62, .15, .40), S, r=.05); b.ball((0, y+.24, -.84), (.135, .15, .165), S, sub=2); b.tube([(0, y+.16, -.66), (0, y+.19, -.50), (0, y+.18, -.1), (0, y+.16, .35), (0, y+.15, .85), (0, y+.13, 1.08)], [.10, .27, .24, .23, .22, .16], S, seg=10, sq=.62); [b.ball((q*.10, y+.17, 1.06), (.075, .15, .10), S, sub=1) for q in (-1, 1)]; [b.tube([(q*.27, y+.18, -.46), (q*.31, y+.14, -.12), (q*.06, y+.30, .02)], [.075, .06, .05], S, seg=6) for q in (-1, 1)]
    b.on((0, y+.31, .52, 0, -np.pi/2, 0), 'box', (0, 0, 0), (.055, .95, .02), S, r=.008); b.box((0, y+.32, .04), (.30, .035, .05), S, r=.01); b.wall(0, 0, .70, 1.35, 0, 0, 1.1)
def mochicat(b, s=1., col='#efe5d6', ribbon='#c77f96'):
    """もちのように丸い猫の置き物"""
    C = Paint(PLA, col, var=.03, gloss=.2); E = Paint(NON, '#3a2f3c', var=0)
    with b.at(0, 0, 0, 0, 0, 0, s):
        b.ball((0, .26, 0), (.44, .29, .38), C, sub=2, rough=.02); b.ball((0, .42, .14), (.29, .24, .25), C, sub=2)
        for q in (-1, 1): b.on((q*.17, .60, .14, 0, 0, -q*.25), 'prism', [(-.085, 0), (.085, 0), (0, .17)], -.03, .03, C, r=.01, back=True); b.tube([(q*.16, .45, .365), (q*.115, .425, .385), (q*.07, .45, .385)], .010, E, seg=3, cap=False); b.ball((q*.17, .37, .345), (.035, .022, .012), Paint(NON, '#e8a0a8'), sub=1); b.ball((q*.16, .05, .33), (.10, .06, .09), C, sub=1)
        b.tube([(-.035, .375, .395), (0, .358, .40), (.035, .375, .395)], .008, E, seg=3, cap=False); b.tube([(.36, .12, -.16), (.52, .14, .02), (.46, .16, .24), (.30, .14, .32)], [.07, .075, .07, .055], C, seg=6); b.tube([(.21*np.cos(t), .305+.02*np.sin(t), .14+.205*np.sin(t)) for t in np.arange(12)/12*TAU], .022, Paint(CLO, ribbon), seg=4, closed=True); b.ball((0, .27, .36), .04, GOLD, sub=1)
def dummy(b, seed=0):
    """稽古の藁人形"""
    b.beam((0, 0, 0), (0, 1.75, 0), .10, .10, TIMB, r=.012); b.beam((-.62, 1.22, 0), (.62, 1.22, 0), .08, .08, TIMB, r=.012); b.lathe([(.05, .55), (.22, .60), (.27, .85), (.29, 1.15), (.22, 1.38), (.05, 1.44)], HAY.dim(.85), seg=9); b.ball((0, 1.66, 0), (.17, .20, .17), Paint(CLO, '#b9a27c', var=.05), sub=1); [b.tube([(.275*np.cos(t), y, .275*np.sin(t)) for t in np.arange(10)/10*TAU], .016, ROPE, seg=3, closed=True) for y in (.80, 1.18)]
    [b.tube([(q*.30, 1.22, 0), (q*.64, 1.21, 0)], [.10, .07], HAY.dim(.85), seg=6) for q in (-1, 1)]; [b.on((.0, y, .30, 0, 0, r), 'box', (0, 0, 0), (.42, .03, .03), Paint(NON, '#5a4632'), r=0) for y, r in ((.96, .6), (1.06, -.5), (1.12, .4))]; [b.beam((0, .06, 0), (.42*np.cos(t), .04, .42*np.sin(t)), .08, .07, TIMB, r=0) for t in np.arange(4)/4*TAU]; b.post(0, 0, .32, 0, 1.8)
def tally(b, x, y, n, s=.34, paint=None):
    """壁に刻んだ、数の線(五つで一組)"""
    p = paint or Paint(NON, '#cfc8dc', var=0)
    for i in range(n): X, Y = x+(i % 7)*s*1.55, y-(i//7)*s*1.35; [b.on((X+k*s*.24, Y, .012, 0, 0, b.u(-.06, .06)), 'box', (0, 0, 0), (.030, s*b.u(.85, 1.05), .012), p, r=0, skip='z- x+ x- y+ y-') for k in range(4)]; b.on((X+s*.36, Y, .016, 0, 0, 1.15), 'box', (0, 0, 0), (.030, s*1.25, .012), p, r=0, skip='z- x+ x- y+ y-')
def trophy(b, h=.5): b.lathe([(h*.26, 0), (h*.26, h*.10), (h*.10, h*.18), (h*.07, h*.38), (h*.22, h*.52), (h*.32, h*.78), (h*.34, h), (h*.28, h), (0, h*.62)], GOLD, seg=10); [b.tube([(q*h*.30, h*.92, 0), (q*h*.50, h*.84, 0), (q*h*.44, h*.62, 0), (q*h*.24, h*.58, 0)], h*.028, GOLD, seg=4) for q in (-1, 1)]
def goldheap(b, r=1.1, h=.55, n=40, seed=0):
    """金貨の山"""
    g = np.random.default_rng(seed); G_ = Paint(MET, '#a87f3a', gloss=.6, var=.10, us=3.); P = [[(q*r*(1+.14*np.sin(3*t+seed)+.08*np.sin(5*t))*np.cos(t), h*(1-q**1.5)*(1+.1*np.sin(4*t)), q*r*(1+.14*np.sin(3*t+seed)+.08*np.sin(5*t))*np.sin(t)) for t in np.arange(16)/16*TAU] for q in (1., .74, .46, .2, .02)]; b.grid(P, G_, closed=True, flip=True)
    for i in range(n): a = g.uniform(0, TAU); q = r*1.25*np.sqrt(g.uniform()); y = max(h*(1-(q/r)**1.5), 0)+.015 if q < r else .012; b.on((q*np.cos(a), y, q*np.sin(a), g.uniform(0, 3), g.uniform(-.5, .5) if q < r else 0, g.uniform(-.5, .5) if q < r else 0), 'lathe', [(.085, -.012), (.085, .012), (0, .014)], GOLD.dim(.92), seg=7)
def bigsword(b, L=3.2):
    """台座に突きたった大剣(切っ先が下)"""
    M = Paint(MET, '#c3cbd8', gloss=.85, var=.04); b.prism([(-.20, .0), (.20, .0), (.23, L*.66), (-.23, L*.66)], -.035, .035, M, r=.03, back=True); b.box((0, L*.33, 0), (.10, L*.62, .085), M.dim(.72), r=.012, skip='y- y+'); b.box((0, L*.69, 0), (1.06, .13, .15), GOLD, r=.035); [b.ball((q*.56, L*.69, 0), .095, GOLD, sub=1) for q in (-1, 1)]; b.ball((0, L*.69, .085), .075, Paint(NON, '#e0604f', slot=GLOW, em=.35), sub=1); b.tube([(0, L*.71, 0), (0, L*.93, 0)], .05, Paint(LEA, '#6a3b34', us=3), seg=7); b.ball((0, L*.955, 0), .10, GOLD, sub=1)
def bed(b, cloth='#3d466c'):
    """使われないままの寝台(頭が -z)"""
    for z, h in ((-1.02, 1.05), (1.02, .62)): b.box((0, h/2, z), (1.15, h, .09), DARKWOOD, r=.03, skip='y-')
    b.box((0, .30, 0), (1.10, .22, 1.96), DARKWOOD, r=.02); b.box((0, .46, 0), (1.02, .18, 1.90), Paint(CLO, '#d9d2c6', var=.03), r=.06); b.box((0, .60, -.72), (.72, .14, .36), Paint(CLO, '#e9e2d4', var=.03), r=.06); b.box((0, .53, .32), (1.10, .16, 1.24), Paint(CLO, cloth, var=.03), r=.05); b.box((0, .60, -.26), (1.08, .07, .20), Paint(CLO, '#8d93b8', var=.03), r=.03); b.wall(0, 0, .58, 1.06, 0, 0, .7)
def clock_(b, r=.62, hh=2.18):
    """とまった時計(壁面 z=0)。夜中の二時すぎ"""
    b.on((0, 0, .02), lambda b: (b.prism(oval(0, 0, r, r, 26), 0, .10, DARKWOOD, r=.03), b.prism(oval(0, 0, r*.86, r*.86, 24), .10, .115, Paint(PAP, '#e9dfc8', var=.02), r=0), [b.on((r*.70*np.sin(t), r*.70*np.cos(t), .118, 0, 0, -t), 'box', (0, 0, 0), (.035, .11, .010), INK, r=0, skip='z-') for t in np.arange(12)/12*TAU]))
    for a, L, w in ((hh/12*TAU, r*.42, .045), ((hh % 1)*TAU, r*.64, .030)): b.on((0, 0, .145, 0, 0, -a), 'box', (0, L/2, 0), (w, L, .010), INK, r=0, skip='z-')
    b.ball((0, 0, .15), .035, BRASS, sub=1)
def noticeboard(b, seed=3):
    """町のまんなかにあった掲示板。貼り紙には、小さな絵"""
    W, H = 3.3, 1.75; [b.box((q*(W/2+.02), 1.35, 0), (.16, 2.7, .16), TIMB, r=.02, skip='y-') for q in (-1, 1)]; b.box((0, 1.72, -.02), (W, H, .09), Paint(WOOD, '#7d5f48', var=.10), r=.01); b.box((0, 1.72+H/2+.03, .02), (W+.1, .12, .16), TIMB, r=.02); b.box((0, 1.72-H/2-.03, .02), (W+.1, .12, .16), TIMB, r=.02)
    for q in (-1, 1): b.on((0, 2.72, q*.02, 0, q*.50), 'box', (0, .12, q*.30), (W+.9, .06, .74), Paint(WOOD, '#6a4d3c', var=.12), r=.015)
    g = np.random.default_rng(seed); K_ = ['heart', 'chest', 'sprout', 'moon', 'castle', 'cat', 'lilac', 'book']
    for i in range(8): x, y = -1.22+(i % 4)*.81+g.uniform(-.05, .05), 2.13-(i//4)*.82+g.uniform(-.04, .04); b.on((x, y, .035+.006*(i % 2), 0, 0, g.uniform(-.09, .09)), lambda b, i=i: (b.quad((-.31, -.36, 0), (.31, -.36, 0), (.31, .36, 0), (-.31, .36, 0), Paint(PAP, ['#efe4cc', '#e4d6bc', '#f2ead8'][i % 3], var=.03)), b.on((0, -.15, .006), pixels, ICON[K_[i]], .030), [b.box((-.02, -.22-.05*k, .004), (.42-.10*(k == 1), .014, .004), INKD_, r=0, skip='z- x+ x- y+ y-') for k in range(2)], b.ball((0, .33, .012), .018, GOLD, sub=1)))
    b.wall(0, 0, W/2+.1, .22, 0, 0, 2.7)
INKD_ = Paint(NON, '#6a6078', var=0)
def garland(b, p, q, sag=1.5, n=15, seed=0, lamps=(4, 10)):
    """祭りの小旗と提灯の綱。色はもう、あせている"""
    g = np.random.default_rng(seed); p, q = A(p), A(q); t = np.linspace(0, 1, n+1); L = p+(q-p)*t[:, None]; L[:, 1] -= sag*4*t*(1-t); b.tube(L, .014, CORD_, seg=3, cap=False); d = unit((q-p)*[1, 0, 1]); C = ['#a4505c', '#c9a45c', '#6f79ae', '#d9cfc0', '#8f78b8', '#6f9a8a']
    for i in range(1, n):
        c = L[i]
        if i in lamps:
            with b.at(*(c-[0, .30, 0])): b.lathe([(.07, .26), (.22, .18), (.28, .0), (.22, -.18), (.07, -.26), (0, -.26)][::-1], Paint(NON, '#ffcf90', slot=GLOW, em=.36), seg=10); b.lathe([(.075, .25), (.08, .31), (0, .32)], IRON, seg=6)
            continue
        w = .27; h = g.uniform(.50, .62); P = [c-d*w, c+d*w, c-[0, h, 0]]; k = Paint(CLO, C[int(g.integers(len(C)))], var=.05)
        for s_ in (1, -1): nn = np.cross(d, [0, 1., 0])*s_; b.emit(P, np.tile(nn, (3, 1)), A([(0, 0), (.4, 0), (.2, .4)]), [(0, 2, 1)] if s_ < 0 else [(0, 1, 2)], k, var=.03)
CORD_ = Paint(FUR, '#6f6474', us=3.)

# ---------- 間取り ----------
Y1, Y2 = -3.2, -5.6; FZ = -99.
def deep():
    I = Inner('deep', Plan(hard=True), seed=71, cell=.3); I.clear = I.bare = True; I.rays = 32; b = I.b; H = Hall(I, wall=DW, trim=DT, step=1.6); g = np.random.default_rng(41)
    H.rect('stair', -5, -4, 5, 8, 0, 7.6).rect('cor', -3.2, -22, 3.2, -6, 0, 6.6).rect('oss', -9, -62, 9, -24, Y1, 10.8)
    RM = dict(sword=(-17, -39.83, 90), book=(17, -39.83, -90), dagger=(-17, -52.5, 90), great=(17, -52.5, -90))
    for k, (x, z, a) in RM.items(): H.rect(k, x-6, z-6, x+6, z+6, Y1, 7.8)
    H.rect('ante', -3.4, -74, 3.4, -64, Y2, 9.8).disc('fire', 0, FZ, 23, Y2, 10.); H.C = dict(oss=9.4, fire=14.5, cor=5.4, ante=8.4, stair=6.6)
    for id, x, z, r, lv, foe in (('stair', 0, 2, 6, 25, 0), ('cor', 0, -14, 7, 25, 0), ('oss1', 0, -40, 8.5, 26, 1), ('oss2', 0, -55, 8, 28, 1), ('sword', -17, -39.83, 6, 28, 1), ('book', 17, -39.83, 6, 28, 0), ('dagger', -17, -52.5, 6, 30, 0), ('great', 17, -52.5, 6, 31, 1), ('ante', 0, -69, 5, 32, 0), ('fire', 0, FZ, 23, 35, 0)): I.room(id, x, z, r, lv, bool(foe))
    H.door('stair', 'n', 0, 4.6, 5.4, 'cor'); H.door('oss', 'w', -39.83, 3.2, 4.4, 'sword').door('oss', 'e', -39.83, 3.2, 4.4, 'book').door('oss', 'w', -52.5, 3.2, 4.4, 'dagger').door('oss', 'e', -52.5, 3.2, 4.4, 'great').door('ante', 'n', 0, 5.2, 6.4, 'fire')
    def gate(z1, z0, w, h, y): I.plan.room(0, (z0+z1)/2, w/2, y, h, rz=(z1-z0)/2+.3, sq=.01); b.quad((-w/2, y, z1), (w/2, y, z1), (w/2, y, z0), (-w/2, y, z0), DT, n=(5, 3))
    gate(-22, -24, 4.6, 5.4, 0.); gate(-62, -64, 4.6, 5.6, Y1)
    pat3 = lambda i, j: (i*7+j*13+(i*j) % 5) % 3 % 2
    def nichef(f, col=None):                                           # 浅いくぼみ: 奥の壁と中の物
        def n(b, w, h): b.quad((-w/2, 0, 0), (w/2, 0, 0), (w/2, h, 0), (-w/2, h, 0), col or DW.dim(.72), n=(2, 3)); f and f(b, w, h)
        return n

    # ===== 下りてきた階段と、はじめの部屋 =====
    def stairup(b, w, h):                                             # 横の壁は開口の縁より少し外、天井は縁より高く(同じ面に重ねない・見上げたとき外が見えない)
        W = w/2+.03; H0 = h+.5; ZE = -7.1
        with b.at(0, 0, .37):
            n = 17; S = DT.dim(.9); [b.box((0, .115+.23*i-(.06 if i == 0 else 0), -.24-.40*i), (2*W, .23+(.12 if i == 0 else 0), .46), S, r=.015, skip='y- z- x- x+') for i in range(n)]
            for q in (-1, 1): b.quad(*[(q*W, y, z) for y, z in (((H0, -.2), (-.05, -.2), (3.6, ZE), (H0+3.4, ZE)) if q < 0 else ((-.05, -.2), (H0, -.2), (H0+3.4, ZE), (3.6, ZE)))], DW.dim(.8), n=(3, 4))
            b.quad((-W, H0+3.4, ZE), (W, H0+3.4, ZE), (W, H0, -.2), (-W, H0, -.2), DW.dim(.7), n=(2, 5)); b.quad((-W, 3.6, ZE), (W, 3.6, ZE), (W, H0+3.4, ZE), (-W, H0+3.4, ZE), Paint(NON, '#ffd9b0', slot=GLOW, em=.62)); b.light(0, 5.6, -5.6, '#ffc890', 2.6, 12, 0, 2)
    tilefloor(b, (-5, -4, 5, 8), 0, 1.0, (FA, FB), pat3, sub=2, seed=5); H.walls('stair', [('s', 0, 3.4, 5.0, .6, 'ogive', stairup)], [('w', 2, .9, 1.7, 3.0, .6, 'ogive', nichef(lambda b, w, h: b.on((0, 0, .02), ghost, 1.5, 9, GHOST, True, 1.7))), ('e', 2, .9, 1.7, 3.0, .6, 'ogive', nichef(lambda b, w, h: b.on((0, 0, .02), ghost, 1.5, 9, GHOST, False, 1.7)))], crown=False); H.vaults('stair', [-5, 5], [-4, 2, 8], 4.6, [2.7], DV, DT, .4, (8, 6), boss=DT)
    [I.on(q*3.5, -2.9, 0, candelabra, 1.8, 5, 1.5, 8., q > 0, IRON) for q in (-1, 1)]; b.on((0, 5.62, -3.93), pixels, ICON['lilac'], .068, 0., None, None, .06); I.on(-3.6, 6.4, 0, rubble, .8, 6, DT, .34); I.on(3.9, 6.6, 0, rubble, .6, 4, DT, .3); I.on(3.7, -2.6, 0, zinnias, 4, .3, 9)

    # ===== 回廊 =====
    tilefloor(b, (-3.2, -22, 3.2, -6), 0, 1.067, (FA, FB), pat3, sub=2, seed=6); nz = (-10., -18.); wn = []
    def lampn(k, dyn=False): return nichef(lambda b, w, h: b.on((0, 0, .02), ghost, k, 8, GHOST, dyn, 1.5))
    def pixn(ic): return nichef(lambda b, w, h: (b.on((0, .55, .03), pixels, ICON[ic], .088, 0., None, None, .10), b.box((0, .08, .16), (w, .16, .34), DT, r=.02, skip='z-'), b.on((-.42, .16, .18), candles, 1, 0., .0, .14), b.on((.42, .16, .18), candles, 1, 0., .0, .09), b.light(0, .55, .55, WARM, .75, 4.5, 1, 2)), Paint(ROC, '#2b2947', var=.04, us=.6))
    for i, z in enumerate((-8., -12., -16., -20.)):
        for q, sd in ((-1, 'w'), (1, 'e')): lamp = (i+(q > 0)) % 2 == 0; wn.append((sd, z, .8, 1.6, 2.7, .55, 'ogive', lampn(1.35, i in (0, 3)) if lamp else pixn(['sprout', 'castle', 'chest', 'heart'][i])))
    H.walls('cor', [('n', 0, 4.6, 5.4, 2.0, 'ogive')], wn, crown=False); H.barrel('cor', 4.3, 2.1, DV, 'z', (10, 8), DT, 4.0, .42)

    # ===== 名を納めた堂 =====
    SX, SZ0, SZ1 = 3.35, -27., -33.5; I.tops.append(lambda x, z, y: np.where((np.abs(x) <= SX+.2) & (z >= SZ0) & (z <= -23.6), 0., y)); H.steps(-SX, SZ0, SX, SZ1, 'z', 0., Y1, 14, DT, 8)
    tilefloor(b, (-SX, SZ0, SX, -24), 0, .84, (FA, FB), pat3, sub=2, seed=7)
    for q in (-1, 1):                                                  # 階段の両わきの石の手すり
        with b.at(q*(SX+.19), 0, 0, np.pi/2): b.prism([(24., Y1), (34.3, Y1), (34.3, Y1+1.25), (33.7, Y1+1.25), (27.1, .98), (24., .98)], -.19, .19, DW, r=0, back=True, var=.02)
        P = [(24., 1.0), (27.15, 1.0), (33.75, Y1+1.28), (34.4, Y1+1.28)]; [b.beam((q*(SX+.19), y0+.05, -u0), (q*(SX+.19), y1+.05, -u1), .54, .14, DT, r=.03) for (u0, y0), (u1, y1) in zip(P[:-1], P[1:])]; b.wall(q*(SX+.19), -29.2, .22, 5.25, 0, Y1, 1.0); b.box((q*(SX+.19), Y1+.75, -34.25), (.62, 1.5, .62), DT, r=.04, skip='y-'); b.on((q*(SX+.19), Y1+1.5, -34.25), ghost, 1.7, 10, GHOST, True, 1.6); b.wall(q*(SX+.19), -34.25, .32, .32, 0, Y1, Y1+1.6)
        b.box((q*(SX+.19), 1.2, -26.9), (.5, .5, .5), DT, r=.03, skip='y-'); b.on((q*(SX+.19), 1.45, -26.9), ghost, 1.2, 8, GHOST, False, 1.3)
    def op(i, j): return 2 if abs(i-9) == 3 and j % 2 == 0 else pat3(i, j)
    tilefloor(b, (-9, -62, 9, -24), Y1, 1.0, (FA, FB, FG.dim(.9)), op, sub=2, seed=8, skip=lambda x, z: (np.abs(x) < SX) & (z > SZ1-.1), under=False); b.quad((-9, Y1-.02, -24), (9, Y1-.02, -24), (9, Y1-.02, -62), (-9, Y1-.02, -62), Paint(ROC, '#4b4a5c', var=.02), n=(6, 12))
    H.walls('oss', [], [('s', 0, -Y1-.02, 4.6, 5.4, 0, 'ogive', None), ('n', 0, .0, 4.6, 5.6, 2.0, 'ogive', None)], crown=False); xs = [-9, -4.3, 4.3, 9]; zs = list(np.linspace(-62, -24, 7)); H.vaults('oss', xs, zs, 6.7, [2.5, 3.5, 2.5], DV, DT, .38, (6, 6), .44, boss=DT); zm = [(p+q)/2 for p, q in zip(zs[:-1], zs[1:])]
    for i, z in enumerate(zm):                                         # 棚: 戸口のある間のほか
        if i in (1, 3): continue
        for q in (-1, 1): b.on((q*9, Y1, z, -q*np.pi/2), lambda b, s=i*2+(q > 0): (b.box((0, .30, .30), (5.2, .60, .62), DT, r=.04, skip='z- y-'), b.on((0, .60, 0), loculi, 5, 5, 4.9, 5.0, s, .16))); b.light(q*7.6, Y1+2.8, z, WARM if (i+(q > 0)) % 2 else GHOST, 1.25, 7.5, 1, 2)
    for z in (zm[2], zm[0]):
        for q in (-1, 1): I.on(q*4.3, z, 0, effigy); [b.on((q*4.3+dx, Y1, z+1.75, 0), candles, 3, .11, .03, h) for dx, h in ((-.45, .16), (.45, .22))]; b.light(q*4.3, Y1+1.1, z+1.9, WARM, 1.3, 7, 1, 0 if q > 0 else 2)
    b.on((0, Y1+5.6, zm[3]), chandelier, 1.15, 10, 4.4, 1.7, 13., True, False, IRON); b.on((0, Y1+5.6, zm[1]), chandelier, 1.15, 10, 4.4, 1.7, 13., True, False, IRON); I.on(-7.6, -26.6, 0, rubble, 1.1, 9, DT, .5); I.on(7.4, -27.2, 0, rubble, 1.0, 8, DT, .45); I.on(7.2, -60.6, 30, rubble, .8, 6, DT, .4); I.chest(-7.3, -60.6, 25)

    # ===== 四つの小部屋 =====
    def shell_(id, col, k=2.3):
        x, z, a = RM[id]; H.floor(id, 1.0, (FA, FB), pat3, 2, seed=20+x % 7); H.walls(id, crown=False); H.vaults(id, [x-6, x+6], [z-6, z+6], 4.5, [2.9], DV, DT, .4, (10, 10), boss=DT); c, s_ = np.cos(np.radians(a)), np.sin(np.radians(a)); return b.at(x, Y1, z, np.radians(a)), (lambda lx, lz: (x+lx*c+lz*s_, z-lx*s_+lz*c)), a
    # 剣: 稽古場。名は「ああああ」
    at, W, a = shell_('sword', '')
    with at:
        b.on((0, 1.55, -5.92), namebox, 'ああああ', ICON['sword'], ((34, 11, '#d8606f'), (34, 6, '#6f9fd8'))); b.on((0, 0, -.2), floorpix, ICON['sword'], .40); [b.on((x, 0, z, y), dummy) for x, z, y in ((-4.2, -2.9, .5), (4.3, -2.6, -.5), (-4.4, 2.2, .9))]; b.on((-5.75, 0, -.4, np.pi/2), rack, 1.7, 'sword', 6); b.wall(-5.7, -.4, .3, .9, 0, 0, .9)
        b.on((5.98, 2.6, 2.6, -np.pi/2), tally, -1.6, .8, 24); [b.on((x, .02, z, y, np.pi/2), sword, 1., .07, OAK, PLANK) for x, z, y in ((3.4, 1.8, .7), (3.9, 2.3, 2.2), (-3.0, -4.2, 1.2))]; b.on((0, 5.0, .6), lambda b: (b.tube([(0, 0, 0), (0, 2.4, 0)], .02, IRON, seg=4), b.lathe([(.05, .05), (.20, -.02), (.24, -.30), (.16, -.50), (0, -.52)][::-1], Paint(NON, '#ffb27a', slot=GLOW, em=.7), seg=9), b.lathe([(.26, -.02), (.10, .12), (0, .14)], IRON, seg=9), b.light(0, -.75, 0, '#ffb488', 2.3, 14, 0, 0)))
    b.light(*(lambda q: (q[0], Y1+2.2, q[1]))(W(0, -4.3)), '#ffb98a', 1.3, 8, 0, 2); I.chest(*W(4.5, -4.6), a-30); I.on(*W(-4.9, 4.9), 0, rubble, .6, 5, DT, .3)
    # 本と杖: 猫のいる書斎。名は「もちこ」
    at, W, a = shell_('book', '')
    with at:
        b.on((0, 1.55, -5.92), namebox, 'もちこ', ICON['cat'], ((34, 22, '#d8606f'), (34, 34, '#6f9fd8'))); b.on((0, 0, .1), floorpix, ICON['book'], .40)
        for q in (-1, 1): [b.on((q*5.98, 0, z, -q*np.pi/2), bookcase, 2.3, 3.3, .42, .9, None, False, True, i) for i, z in enumerate((-3.6, -1.1))]
        b.on((-3.9, 0, -4.4, .5), lambda b: (b.lathe([(.62, 0), (.62, .10), (.50, .18), (.50, .55), (.60, .64), (.60, .70), (0, .70)], DT, seg=14, sharp=30), b.lathe([(.44, .70), (.52, .76), (.48, .84), (0, .85)], Paint(CLO, '#8f78b8', var=.03), seg=14, sharp=80), b.on((0, .84, 0), mochicat, 1.15), b.post(0, 0, .62, 0, 1.6)))
        [b.on((x, 0, z, y), mochicat, s, c, r) for x, z, y, s, c, r in ((-2.9, -5.0, .2, .62, '#c9a27a', '#6f79ae'), (4.7, 3.7, -2.2, .70, '#8d8a98', '#c9a45c'))]; [b.on((x, 0, z), lambda b, c=c: b.lathe([(.44, 0), (.52, .08), (.44, .18), (0, .20)], Paint(CLO, c, var=.04), seg=13, sharp=80)) for x, z, c in ((-4.4, 3.2, '#8f78b8'), (-3.4, 4.2, '#c48a9c'), (4.6, 4.9, '#6f79ae'))]
        b.on((3.7, 0, -4.4), lambda b: (b.lathe([(.46, 0), (.46, .12), (.30, .20), (.24, .60), (.34, .70), (0, .72)], DT, seg=12, sharp=30), b.tube([(0, .2, 0), (.01, 1.5, 0), (0, 2.5, 0)], [.035, .03, .035], PALEWOOD, seg=6), b.tube([(.20*np.sin(t), 2.72-.20*np.cos(t), 0) for t in np.linspace(.3, 5.6, 12)], .028, GOLD, seg=5), b.ball((0, 2.72, 0), .10, Paint(NON, '#dcc4ff', slot=GLOW, em=.8), sub=1), b.light(0, 2.75, .2, '#dccaff', 1.6, 10, 0, 0), b.post(0, 0, .46, 0, 2)))
        for x, y, z, yw, pt in ((-2.0, 2.2, -2.6, .3, 1.0), (4.1, 3.9, -3.5, -.45, 1.15), (.4, 4.3, -3.6, .1, 1.2), (-3.6, 3.7, .4, .7, 1.1), (3.4, 3.5, 1.2, -.8, 1.1)): b.on((x, y, z, yw, pt), openbook, .46)
        b.on((2.9, 0, 3.4, .4), bookspill, 9, .7); b.on((-1.9, 0, -4.9, .3), books, 6, .34); b.on((1.7, 0, -5.0, -.4), books, 5, .34)
    b.light(*(lambda q: (q[0], Y1+4.6, q[1]))(W(0, .4)), '#dccbff', 1.7, 14, 0, 2); b.light(*(lambda q: (q[0], Y1+1.6, q[1]))(W(-3.0, -3.4)), '#ffc9a0', 1.2, 6, 1, 2); I.chest(*W(-4.6, .9), a+90); I.flower(*W(4.9, 2.6)); I.on(*W(4.7, 2.2), 0, zinnias, 4, .28, 3)
    # 短剣: 夜ふけの部屋。名は「クロ」
    at, W, a = shell_('dagger', '')
    with at:
        b.on((0, 1.55, -5.92), namebox, 'クロ', ICON['moon'], ((34, 7, '#d8606f'), (34, 13, '#6f9fd8'))); b.on((0, 0, .1), floorpix, ICON['moon'], .40)
        with b.at(-4.6, 0, -3.4, np.pi/2-.05):                          # 灯りのついたままの机
            table(b, 2.1, .95, .76, DARKWOOD); b.wall(0, 0, 1.05, .48, 0, 0, .8); [b.on((x, .76, z, y), mug, c) for x, z, y, c in ((-.82, .15, .3, '#5f6f9a'), (-.62, -.18, 1.6, '#8b5f3f'), (-.38, .24, 2.6, '#a8a2b4'), (-.90, -.24, .9, '#6a4a5a'), (-.55, .05, 3.6, '#3f5f6a'))]; b.on((.10, .765, .08, .1), openbook, .24); b.on((.55, .76, -.22), lambda b: (b.lathe([(.11, 0), (.10, .03), (.02, .05), (.018, .30), (0, .31)], BRASS, seg=8), b.lathe([(.05, .46), (.17, .30), (.16, .30), (0, .44)], Paint(CLO, '#ffd08a', slot=GLOW, em=.75), seg=10), b.light(0, .52, .12, '#ffbf74', 2.7, 9, 0, 0))); [b.box((.75+.02*k, .775+.012*k, .20), (.26, .010, .19), Paint(PAP, '#d9cdb6', var=.08), r=0, skip='y-') for k in range(4)]
            b.on((.05, 0, .92, np.pi+.35), chair_, 1.15, Paint(CLO, '#3d466c'), DARKWOOD, .5); b.on((.02, .80, 1.16, .35), 'box', (0, 0, 0), (.56, .62, .10), Paint(CLO, '#2f3556', var=.04), r=.04)
        b.on((-5.97, 2.05, -3.4, np.pi/2), lambda b: (b.quad((-.75, 0, .01), (.75, 0, .01), (.75, 1.5, .01), (-.75, 1.5, .01), Paint(NON, '#33407e', slot=GLOW, em=.30)), b.on((.12, .36, .02), pixels, ICON['moon'], .052, 0., None, None, .55), [b.box((x, .75, .05), (.09, 1.62, .10), DARKWOOD, r=.015) for x in (-.78, 0, .78)], [b.box((0, y, .05), (1.62, .09, .10), DARKWOOD, r=.015) for y in (0, .75, 1.5)], b.box((0, -.08, .12), (1.8, .08, .28), DARKWOOD, r=.02)))
        b.on((4.6, 0, -3.6, 0), bed); b.on((5.96, 2.9, 1.0, -np.pi/2), clock_); b.on((-5.96, 2.1, 1.6, np.pi/2), lambda b: (b.prism(oval(0, 0, .62, .62, 22), 0, .08, Paint(WOOD, '#8a6a4e', var=.1), r=.02), [b.prism(oval(0, 0, q, q, 18), .08, .085+.004*i, Paint(NON, c, var=0), r=0) for i, (q, c) in enumerate(((.48, '#d9cfc0'), (.33, '#a4505c'), (.17, '#d9cfc0'), (.07, '#a4505c')))], [b.on((x, y, .10, r, np.pi/2-.1), lambda b: (b.on((0, .0, 0), sword, .42, .05, IRON, STEEL_))) for x, y, r in ((.03, .05, .2), (-.10, -.06, -.3), (.14, -.12, .1))]))
        b.on((2.2, 0, 4.0, .4), lambda b: (b.box((0, .14, 0), (.40, .28, .30), Paint(LEA, '#4a4460'), r=.06), b.tube([(-.12, .28, 0), (0, .40, 0), (.12, .28, 0)], .018, Paint(LEA, '#3a3450'), seg=4)))
    b.light(*(lambda q: (q[0], Y1+5.0, q[1]))(W(1.0, 0)), '#6f86d8', 1.7, 14, 0, 2); b.light(*(lambda q: (q[0], Y1+2.6, q[1]))(W(0, -4.4)), '#8fa0e8', .9, 7, 0, 2); I.chest(*W(4.7, 4.5), a+215)
    # 大剣: 宝の間。名は「MAX」
    at, W, a = shell_('great', '')
    with at:
        b.on((0, 1.55, -5.92), namebox, 'MAX', ICON['great'], ((34, 34, '#d8606f'), (34, 34, '#6f9fd8'))); b.on((0, 0, .6), floorpix, ICON['great'], .38)
        b.on((-4.1, 0, -3.9, .5), lambda b: (b.lathe([(1.15, 0), (1.15, .22), (.95, .34), (.95, .62), (1.05, .72), (1.05, .80), (0, .80)], DT, seg=8, sharp=30, start=np.pi/8), b.on((0, .62, 0, 0, 0, .05), bigsword, 3.3), b.post(0, 0, 1.0, 0, 3)))
        for x, z, r, h, s in ((4.0, -4.0, 1.35, .75, 1), (2.5, -5.0, .8, .42, 2), (-4.9, 1.6, .85, .45, 3), (5.0, 2.0, .8, .4, 4)): b.on((x, 0, z), goldheap, r, h, int(60*r), s); b.post(x, z, r*.62, 0, .6)
        for q in (-1, 1): b.on((q*5.98, 4.9, -.6, -q*np.pi/2), tapestry, 1.9, 3.7, '#8f3440', True, '#d9b45c', .0, 5+q)
        b.on((-5.72, 0, 3.8, np.pi/2), lambda b: ([b.box((0, y, .02), (2.2, .08, .42), DARKWOOD, r=.01) for y in (.5, 1.15, 1.8)], [b.box((q*1.08, .98, .02), (.08, 1.96, .42), DARKWOOD, r=.01) for q in (-1, 1)], [b.on((-.8+.4*i, .54+.65*j, .02), trophy, b.u(.34, .48)) for j in range(2) for i in range(5)], [b.on((-.95+.19*i, 1.84, .02+.14*k), bottle, .24, ['#c8604f', '#6f9fd8', '#7fb87a'][int(i+k+.5) % 3]) for i in range(11) for k in (-.5, .5)], b.wall(0, 0, 1.1, .25, 0, 0, 1.9)))
        b.on((4.4, 0, -2.0, -.6), trophy, 1.05); b.on((-2.0, 0, -5.0, .3), trophy, .8); b.on((1.0, 0, -5.2), lambda b: (b.lathe([(.36, 0), (.36, .34), (.30, .46), (0, .46)], Paint(LEA, '#7a4a3a'), seg=10), [b.on((.26*np.cos(t), .5, .26*np.sin(t), t), 'ball', (0, 0, 0), .06, Paint(NON, c, gloss=.9, em=.1), sub=1) for t, c in ((0, '#d8563f'), (2, '#6f9fd8'), (4, '#b79adf'))])); b.on((0, 5.2, .6), chandelier, 1.0, 10, 2.2, 2.2, 14., True, False, GOLD)
    b.light(*(lambda q: (q[0], Y1+1.8, q[1]))(W(3.0, -2.4)), '#ffdca0', 1.1, 8, 0, 2); b.light(*(lambda q: (q[0], Y1+2.6, q[1]))(W(-3.4, -2.6)), '#ffe0a0', 1.2, 8, 0, 2); I.chest(*W(4.5, 4.4), a+215)

    # ===== 大広間への下り =====
    I.tops.append(lambda x, z, y: np.where((np.abs(x) < 3.5) & (z <= -61.6) & (z >= -66.), Y1, y)); H.steps(-3.4, -66., 3.4, -71.4, 'z', Y1, Y2, 10, DT, 8); tilefloor(b, (-3.4, -66, 3.4, -64), Y1, 1.0, (FA, FB), pat3, sub=2, seed=9); tilefloor(b, (-3.4, -74, 3.4, -71.4), Y2, 1.0, (FA, FB), pat3, sub=2, seed=10)
    H.walls('ante', [], [('s', 0, Y1-Y2-.02, 4.6, 5.6, 0, 'ogive', None)]+[(sd, z, 3.1, 1.6, 2.8, .55, 'ogive', f) for sd, z, f in (('w', -67.2, lampn(1.6, True)), ('e', -67.2, lampn(1.6)), ('w', -71.4, pixn('lilac')), ('e', -71.4, pixn('lilac')))], crown=False); H.barrel('ante', 6.9, 2.5, DV, 'z', (10, 5), DT, 5.0, .42)

    # ===== 五人の焚き火の跡 =====
    N, R, HW = 24, 23., 10.; IND = Paint(ROC, '#262545', var=.05, us=.6, gloss=.3)
    P5 = {120: 'aaaa', 150: 'mochi', 180: 'you', 210: 'kuro', 240: 'max'}; ICN = {30: 'heart', 60: 'castle', 90: 'chest', 270: 'sprout', 300: 'cat', 330: 'moon'}
    def heron(k):
        def f(b, w, h):
            b.quad((-w/2, 0, 0), (w/2, 0, 0), (w/2, h, 0), (-w/2, h, 0), IND, n=(4, 6)); px = .176; C = curve(w, h); nx = int(w/px); ny = int(h/px); R_ = []
            for j in range(ny): y = (ny-1-j+.5)*px; R_.append(''.join('#' if (i in (1, nx-2) or ny-1-j == 1) and y < top_at(C, (i+.5-nx/2)*px)-.25 else ('*' if (i*7+j*11+i*j) % 23 == 0 and y < top_at(C, (i+.5-nx/2)*px)-.3 and y > 1. else '.') for i in range(nx)))
            pixels(b, R_, px, .010, {'#': '#b9934f', '*': '#5a5a94'}, em=.0, seed=3); you = k == 'you'
            b.on((0, .62, .016), pixels, HERO[k], px*.98, 0., None, None, .30 if not you else .42, .06, .05, 5)
        return f
    def icon_(k): return nichef(lambda b, w, h: b.on((0, .7, .012), pixels, ICON[k], .155, 0., None, None, .10), IND)
    wins = [(a, 1.35, 3.7, 5.9, .75, 'ogive', heron(k)) for a, k in P5.items()]+[(a, 1.7, 3.0, 4.3, .6, 'ogive', icon_(k)) for a, k in ICN.items()]; H.ring('fire', N, [], wins, crown=True)
    tilefloor(b, (-23.5, FZ-23.5, 23.5, FZ+23.5), Y2, 1.12, (FA, FB, FG.dim(.92)), lambda i, j: (lambda r: 2 if 11.3 < r < 12.3 else pat3(i, j))(np.hypot((i-20.5)*1.12, (j-20.5)*1.12)), sub=2, seed=18, inside=lambda x, z: np.hypot(x, z-FZ) < R+.9)
    for a in P5:                                                       # 絵の下の灯りの棚
        t = np.radians(a)
        with b.at((R-.28)*np.sin(t), Y2, FZ+(R-.28)*np.cos(t), t+np.pi):
            b.box((0, .52, .30), (4.5, 1.04, .72), DT, r=.05, skip='z- y-'); b.box((0, 1.10, .32), (4.8, .16, .84), DT, r=.04); b.wall(0, .32, 2.4, .42, 0, 0, 1.2); lit = P5[a] != 'you'
            for k, x in enumerate(np.linspace(-2.0, 2.0, 9)): h = .08+.16*((k*5+a) % 7)/7; b.on((x, 1.18, .42+.12*((k*3) % 3-1)), candles, 1, 0., .0, h, (k+int(a)) % 3 != 0)
            b.on((-1.0 if lit else .0, 1.18, .62), zinnias, 5 if not lit else 3, .22, int(a)); b.light(0, 1.75, 1.0, WARM, 1.9, 8.5, 1, 0 if a in (150, 180, 210) else 2)
    # 柱とまるい天井。夜空を写した石に、四角い星
    for a in range(15, 360, 30): t = np.radians(a); b.on(((R-1.15)*np.sin(t), Y2, FZ+(R-1.15)*np.cos(t), t+np.pi), pier, HW, .34, DT, DT, True, 8, 4)
    ys, rise, m = Y2+HW, 7.6, 48; el = np.linspace(0, np.pi/2*.93, 9); se = np.sin(el[-1]); DP = lambda e, th, o=0.: A([(23.25*np.cos(e)-o*np.cos(e))*np.sin(th), ys+rise*np.sin(e)/se-o*np.sin(e), FZ+(23.25*np.cos(e)-o*np.cos(e))*np.cos(th)]); dm = Paint(NON, '#ffffff', slot=GLOW, em=.13, var=0)
    b.grid([[tuple(DP(e, i/m*TAU)) for i in range(m)] for e in el], dm, closed=True, flip=True, shade=np.stack([np.tile(hexc('#565bb4')*(1-k/8)+hexc('#26285e')*k/8, (m, 1)) for k in range(9)])) ; rO = 23.25*np.cos(el[-1]); yO = ys+rise
    for a in range(15, 360, 30): t = np.radians(a); b.tube([tuple(DP(e, t, .10)) for e in el], .16, DT.dim(.9), seg=5, cap=False)
    b.lathe([(rO+.6, yO+1.3), (rO-.12, yO+1.3), (rO-.12, yO-.16), (rO+.5, yO-.10)], DT, seg=28, c=(0, 0, FZ), sharp=30); b.lathe([(rO+.4, yO+1.25), (0, yO+1.25)][::-1], Paint(NON, '#dfe6ff', slot=GLOW, em=.85), seg=20, c=(0, 0, FZ))
    S = []; g2 = np.random.default_rng(5)
    def star(e, th, s, col, em):
        c = DP(e, th, .24); u = unit(DP(e, th+.01)-DP(e, th-.01)); v = unit(DP(e+.01, th)-DP(e-.01, th)); S.append((c, u, v, s, col, em))
    for _ in range(430): e = np.arcsin(g2.uniform(.02, .96)); star(e, g2.uniform(0, TAU), g2.uniform(.045, .10)*(1.7 if g2.uniform() < .12 else 1), ['#fff4da', '#cfd8ff', '#e2ccff', '#ffd9a0'][int(g2.integers(4))], 0)
    mo = rows(ICON['moon'][1]); px = .30                                # 北の空の、升目の月
    for j, r in enumerate(mo):
        for i, c in enumerate(r):
            if c in 'yYw': e = .62-(j-8)*px/19.; star(e, np.pi+.62+(i-7)*px/(23*np.cos(.62)), px*.47, ICON['moon'][0][c], 0)
    five = [(.34, -.52), (.50, -.30), (.40, -.02), (.60, .16), (.42, .40)]      # 手をつなぐ五つの星
    for k, (e, d) in enumerate(five):
        for i, j in ((0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)): star(e+j*.30/21, np.pi-d-.12+i*.30/(23*np.cos(e)), .14, '#fff0c4' if k < 4 else '#d9c2ff', 0)
        if k < 4: (e2, d2) = five[k+1]; [star(e+(e2-e)*q, np.pi-.12-(d+(d2-d)*q), .040, '#b9a3e0', 0) for q in np.linspace(.12, .88, 11)]
    P = np.concatenate([[c-(u+v)*s, c+(u-v)*s, c+(u+v)*s, c-(u-v)*s] for c, u, v, s, *_ in S]); Nn = np.concatenate([np.tile(np.cross(u, v), (4, 1)) for c, u, v, *_ in S]); col = np.repeat(A([hexc(q[4]) for q in S]), 4, 0); k4 = np.arange(len(S))[:, None, None]*4; F1 = (k4+np.array([(0, 1, 2), (0, 2, 3)])[None]).reshape(-1, 3); cen = A([0, ys, FZ]); fl = ((cen-P)*Nn).sum(1) < 0; Nn[fl] *= -1; F1 = np.where(fl[F1[:, 0]][:, None], F1[:, ::-1], F1); b.emit(P, Nn, P[:, :2]*0, F1, Paint(NON, '#ffffff', slot=GLOW, em=.62, var=0), shade=col, var=0)
    for i, (a, L, s) in enumerate(((20, 5.5, .5), (95, 3.6, .9), (150, 6.4, -.4), (215, 4.4, .7), (300, 5.2, -.7))):   # 天の穴のふちから下がる根
        t = np.radians(a); p = A([rO*np.sin(t), 0, FZ+rO*np.cos(t)]); root(b, [(p[0]*1.08, yO+.9, FZ+(p[2]-FZ)*1.08), (p[0]*.96, yO-.2, FZ+(p[2]-FZ)*.96), (p[0]*(1.1+.1*s), yO-L*.5, FZ+(p[2]-FZ)*(1.1-.1*s)), (p[0]*(1.0+.25*s), yO-L, FZ+(p[2]-FZ)*(1.0-.2*s))], .15, .02, 6, .22, 30+i, Paint(BAR, '#7a6a72', var=.06, us=.7)); [b.ball((p[0]*(1.0+.25*s)+dx, yO-L+dy, FZ+(p[2]-FZ)*(1.0-.2*s)+dz), .045, Paint(NON, '#d9c2ff', slot=GLOW, em=.55), sub=1) for dx, dy, dz in ((0, -.05, 0), (.10, .22, .05), (-.08, .45, .06))]
    # 綱の旗と提灯
    cor_ = [((R-1.4)*np.sin(np.radians(p)), FZ+(R-1.4)*np.cos(np.radians(p))) for p in range(15, 360, 30)]
    for i, (p, q) in enumerate(((0, 2), (2, 4), (4, 6), (6, 8), (8, 10), (10, 0))): (x0, z0), (x1, z1) = cor_[(p+1) % 12], cor_[(q+1) % 12]; garland(b, (x0, Y2+8.9, z0), (x1, Y2+8.9, z1), 2.1, 22, i, (4, 11, 18))
    # まんなか: 火の消えた跡
    with b.at(0, Y2, FZ, np.pi):                                       # 局所 +z = 奥(入口の反対)
        b.lathe([(3.9, .004), (3.86, .014), (0, .014)], Paint(ROC, '#5d5a72', var=.05, us=.6), seg=40); circle_(b, 3.62, .10, .022); b.lathe([(1.30, .012), (1.05, .030), (.55, .060), (0, .075)], Paint(PLA, '#3b3644', var=.08, us=.8), seg=16, sharp=80); b.lathe([(.80, .05), (.45, .095), (0, .115)], Paint(PLA, '#6e6876', var=.10, us=.9), seg=13, sharp=80)
        for i in range(12): t = i/12*TAU; b.box((1.02*np.cos(t), .10, 1.02*np.sin(t)), (.40, .28, .32), Paint(ROC, '#66627a', var=.10, us=.9).dim(.86), r=.09, rot=ry(-t+b.u(-.2, .2)), jit=.04, skip='y-')
        for a, l, y in ((.3, .62, .16), (1.5, .55, .19), (2.7, .66, .14), (4.0, .5, .2), (5.2, .6, .17)): b.tube([(l*np.cos(a), .10, l*np.sin(a)), (l*.4*np.cos(a+.3), y, l*.4*np.sin(a+.3)), (-l*.25*np.cos(a), y+.07, -l*.25*np.sin(a))], [.075, .070, .045], Paint(BAR, '#2c2730', us=.9), seg=6)
        SE = [(-125, 'sword', '#8a4a44'), (-65, 'book', '#8c7a9c'), (-5, 'moon', '#4a5174'), (55, 'great', '#7d3a44'), (115, 'lilac', '#c9b2ee')]; RS = 3.0
        for i, (a, ic, c) in enumerate(SE):
            t = np.radians(a); x, z = RS*np.sin(t), RS*np.cos(t)
            with b.at(x, 0, z, t+np.pi):                                # 局所 +z = 火のほう
                own = i == 4; S_ = Paint(ROC, '#bdb4c8' if own else '#7f7b8d', var=.03, gloss=.4 if own else .08, us=.7); b.lathe([(.80, -.01), (.80, .09), (.75, .13), (0, .13)], S_, seg=18, sharp=35)
                if own:                                                 # 五つめ: ほこりがない。彫った名と、藤色の花
                    P_ = []; [P_.extend([[(-.42+.21*k+q[0]*.17, .52-(q[1])*.17) for q in s_] for s_ in GLY[(k*5+3) % len(GLY)]]) for k in range(4)]; put_strokes(b, P_, .134, Paint(NON, '#6f5aa0', var=0)); b.lathe([(.44, .13), (.47, .17), (.40, .22), (0, .23)], Paint(CLO, '#b79adf', var=.03), seg=16, sharp=80, c=(0, 0, -.14)); b.on((.62, .13, -.30), lambda b: [b.on((dx, 0, dz, 0), lilacsprig, h) for dx, dz, h in ((0, 0, .42), (.07, .05, .34), (-.06, .04, .30))])
                else:
                    b.lathe([(.66, .131), (.50, .143), (0, .150)], Paint(PLA, '#918c9a', var=.12, us=1.2), seg=13, sharp=80); b.box((0, .165, -.18), (.86, .05, .62), Paint(CLO, c, var=.06), r=.02, rot=ry(b.u(-.15, .15)))
            t2 = np.radians(a); b.on((8.6*np.sin(t2), 0, 8.6*np.cos(t2), np.pi), floorpix, ICON[ic], .36, .0, 11+i)
        def by(i, dx, dz, f, *k, yw=0.): t = np.radians(SE[i][0]); c, s_ = np.cos(t+np.pi), np.sin(t+np.pi); X, Z = RS*np.sin(t)+dx*c+dz*s_, RS*np.cos(t)-dx*s_+dz*c; b.on((X, 0, Z, t+np.pi+yw), f, *k)
        by(0, -1.15, -.35, lambda b: (b.on((0, .10, 0, .5, np.pi/2-.12), sword, 1.02, .08, OAK.dim(.9), PLANK.dim(.9)), b.on((.05, .04, -.35, .3, -np.pi/2), lambda b: (b.prism(oval(0, 0, .34, .34, 18), 0, .05, OAK.dim(.85), r=.01), b.on((0, 0, .055), 'icon', 'star', .36, Paint(NON, '#c98a52'), .01)))))
        by(1, 1.12, -.30, lambda b: (b.on((0, 0, 0, .3), books, 4, .36), b.on((0, .20, 0, -.4), mochicat, .48), b.on((-.45, .01, .25, .8), openbook, .22)))
        by(2, -1.10, -.25, lambda b: (b.lathe([(.12, 0), (.12, .04), (.09, .06), (.09, .30), (.12, .32), (.05, .42), (0, .43)], IRON, seg=8), b.lathe([(.075, .07), (.075, .29), (0, .29)], Paint(NON, '#8c86a4', gloss=.8), seg=8), b.on((.38, 0, .15), mug, '#5f6f9a'), b.on((.30, 0, -.30, .5), 'box', (0, .09, 0), (.52, .18, .40), Paint(CLO, '#2f3556', var=.05), r=.07)))
        by(3, 1.15, -.25, lambda b: (b.on((0, 0, 0), trophy, .62), b.on((-.38, 0, .20), trophy, .34), b.on((.30, .0, .25), goldheap, .24, .12, 7, 3)))
        for i, (a, *_) in enumerate(SE): t = np.radians(a); wx, wz = -RS*np.sin(t), FZ-RS*np.cos(t); I.spot(f'sit{i+1}', wx, wz, a, Y2+.13); I.tops.append(lambda x, z, y, wx=wx, wz=wz: np.where(np.hypot(x-wx, z-wz) < .80, Y2+.13, y))
    for i, (lx, lz) in enumerate(((-5.4, -.4), (-4.0, 4.2), (-.2, 6.2), (4.4, 4.0))): x, z = -lx, FZ-lz; I.spot(f'hero{i+1}', x, z, np.degrees(np.arctan2(0-x, FZ+9-z)))
    t = np.radians(322); b.on((18.0*np.sin(t), Y2, FZ+18.0*np.cos(t), t+np.pi), lambda b: (noticeboard(b), b.on((0, 2.62, .80), lambda b: (b.tube([(0, .1, -.35), (0, .16, 0), (0, .05, 0)], .015, IRON, seg=4), b.lathe([(.05, .05), (.10, -.02), (.10, -.24), (0, -.26)][::-1], Paint(NON, '#ffcf90', slot=GLOW, em=.6), seg=7), b.light(0, -.3, .5, WARM, 1.9, 8, 1, 0))))); t = np.radians(38); I.on(18.2*np.sin(t), FZ+18.2*np.cos(t), 218, lambda b: (bench(b, 1.9, .42, .44, True, TIMB), b.wall(0, 0, .95, .22, 0, 0, .5))); t = np.radians(52); I.on(18.0*np.sin(t), FZ+18.0*np.cos(t), 232, lambda b: (bench(b, 1.9, .42, .44, True, TIMB), b.wall(0, 0, .95, .22, 0, 0, .5)))
    I.on(*(lambda t: (19.6*np.sin(t), FZ+19.6*np.cos(t)))(np.radians(135)), 0, rubble, .9, 7, DT, .42); I.on(*(lambda t: (19.8*np.sin(t), FZ+19.8*np.cos(t)))(np.radians(255)), 0, rubble, .8, 6, DT, .4); t = np.radians(225); I.chest(19.4*np.sin(t), FZ+19.4*np.cos(t), 45)
    for a, r, n, s in ((100, 4.6, 7, 1), (118, 5.0, 5, 2), (88, 5.5, 5, 4), (200, 13.5, 5, 5), (20, 14.2, 4, 6), (-60, 13.0, 5, 7)): t = np.radians(a); I.on(-r*np.sin(t), FZ-r*np.cos(t), 0, zinnias, n, .42, s)
    t = np.radians(106); I.flower(-5.3*np.sin(t), FZ-5.3*np.cos(t)); I.flower(*(lambda t: (-13.4*np.sin(t), FZ-13.4*np.cos(t)))(np.radians(-57)))

    # ===== 立ち位置 =====
    I.spot('entry', 0, 2.2, 180); I.spot('exit', 0, 5.4, 0); I.spot('fire', 0, FZ, 180)
    # ===== 光 =====
    col = slin(hexc(MOON))*3.3; I.sun = [(unit(A([.0, 1., .0])), lambda P: np.where((np.hypot(P[:, 0], P[:, 2]-FZ) < 3.6)[:, None], 1., 0.)*col*sstep(3.5, 2.2, np.hypot(P[:, 0], P[:, 2]-FZ))[:, None], .035)]; I.bounce = 1.2
    I.light(0, Y2+9.5, FZ, '#8fa2ee', 5.2, 34, size=2.2, dyn=False); I.light(0, Y2+4.2, FZ, '#cfd8ff', 2.4, 17, size=.6, dyn=True, bake=.25)
    def ray(q):
        for s_, r1 in ((1., 3.0), (.6, 1.9)): q.grid([[(((rO-.2)*(1-t)+r1*t)*s_*np.cos(a), yO+.8+(Y2+.1-yO-.8)*t, FZ+((rO-.2)*(1-t)+r1*t)*s_*np.sin(a)) for a in np.arange(20)/20*TAU] for t in np.linspace(0, 1, 10)], Paint(NON, '#cfd8ff', var=0), closed=True)
    I.shafts.append(('fire', ray, lambda P: .060*sstep(Y2-.2, Y2+3.2, P[:, 1])))
    H.ceil(); zone = lambda id, up, dn, fog, d=.010, amb=.17: dict(x=RM[id][0], z=RM[id][1], r=6.5, f=3.5, air=dict(up=up, dn=dn, fog=fog, d=d, amb=amb))
    I.zones = [zone('sword', '#a08088', '#7a5448', '#4a2c2e'), zone('book', '#9a84bc', '#6d5480', '#3f3258'), zone('dagger', '#5a69a8', '#40405e', '#1d2140', .012, .15), zone('great', '#a8906c', '#80603c', '#4d3a22'), dict(x=0, z=FZ, r=21, f=8, air=dict(up='#8b97d4', dn='#6a6088', amb=.28, fog='#262a5a', d=.0060, max=.60, keyk=.72))]
    I.air = dict(up='#7c78a8', dn='#574e6c', amb=.18, body=1.8, fog='#28243f', d=.011, max=.78, key='#d6dcff', keyk=.5, keyd=[.30, .90, .34], shadow=.62, sky='#0c0b1a', glow='#3a3566', glowk=.3, cloud='#2a2748', cloud2='#151326', far=150); I.pal = {1: '#a9a3b8', 2: '#5e6478', 3: '#6d5a4f', 4: '#6d4a5c'}
    return I.finish((-26, -125, 26, 11), 16.)
STEEL_ = Paint(MET, '#b9c0cc', gloss=.8, var=.05)
def circle_(b, r, w, y): from arch_ink import circle; circle(b, r, w, y, Paint(NON, '#a98f66', var=0))
def lilacsprig(b, h=.4):
    """小さな藤色の花の枝"""
    b.tube([(0, 0, 0), (.02, h*.6, .01), (.03, h, 0)], .007, STEM, seg=3, cap=False); g = np.random.default_rng(int(h*100)); [b.ball((.03+g.uniform(-.045, .045)*(1.3-k/9), h*(.62+.045*k), g.uniform(-.045, .045)*(1.3-k/9)), .024, Paint(NON, ['#c3a4ee', '#a888dc', '#e2d2f8'][k % 3], em=.08), sub=0) for k in range(10)]; b.card((.07, h*.42, .02), (0, 1, .2), .12, .09, 6, A(hexc('#6d8f58')), sway=.05)
