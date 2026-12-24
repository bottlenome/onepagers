"""城の内部: 玉座の間(throne)、古城(oldcastle)、古城・深層(deep)"""
from arch_hall import *
import arch_castle, arch_hall
from arch_castle import planter

VAUL = Paint(PLA, '#e9e0d0', var=.02, us=.35); WOODD = Paint(WOOD, '#5f4535', var=.10)
def bigdoor(b, w, h, col='#5a3b2c'):
    """両開きの大扉(とがり)"""
    C = curve(w, h); b.prism(np.concatenate([[(-w/2, 0)], C, [(w/2, 0)]])[::-1], -.10, .0, Paint(WOOD, col, var=.05)); T = lambda x: float(top_at(C, x))
    for i in range(10): x = -w/2+w*(i+.5)/10; b.box((x, T(x)/2-.08, .02), (w/10-.03, max(T(x)-.2, .2), .05), Paint(WOOD, col, var=.10), r=.01, skip='z-')
    for y in (.9, 2.3, 3.7):
        if y < T(w*.3): [b.box((s*w*.25, y, .06), (w*.44, .16, .04), IRON, r=.01, skip='z-') for s in (-1, 1)]
    [b.tube([(s*.30+.13*np.cos(t), 1.55+.13*np.sin(t), .11) for t in np.arange(12)/12*TAU], .022, GOLD, seg=4, closed=True) for s in (-1, 1)]; b.box((0, T(0)/2, .05), (.05, T(0), .06), IRON, r=0, skip='z-')
def seat_royal(b, h=3.2, w=1.2, cloth=VELV, emb='star'):
    b.box((0, .13, .1), (w+.9, .26, 1.75), TRI, r=.03); m = GOLD
    with b.at(0, .26, 0):
        [b.box((q*(w/2), .36, .36), (.13, .72, .13), m, r=.03) for q in (-1, 1)]; [b.ball((q*w/2, .82, .38), .10, m, sub=1) for q in (-1, 1)]; [b.box((q*w/2, .66, 0), (.13, .09, .80), m, r=.03) for q in (-1, 1)]; b.box((0, .20, .04), (w-.05, .28, .78), DARKWOOD, r=.02); b.box((0, .37, .06), (w-.10, .10, .74), cloth, r=.045)
        O = ogive(w+.10, h-.3, 6); b.prism(O, -.46, -.34, m, r=.03); I_ = ogive(w-.22, h-.62, 6); b.prism(I_+[0, .1], -.34, -.31, cloth, r=.02); [b.lathe([(.09, 0), (.09, h-1.1), (.12, h-1.05), (.05, h-.85), (.07, h-.75), (0, h-.55)], m, seg=8, c=(q*(w/2+.09), 0, -.40)) for q in (-1, 1)]; b.on((0, h-.86, -.29), 'icon', emb, .42, m, .05); b.lathe([(.07, h-.32), (.10, h-.22), (.0, h-.05)], m, seg=8, c=(0, 0, -.40)); b.ball((0, h-.12, -.40), .07, Paint(NON, '#d8563f', gloss=.8), sub=1)
    b.wall(0, 0, w/2+.45, .85, 0, 0, h)
def cityglass(b, w, h):
    """町を見おろす窓。下のほうに屋根と塔の影"""
    glass(b, w, h, 4, 6, lambda i, j, nx, ny: 'w' if (i+j) % 3 else 's', em=.86, lead=.010, stone=TRI)
    for x0, dx, hh, k in ((-w*.5, w*.16, .55, 0), (-w*.33, w*.14, .80, 1), (-w*.18, w*.12, .50, 0), (-w*.05, w*.15, .95, 1), (w*.10, w*.10, .60, 0), (w*.20, w*.16, .78, 1), (w*.36, w*.14, .52, 0)): b.on((x0+dx/2, .03, .012+.004*k), 'prism', [(-dx/2, 0), (dx/2, 0), (dx/2, hh), (0, hh+dx*.6), (-dx/2, hh)], 0, .006, Paint(NON, ['#9fb3d6', '#8aa0c8'][k], slot=GLOW, em=.5, var=.03), 0)
STAIN['s'] = '#dcebf8'

def throne():
    fl0 = arch_hall.FLAME; arch_hall.FLAME = fl0.but(em=.62)                       # 広間は明るいので、炎の光りかたをひかえめに
    I = Inner('throne', Plan(hard=True), seed=21, cell=.25); I.clear = I.bare = True; I.under = -.30; b = I.b; H = Hall(I, wall=Paint(STN, '#c9bda9', var=.025, hue=.01, us=.40)); W, Z0, Z1, T = 8.6, -27., 23., 12.8; n = 9; B = (Z1-Z0)/n; X = 5.0; zc = [Z0+B*(i+.5) for i in range(n)]; YS, RN, RA = 7.2, 4.6, 3.3; DY = .72
    H.rect('hall', -W, Z0, W, Z1, 0, T); I.room('hall', 0, -2, 25, 0, False); I.tops.append(lambda x, z, y: np.where((np.abs(x) < X) & (z < -21.2), DY, y)); H.steps(-X, -19.5, X, -21.2, 'z', 0, DY, 4, MARB, 20)
    # 壁と窓(東から朝の日)
    sun = Sun((.70, .60, .16), '#fff0d2'); sun.col = sun.col*2.9; WW, WH, WY = 2.3, 6.3, 3.0; wins = []
    for i, z in enumerate(zc):
        for sd in 'ew':
            if (sd, i) == ('w', 1): continue
            if (sd, i) == ('e', 1): wins.append(('e', z, .55, 3.0, 5.6, .55, 'ogive', cityglass)); sun.window((W+.35, .55, z), (0, 0, 1), 3.0, 5.6, 4, 6, lambda i, j, nx, ny: 'w'); continue
            wins.append((sd, z, WY, WW, WH, .55, 'ogive', lambda b, w, h: glass(b, w, h, 6, 14, stain_a, stone=TRI, em=.66))); sd == 'e' and sun.window((W+.35, WY, z), (0, 0, 1), WW, WH, 6, 14, stain_a)
    H.walls('hall', [('s', 0, 4.4, 6.6, .7, 'ogive', bigdoor)], wins, crown=False); I.sun = [(sun.d, sun, .010)]; I.sky = tuple(slin(hexc('#bcd0f2'))*1.5); I.bounce = .95
    b.quad((-W, T, Z0), (W, T, Z0), (W, T, Z1), (-W, T, Z1), Paint(PLA, '#6a6258'), n=(6, 16))
    # とがり天井と柱
    for i in range(n):
        z0, z1 = Z0+B*i, Z0+B*(i+1); vault(b, -X, X, z0, z1, YS, RN, VAUL, TRI, (12, 8), .11, GOLD)
        for q in (-1, 1): vault(b, min(q*X, q*W), max(q*X, q*W), z0, z1, YS, RA, VAUL, TRI, (6, 8), .08)
        for q in (-1, 1): rib(b, (q*X, z0), (q*X, z1), YS, RN*.93, .62, .30, TRI, 12)
        if 0 < i:
            rib(b, (-X, z0), (X, z0), YS, RN, .60, .28, TRI, 14)
            for q in (-1, 1): I.on(q*X, z0, 0, pier, YS+.02-(DY if z0 < -21.3 else 0), .43, seg=12); rib(b, (q*X, z0), (q*W, z0), YS, RA, .40, .20, TRI, 8); [b.box((q*(W-.12), YS*(j+.5)/4, z0), (.30, YS/4, .52), TRI, r=.03, skip='y- y+') for j in range(4)]; b.box((q*(W-.16), YS-.12, z0), (.44, .30, .70), TRI, r=.05)
    # 床: 大理石の市松、中央に赤い敷物
    pat = lambda i, j: 2 if (i in (4, 14)) else (i+j) % 2
    tilefloor(b, (-W, -19.5, W, Z1), 0., .905, (MARB, MARD.dim(1.06), Paint(ROC, '#b9a27c', gloss=.4, var=.04)), pat, sub=3, seed=5); tilefloor(b, (-X, Z0, X, -21.2), DY, .9, (MARB, MARD.dim(1.06)), sub=2, seed=6)
    for q in (-1, 1): tilefloor(b, (min(q*X, q*W), Z0, max(q*X, q*W), -19.5), 0., .9, (MARB, MARD.dim(1.06)), sub=3, seed=7); b.quad(*[(q*X, y, z) for y, z in (((0, Z0), (0, -21.2), (DY, -21.2), (DY, Z0)) if q > 0 else ((0, -21.2), (0, Z0), (DY, Z0), (DY, -21.2)))], TRI, n=(8, 1)); [b.quad(*[(q*X, y, z) for y, z in (((0, -21.2+.425*(3-i)), (0, -21.2+.425*(4-i)), (DY*i/4+DY/4, -21.2+.425*(4-i)), (DY*i/4+DY/4, -21.2+.425*(3-i))) if q > 0 else ((0, -21.2+.425*(4-i)), (0, -21.2+.425*(3-i)), (DY*i/4+DY/4, -21.2+.425*(3-i)), (DY*i/4+DY/4, -21.2+.425*(4-i))))], TRI) for i in range(4)]; b.on((0, DY, 0), balustrade, (q*(X-.1), 0, Z0+.2), (q*(X-.1), 0, -21.4), TRI, .95); b.wall(q*(X-.1), -24.2, .14, 2.9, 0, 0, 2)
    st = [(-19.5-.425*i+(.0), DY*i/4) for i in range(5)]; path = [(21.0, 0), (-19.5, 0)]
    for i in range(4): z = -19.5-.425*i; path += [(z+.012, DY*(i+1)/4), (z-.425, DY*(i+1)/4)]
    runner(b, path+[(-25.4, DY)], 1.7)
    # 王座と、花の置かれた妃の椅子
    I.on(0, -24.7, 0, seat_royal, 3.4, 1.3); I.on(-2.5, -24.4, 12, seat_royal, 2.5, 1.0, LILV, 'leaf'); b.on((-2.38, DY+.72, -24.2, .5), lambda b: [b.tube([(0, 0, 0), (.16, .02, .10), (.34, .015, .16)], .010, Paint(NON, '#6f8f4a'), seg=4)]+[b.ball((.36+.05*np.cos(t), .03, .17+.05*np.sin(t)), .035, Paint(NON, '#c9b2f0'), sub=1) for t in np.arange(5)/5*TAU])
    I.on(2.5, -24.8, -12, candelabra, 1.9, 7, 1.15, 8.); I.on(-3.9, -25.2, 0, candelabra, 1.9, 7, .55, 7., False); I.on(3.9, -25.2, 0, candelabra, 1.9, 7, .55, 7., False)
    I.light(0, 5.0, -21.6, '#ffe6cc', 1.05, 7.0, flick=0, bake=False, dyn=True); I.light(0, 5.4, -24.3, '#ffdcc4', .85, 5.2, flick=0, size=.8, bake=True, dyn=False)      # 王と幕だけを、正面の上からやわらかく照らす
    with b.at(0, DY, Z0+.02):                                      # 王座のうしろの幕と天蓋
        with b.at(0, 8.0, .05): drape(b, 3.4, 7.9, VELV, 9, .07, hem=None); [b.on((q*2.35, 0, .05), drape, 1.7, 7.9, LILV, 5, .12, 0., -q*.0) for q in (-1, 1)]
        b.box((0, 8.1, .75), (4.4, .30, 1.5), GOLD, r=.05); [b.on((x, 8.0, 1.52), 'prism', [(-.2, 0), (.2, 0), (0, -.42)], -.02, .02, VELV, .0) for x in np.linspace(-2.0, 2.0, 11)]; b.on((0, 8.62, 1.0), 'icon', 'star', .9, GOLD, .08); [b.ball((q*2.1, 8.4, 1.4), .13, GOLD, sub=1) for q in (-1, 1)]
    with b.at(0, 0, Z0): [glass_wall(b, q*3.75, 3.2, 1.0, 5.2, em=.58) for q in (-1, 1)]; [glass_wall(b, q*6.8, 2.6, 1.5, 5.4, em=.58) for q in (-1, 1)]
    b.on((0, 10.35, Z1-.02, np.pi), rose, 0, 0, 1.25, TRI, 0., .95); b.on((0, 10.75, Z0+.02), rose, 0, 0, .95, TRI, 0., .95)
    # 旗・燭台・飾り鎧・腰かけ
    for i in range(1, n):
        z = Z0+B*i
        if z < -21: continue
        for q in (-1, 1):
            with b.at(q*(X-.52), 6.35, z, -q*np.pi/2): b.banner(0, 0, .82, 2.5, LILV if i % 2 else Paint(CLO, '#35507a', var=.03, us=1.), z=.05, icon='star' if i % 2 else 'crown_' if False else 'leaf', amp=.10)
            I.on(q*(W-.62), z, -q*90, armorstand, 1.95) if i % 2 == 0 else None
    for i, z in enumerate((-13.0, -4.6, 5.0, 14.4)): [I.on(q*2.75, z, 0, candelabra, 1.8, 5, 1.25, 8.5, True) for q in (-1, 1)]
    for z in (zc[3], zc[5], zc[7]): b.on((0, 6.7, z), chandelier, 1.35, 12, 4.9, 1.7, 15., True, True, GOLD)
    for z in (zc[3], zc[4], zc[6], zc[7]): [I.on(q*(W-.55), z, -q*90, bench, 1.9, .42, .42, True) for q in (-1, 1)]; [b.wall(q*(W-.55), z, .24, .95, 0, 0, .5) for q in (-1, 1)]
    for z in (zc[2]+1.9, zc[8]): [I.put('cs_planter', q*(W-.9), z, 0) for q in (-1, 1)]
    [I.on(q*3.2, Z1-.7, 180, armorstand, 2.0) for q in (-1, 1)]
    # 妃の肖像(西の壁)と、朝の窓(東)
    pz = zc[1]; PY = 2.95
    with b.at(-W+.03, PY, pz, np.pi/2): lady(b, 'queen'); frame_(b, 2., 2.8, .26); b.box((0, -1.95, .04), (1.0, .22, .05), GOLD, r=.02); [b.on((q*1.75, -.55, 0), sconce, .95, 7., False, GOLD) for q in (-1, 1)]
    I.light(-W+1.7, 4.9, pz, '#fff0d0', .95, 7, size=.5, dyn=False); b.on((-W+.5, 0, pz, np.pi/2), lambda b: (b.box((0, .42, 0), (1.5, .07, .44), WOODD, r=.02), [b.box((q*.62, .2, 0), (.10, .4, .36), WOODD, r=.02) for q in (-1, 1)], [b.on((x, .455, .02), pot, .10, .22, CLAY, '#b79adf') for x in (-.45, .45)])); b.wall(-W+.4, pz, .32, .8, 0, 0, .5)
    fc = lambda k, f: k.on((-W+.03+.075, PY+.47, pz-.10, np.pi/2), f); I.states = [('off_face', lambda k: fc(k, lambda k: poly(k, oval(0, 0, .24, .31, 24), '#fbf7ee', .016))), ('on_face', lambda k: fc(k, queenface))]
    # 立ち位置
    I.spot('entry', 0, 19.4, 180); I.spot('exit', 0, 21.4, 0); I.spot('king', 0, -22.5, 0); I.spot('jorg', 3.0, -16.9, -70); I.spot('guard1', -3.4, -18.6, 0); I.spot('guard2', 3.4, -18.6, 0); I.spot('portrait', -W+.9, pz, 90); [I.spot(f'c{i+1}', x, z, 180) for i, (x, z) in enumerate(((0, -16.6), (-1.5, -15.8), (1.5, -15.6), (-2.6, -14.6)))]
    # 光の筋
    for i, z in enumerate(zc):
        if i in (0,): continue
        o = A([W-.05, WY+WH*.45, z]); d = -sun.d; L = 9.2; c = ['#ffe9c0', '#e3d0ff', '#ffe0c8', '#d5e2ff'][i % 4]
        def f(k, o=o, c=c):
            for s_ in (1., .6): k.grid([[tuple(o+d*t+A([0, 1, 0])*np.sin(a)*WH*.40*s_+A([0, 0, 1])*np.cos(a)*WW*.44*s_) for a in np.arange(12)/12*TAU] for t in np.linspace(0, L, 8)], Paint(NON, c, var=0), closed=True)
        I.shafts.append((f'w{i}', f, lambda P_: .036*sstep(-.4, 2.2, P_[:, 1])*sstep(W+.2, W-1.2, P_[:, 0])))
    I.ceilf = lambda XX, ZZ, D, Y, H_: np.where(np.abs(XX) < X, 10.4, 8.6)
    I.air = dict(up='#cfc6e6', dn='#a08a8c', amb=.20, body=1.9, fog='#4a4460', d=.0055, max=.7, key='#fff0d4', keyk=.6, keyd=[.70, .60, .16], shadow=.6, sky='#bcd0f2', far=120)
    arch_hall.FLAME = fl0; return I.finish((-W-1, Z0-1, W+1, Z1+1), 14.)
def glass_wall(b, x, y, w, h, pat=stain_a, z=.0, nx=4, ny=12, em=.9):
    """壁にはめた窓(穴はあけない)"""
    with b.at(x, y, z+.03): glass(b, w, h, nx, ny, pat, em=em); O = np.concatenate([[(-w/2, 0)], curve(w, h), [(w/2, 0)]]); t = np.gradient(O, axis=0); nn = np.stack([t[:, 1], -t[:, 0]], 1); nn /= np.linalg.norm(nn, axis=1)[:, None]+1e-9; q = lambda o, zz: np.c_[O-nn*o, np.full(len(O), zz)]; b.grid([q(0, -.02), q(0, .14), q(.12, .18), q(.26, .12), q(.26, -.03)], TRI, crease=30); b.box((0, -.09, .08), (w+.6, .18, .30), TRI, r=.03)
