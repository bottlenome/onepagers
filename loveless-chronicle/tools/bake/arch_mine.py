"""鉱山の町: 灰色の石積みと太い丸太、急な石板屋根、煙突、軌道"""
from arch_shop import *
from arch_house import *
from arch_rock import *
from arch_site import mesh
from arch_t1 import FLW
GR = '#d9c9ab'; SL = '#66718a'; LG = '#74503a'
P3 = {1: GR, 2: SL, 3: LG, 4: '#c9553d'}
RUB = Paint(STN, '#a59f99', var=.06, hue=.03, us=.40, dirt=.45); RUBQ = Paint(ROC, '#b9b2a8', var=.07, us=.6, dirt=.3); PLKW = Paint(WOOD, '#ffffff', slot=1, var=.09, us=.8, dirt=.3); SHR = Paint(WOOD, '#a8584a', var=.08); SHB = Paint(WOOD, '#5a7486', var=.08); ORE = ['#8f8a94', '#a08f7c', '#7c7f8c', '#c98a4a', '#7f97b8']
SK = dict(kind='rect', tw=.60, te=.60, ox=.45, oz=.55, moss=.04)
def logs(b, L, y0, y1, z, holes=(), r=.15, paint=None):
    """横積みの丸太壁"""
    P = paint or Paint(BAR, '#a87f5c', var=.09, us=.5); n = int((y1-y0)/(r*1.86))
    if b.lo: b.panel(L, y1, [h for h in holes], Paint(WOOD, '#a87f5c'), y0=y0); return
    for i in range(n):
        y = y0+(i+.5)*(y1-y0)/n; xs = [(-L/2-.22*(1 if i % 2 else .2), L/2+.22*(1 if i % 2 else .2))]
        for h in holes:
            if h[1]-.02 < y < h[3]+.02: xs = [q for a, c in xs for q in ((a, min(c, h[0]-.04)), (max(a, h[2]+.04), c)) if q[1]-q[0] > .1]
        for a, c in xs: b.tube([(a, y, z-.05), (c, y+b.u(-.01, .01), z-.05)], r*b.u(.95, 1.06), P.dim(b.u(.86, 1.08)), seg=7)
def bigchim(b, x, z, y1, w=1.3, d=1., y0=-.5, side=1):
    """外付けの大きな石の煙突(すぼまる肩)"""
    m = y0+(y1-y0)*.42; b.box((x, (y0+m)/2, z), (w, m-y0, d), RUB, r=.06, skip='y-'); b.box((x, m+.3, z), (w, .62, d), RUBQ, r=.05, top=(.62, .75)); b.box((x, (m+.6+y1)/2, z), (w*.60, y1-m-.6, d*.72), RUB, r=.05, skip='y-'); b.box((x, y1+.05, z), (w*.60+.18, .20, d*.72+.18), RUBQ, r=.04); [b.lathe([(.13, y1+.1), (.15, y1+.45), (.18, y1+.5)], CLAY, seg=8, c=(x+q*.18, 0, z)) for q in (-1, 1)]; b.smoke.append(list(b.pt((x, y1+.6, z)))); b.wall(x, z, w/2, d/2, 0, y0-1, m+.5)

@mesh('mn_inn', pal=P3, warp=dict(H=10, eave=5.8, w=11, flare=.03, wob=.05, sag=.20), rays=40)
def _(b):
    W, D = 11., 7.; F = D/2
    y, w2, d2 = block(b, W, D, [3.1, 2.5], {(0, 'f'): [win(-4.2, 1.2, 1.15, shutters=SHR, box=FLW), gap(-1.3, 3.0, 2.35), door(2.0, 1.35, 2.3, arch=True, stone=RUBQ, lit=True, step=False, paint=SHR), win(4.3, 1.2, 1.15, shutters=SHR, box=FLW)], (1, 'f'): [win(x, .95, 1.15, y=.75, shutters=SHR) for x in (-4.1, -1.4, 1.4, 4.1)],
        (0, 'l'): [win(1.4, .9, 1.)], (1, 'l'): [win(1.4, .9, 1.1)], (0, 'r'): [win(-1.4, .9, 1.), win(1.4, .9, 1.)], (1, 'r'): [win(-1.4, .9, 1.1), win(1.4, .9, 1.1)], (0, 'b'): [win(-3, .8, .9), win(3, .8, .9)], (1, 'b'): [win(-3, .9, 1.1), win(0, .9, 1.1), win(3, .9, 1.1)]}, base=.35, jet=.32, style='cross', stone=True, low=RUB, wall=PLKW, solid=False)
    gabled(b, w2, d2, y, 4.7, wall=PLKW, gw=(win(0, .9, 1.1, y=1.0), win(0, .9, 1.1, y=1.)), gstyle='posts', solid=False, **SK); [dormer(b, x, d2/2-.75, y+.95, 1.2, 1.0, 1.9, .95, kind='rect', wall=PLKW) for x in (-2.8, 2.8)]
    bigchim(b, -W/2-.45, -1.2, 11.6, 1.7, 1.2); b.chimney(3.2, -1.2, y+2.2, y+5.2, .75, .75, paint=RUB)
    with b.at(0, 0, F):
        stall(b, -2.8, .2, .35, 2.35, 2.0, goods=('mix', 'jar', 'potion'), front=[mug, candle, mug], cz=1.3); b.on((-1.3, 2.85, .30), 'awning', 3.6, 1.4, .5, CLOTH, n=6, poleh=2.75); b.on((4.2, .35, .35), bench, 1.8); b.lantern(1.0, 2.5, .02, k=1.9); b.lantern(3.1, 2.5, .02, k=1.9); b.on((2.0, 3.0, .35), 'sign', 'bed', .7); b.mark('door', 2., 0, 1.2, 0)
        for i, x in enumerate((2.0,)): b.box((x, .1, .36), (1.9, .34, .7), RUBQ, r=.05)
        b.floor(2.0, .36, .95, .36, .27); b.on((-4.9, 0, .5), barrel); b.on((-4.2, 0, .55), barrel)
    solidbox(b, W, D, 3.45, -2.8, .2, 2.0); b.wall(0, 0, w2/2, d2/2, 0, 3.4, y+.4); b.wall(0, 0, w2/2, 1.8, 0, y, y+3.6)
@mesh('mn_shop', pal={**P3, 1: '#cdb48e', 4: '#5f7f92'}, warp=dict(H=9, eave=5.4, w=8, flare=.03, wob=.05, sag=.12, ridge='z'), rays=40)
def _(b):
    """鉱夫の道具と食べ物の店"""
    W, D = 8., 6.8; F = D/2
    y, w2, d2 = block(b, W, D, [3.1, 1.5], {(0, 'f'): [gap(-1.2, 4.0, 2.4), door(2.5, 1.2, 2.25, arch=True, stone=RUBQ, step=False, paint=SHB)], (0, 'l'): [win(0, 1., 1.1, shutters=SHB)], (0, 'r'): [win(0, 1., 1.1, shutters=SHB)], (0, 'b'): [win(0, 1., 1.)]}, base=.25, jet=.3, style='posts', stone=True, low=RUB, wall=PLKW, solid=False)
    gabled(b, w2, d2, y, 5.0, ridge='z', wall=PLKW, gw=(win(0, 1.3, 1.4, y=.6, cross=(2, 1), shutters=SHB, box=FLW), win(0, .9, 1.1, y=.9)), gstyle='cross', solid=False, **SK); b.chimney(-2.0, -1.4, y+1.8, y+5.2, .8, .8, paint=RUB)
    def picks(b, x0, x1, yt, dep): [b.on((x0+.5+.5*i, .3, -dep+.16, 0, -.12), pick) for i in range(4 if not b.lo else 0)]; b.on((x1-.6, yt-.1, -dep+.5), lambda b: [b.tube([(q*.2, 0, 0), (q*.2, -.45, 0)], .008, IRON, seg=3) or b.on((q*.2, -.75, 0), 'lantern', 0, 0, 0, arm=0, post=True, size=.8, k=.6) for q in (-1, 1)])
    with b.at(0, 0, F):
        stall(b, -3.2, .8, .25, 2.4, 2.1, goods=('bread', 'jar', 'potion'), front=[tray(['#b9a27c', '#c9a878']), lambda b: b.on((0, 0, 0), bread, 1.3), lambda b: books(b, 2), lambda b: b.on((0, 0, 0), jar, .22)], cz=1.3, hang=picks); b.on((-1.2, 2.85, .30), 'awning', 4.6, 1.5, .5, CLOTH, n=8, poleh=2.75); b.on((2.5, 2.9, .3), 'sign', 'bottle', .62); b.on((3.7, 0, .5), barrel); b.on((-3.9, 0, .7, .2), crate); b.lantern(1.6, 2.45, .02, k=1.8)
    solidbox(b, W, D, 3.35, -3.2, .8, 2.1); b.wall(0, 0, w2/2, d2/2, 0, 3.3, y+.4); b.wall(0, 0, 1.8, d2/2, 0, y, y+3.6)
def pick(b, L=1.05): b.tube([(0, 0, 0), (0, L, 0)], .024, OAK, seg=5); b.tube([(-.34, L-.16, 0), (-.18, L-.02, 0), (0, L+.02, 0), (.18, L-.02, 0), (.34, L-.16, 0)], [.008, .026, .036, .026, .008], STEEL, seg=5)
@mesh('mn_house_a', pal=P3, warp=dict(H=9, eave=5.2, w=6, flare=.035, wob=.05, sag=.12, ridge='z', lean=(.002, 0)), rays=40)
def _(b):
    W, D = 6.2, 6.4
    y, w2, d2 = block(b, W, D, [3.0, 1.9], {(0, 'f'): [door(-1.4, 1.15, 2.2, arch=True, stone=RUBQ, lit=True, paint=SHB), win(1.3, 1., 1.1, shutters=SHB, box=FLW)], (1, 'f'): [win(-1.4, .85, 1.0, y=.55), win(1.4, .85, 1.0, y=.55)], (0, 'l'): [win(1., .8, 1.)], (1, 'l'): [win(1., .8, .95, y=.5)], (1, 'r'): [win(-1., .8, .95, y=.5), win(1.2, .8, .95, y=.5)], (0, 'b'): [win(0, .8, 1.)], (1, 'b'): [win(0, .8, 1., y=.5)]}, base=.35, jet=.28, style='cross', stone=True, low=RUB, wall=PLKW)
    gabled(b, w2, d2, y, 4.6, ridge='z', wall=PLKW, gw=(win(0, .85, 1.1, y=.9), win(0, .8, 1., y=.9)), gstyle='king', **SK); bigchim(b, -W/2-.40, .6, 10.6, 1.4, 1.1); b.lantern(-2.3, 2.45, D/2+.02, k=1.7)
@mesh('mn_house_b', pal={**P3, 2: '#5b6472'}, warp=dict(H=6.5, eave=3., w=8, flare=.02, wob=.05, sag=.20), rays=40)
def _(b):
    """丸太小屋"""
    W, D, H = 7.4, 5.4, 2.9; b.base(W, D, .4, paint=RUBQ); H0 = .35
    with b.at(0, 0, D/2): logs(b, W, H0, H, 0, [b.window(-2.1, 1.15, 1.0, 1.0, shutters=SHR, box=FLW, depth=-.02), b.door(.3, 1.15, 2.15, y=H0, lit=True, paint=SHR), b.window(2.5, 1.15, .9, 1.0, shutters=SHR, depth=-.02)])
    with b.at(0, 0, -D/2, np.pi): logs(b, W, H0, H, 0, [b.window(0, 1.15, .9, .9, depth=-.02)])
    for q in (-1, 1):
        with b.at(q*W/2, 0, 0, q*np.pi/2): logs(b, D, H0+.14, H, 0, [b.window(0, 1.15, .85, .95, depth=-.02)])
    gabled(b, W, D, H, 3.9, wall=PLKW, gw=(win(0, .8, .95, y=.8), win(0, .8, .95, y=.8)), gstyle='posts', **SK); dormer(b, 0, D/2-.6, H+.75, 1.2, .95, 1.8, .85, kind='rect', wall=PLKW); bigchim(b, W/2+.42, -.9, 7.9, 1.4, 1.1); b.wall(0, 0, W/2+.1, D/2+.1, 0, -1.2, H+.4)
    with b.at(0, 0, D/2): b.on((2.4, .0, .55), bench, 1.6); b.lantern(1.25, 2.35, .06, k=1.7)
@mesh('mn_mina', pal={**P3, 1: '#ead9ba', 4: '#d98a9c'}, warp=dict(H=6.5, eave=2.9, w=6, flare=.04, wob=.06, sag=.14, lean=(-.002, 0)), rays=40)
def _(b):
    """ミナの小さな家"""
    W, D = 5.4, 5.0
    y, _, _ = block(b, W, D, [2.85], {(0, 'f'): [door(-.9, 1.1, 2.15, arch=True, stone=RUBQ, lit=True, paint=Paint(WOOD, '#7a93a8', var=.08)), win(1.3, 1.05, 1.1, shutters=SHB, box=['#e58aa0', '#f4efe4'])], (0, 'r'): [win(0, .9, 1., box=['#f2c14e'])], (0, 'l'): [win(.9, .8, .9)], (0, 'b'): [win(0, .8, .9)]}, base=.3, style='cross', low=RUB, stone=True, wall=WALL)
    gabled(b, W, D, y, 3.7, wall=WALL, ridge='x', gw=(win(0, .75, .9, y=.8), win(0, .7, .85, y=.8)), gstyle='king', **SK); dormer(b, 1.2, D/2-.55, y+.7, 1.1, .9, 1.6, .8, kind='rect'); bigchim(b, -W/2-.38, -.6, 7.2, 1.2, 1.)
    with b.at(0, 0, D/2): b.lantern(-1.85, 2.3, .02, k=1.7); b.on((-2.3, 0, .5), pot, .22, .34, CLAY, '#e58aa0'); b.on((-.0, 0, .45), pot, .18, .30, CLAY, '#f2c14e'); b.mark('door', -.9, 0, 1.15, 0); b.on((1.35, 0, .55), bench, 1.4); b.mark('sit', 1.6, 0, .66, 0); b.wall(1.35, .55, .7, .2, 0, 0, .42)
    b.ivy(W/2-1., .4, W/2-.1, 2.7, 16, z=D/2+.08)

@mesh('mn_forge', pal={**P3, 4: '#a8483a'}, warp=dict(H=11, wob=.03, sag=.16, w=11, eave=4.6), rays=44, aod=3.)
def _(b):
    """鍛冶場。+z へ大きく開いた作業場に、炉・ふいご・金床"""
    W, D, H = 12.4, 9., 4.5; F = D/2
    b.box((0, .06, .2), (W+.6, .55, D+1.2), RUBQ.but(surf=STN, us=.45, col=hexc('#8f8880')), r=.06, skip='y-'); b.floor(0, .2, W/2+.3, D/2+.6, .33)
    for x, z, L, a in ((0, -F, W, np.pi), (-W/2, -.9, D-1.8, -np.pi/2), (W/2, -.9, D-1.8, np.pi/2)):       # 三方の石壁
        with b.at(x, 0, z, a):
            hole = [b.window(-2.8, 1.7, 1., 1.1), b.window(2.8, 1.7, 1., 1.1)] if a == np.pi else [b.window(0, 1.7, 1.1, 1.1)]; b.panel(L, H, hole, RUB, y0=.0)
        with b.at(x, 0, z, a+np.pi): b.panel(L, H, [(-3.3, 1.7, -2.3, 2.8), (2.3, 1.7, 3.3, 2.8)] if a == np.pi else [(-.55, 1.7, .55, 2.8)], RUB.dim(.72), y0=.3, x0=None)
        b.wall(x, z, *((L/2, .3) if a == np.pi else (.3, L/2)), 0, -1, H)
    for x in (-W/2+.1, -2.1, 2.1, W/2-.1):                                             # 正面の太い柱
        b.tube([(x, 0, F), (x+b.u(-.05, .05), H-.3, F)], [.30, .25], Paint(BAR, '#8a6248', var=.05, us=.6), seg=9); b.box((x, .42, F), (.86, .5, .86), RUBQ, r=.07); b.post(x, F, .36, -1, H)
        for q in (-1, 1): (abs(x+q*.9) < W/2) and b.beam((x+q*.12, H-1.3, F), (x+q*1.05, H-.28, F), .18, .2, TIMB, r=.03, bend=.06)
    b.beam((-W/2-.5, H-.12, F), (W/2+.5, H-.12, F), .36, .42, TIMB, r=.05); [b.beam((-W/2-.2, H+.02, z), (W/2+.2, H+.02, z), .26, .3, TIMB, r=0) for z in (-1.5, 1.6)]
    gabled(b, W, D, H, 5.2, wall=PLKW, gw=(win(0, 1.1, 1.3, y=1.1), win(0, 1.1, 1.3, y=1.1)), gstyle='posts', solid=False, **SK); b.wall(0, 0, W/2, 2., 0, H+.3, H+4)
    with b.at(-2.2, 0, -F+1.35):                                                         # 炉と大煙突
        b.box((0, .85, 0), (3.6, 1.35, 2.3), RUB, r=.08); b.box((0, 1.60, .12), (3.8, .20, 2.6), RUBQ, r=.05); b.quad((-1.1, 1.72, .95), (1.1, 1.72, .95), (1.1, 1.72, -.6), (-1.1, 1.72, -.6), Paint(NON, '#ff8a3c', slot=FIRE, em=.8), n=(2, 2)); fire(b, 0, 1.68, .1, 1.7, 9); [b.ball((b.u(-1, 1), 1.76, b.u(-.4, .8)), .13, Paint(ROC, '#5a2f26' if i % 2 else '#e2592c', em=0 if i % 2 else .5), sub=0) for i in range(14 if not b.lo else 0)]
        for q in (-1, 1): b.box((q*1.55, 2.25, -.1), (.55, 1.2, 2.0), RUB, r=.05)
        b.box((0, 3.05, -.1), (3.8, .5, 2.2), RUBQ, r=.06); b.box((0, 4.3, -.2), (3.4, 2.2, 1.9), RUB, r=.06, top=(.62, .75)); b.box((0, 8.6, -.35), (2.0, 7.2, 1.4), RUB, r=.06, top=(.88, .88)); b.box((0, 12.25, -.35), (2.1, .3, 1.55), RUBQ, r=.05); [b.lathe([(.22, 12.3), (.26, 12.9), (.31, 12.95)], CLAY, seg=9, c=(q*.42, 0, -.35)) for q in (-1, 1)]
        b.smoke.append(list(b.pt((-.4, 13., -.35)))); b.smoke.append(list(b.pt((.4, 13., -.35)))); b.light(0, 2.3, 1.3, '#ff8a3c', 4.2, 15, 1, 0); b.wall(0, 0, 1.9, 1.3, 0, -1, 6)
    with b.at(1.55, .33, -F+1.5, -np.pi/2):                                              # 大きなふいご(先は炉へ)
        L_ = Paint(LEA, '#7a4a34', us=1.2); Pw = [(0, .16), (.35, .55), (1.1, .82), (1.75, .62), (1.95, .2)]
        with b.at(0, 1.15, -.3, 0, 0, 0): 
            for y, t in ((-.45, 0), (.55, .22)): b.on((0, y, 0, 0, np.pi/2+t*.7), 'prism', A([(q*w, -z) for z, w in Pw for q in (1,)]+[(-w, -z) for z, w in Pw[::-1]]), -.05, .05, OAK, .015, True)
            for k in range(5): t0, t1 = k/5, (k+1)/5; [b.quad(*[(q*np.interp(z, [p[0] for p in Pw], [p[1] for p in Pw])*(1.02 if (kk % 2) else .86), -.42+(.93+.16*z)*tt*(.35+.65*z/1.95), -z*0-z*1.) for z, tt, kk in ((.1, t0, k), (1.95, t0, k), (1.95, t1, k+1), (.1, t1, k+1))], L_, both=True) for q in (-1, 1)]
            b.quad((-.2, -.4, -1.95), (.2, -.4, -1.95), (.2, .68, -1.95), (-.2, .68, -1.95), L_, both=True); b.tube([(0, -.05, .55), (0, -.1, -.1)], [.06, .13], IRON, seg=7); b.beam((0, .95, -2.9), (0, 1.15, -.6), .10, .12, OAK, r=.02); b.beam((0, .5, -1.6), (0, 1.05, -1.6), .06, .06, IRON, r=0)
        [b.box((x, .35, z), (.14, .75, .14), TIMB, r=.02) for x in (-.6, .6) for z in (-.8, -2.)]; b.wall(0, -1.3, .8, 1.1, 0, 0, 2)
    with b.at(-.6, .33, 1.5, .25): anvil(b); b.mark('anvil', 0, 0, .95, np.pi); b.mark('smith', 0, 0, -1.1, 0)
    with b.at(3.9, .33, -1.6): b.on((0, 0, 0), waterbox); b.wall(0, 0, .8, .45, 0, 0, .7)
    b.on((W/2-.65, .33, .6, -np.pi/2), rack, 2.4, 'sword', 6); b.on((-W/2+.65, .33, .2, np.pi/2), rack, 2.4, 'axe', 5); b.wall(W/2-.6, .6, .3, 1.3, 0, 0, 1.5); b.wall(-W/2+.6, .2, .3, 1.3, 0, 0, 1.5); b.on((4.4, .33, 2.9), orebox); b.on((-4.6, .33, 3.0), barrel); b.on((-4.0, .33, 3.4), barrel, .24, .6); b.wall(4.4, 2.9, .7, .5, 0, 0, .8); b.wall(-4.3, 3.2, .7, .5, 0, 0, .8)
    if not b.lo: [b.on((x, H-.55, -F+.32), lambda b: b.tube([(0, 0, 0), (0, -.7, .02), (.02*(-1)**i, -.95, .02)], [.016, .016, .03], IRON, seg=4)) for i, x in enumerate(np.linspace(.6, 5.2, 9))]; b.box((2.9, H-.55, -F+.30), (5.2, .07, .07), OAK, r=0); b.on((4.8, 2.4, -F+.32), shield, .8, '#a8483a', 'hammer' if 'hammer' in ICON else 'swords')
    for x in (-2.1, 2.1): b.on((x, 3.2, F+.30), 'lantern', 0, 0, 0, arm=.3, k=2., rng=9)
    b.on((0, H+.35, F+.72), lambda b: (b.box((0, 0, 0), (1.9, 1.1, .09), DARKWOOD, r=.03), b.on((0, 0, .06), 'icon', 'hammer' if 'hammer' in ICON else 'swords', .85, BRASS)))
    b.mark('smith_c', .9, 0, 2.1, np.pi)
def anvil(b):
    b.lathe([(.36, 0), (.33, .5), (0, .5)], Paint(BAR, '#7a5a44', us=.8), seg=10); b.lathe([(.35, .38), (.36, .45)], IRON, seg=10); b.box((0, .56, 0), (.44, .12, .30), IRON, r=.02); b.box((0, .68, 0), (.24, .14, .20), IRON, r=.02); b.box((.02, .82, 0), (.62, .16, .24), Paint(MET, '#8d93a0', gloss=.75, us=1.), r=.02); b.tube([(-.28, .84, 0), (-.62, .87, 0)], [.10, .02], Paint(MET, '#8d93a0', gloss=.75), seg=8); b.on((.1, .91, .02, .5, np.pi/2), lambda b: (b.tube([(0, 0, 0), (0, .45, 0)], .018, OAK, seg=5), b.box((0, .45, 0), (.18, .09, .09), IRON, r=.012))); b.post(0, 0, .38, 0, .9)
def waterbox(b): b.box((0, .33, 0), (1.5, .62, .8), OAK, r=.03, skip='y+'); b.quad((-.7, .55, .35), (.7, .55, .35), (.7, .55, -.35), (-.7, .55, -.35), Paint(NON, '#3f6f78', slot=WATER)); [b.box((x, .33, 0), (.05, .66, .86), IRON, r=0) for x in (-.55, .55)]
def orebox(b): b.box((0, .3, 0), (1.3, .6, .9), PLANK, r=.03); [b.rock((b.u(-.5, .5), .62+b.u(0, .15), b.u(-.3, .3)), (.3, .24, .28), Paint(ROC, b.pick(ORE), us=1.4), sub=1) for _ in range(9 if not b.lo else 2)]
@mesh('mn_perch', rays=36)
def _(b):
    """平たい頂の岩。のちに竜の子がとまる"""
    f = lambda P: crag(P, np.maximum(np.maximum(np.hypot(P[:, 0]/1.25, P[:, 2])-1.35+(P[:, 1]-1.2)*.20, P[:, 1]-1.62), -P[:, 1]-.7), .20, .5, 4, .10); blob(b, f, (-2.6, -.9, -2.4), (2.6, 2.2, 2.4), .16, 900, RUBQ); b.post(0, 0, 1.45, -1, 1.55); b.mark('top', 0, 1.58, 0, 0); [b.card((b.u(-1.8, 1.8), .05, 1.5+b.u(-.2, .4)), (0, .2, 1), .6, .5, 3, '#7a9a52', anchor=0, sway=.3) for _ in range(5)]
@mesh('mn_head', pal=P3, rays=36, aod=3.)
def _(b):
    """巻き上げ櫓(高さ 15m)。滑車が二つ"""
    H = 13.; L = lambda x0, x1, y0, y1, z0, z1, w=.34: b.beam((x0, y0, z0), (x1, y1, z1), w, w, TIMB, r=.04 if not b.lo else 0)
    for q in (-1, 1): L(q*2.6, q*1.1, -.6, H, 2.4, .9); L(q*2.6, q*1.1, -.6, H, -2.4, -.9); L(q*1.9, q*1.1, -.6, H-.6, -8.2, -.9, .38); b.box((q*2.6, .1, 2.4), (.9, .8, .9), RUBQ, r=.08); b.box((q*2.6, .1, -2.4), (.9, .8, .9), RUBQ, r=.08); b.box((q*1.9, .1, -8.2), (.9, .8, .9), RUBQ, r=.08); [b.post(q*2.55, z, .45, -1, 3) for z in (2.35, -2.35)]; b.post(q*1.88, -8.1, .45, -1, 3)
    for y in (2.9, 5.8, 8.7, 11.4):
        t = (y+.6)/(H+.6); x, z = lerp(2.6, 1.1, t), lerp(2.4, .9, t); [L(-x, x, y, y, q*z, q*z, .24) for q in (-1, 1)]; [L(q*x, q*x, y, y, -z, z, .24) for q in (-1, 1)]
        if y < 11: y2 = y+2.9 if y < 8 else 11.4; t2 = (y2+.6)/(H+.6); x2, z2 = lerp(2.6, 1.1, t2), lerp(2.4, .9, t2); L(-x, x2, y, y2, z, z2, .16); L(x, -x2, y, y2, -z, -z2, .16); L(q*0+x, x2, y, y2, z, -z2, .16); L(-x, -x2, y, y2, -z, z2, .16)
    b.box((0, H+.1, 0), (3.0, .3, 2.6), PLANK, r=.03); [b.box((q*1.25, H+.95, 0), (.22, 1.7, .22), TIMB, r=.03) for q in (-1, 1)]; [b.on((x, H+1.35, 0, np.pi/2), wheel, 1.15, .14, IRON, 8) for x in (-.55, .55)]; b.tube([(-1.4, H+1.35, 0), (1.4, H+1.35, 0)], .09, IRON, seg=6)
    with b.at(0, H+1.9, 0): b.gable(3.4, 2.8, .8, 1.2, ox=.3, oz=.3, kind='rect', tw=.5, te=.5, rafters=False)
    [b.tube([(x, H+1.35, 1.15), (x, .4, 1.2)], .025, IRON, seg=3) for x in (-.55, .55)]; [b.tube([(x, H+1.6, -1.1), (x*.6, 1.6, -11.6)], .025, IRON, seg=3) for x in (-.55, .55)]
    b.box((0, .35, 1.2), (3.6, .9, 2.0), RUB, r=.06); b.quad((-1.3, .83, 1.9), (1.3, .83, 1.9), (1.3, .83, .5), (-1.3, .83, .5), INK); b.wall(0, 1.2, 1.8, 1.0, 0, -1, .85); [b.box((x, 1.3, 2.1), (.1, .95, .1), TIMB, r=0) for x in (-1.7, 0, 1.7)]; b.box((0, 1.7, 2.1), (3.6, .1, .1), TIMB, r=0)
    with b.at(0, 0, -12.6):                                       # 巻き上げ小屋
        y, w2, d2 = block(b, 4.8, 4.2, [2.8], {(0, 'l'): [door(0, 1.15, 2.2)], (0, 'r'): [win(0, 1., 1.)], (0, 'f'): [gap(0, 1.6, 1.4, y=1.)], (0, 'b'): [win(0, .9, .9)]}, base=.25, style='cross', wall=PLKW); gabled(b, w2, d2, y, 2.6, wall=PLKW, ridge='z', gstyle='posts', **SK)
        b.box((0, 2., 1.8), (1.6, 1.4, .1), INK, r=0)
    b.lantern(1.3, 3.0, 2.2, k=1.8)
def cart_ore(b, load=True):
    """トロッコ。軌道の上面が y=0"""
    for z in (-.55, .55):
        for q in (-1, 1): b.on((q*.42, .19, z, np.pi/2), lambda b: b.lathe([(.05, -.05), (.19, -.05), (.21, -.03), (.21, .02), (.17, .05), (.05, .05)], IRON, seg=10) if False else b.prism(circ(.19, 10), -.05, .05, IRON, back=True))
        b.tube([(-.42, .19, z), (.42, .19, z)], .035, IRON, seg=5)
    b.box((0, .36, 0), (.86, .12, 1.7), DARKWOOD, r=.02); P0 = [(-.46, .42, -.8), (.46, .42, -.8), (.46, .42, .8), (-.46, .42, .8)]; P1 = [(-.62, 1.12, -1.), (.62, 1.12, -1.), (.62, 1.12, 1.), (-.62, 1.12, 1.)]; M = Paint(MET, '#7a6a5e', gloss=.35, us=.9, dirt=.4)
    for i in range(4): j = (i+1) % 4; b.quad(P0[j], P0[i], P1[i], P1[j], M, both=True); b.beam(P1[i], P1[j], .07, .07, IRON, r=0); b.beam(P0[i], P1[i], .06, .06, IRON, r=0)
    if load: b.lathe([(.56, 0), (.40, .22), (0, .34)], Paint(ROC, '#6f6a72', us=1.), seg=9, c=(0, 1.02, 0), sq=1.5) if False else [b.rock((b.u(-.38, .38), 1.10+b.u(0, .18), b.u(-.7, .7)), (.42, .34, .42), Paint(ROC, b.pick(ORE), us=1.2), sub=1) for _ in range(12 if not b.lo else 3)]
@mesh('mn_cart', rays=36)
def _(b): cart_ore(b); b.wall(0, 0, .65, 1.05, 0, 0, 1.2)
@mesh('mn_cart2', rays=36)
def _(b): cart_ore(b, False); b.wall(0, 0, .65, 1.05, 0, 0, 1.2)
@mesh('mn_ore', rays=36)
def _(b):
    """鉱石の山"""
    f = lambda P: crag(P, np.hypot(np.hypot(P[:, 0]/1.5, P[:, 2]/1.15), P[:, 1]/.85)-1.25, .28, .9, 2, 0); blob(b, f, (-2.6, -.3, -2.2), (2.6, 1.7, 2.2), .2, 500, Paint(ROC, '#8f8a90', us=.8, var=.05)); [b.rock((1.9*np.cos(a)*b.u(.6, 1.1), .1+.7*b.u(), 1.4*np.sin(a)*b.u(.6, 1.1)), (.4, .3, .36), Paint(ROC, b.pick(ORE), us=1.2, gloss=.4), sub=1) for a in np.arange(18 if not b.lo else 0)*.35]; b.wall(0, 0, 1.5, 1.15, 0, -1, 1.)
@mesh('mn_gate', pal=P3, rays=36, aod=3.)
def _(b):
    """丸太と石の門(幅 6m)"""
    w = 3.
    for q in (-1, 1): b.box((q*(w+.8), 1.1, 0), (1.7, 3.4, 1.7), RUB, r=.10, top=(.86, .86)); b.box((q*(w+.8), 2.9, 0), (1.65, .25, 1.65), RUBQ, r=.05); b.tube([(q*(w+.75), 2.8, 0), (q*(w+.60), 5.9, 0)], [.28, .24], Paint(BAR, '#8a6248', us=.6), seg=9); b.wall(q*(w+.8), 0, .85, .85, 0, -1, 5); b.beam((q*(w+.6), 4.4, 0), (q*(w-.7), 5.4, 0), .2, .22, TIMB, r=.03); b.on((q*(w-.1), 5.05, 0), 'lantern', 0, 0, 0, arm=0, post=True, size=1.35, k=2., rng=10); b.tube([(q*(w-.1), 5.1, 0), (q*(w-.1), 5.5, 0)], .012, IRON, seg=3)
    b.tube([(-w-1.5, 5.65, 0), (w+1.5, 5.75, 0)], .27, Paint(BAR, '#8a6248', us=.6), seg=9); b.tube([(-w-1.2, 6.2, 0), (w+1.2, 6.25, 0)], .2, Paint(BAR, '#7a5640', us=.6), seg=8)
    with b.at(0, 5.75, 0): b.gable(2*w+3.6, 1.3, .6, .95, ox=.3, oz=.35, kind='rect', tw=.46, te=.5, rafters=False)
    b.on((0, 4.75, 0), lambda b: (b.box((0, 0, 0), (1.7, 1., .09), DARKWOOD, r=.03), [b.on((0, 0, q*.05, 0 if q > 0 else np.pi), 'icon', 'hammer' if 'hammer' in ICON else 'swords', .8, BRASS) for q in (-1, 1)], [b.tube([(x, .5, 0), (x, .8, 0)], .012, IRON, seg=3) for x in (-.6, .6)]))
@mesh('mn_pipe', pal=P3, rays=36, aod=2.)
def _(b):
    """水車と樋"""
    with b.at(0, 2.3, 0, np.pi/2):
        R = 2.1; [b.on((0, 0, z), 'prism', [(np.cos(t)*R, np.sin(t)*R) for t in np.arange(18)/18*TAU]+[], -.05, .05, OAK) if False else [b.beam((R*np.cos(t), R*np.sin(t), z), (R*np.cos(t+TAU/14), R*np.sin(t+TAU/14), z), .14, .10, OAK, r=0) for t in np.arange(14)/14*TAU] for z in (-.45, .45)]; [b.beam((0, 0, z), (R*np.cos(t), R*np.sin(t), z), .09, .09, OAK, r=0) for z in (-.45, .45) for t in np.arange(7)/7*TAU]; [b.on((R*.93*np.cos(t), R*.93*np.sin(t), 0, 0, 0, t), 'box', (0, 0, 0), (.42, .05, .9), PLANK, 0) for t in np.arange(14)/14*TAU]; b.tube([(0, 0, -1.2), (0, 0, 1.2)], .12, IRON, seg=7)

@mesh('mg_portal', low=-1.9, pal=P3, rays=44, aod=4., lm=150)
def _(b):
    """坑口。岩山に組んだ材木の入口(+z が表)。床は y=0、奥行き 9m"""
    R = Paint(ROC, '#8f8881', var=.05, hue=.03, us=.34, dirt=.25)
    def f(P):
        x, y, z = P.T; q = np.sqrt((x/15.)**2+((y+1)/14.5)**2+((z+11.5)/11.5)**2); d = (q-1)*11.5; w = np.sqrt(((x-12)/6.5)**2+((y+1)/8.)**2+((z+3)/8.)**2); d = np.minimum(d, (w-1)*6.5); w = np.sqrt(((x+13)/6.)**2+((y+1)/6.)**2+((z+4)/7.)**2); d = np.minimum(d, (w-1)*6.); d = np.maximum(d, z-(.3+.55*np.maximum(0, np.abs(x)-4.6)))
        d = crag(P, d, 1.5, .15, 11, .75); face = np.maximum(np.maximum(np.abs(x)-3.3, y-5.0), z-3.); d = np.maximum(d, np.where(face < 1.5, np.maximum(d, z+.05+face*.0), d)*0+d); t = np.maximum(np.abs(x)-2.7, np.maximum(y-4.3, -z-9.5)); return np.maximum(np.maximum(d, -t), -y-9.)
    blob(b, f, (-20, -10, -25), (20, 15, 6), .55, 5200, R, lotris=700, wrap=30)
    D_ = Paint(BAR, '#8a6248', var=.05, us=.6)
    for i, z in enumerate((.35, -2.2, -4.8, -7.2)):
        k = 1.15 if i == 0 else 1.
        for q in (-1, 1): b.beam((q*2.75, -.6, z), (q*2.35, 3.55, z), .40*k, .40*k, D_, r=.05); b.box((q*2.75, .12, z), (.75, .5, .7), RUBQ, r=.07) if i == 0 else None; b.beam((q*2.4, 2.5, z), (q*1.4, 3.6, z), .22, .24, TIMB, r=.03)
        b.beam((-3.3, 3.75, z), (3.3, 3.82, z), .46*k, .44*k, D_, r=.05)
    for i in range(9): x = -2.6+i*.65; b.beam((x, 4.08, .75), (x+b.u(-.05, .05), 4.05, -8), .5, .10, PLANK.dim(b.u(.7, .95)), r=0)
    for q in (-1, 1): [b.box((q*2.86, .45+i*.62, -4), (.10, .52, 8), PLANK.dim(b.u(.55, .75)), r=0, grain='z') for i in range(5)]
    b.quad((-2.8, -.2, -8.3), (2.8, -.2, -8.3), (2.8, 4.1, -8.3), (-2.8, 4.1, -8.3), INK); b.quad((-2.8, .0, .9), (2.8, .0, .9), (2.8, .0, -8.4), (-2.8, .0, -8.4), Paint(GRS, '#8a7a66', us=.4), n=(3, 5))
    with b.at(0, 3.9, .8): b.gable(6.6, 1.9, .55, 1.25, ox=.35, oz=.45, kind='rect', tw=.5, te=.5, rafters=False); gablewall(b, 6.4, .3, 1.2, wall=PLKW, style='none') if False else None
    b.on((0, 4.62, 1.92), lambda b: (b.box((0, 0, 0), (1.5, .95, .1), DARKWOOD, r=.03), b.on((0, 0, .06), 'icon', 'hammer', .75, BRASS)))
    for q in (-1, 1): b.on((q*2.15, 3.1, .75), 'lantern', 0, 0, 0, arm=.3, size=1.3, k=2.2, rng=11); b.beam((q*3.0, -.3, 1.75), (q*3.0, 4.25, 1.75), .26, .26, D_, r=.04); b.post(q*3.0, 1.75, .2, -1, 5)
    b.on((0, 3.2, -4.8), 'lantern', 0, 0, 0, arm=0, post=True, size=1.1, k=1.6); b.lights[-1][7] = 0                # 奥の灯りは昼も
    b.floor(0, -3.6, 2.85, 4.6, .02); b.wall(-3.6, -4.2, .85, 5., 0, -4, 6); b.wall(3.6, -4.2, .85, 5., 0, -4, 6); b.wall(0, -9.2, 3.6, .8, 0, -4, 6); b.wall(-8.5, -6.4, 5., 6.2, 0, -8, 8); b.wall(8.5, -6.4, 5., 6.2, 0, -8, 8); b.wall(0, -16, 11, 6.2, 0, -8, 8); b.wall(13.6, -3.2, 3.6, 4.4, 0, -8, 6); b.wall(-14.4, -4, 3.4, 4.2, 0, -8, 5)
    b.mark('door', 0, .02, .2, 0); b.mark('door_c', 0, 0, 3.3, np.pi)
