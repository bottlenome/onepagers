"""始まりの町の家並み。白壁と木組み、茅と素焼き瓦"""
from arch_shop import *
CR = '#f1e4c9'; TC = '#b8613f'; WD = '#6b4a36'
P1 = {1: CR, 2: TC, 3: WD, 4: '#d8563f'}
FLW = ['#e0596a', '#f2c14e', '#f4efe4']
SH_G = Paint(WOOD, '#6f8a6a', var=.08); SH_B = Paint(WOOD, '#5f7f92', var=.08); SH_R = Paint(WOOD, '#a8584a', var=.08)

@mesh('t1_inn', pal=P1, warp=dict(H=9.3, eave=5.6, w=12, flare=.025, wob=.045, sag=.22), rays=40)
def _(b):
    W, D, F = 11.5, 6.6, 3.3
    y, w2, d2 = block(b, W, D, [2.95, 2.35], {
        (0, 'f'): [win(-4.35, 1.3, 1.25, shutters=SH_G, box=FLW), gap(-1.42, 2.5, 2.25), door(1.42, 1.35, 2.3, arch=True, stone=STONE, lit=True, step=False), win(4.25, 1.7, 1.25, cross=(2, 1), lit=True)],
        (1, 'f'): [win(-4.5, .95, 1.15, y=.75, box=FLW, shutters=SH_G), win(-2.4, .95, 1.15, y=.75), win(2.4, .95, 1.15, y=.75), win(4.5, .95, 1.15, y=.75, box=FLW, shutters=SH_G)],
        (0, 'l'): [win(0, 1.0, 1.1)], (1, 'l'): [win(-1.4, .9, 1.1), win(1.4, .9, 1.1, box=FLW)], (1, 'r'): [win(0, .9, 1.1)], (0, 'b'): [win(-3.4, .9, 1.0), door(2.2, 1.2, 2.2), win(-.4, .9, 1.0)], (1, 'b'): [win(-3.2, .9, 1.1), win(0, .9, 1.1), win(3.2, .9, 1.1)]}, base=.42, jet=.28, style='fancy', styles={0: 'rail'}, solid=False)
    gabled(b, w2, d2, y, 3.35, gw=(win(0, .85, 1.0, y=.75), win(0, .8, 1.0, y=.75)), moss=.12, cut=lambda p: abs(p[0]) < 1.75 and p[2] > 0 and p[1] < y+2.55, solid=False)
    # 玄関の上の大きな妻
    with b.at(0, 0, d2/2-.05):
        with b.at(0, 0, .42): gablewall(b, 3.3, y-.02, 2.35, w=win(0, 1.0, 1.05, y=.42, box=FLW, cross=(1, 1)), style='king')
        for q in (-1, 1): b.quad(*( [(q*1.65, y-.4, -.3), (q*1.65, y-.4, .42), (q*1.65, y+.05, .42), (q*1.65, y+.05, -.3)] if q > 0 else [(q*1.65, y-.4, .42), (q*1.65, y-.4, -.3), (q*1.65, y+.05, -.3), (q*1.65, y+.05, .42)]), WALL)
        b.box((0, y-.10, .38), (3.6, .22, .30), TIMB, r=.03, grain='x'); [b.beam((q*1.4, y-.75, 0), (q*1.4, y-.15, .42), .13, .15, TIMB, r=.02, bend=.05) for q in (-1, 1)]
        with b.at(0, 0, -1.25, np.pi/2): b.gable(3.6, 3.3, y, 2.35, ox=.35, oz=.38, rafters=False, soffit=True, moss=.12)
    for x in (-3.9, 3.9): dormer(b, x, d2/2-.62, y+.62, 1.15, .95, 1.7, .62)
    b.chimney(-4.6, -1.0, y+1.2, y+4.3, .85, .7, pots=2); b.chimney(3.2, -1.3, y+1.2, y+4.0, .65, .65, pots=1)
    with b.at(0, 0, D/2):
        porch(b, W, 2.45, 2.98, 3.42, posts=5, floor=.42, brace=True)
        stall(b, -2.67, -.17, .42, 2.25, 1.9, goods=('mix', 'jar', 'book'), front=[mug, lambda b: bookup(b, 3), candle], cz=1.2, hang=None)
        for x, s in ((1.42, 1.5),): b.box((x, .11, 2.72), (s, .24, .55), STONE, r=.05, jit=.02); b.floor(x, 2.72, s/2, .30, .23)
        with b.at(4.3, .42, .36): bench(b, 2.3, .40)
        b.mark('door', 1.42, .42, .85, 0)
        for i, x in enumerate((-4.85, -3.75, 3.55, 4.75)): b.mark(f's{i+1}', x, 0, 2.45+.03, 0)
        b.mark('s5', 3.75, .42, .47, 0); b.mark('s6', 4.85, .42, .47, 0)
        for x in (-2.85, 2.85): b.lantern(x, 2.45, 2.52, arm=.26, k=2., rng=9)
        for x in (-4.3, 0, 4.3):                                   # 軒の吊り花
            if not b.lo: b.tube([(x, 2.72, 2.35), (x, 2.42, 2.35)], .008, ROPE, seg=3); b.lathe([(.08, 0), (.17, .12), (.18, .16), (0, .15)], OAK, seg=8, c=(x, 2.26, 2.35)); b.bush(x, 2.46, 2.35, .24, flower=FLW[0 if x else 1], n=9)
    # 台所の下屋(茅葺き)
    with b.at(W/2+2.15, 0, -.5):
        yy, w3, d3 = block(b, 4.3, 5.0, [2.5], {(0, 'f'): [win(.2, 1.5, 1.0, cross=(2, 1), box=FLW)], (0, 'r'): [win(.6, .9, 1.0), door(-1.2, 1.1, 2.1)]}, base=.35, style='brace', solid=False); gabled(b, w3, d3, yy, 2.0, kind='thatch', gw=(win(0, .6, .7, y=.55), None), ox=.4, oz=.5, solid=False); b.chimney(1.2, -.9, yy+.9, yy+3.1, .8, .7)
        with b.at(2.55, 0, -1.9): barrel(b, water=True)
        b.wall(0, 0, 2.15, 2.5, 0, -1.2, yy); b.wall(0, 0, 2.3, 1.4, 0, yy, yy+1.6)
    b.ivy(-W/2+.1, .5, -W/2+1.6, 5.0, 26, z=D/2+.10); 
    solidbox(b, W, D, 3.37, -2.67, -.17, 1.9); b.wall(0, 0, w2/2, d2/2, 0, 3.2, y+.3); b.wall(0, 0, w2/2, 1.7, 0, y, y+2.2)
    with b.at(-1.6, 0, -D/2-.55, np.pi): bench(b, 1.7, .40, back=True); b.mark('night', -.35, 0, .10, 0); b.wall(0, 0, .85, .2, 0, 0, .42)
    b.lantern(.55, 2.35, -D/2, arm=-.3, k=1.5)

@mesh('t1_guild', pal={**P1, 2: '#a5533a', 4: '#35507a'}, warp=dict(H=9.6, eave=5.8, w=9, flare=.02, wob=.04, sag=.14, ridge='z'), rays=40)
def _(b):
    W, D = 8.2, 7.4
    y, w2, d2 = block(b, W, D, [3.15, 2.45], {
        (0, 'f'): [gap(-1.85, 3.1, 2.4), door(1.75, 1.6, 2.45, arch=True, stone=STONE, lit=True, paint=Paint(WOOD, '#5b3b2c', var=.08))],
        (1, 'f'): [win(-2.6, .95, 1.2, y=.72, shutters=SH_B), win(0, 1.5, 1.2, y=.72, cross=(2, 1), lit=True), win(2.6, .95, 1.2, y=.72, shutters=SH_B)],
        (0, 'l'): [win(-1.6, .85, 1.0, y=1.2), win(1.4, .85, 1.0, y=1.2)], (1, 'l'): [win(-1.9, .9, 1.1), win(1.0, .9, 1.1)], (0, 'b'): [win(1.4, .9, 1.0)], (1, 'b'): [win(-1.6, .9, 1.1), win(1.6, .9, 1.1)], (1, 'r'): [win(1.6, .9, 1.1)]}, base=.3, jet=.34, style='cross', stone=True, low=BRICKS, solid=False)
    gabled(b, w2, d2, y, 3.9, ridge='z', gw=(win(0, 1.0, 1.15, y=.85, box=FLW), win(0, .8, 1.0, y=.8)), gstyle='posts', moss=.10, solid=False)
    f = d2/2
    with b.at(0, y+2.62, f+.07): b.prism(circ(.55, 18), -.02, .05, Paint(WOOD, '#5a3f33', us=1.5), r=.02); b.on((0, 0, .05), 'icon', 'swords', .84, GOLD, .03)
    for x in (-3.65, 3.65): b.banner(x, y-.18, .72, 2.0, z=f+.12, icon='shield')
    with b.at(0, 0, D/2):
        stall(b, -3.38, -.32, .30, 2.4, 2.0, goods=('book', 'mix', 'book'), front=[lambda b: books(b, 3), lambda b: bookup(b, 4), candle, lambda b: books(b, 2)], cz=1.5, cloth=Paint(CLO, '#35507a'))
        b.on((-1.85, 0, .02), 'awning', 3.7, 1.5, .55, y=3.28, n=8, poleh=0)
        outstair(b, 1.9, .30, .62) if False else [b.box((1.75, .15-.15*i+.0, .30+.30*i), (2.0-.1*i, .32, .34), STONE, r=.04, jit=.015) for i in (0, 1)]; b.floor(1.75, .32, 1.0, .32, .30)
        for x in (-3.58, -.12): b.post(x, 1.46, .1, 0, 2.5)
    # 鐘の塔
    with b.at(W/2-.3, 0, -D/2+1.2):
        T, H = 2.7, 9.0; b.base(T, T, .5)
        for s_, a in SIDES.items():
            with b.at(yaw=a):
                with b.at(0, 0, T/2):
                    facade(b, T, .5, 6.4, [win(0, .7, 1.2, y=3.3+(.0 if s_ in 'fb' else .5))] if s_ in 'fr' else [], wall=BRICKS, style='none'); b.box((0, 6.45, .02), (T+.25, .2, .2), STONE, r=.04)
                    for q in (-1, 1): b.box((q*(T/2-.13), 7.5, -.13), (.24, 2.0, .24), TIMB, r=.03, skip='y-')
                    b.box((0, 6.95, -.08), (T-.4, .10, .12), TIMB, r=.02, grain='x'); b.box((0, 8.42, -.12), (T+.1, .22, .22), TIMB, r=.03, grain='x'); [b.beam((q*(T/2-.2), 7.6, -.1), (q*(T/2-.75), 8.3, -.1), .10, .12, TIMB, r=.015, bend=.05*q) for q in (-1, 1)]
        b.quoins(T, T, .5, 6.4); b.quad((-T/2, 6.5, T/2), (T/2, 6.5, T/2), (T/2, 6.5, -T/2), (-T/2, 6.5, -T/2), PLANK, n=(2, 2)); b.gable(T, T, 8.5, 2.6, ox=.45, oz=.45, hip=T/2+.45-.02, ridge=False, moss=.1)
        b.lathe([(.36, 7.35), (.34, 7.42), (.24, 7.62), (.19, 7.88), (.10, 7.98), (0, 8.0)], BRASS, seg=12); b.tube([(0, 7.98, 0), (0, 8.4, 0)], .03, IRON); b.ball((0, 7.33, 0), .07, IRON); b.tube([(0, 11.0, 0), (0, 12.6, 0)], .035, IRON, seg=5); b.ball((0, 12.65, 0), .07, GOLD); b.flag(.04, 12.1, 0, 1.7, .75, Paint(CLO, '#d8563f'), yaw=-.6)
        b.wall(0, 0, T/2, T/2, 0, -1.2, 9.6)
    solidbox(b, W, D, 3.45, -3.38, -.32, 2.0); b.wall(0, 0, w2/2, d2/2, 0, 3.4, y+.3); b.wall(0, 0, 1.9, d2/2, 0, y, y+2.4); b.chimney(-2.5, -1.8, y+.7, y+3.8, .7, .7)
    b.mark('board', 0, 0, 0, 0)

@mesh('t1_shop', pal={**P1, 1: '#ecd8b2', 4: '#c98a2e'}, warp=dict(H=6.6, eave=3.2, w=8, flare=.03, wob=.05, sag=.18), rays=40)
def _(b):
    W, D = 8.0, 5.8; y, w2, d2 = block(b, W, D, [2.95], {(0, 'f'): [gap(-1.35, 4.0, 2.35), door(2.55, 1.2, 2.25, paint=Paint(WOOD, '#7a8f5a', var=.08))], (0, 'l'): [win(.2, 1.0, 1.05, shutters=SH_R)], (0, 'r'): [win(-.4, 1.0, 1.05, shutters=SH_R, box=FLW)], (0, 'b'): [win(-1.8, .9, 1.0), win(1.8, .9, 1.0)]}, base=.28, style='brace', solid=False)
    gabled(b, w2, d2, y, 3.15, kind='thatch', gw=(win(0, .75, .9, y=.7), win(0, .75, .9, y=.7)), ox=.55, oz=.7, brow=[(-1.2, 1, 1.5, .85)], solid=False)
    dormer(b, -1.2, d2/2-.28, y+.42, 1.35, .95, 1.6, .35, kind='rect', paint=THATCH.but(slot=0)) if False else None
    with b.at(-1.2, y+.30, d2/2-.02): b.panel(1.5, .95, [], WALL, y0=-.3, step=2); b.window(0, .02, .95, .72, depth=-.02)
    b.chimney(2.7, -1.2, y+1.0, y+4.1, .75, .7)
    with b.at(0, 0, D/2):
        stall(b, -3.33, .63, .28, 2.35, 2.0, goods=('potion', 'mix', 'jar'), front=[tray(['#c8452f']), tray(['#8fae3f', '#e0b23c']), lambda b: [b.on((q*.12, 0, 0), bottle, .24, GLASSC[q+1]) for q in (-1, 0, 1)], tray(['#c98f4e'])], cz=1.55)
        b.on((-1.35, 0, .03), 'awning', 4.7, 1.55, .55, y=3.05, n=9, poleh=0)
        for x in (-3.66, .96): b.post(x, 1.5, .1, 0, 2.4)
        with b.at(3.7, 0, .55, .3): barrel(b)
        with b.at(-3.75, 0, .5, -.2): crate(b, .6, .5, open=True, fill=['#d9822f']); b.wall(0, 0, .3, .3, 0, 0, .5)
        b.post(3.7, .55, .3, 0, .85); b.lantern(1.72, 2.25, .0, arm=.32)
        # 軒に吊った玉葱と薬草
        if not b.lo:
            for x in np.linspace(-3.0, .3, 6): b.tube([(x, 2.62, -.18), (x, 2.40, -.18)], .006, ROPE, seg=3); [b.ball((x+b.u(-.05, .05), 2.38-k*.07, -.18+b.u(-.04, .04)), .05, Paint(PLA, b.pick(['#c98a4a', '#a8452f', '#e4d2a8']), gloss=.3), sub=0) for k in range(4)]
    b.ivy(2.0, .5, 3.9, 3.0, 20, z=D/2+.10); solidbox(b, W, D, 3.25, -3.33, .63, 2.0); b.wall(0, 0, 4.4, 2.1, 0, 3.2, y+1.8)
    b.mark('side', 3.0, 0, D/2+1.4, 0)

@mesh('t1_mayor', pal={**P1, 1: '#f3ead6', 2: '#7a5a62', 3: '#57463c', 4: '#b79adf'}, warp=dict(H=9.6, eave=5.6, w=9, flare=.02, wob=.035, sag=.08), rays=40)
def _(b):
    W, D = 8.4, 6.8; y, w2, d2 = block(b, W, D, [2.9, 2.5], {
        (0, 'f'): [win(-2.7, 1.5, 1.3, cross=(2, 1), shutters=None, box=['#b79adf', '#f4efe4']), door(0, 1.35, 2.35, arch=True, stone=STONE, paint=Paint(WOOD, '#3f6a5e', var=.06), lit=False, step=False), win(2.7, 1.5, 1.3, cross=(2, 1), box=['#b79adf', '#f4efe4'])],
        (1, 'f'): [win(-2.7, 1.0, 1.25, shutters=SH_B), win(0, 1.5, 1.25, cross=(2, 1), lit=True), win(2.7, 1.0, 1.25, shutters=SH_B)],
        (0, 'l'): [win(-1.3, .9, 1.1), win(1.3, .9, 1.1)], (1, 'l'): [win(-1.3, .9, 1.15), win(1.3, .9, 1.15)], (0, 'r'): [win(0, .9, 1.1)], (1, 'r'): [win(-1.3, .9, 1.15), win(1.3, .9, 1.15)], (1, 'b'): [win(-2, .9, 1.1), win(2, .9, 1.1)], (0, 'b'): [win(-2, .9, 1.1), door(1.8, 1.1, 2.1)]}, base=.55, jet=.22, style='fancy', styles={0: 'arch'})
    b.gable(w2, d2, y, 3.5, ox=.55, oz=.55, hip=2.6, moss=.05); b.wall(0, 0, w2/2-1, 1.7, 0, y, y+2.2)
    for x in (-2.0, 2.0): dormer(b, x, d2/2-.35, y+.45, 1.25, 1.05, 1.7, .75)
    b.chimney(-1.6, -1.2, y+1.8, y+4.5, .75, .65, pots=2); b.tube([(1.6, y+3.55, 0), (1.6, y+5.0, 0)], .03, IRON, seg=5); b.on((1.6, y+4.6, 0, .5), 'icon', 'star', .7, GOLD, .03)
    with b.at(0, 0, D/2):
        for x in (-1.15, 1.15): b.box((x, 1.72, 1.35), (.18, 2.4, .18), TIMB, r=.03, jit=.01); b.box((x, .55, 1.35), (.34, .2, .34), STONE, r=.04); b.post(x, 1.35, .13, 0, 3)
        with b.at(0, 0, .62, np.pi/2): gab = b.gable(1.8, 2.5, 2.85, .95, ox=.15, oz=.25, tw=.34, te=.32, rafters=False, moss=.05)
        with b.at(0, 0, 1.55): gablewall(b, 2.5, 2.87, .95, style='none'); b.on((0, 3.18, .02), 'icon', 'book', .5, GOLD, .03); b.box((0, 2.80, -.05), (2.7, .2, .22), TIMB, r=.03, grain='x')
        b.box((0, .20, .85), (3.0, .70, 1.7), STONE, r=.05, skip='y-'); b.floor(0, .85, 1.5, .85, .55); outs = [b.box((0, .37-.18*(i+1)-.25+.0, 1.7+.15+.32*i), (2.4, .5, .36), STONE, r=.04, jit=.012) for i in range(2)]; b.floor(0, 2.02, 1.2, .34, .55, .10)
        for q in (-1, 1): b.lantern(q*1.15, 2.35, 1.44, arm=.24, k=1.8)
        b.mark('mayor', 0, 0, 3.1, 0); b.mark('mayor_c', 0, 0, 5.2, np.pi)
        for q in (-1, 1): b.bush(q*2.7, .35, .55, .62, flower='#b79adf'); b.bush(q*3.7, .30, .45, .5)
    b.ivy(-4.1, .6, -3.6, 5.2, 14, z=D/2+.12)

@mesh('t1_toma', pal={**P1, 1: '#efe0c4', 3: '#7d5a3e'}, warp=dict(H=5.6, eave=2.9, w=6, flare=.05, wob=.05, sag=.14, lean=(.004, 0)), rays=44)
def _(b):
    W, D = 5.8, 4.8; y, w2, d2 = block(b, W, D, [2.55], {(0, 'f'): [door(-1.25, 1.2, 2.15, arch=True, stone=STONE, paint=Paint(WOOD, '#6f8a9a', var=.08)), win(1.35, 1.25, 1.05, cross=(1, 1), box=FLW, shutters=SH_B)], (0, 'l'): [win(0, .9, 1.0)], (0, 'r'): [win(0, .9, 1.0, box=FLW)], (0, 'b'): [win(0, .9, .95)]}, base=.25, style='arch')
    gabled(b, w2, d2, y, 2.75, kind='thatch', gw=(win(0, .6, .7, y=.6), win(0, .6, .7, y=.6)), ox=.5, oz=.65, brow=[(-1.2, 1, 1.0, .45)]); b.chimney(1.7, -.6, y+1.2, y+3.7, .7, .7); b.lantern(-2.1, 2.05, D/2, arm=.28)
    b.ivy(-2.8, .3, -1.95, 2.7, 16, z=D/2+.10); 
    with b.at(-2.55, 0, D/2+.42): pot(b, .2, .36, plant='#e58aa0')
    with b.at(2.6, 0, D/2+.38): barrel(b, .27, .78, water=True)

@mesh('cot_a', pal=P1, warp=dict(H=6.3, eave=3.0, w=8, flare=.045, wob=.055, sag=.22), rays=44)
def _(b):
    """茅葺きの平屋"""
    W, D = 7.4, 5.4; y, w2, d2 = block(b, W, D, [2.6], {(0, 'f'): [win(-2.35, 1.05, 1.05, shutters=SH_G, box=FLW), door(-.35, 1.2, 2.15, arch=True, stone=STONE), win(2.0, 1.25, 1.05, cross=(1, 1), shutters=SH_G, box=FLW)], (0, 'l'): [win(0, .95, 1.0)], (0, 'r'): [win(-1.1, .9, 1.0)], (0, 'b'): [win(-1.6, .9, 1.0), door(1.4, 1.1, 2.1)]}, base=.32, style='brace')
    gabled(b, w2, d2, y, 3.1, kind='thatch', gw=(win(0, .8, .9, y=.65), win(0, .7, .8, y=.7)), ox=.55, oz=.65, brow=[(1.4, 1, 1.2, .80)])
    with b.at(1.4, y+.28, d2/2+.0): b.panel(1.35, .9, [], WALL, y0=-.3, step=2); b.window(0, .03, .85, .68, depth=-.02)
    # 石の煙突を妻側に
    with b.at(-w2/2-.25, 0, -.3): b.box((0, 1.4, 0), (.75, 3.6, 1.5), BRICKS, r=.05, top=(.95, .62), skip='y-'); b.chimney(.05, 0, 3.1, y+3.7, .62, .78); b.wall(0, 0, .4, .75, 0, 0, 5)
    with b.at(3.2, 0, D/2+.45): barrel(b, .28, .8)
    b.post(3.2, D/2+.45, .28, 0, .8)
@mesh('cot_b', pal={**P1, 1: '#ecd3bf'}, warp=dict(H=7.6, eave=4.0, w=7, flare=.03, wob=.05, sag=.12, ridge='z'), rays=44)
def _(b):
    """妻を通りに向けた瓦の家"""
    W, D = 5.8, 6.8; y, w2, d2 = block(b, W, D, [2.75, 1.35], {(0, 'f'): [door(-1.35, 1.2, 2.2, lit=True, side=-1), win(1.15, 1.6, 1.15, cross=(2, 1), box=FLW)], (1, 'f'): [win(-1.3, .9, .85, y=.28), win(1.3, .9, .85, y=.28)], (0, 'l'): [win(-1.4, .9, 1.05, shutters=SH_R), win(1.4, .9, 1.05, shutters=SH_R)], (0, 'r'): [win(1.2, .9, 1.05)], (0, 'b'): [win(0, 1., 1.05)]}, base=.32, jet=.30, style='cross', styles={0: 'brace'})
    gabled(b, w2, d2, y, 3.3, ridge='z', gw=(win(0, .95, 1.05, y=.7, shutters=SH_R, box=FLW), win(0, .8, .9, y=.7)), moss=.25)
    with b.at(yaw=np.pi/2): dormer(b, -.6, w2/2-.62, y+.62, 1.2, .9, 1.4, .55)
    b.chimney(-1.3, -1.6, y+1.4, y+3.9, .62, .62); b.ivy(1.9, .4, 2.85, 4.2, 26, z=D/2+.12); b.box((-1.35, 2.75, D/2+.55), (1.9, .06, .9), TIMB, rot=rx(.30), r=.01) if False else None
    with b.at(2.3, 0, D/2+.5): pot(b, .22, .4, plant='#f0c050')
@mesh('cot_c', pal={**P1, 1: '#f2ead8', 2: '#a5533a'}, warp=dict(H=7.2, eave=3.4, w=10, flare=.03, wob=.05, sag=.2), rays=44)
def _(b):
    """鉤の手に曲がった家"""
    W, D = 8.6, 5.0; y, w2, d2 = block(b, W, D, [2.8], {(0, 'f'): [door(-.55, 1.2, 2.2, arch=True, stone=STONE, lit=True), win(-2.9, 1.4, 1.1, cross=(2, 1), box=FLW, shutters=None)], (0, 'l'): [win(0, 1.0, 1.05, shutters=SH_G)], (0, 'r'): [win(0, .9, 1.0)], (0, 'b'): [win(-2.4, .9, 1.0), win(.4, .9, 1.0), win(2.8, .9, 1.0)]}, base=.32, style='arch')
    gabled(b, w2, d2, y, 3.0, gw=(win(0, .8, .9, y=.6), win(0, .8, .9, y=.6)), moss=.15, cut=lambda p: p[0] > .95 and p[0] < 3.55+.2 and p[2] > .2 and p[1] < y+2.9-1.05*abs(p[0]-2.3)*1.1)
    with b.at(2.3, 0, D/2+1.1):
        yy, w3, d3 = block(b, 3.7, 2.6, [2.8], {(0, 'f'): [win(0, 1.7, 1.2, cross=(2, 1), box=FLW, lit=True)], (0, 'l'): [win(.2, .8, 1.0)]}, base=.32, style='brace')
        with b.at(0, 0, -.9): gabled(b, 3.7, 4.4, yy, 2.55, ridge='z', gw=(win(0, .8, .95, y=.6), None), moss=.15, ox=.4, oz=.45)
    b.on((-1.9, 0, D/2), porch, 3.7, 1.7, 2.62, 3.02, posts=3)
    dormer(b, -2.3, d2/2-.5, y+.55, 1.25, .95, 1.6, .6); b.chimney(-3.0, -.9, y+1.5, y+3.8, .7, .65)
    with b.at(-3.6, 0, D/2+.75, .1): bench(b, 1.3)
@mesh('cot_d', pal={**P1, 1: '#dfe0c8', 2: '#8f5a48'}, warp=dict(H=8.6, eave=5.0, w=6, flare=.03, wob=.05, sag=.08, lean=(.0025, 0)), rays=44)
def _(b):
    """背の高い二階家"""
    W, D = 5.6, 5.2; y, w2, d2 = block(b, W, D, [2.7, 2.3], {(0, 'f'): [door(1.3, 1.2, 2.2, paint=Paint(WOOD, '#a8584a', var=.08), lit=True, side=-1), win(-1.25, 1.3, 1.1, box=FLW)], (1, 'f'): [win(-1.4, .95, 1.1, shutters=SH_B, y=.7), win(1.4, .95, 1.1, shutters=SH_B, y=.7)], (0, 'l'): [win(0, .9, 1.0)], (1, 'l'): [win(-1.1, .85, 1.05), win(1.1, .85, 1.05)], (1, 'r'): [win(0, .9, 1.05, box=FLW)], (0, 'r'): [win(1.0, .8, 1.0)], (1, 'b'): [win(-1.2, .85, 1.05), win(1.2, .85, 1.05)], (0, 'b'): [win(0, .9, 1.0)]}, base=.30, jet=.32, style='fancy', styles={0: 'rail'})
    b.gable(w2, d2, y, 2.9, ox=.5, oz=.5, hip=1.7, moss=.3); b.wall(0, 0, 1.8, 1.6, 0, y, y+1.8); dormer(b, 0, d2/2-.40, y+.42, 1.2, .95, 1.5, .6); b.chimney(1.4, -1.0, y+1.2, y+3.6, .6, .6)
    b.ivy(-2.75, .4, -2.2, 4.6, 18, z=D/2+.12)

@mesh('t1_mill', pal={**P1, 1: '#f3ead8', 3: '#6b4a36'}, warp=dict(H=11, wob=.04, flare=.0, w=5), rays=40)
def _(b):
    """風車小屋。羽根(t1_sail)は (0, 9.15, 2.35) に付く"""
    n = 14; b.lathe([(3.05, -.8), (3.0, .15), (2.86, 2.9)], BRICKS, seg=n*2, sharp=50, losg=10)
    for i in range(18): t = i/18*TAU; b.box((3.0*np.cos(t), .05, 3.0*np.sin(t)), (.95, .55, .4), STONE, r=.07, rot=ry(-t+np.pi/2), jit=.03) if not b.lo else None
    b.lathe([(3.02, 2.9), (3.02, 3.1), (2.84, 3.12)], STONE, seg=n*2, losg=10); b.lathe([(2.84, 3.1), (2.42, 5.6), (2.12, 8.1)], WALL, seg=n*2, sharp=50, losg=10)
    for i in range(7 if not b.lo else 0): t = (i+.5)/7*TAU; b.beam((2.83*np.cos(t), 3.1, 2.83*np.sin(t)), (2.10*np.cos(t), 8.1, 2.10*np.sin(t)), .17, .14, TIMB, r=.025, up=(np.cos(t), .1, np.sin(t)))
    for h, r in ((5.55, 2.44), (8.05, 2.16)): b.lathe([(r-.02, h-.1), (r+.07, h-.09), (r+.07, h+.09), (r-.02, h+.1)], TIMB, seg=n*2, sharp=30, losg=10)
    # 回り縁
    if not b.lo:
        for i in range(24):
            t = i/24*TAU; c, s = np.cos(t), np.sin(t); b.box((3.25*c, 3.22, 3.25*s), (.86, .07, .95), PLANK, r=.012, rot=ry(-t+np.pi/2), grain='z')
            if i % 2 == 0: b.box((3.62*c, 3.72, 3.62*s), (.09, 1.0, .09), TIMB, r=.014); b.beam((2.82*c, 2.35, 2.82*s), (3.5*c, 3.15, 3.5*s), .09, .10, TIMB, r=.014, up=(c, 0, s))
        for y in (3.85, 4.2): b.tube([(3.62*np.cos(t), y, 3.62*np.sin(t)) for t in np.arange(24)/24*TAU], .035, TIMB, seg=5, closed=True)
    # 帽子: 茅の丸屋根
    b.lathe([(2.18, 8.12), (2.62, 8.05), (2.66, 8.25), (2.35, 8.9), (1.75, 9.75), (.95, 10.45), (.25, 10.75), (0, 10.78)], THATCH, seg=20, sharp=70, losg=9); b.lathe([(2.05, 8.0), (2.62, 8.05)], THATCH.dim(.5), seg=20, losg=9); b.ball((0, 10.85, 0), .16, OAK)
    b.box((0, 9.15, 1.75), (.9, .9, 1.0), TIMB, r=.05); b.tube([(0, 9.15, 1.9), (0, 9.15, 2.55)], .17, TIMB, seg=8)
    for a, y, w in ((.0, 4.3, .8), (1.9, 5.9, .7), (-1.7, 5.9, .7), (.55, 6.6, .7), (2.9, 4.4, .8), (.0, 6.9, .7)):
        r = np.interp(y+.5, [3.1, 5.6, 8.1], [2.84, 2.42, 2.12])
        with b.at(0, 0, 0, a): 
            with b.at(0, 0, r-.03): b.window(0, y, w, 1.0, depth=-.03)
    with b.at(0, 0, 2.93): b.door(0, 1.35, 2.3, arch=True, stone=STONE, y=0, depth=.05, paint=Paint(WOOD, '#7c4f35')); b.lantern(1.25, 2.2, 0)
    b.post(0, 0, 3.05, -1, 10)
    with b.at(1.75, 0, 3.0, .5): sack(b); b.post(0, 0, .25, 0, .5)
    with b.at(2.25, 0, 2.7, 1.5): sack(b, .22, .46, '#c4ac82')
@mesh('t1_sail', pal={3: '#7b5a41'})
def _(b):
    """風車の羽根。軸は z、中心が原点"""
    b.lathe([(0, 0), (.24, .0), (.26, .12), (.20, .24), (0, .30)], TIMB, seg=10, c=(0, 0, 0)) if False else b.tube([(0, 0, -.12), (0, 0, .22)], [.27, .22], TIMB, seg=10)
    for i in range(4):
        with b.at(0, 0, 0, 0, 0, i*np.pi/2+.35):
            b.beam((0, .1, .10), (0, 5.6, .10), .17, .15, TIMB, r=.03, up=(0, 0, 1), top=(.6, .6)); L = 4.3; y0 = 1.15
            for x in (.12, .62, 1.12): b.beam((x, y0, .10+.05*x), (x, y0+L, .10+.05*x), .05, .05, TIMB, r=.01, up=(0, 0, 1))
            for k in range(9 if not b.lo else 3): yy = y0+L*k/(8 if not b.lo else 2); b.beam((-.12, yy, .10), (1.18, yy, .17), .05, .05, TIMB, r=.01, up=(0, 0, 1))
            P = [[(x, y0+L*j/8, .15+.05*x+.05*np.sin(j/8*np.pi)*np.sin(x/1.15*np.pi)) for x in (.08, .45, .8, 1.14)] for j in range(9)]; b.grid(P, Paint(CLO, '#eee0c0', var=.05, slot=FLAP), flip=False, both=True, flap=np.array([[.05, .16, .16, .1]]*9))
def brazier(b, k=1.9): b.lathe([(.12, 0), (.16, .05), (.30, .18), (.34, .28), (.28, .28), (.0, .2)], BRASS, seg=10); fire(b, 0, .2, 0, .75, 5); b.light(0, .7, 0, '#ffae5c', k, 10, 1, 1)
@mesh('t1_job', pal={4: '#5a4f86', 3: '#6b4d38'}, rays=48, aod=3.)
def _(b):
    """転職場: 柱に囲まれた円い石舞台。+z が入口、奥(-z)に本の台"""
    R = 5.6; ML = Paint(ROC, '#cfc6b4', var=.05, us=.6, dirt=.3)
    for k, (r, y) in enumerate(((R+.75, .15), (R+.38, .30), (R, .45))): b.lathe([(r+.03, -.6), (r+.03, y-.03), (r, y)] + [(r-.42, y+.002)], ML.dim(.94-.03*(k % 2)), seg=40, sharp=20, losg=14)
    # 舞台の敷石: 輪ごとに切った扇形
    rings = [(0, 1.05, 1), (1.05, 2.15, 9), (2.15, 3.35, 14), (3.35, 4.5, 19), (4.5, R-.0, 24)]
    if b.lo: b.lathe([(R, .45), (0, .45)], ML, seg=14)
    else:
        b.lathe([(R-.02, .43), (0, .43)], MORTAR.dim(.6), seg=24)
        for k, (r0, r1, n) in enumerate(rings):
            if n == 1: b.lathe([(r1-.03, .43), (r1-.05, .465), (0, .465)], ML, seg=24); continue
            for i in range(n):
                a0, a1 = (i+.0)/n*TAU+.012/r0+k*.2, (i+1)/n*TAU-.012/r0+k*.2; m = 3; P = [[(r*np.cos(a), .465 if q in (1, 2) else .43, r*np.sin(a)) for a in np.linspace(a0+(0 if q in (0, 3) else .02/r1), a1-(0 if q in (0, 3) else .02/r1), m)] for q, r in enumerate((r0+.012, r0+.035, r1-.035, r1-.012))]; b.grid(P, ML, N=np.tile([0, 1., 0], (4, m, 1)), var=.09)
    # 中央の輪(金)と光る印
    b.lathe([(1.02, .467), (1.02, .485), (1.16, .485), (1.16, .467)], GOLD, seg=36, sharp=20); b.lathe([(1.98, .467), (1.98, .48), (2.05, .48), (2.05, .467)], GOLD, seg=36, sharp=20); g = Paint(NON, '#c9b0ff', slot=GLOW, em=.55, var=0)
    for i in range(12 if not b.lo else 0):
        t = i/12*TAU; c, s = np.cos(t), np.sin(t)
        with b.at(1.56*c, .468, 1.56*s, -t+np.pi/2, -np.pi/2): b.prism(A([[(0, .15), (-.10, -.12), (.10, -.12)], [(-.02, -.15), (.02, -.15), (.02, .15), (-.02, .15)], [(0, .13), (-.08, 0), (0, -.13), (.08, 0)]][i % 3]), 0, .012, g)
    # 柱
    for i in range(9):
        t = np.pi*1.5+(i-4)*.62
        c, s = np.cos(t), np.sin(t); h = 3.9; r = R-.35
        with b.at(r*c, .45, r*s, -t-np.pi/2):
            b.box((0, .11, 0), (.78, .22, .78), ML, r=.04); b.lathe([(.34, .22), (.36, .30), (.30, .36), (.285, .40), (.30, 1.6), (.25, h-.42), (.29, h-.34), (.38, h-.22)], ML, seg=14, sharp=50); b.box((0, h-.11, 0), (.82, .22, .82), ML, r=.04); b.post(0, 0, .4, -.5, h)
            if i % 2: b.on((0, h, 0), brazier)
        if i < 8:                                  # まぐさ石
            t2 = t+.31; q = (r-.02)*np.cos(.31)
            with b.at(q*np.cos(t2), .45+h, q*np.sin(t2), -t2-np.pi/2):
                L = 2*(r)*np.sin(.31)-.05; b.box((0, .20, 0), (L, .40, .62), ML, r=.05, jit=.012, grain='x'); b.box((0, .46, 0), (L+.05, .14, .80), ML, r=.04, grain='x')
        if i in (2, 6) and not b.lo: pass
    # 本の台(奥 -z)。大きな開いた本
    with b.at(0, .45, -3.55):
        b.box((0, .14, 0), (2.4, .28, 1.5), ML, r=.05); b.box((0, .80, -.05), (1.0, 1.1, .62), ML, r=.06, top=(.86, .8)); b.box((0, 1.38, 0), (2.05, .14, 1.05), ML, r=.05, rot=rx(.35))
        with b.at(0, 1.50, .02, 0, .35+np.pi/2*0):
            for q in (-1, 1):
                X = np.linspace(0, 1, 9); Y = .16*np.sin(X*np.pi*.82)*(1-X*.45)+.05; P = [[(q*x*.92, y, z) for x, y in zip(X, Y)] for z in (.42, -.42)]; b.grid(P, Paint(PAP, '#f4ecdc', var=.02), flip=q < 0, uv=None); b.grid([[(q*x*.92, y, .42) for x, y in zip(X, Y)], [(q*x*.94, .0, .43) for x in X]], Paint(PAP, '#d9cba8', var=.02), flip=q > 0, both=True); b.grid([[(q*.92, Y[-1], .42), (q*.92, Y[-1], -.42)], [(q*.94, 0, .43), (q*.94, 0, -.43)]], Paint(PAP, '#d9cba8'), both=True)
                if not b.lo: [b.box((q*(.18+.34), np.interp(.565, X, Y)+.008, z), (.56-.12*(k % 3), .006, .022), INK, r=0, rot=rz(-q*.12)) for k, z in enumerate(np.linspace(-.30, .28, 9))]
            b.box((0, -.02, 0), (1.98, .05, .94), Paint(LEA, '#5a4f86', us=1.), r=.015); b.box((.10, .16, .62), (.09, .012, .5), Paint(CLO, '#d8563f'), r=0, rot=rx(.75))
        b.wall(0, 0, 1.0, .6, 0, -.5, 1.5)
        for q in (-1, 1): b.on((q*1.0, .28, .35), candle, .22, q > 0); b.on((q*1.08, .28, .15), candle, .12, False)
    b.mark('job', 1.75, .45, -2.55, .30); b.mark('job_c', .95, .45, -.55, np.pi+.38); b.mark('ring', 0, .465, 0, 0)
    for a in (0, np.pi/6, np.pi/3): b.floor(0, 0, R*.707, R*.707, .45, None, a); b.floor(0, 0, (R+.4)*.707, (R+.4)*.707, .30, None, a+.26); b.floor(0, 0, (R+.78)*.707, (R+.78)*.707, .15, None, a+.13)
@mesh('t1_gate', pal={2: TC, 3: WD}, warp=dict(H=5.6, wob=.03, sag=.10, eave=4.2, w=7))
def _(b):
    """町の門。通りは z 方向。幅 6.4m"""
    for q in (-1, 1):
        with b.at(q*3.75, 0, 0): b.box((0, .9, 0), (1.05, 3.0, 1.2), BRICKS, r=.05, top=(.9, .9), skip='y-', jit=.03); b.quoins(1.02, 1.16, -.2, 2.3) if not b.lo else None; b.box((0, 2.42, 0), (1.25, .16, 1.4), STONE, r=.04, jit=.015); b.box((0, 3.5, 0), (.34, 2.1, .34), TIMB, r=.04, jit=.015); b.wall(0, 0, .55, .62, 0, -1, 4.4)
        b.beam((q*3.6, 3.1, 0), (q*2.1, 4.25, 0), .22, .24, TIMB, r=.03, bend=.16); b.beam((q*4.1, 2.6, 0), (q*4.6, 4.3, 0), .14, .16, TIMB, r=.02)
        b.lantern(q*2.85, 3.45, 0, arm=0, post=True, size=1.35, k=2.4, rng=11); b.tube([(q*2.85, 4.2, 0), (q*2.85, 3.68, 0)], .012, IRON, seg=3)
    b.beam((-4.9, 4.42, 0), (4.9, 4.42, 0), .30, .34, TIMB, r=.04, bend=-.10); b.gable(9.6, 1.5, 4.62, .85, ox=.25, oz=.35, tw=.34, te=.32, moss=.3, rafters=True, barge=.18)
    with b.at(0, 4.05, .0): b.prism(circ(.46, 16), -.06, .06, Paint(WOOD, '#7d5a3e', us=1.4), r=.02, back=True); b.on((0, 0, .06), 'icon', 'leaf', .62, GOLD, .025); b.on((0, 0, -.06, np.pi), 'icon', 'leaf', .62, GOLD, .025)
    for q in (-1, 1): b.ivy(q*3.75-.5, .3, q*3.75+.5, 3.2, 12, z=.62); b.on((0, 0, 0, np.pi), 'ivy', -q*3.75-.5, .2, -q*3.75+.5, 2.6, 8, z=.62)
@mesh('ringbench', pal={3: '#7b5a41'})
def _(b):
    """木をかこむ円い腰かけ(内径 1.0m)"""
    n = 10
    for i in range(n):
        t = (i+.5)/n*TAU; r = 1.45; w = 2*r*np.tan(np.pi/n)
        with b.at(0, 0, 0, t):
            for z, d in ((1.24, .17), (1.44, .17), (1.64, .17)): b.box((0, .385, z), (2*z*np.tan(np.pi/n)-.02, .06, d), TIMB, r=.012, grain='x')
            b.box((0, .17, 1.42), (.12, .40, .42), TIMB, r=.02)
    b.lathe([(1.12, 0), (1.10, .16), (0, .22)], SOIL, seg=14)
    for i in range(3): b.wall(0, 0, 1.70*.72, 1.70*.72, i*np.pi/6, 0, .42)
    for i, a in enumerate((.3, 1.6, 2.9, 4.2)): b.mark(f'seat{i}', 1.55*np.sin(a), 0, 1.55*np.cos(a), a)
@mesh('teatable', pal={3: '#8a6748', 4: '#e9dfca'})
def _(b):
    """トマの庭の卓。ふたり分の茶碗"""
    table(b, 1.05, round_=True, h=.70, cloth=CLOTH)
    for q in (-1, 1):
        with b.at(q*.95, 0, .12*q, -q*np.pi/2): b.lathe([(.19, .37), (.20, .385), (.20, .42), (.18, .43), (0, .43)], TIMB, seg=10); [b.beam((.16*np.cos(t), 0, .16*np.sin(t)), (.11*np.cos(t), .38, .11*np.sin(t)), .04, .04, TIMB, r=.01) for t in (.5, 2.6, 4.7)]; b.wall(0, 0, .2, .2, 0, 0, .42)
        b.mark('sit' if q < 0 else 'sit2', q*.95-q*.10, 0, .12*q, -q*np.pi/2)
        with b.at(q*.26, .715, .06*q): b.lathe([(.035, 0), (.055, .012), (.06, .055), (.052, .055), (.045, .02), (0, .018)], Paint(PLA, '#dfe6e4', gloss=.6), seg=9); b.lathe([(.048, .045), (0, .046)], Paint(NON, '#8a5a2c', gloss=.8), seg=8)
    with b.at(0, .715, -.22, .6): b.lathe([(.06, 0), (.10, .03), (.11, .08), (.08, .13), (.04, .145), (.03, .17), (0, .18)], Paint(PLA, '#6f8a86', gloss=.6), seg=10); b.tube([(.09, .06, 0), (.16, .09, 0), (.18, .14, 0)], [.018, .013, .010], Paint(PLA, '#6f8a86', gloss=.6), seg=5); b.tube([(-.09, .11, 0), (-.16, .13, 0), (-.16, .05, 0), (-.10, .04, 0)], .010, OAK, seg=4, cap=False)
    b.post(0, 0, .52, 0, .72)
def pole(icon, board=None, col=GOLD):
    def f(b): b.box((0, 1.45, 0), (.17, 3.5, .17), TIMB, r=.03, jit=.02, skip='y-', top=(.85, .85)); b.box((0, .10, 0), (.40, .5, .40), STONE, r=.06, jit=.02); b.ball((0, 3.26, 0), .10, BRASS, sub=1); b.on((0, 3.0, 0, -np.pi/2), 'sign', icon, .95, board=board, arm=1.15, paint=col); b.lantern(.0, 2.35, .06, arm=.26, k=1.8); b.post(0, 0, .16, 0, 3.2)
    return f
for _i in ('bed', 'swords', 'sword', 'shield', 'bottle', 'book', 'mug', 'coin', 'key', 'gear', 'leaf', 'bow', 'hammer', 'star', 'moon', 'anchor', 'ring', 'fish'):
    (lambda i: mesh('pole_'+i, pal={3: WD}, seed=sum(map(ord, i)))(lambda b, i=i: pole(i)(b)))(_i)
