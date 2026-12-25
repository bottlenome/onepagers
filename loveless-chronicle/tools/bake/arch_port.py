"""港町: 白い漆喰の厚い壁、青と赤茶の浅い瓦屋根、アーチ、屋上の藤棚、桟橋と船"""
from arch_shop import *
from arch_house import *
from arch_site import mesh
from arch_mark import lancet, ogive, balustrade
WH = '#fbf5ea'; BL = '#4a80b0'; TR = '#c0704f'; WP = '#a08468'
P2 = {1: WH, 2: BL, 3: WP, 4: '#d8764f'}; P2R = {**P2, 2: TR, 4: '#4a80b0'}
S_BL = Paint(WOOD, '#5b93bd', var=.06, us=1.4); S_TE = Paint(WOOD, '#6fa79b', var=.06, us=1.4); S_RD = Paint(WOOD, '#d07a5c', var=.06, us=1.4); CO = Paint(ROC, '#e6d9c2', var=.04, us=.6); PLA2 = Paint(PLA, '#ffffff', slot=1, var=.02, dirt=.5)
WARM = dict(H=8, wob=.05, flare=.05, sag=.06)
def ring_arch(b, x, w, y, h, stone=CO, dep=.10, back=.35, n=9):
    """壁の穴(四角)の上をアーチに埋め、縁に石を並べる"""
    r = w/2; ys = y+h-r; b.arch_fill(x, ys, r, WALL)
    if b.lo: return
    for i in range(n): t0, t1 = np.pi*i/n+.015, np.pi*(i+1)/n-.015; R0, R1 = r-.01, r+.24+.05*(i % 2); b.prism([(x+R0*np.cos(t0), ys+R0*np.sin(t0)), (x+R1*np.cos(t0), ys+R1*np.sin(t0)), (x+R1*np.cos(t1), ys+R1*np.sin(t1)), (x+R0*np.cos(t1), ys+R0*np.sin(t1))], -.12, dep-.03, stone, r=.02)
    for q in (-1, 1): b.box((x+q*(r+.13), ys-.10, -.02), (.34, .20, .28), stone, r=.03)
def balcony(b, x, y, w, d=.95, flowers=None, rail=IRON):
    """鉄の手すりのついた小さな露台"""
    b.box((x, y-.10, d/2), (w, .20, d), CO, r=.04); [b.prism(A([(0, 0), (0, -.55), (.12, -.5), (d*.8, -.02), (d*.8, 0)]), -.09, .09, CO, r=.02, back=True) if False else b.on((x+q*w*.36, y-.2, 0, -np.pi/2), 'prism', A([(0, 0), (0, -.5), (.14, -.46), (d*.75, -.06), (d*.75, 0)]), -.09, .09, CO, back=True) for q in (-1, 1)]
    if b.lo: b.quad((x-w/2, y, d-.04), (x+w/2, y, d-.04), (x+w/2, y+.95, d-.04), (x-w/2, y+.95, d-.04), rail.dim(1.1), both=True) if False else None; return
    n = int(w/.16); P = [(x-w/2+.04, d*0+.04), (x-w/2+.04, d-.05), (x+w/2-.04, d-.05), (x+w/2-.04, .04)]
    for (x0, z0), (x1, z1) in zip(P[:-1], P[1:]):
        for yy in (.12, .95): b.beam((x0, y+yy, z0), (x1, y+yy, z1), .035, .035, rail, r=0)
        L = np.hypot(x1-x0, z1-z0); m = max(2, int(L/.17))
        for i in range(m): t = (i+.5)/m; b.beam((x0+(x1-x0)*t, y+.12, z0+(z1-z0)*t), (x0+(x1-x0)*t, y+.95, z0+(z1-z0)*t), .018, .018, rail, r=0)
    if flowers: b.flowerbox(x, y+.88, w-.2, flowers, z=d+.06)
def parapet(b, W, D, y, h=.75, cap=True, open=()):
    """屋上の低い壁"""
    for a, L, off in ((0, W, D/2), (np.pi, W, D/2), (np.pi/2, D, W/2), (-np.pi/2, D, W/2)):
        with b.at(yaw=a): b.box((0, y+h/2, off-.13), (L, h, .26), PLA2, r=0, skip='y-'); cap and b.box((0, y+h+.04, off-.13), (L+.1, .10, .38), CO, r=.03)
    b.quad((-W/2, y+.05, D/2), (W/2, y+.05, D/2), (W/2, y+.05, -D/2), (-W/2, y+.05, -D/2), CLAY.but(us=.8), n=(3, 3))
def pergola(b, x0, x1, z0, z1, y, h=2.3, col='#c8609a', n=26):
    """藤棚"""
    for x in (x0, x1):
        for z in (z0, z1): b.box((x, y+h/2, z), (.13, h, .13), Paint(WOOD, '#f3ead8', var=.05), r=.02)
    for z in (z0, z1): b.beam((x0-.3, y+h, z), (x1+.3, y+h, z), .10, .16, Paint(WOOD, '#f3ead8', var=.05), r=.02)
    if b.lo: b.quad((x0-.2, y+h+.15, z1+.2), (x1+.2, y+h+.15, z1+.2), (x1+.2, y+h+.15, z0-.2), (x0-.2, y+h+.15, z0-.2), Paint(GRS, '#6f8a4c'), both=True); return
    m = int((x1-x0)/.45)
    for i in range(m+1): x = lerp(x0, x1, i/m); b.beam((x, y+h+.12, z0-.3), (x, y+h+.12, z1+.3), .06, .09, Paint(WOOD, '#f3ead8', var=.05), r=0)
    for i in range(n): b.card((b.u(x0-.2, x1+.2), y+h+.22+b.u(-.05, .2), b.u(z0-.3, z1+.3)), (b.u(-.4, .4), 1, b.u(-.2, .7)), .9, .9, 2 if b.u() < .55 else 1, col if b.u() < .6 else '#7a9a52', roll=b.u(0, 6), sway=.2)
    for i in range(int(n*.4)): b.card((b.u(x0, x1), y+h+.05, z1+.32), (b.u(-.2, .2), .1, 1), .7, .9, 2 if i % 2 else 1, col if i % 2 else '#6f9048', anchor=.95, sway=.4)
def cornice(b, W, D, y, h=.18, out=.10):
    for a, L, off in ((0, W, D/2), (np.pi, W, D/2), (np.pi/2, D, W/2), (-np.pi/2, D, W/2)): b.on((0, 0, 0, a), 'box', (0, y, off+out/2-.02), (L+out*2, h, out+.08), CO, r=.03, skip='z-')
def pblock(b, W, D, hs, walls, base=.35, **k): k.setdefault('stone', False); return block(b, W, D, hs, walls, base=base, style='none', corners=False, frame=k.pop('frame', S_BL), **k)
def bougain(b, x0, y0, x1, y1, z, n=24, col='#c8609a'): b.ivy(x0, y0, x1, y1, n, z=z); [b.card((b.u(x0-.2, x1+.2), y0+(y1-y0)*b.u(.35, 1.08), z+.12), (b.u(-.4, .4), b.u(0, .6), 1), .62, .62, 2, col, roll=b.u(0, 6), sway=.12) for _ in range(int(n*.6) if not b.lo else 0)]

@mesh('pt_inn', pal=P2, warp=dict(H=9, wob=.045, flare=.045, w=13, sag=.05, eave=6), rays=40)
def _(b):
    """港の宿。一階はアーチの並ぶ開けた帳場、二階は海を見る露台"""
    W, D = 13., 7.6; F = D/2; h1, h2 = 3.35, 2.9
    ar = [(-4.45, 2.5), (-1.45, 2.5), (1.55, 2.5)]
    y, w2, d2 = pblock(b, W, D, [h1, h2], {(0, 'f'): [gap(x, w, 2.75) for x, w in ar]+[door(4.75, 1.35, 2.3, arch=True, stone=CO, lit=True, step=False, paint=S_BL)],
        (1, 'f'): [win(-4.9, .95, 1.45, y=.7, shutters=S_BL), win(-2.3, .95, 1.9, y=.15, shutters=S_BL), win(0, .95, 1.9, y=.15, shutters=S_BL), win(2.3, .95, 1.9, y=.15, shutters=S_BL), win(4.9, .95, 1.45, y=.7, shutters=S_BL)],
        (0, 'l'): [win(0, 1., 1.3, shutters=S_BL)], (1, 'l'): [win(-1.7, .9, 1.3, shutters=S_BL), win(1.7, .9, 1.3, shutters=S_BL)], (0, 'r'): [win(-1.6, .9, 1.2, box=['#e0596a']), win(1.6, .9, 1.2, box=['#f2c14e'])], (1, 'r'): [win(0, .9, 1.3, shutters=S_BL)], (0, 'b'): [win(-3, .9, 1.1), win(3, .9, 1.1)], (1, 'b'): [win(-3, .9, 1.1), win(0, .9, 1.1), win(3, .9, 1.1)]}, solid=False)
    cornice(b, W, D, .35+h1); cornice(b, W, D, y-.05, .24, .16); gabled(b, W, D, y, 2.1, wall=WALL, frame=Paint(WOOD, '#a08468', slot=3), gstyle='none', ox=.35, oz=.45, gw=(win(0, .7, .8, y=.4), win(0, .7, .8, y=.4)), tw=.52, te=.5, solid=False)
    with b.at(0, 0, F):
        for x, w in ar: ring_arch(b, x, w, .35, 2.75)
        stall(b, -5.65, -.25, .35, 2.75, 2.2, goods=('mix', 'jar', 'potion'), front=[candle, mug, tray(['#e0a13c', '#c9553d']), mug], cz=1.35, cloth=None, at=-1.45); niche(b, .32, 2.78, .35, 3.1, 1.7, WALL); b.on((1.55, .35, -.9), table, 1.2, .7); b.on((1.55, 1.12, -.9), candle)
        balcony(b, 0, .35+h1+.02, 7.0, 1.15, flowers=['#e0596a', '#f4efe4', '#f2c14e'])
        # 縁先の石畳の壇
        b.box((0, -.10, 1.9), (W+.4, .60, 3.8), CO.but(surf=STN, us=.5), r=.05, skip='y- z-'); b.floor(0, 1.9, W/2+.2, 1.9, .20); 
        for i, (x, z) in enumerate(((-5.1, 2.5), (-1.7, 2.7), (3.4, 2.4))): b.on((x, .20, z), roundtable, 5 if i else 4)
        for i, (x, z, a) in enumerate(((-6.05, 2.5, 1), (-4.15, 2.5, -1), (-2.65, 2.7, 1), (-.75, 2.7, -1), (2.45, 2.4, 1), (4.35, 2.4, -1))): b.on((x, .20, z), chair, a); b.mark(f's{i+1}', x+a*.12, .20, z, a*np.pi/2)
        for x in (-6.1, 6.1): b.on((x, .2, 3.4), pot, .34, .5, CLAY, '#c8609a')
        b.lantern(-2.95, 2.75, .02, k=2., rng=9); b.lantern(3.35, 2.75, .02, k=2., rng=9); b.mark('door', 4.75, .20, 1.0, 0)
    bougain(b, 5.7, .4, 6.4, 5.4, F+.08, 30)
    b.chimney(-4.2, -1.2, y+.6, y+2.7, .7, .7, paint=Paint(PLA, WH, us=.6)); solidbox(b, W, D, .35+h1, -5.65, -.25, 2.2); b.wall(0, 0, W/2, D/2, 0, 3.5, y+.2)
def roundtable(b, n=4):
    b.lathe([(.05, 0), (.055, .68), (.30, .70)], IRON, seg=6); b.lathe([(.24, 0), (.22, .04), (.05, .10)], IRON, seg=8); b.lathe([(.46, .70), (.47, .73), (.46, .755), (0, .755)], Paint(WOOD, '#e9dcc4', var=.05), seg=14); b.wall(0, 0, .30, .30, 0, 0, .8)
    if not b.lo: b.on((.15, .755, .1), mug, '#d8c9b0'); b.on((-.16, .755, -.08), bottle, .22, '#5d8a4a')
def chair(b, side=1):
    """背もたれのある椅子(side: 背は -side の側)"""
    P = S_BL
    for x in (-.17, .17):
        for z in (-.17, .17): b.box((x, .20, z), (.04, .40, .04), P, r=0)
    b.box((0, .405, 0), (.42, .035, .42), P, r=.01); [b.box((-side*.19, .62, z), (.035, .46, .04), P, r=0) for z in (-.17, .17)]; [b.box((-side*.19, y, 0), (.03, .08, .36), P, r=0) for y in (.60, .78)]

def pshop(b, W, D, floors, x0, x1, goods, front, aw, roof='gable', sign=None, extra=None, doorx=None, hang=None):
    """港の店: 広い売り口の上に天幕"""
    F = D/2; hs = [3.2, 2.7][:floors]; wl = {(0, 'f'): [gap((x0+x1)/2, x1-x0, 2.45), door(doorx, 1.15, 2.2, arch=True, stone=CO, paint=aw, step=False)], (0, 'l'): [win(0, .9, 1.1, shutters=aw)], (0, 'r'): [win(0, .9, 1.1, shutters=aw)], (0, 'b'): [win(-1.4, .8, 1.), win(1.4, .8, 1.)]}
    if floors > 1: wl.update({(1, 'f'): [win(-W*.27, .9, 1.3, y=.65, shutters=aw, box=['#e0596a', '#f4efe4']), win(W*.27, .9, 1.3, y=.65, shutters=aw, box=['#f2c14e', '#e0596a'])], (1, 'l'): [win(0, .85, 1.2, shutters=aw)], (1, 'r'): [win(0, .85, 1.2, shutters=aw)], (1, 'b'): [win(0, .85, 1.2)]})
    y, _, _ = pblock(b, W, D, hs, wl, base=.25, frame=aw, solid=False); cornice(b, W, D, .25+hs[0]) if floors > 1 else None; cornice(b, W, D, y-.04, .22, .14)
    if roof == 'gable': gabled(b, W, D, y, W*.17, frame=Paint(WOOD, '#a08468', slot=3), gstyle='none', ridge='x', ox=.3, oz=.42, tw=.52, te=.5, solid=False)
    elif roof == 'front': gabled(b, W, D, y, W*.27, frame=Paint(WOOD, '#a08468', slot=3), gstyle='none', ridge='z', gw=(win(0, .7, .85, y=.35), None), ox=.3, oz=.42, tw=.52, te=.5, solid=False)
    else: parapet(b, W-.05, D-.05, y); pergola(b, -W*.33, W*.33, -D*.28, D*.30, y, n=30)
    with b.at(0, 0, F):
        stall(b, x0, x1, .25, 2.45, 2.0, goods=goods, front=front, cz=1.25, hang=hang); b.on(((x0+x1)/2, 2.78, .05), 'awning', x1-x0+.5, 1.5, .55, CLOTH, n=6); b.lantern(doorx+(.95 if doorx > 0 else -.95), 2.35, .02, k=1.8)
        if sign: b.on((doorx, 3.05, .02), 'sign', sign, .62)
        if extra: extra(b)
    solidbox(b, W, D, y, x0, x1, 2.0)
@mesh('pt_weapon', pal=P2R, warp=dict(H=8, wob=.05, flare=.05, w=8, sag=.05, eave=6), rays=40)
def _(b): pshop(b, 7.8, 6.2, 2, -3.35, .75, (), [lambda b: b.on((0, .02, 0, .3, np.pi/2), sword, .8), lambda b: b.on((0, .02, 0, -.5, np.pi/2), sword, .7, .05, BRONZE), lambda b: b.on((-.2, .02, .1, 1.2, np.pi/2), axe, .7)], S_BL, 'front', 'swords', doorx=2.4, hang=arms)
def arms(b, x0, x1, yt, dep):
    """奥の壁に武器を掛ける"""
    if b.lo: return
    for i in range(4): x = lerp(x0+.5, x1-.5, i/3); b.on((x, yt-1.75+.1*(i % 2), -dep+.08, 0, 0, .5-i*.33), [lambda b: sword(b, 1.05, .075), lambda b: axe(b, .95), lambda b: sword(b, .95, .06, BRONZE), lambda b: axe(b, .85)][i])
    b.on(((x0+x1)/2, yt-.75, -dep+.06), shield, .7, '#c9553d', 'anchor'); b.on((x1-.18, yt-1.55, -1.1, -np.pi/2), bow); b.on((x0+.16, yt-1.55, -1.0, np.pi/2), bow, 1.2, '#6a4a2c')
    b.box(((x0+x1)/2, yt-2.0, -dep+.05), (x1-x0-.4, .10, .06), OAK, r=0); b.on((x0+.65, .25, -dep+.25), spear, 1.9); b.on((x0+.85, .25, -dep+.25), spear, 1.8)
@mesh('pt_armor', pal={**P2, 4: '#c99a3f'}, warp=dict(H=8, wob=.05, flare=.05, w=8, sag=.05, eave=4), rays=40, seed=31)
def _(b): pshop(b, 7.4, 6.4, 1, -.7, 3.2, ('helm',), [], S_TE, 'flat', 'shield', doorx=-2.35, hang=armory)
def armory(b, x0, x1, yt, dep):
    if b.lo: return
    b.on((x0+.65, .25, -dep+.55, .2), armor, '#8d95a6', GOLD, True, '#35507a'); b.on((x1-.65, .25, -dep+.55, -.2), armor, '#a9793f', GOLD, True, '#7a3b34'); b.on(((x0+x1)/2, yt-.95, -dep+.06), shield, .75, '#5b7a5a', 'fish'); [b.on((x, .25+.955, .05), g_helm, 0) for x in (x0+.7, x1-.7)]
@mesh('pt_item', pal={**P2, 1: '#fdf3e0', 2: TR, 4: '#6fa79b'}, warp=dict(H=8, wob=.05, flare=.05, w=8, sag=.06, eave=6), rays=40, seed=44)
def _(b): pshop(b, 8.4, 6., 2, -3.7, .5, ('mix', 'potion', 'jar'), [tray(['#e0a13c', '#c9553d', '#9fbf5a']), lambda b: b.on((0, 0, 0), jar, .24, '#8fb3c9'), tray(['#e6e0d0', '#d9a0a0']), lambda b: b.on((0, 0, 0), bottle, .26)], S_RD, 'gable', 'bottle', doorx=2.45)

def tallhouse(b, W, D, hs, sh, roof, balc=True, stair=True, flowers=('#e0596a', '#f2c14e')):
    F = D/2; n = len(hs); wl = {(0, 'f'): [door(-W*.22, 1.1, 2.15, arch=True, stone=CO, paint=sh, lit=True), win(W*.24, .9, 1.15, shutters=sh, box=list(flowers))], (0, 'b'): [win(0, .8, 1.)]}
    for i in range(1, n): wl[(i, 'f')] = [win(-W*.24, .85, 1.75 if balc and i == 1 else 1.2, y=.2 if balc and i == 1 else .7, shutters=sh), win(W*.24, .85, 1.75 if balc and i == 1 else 1.2, y=.2 if balc and i == 1 else .7, shutters=sh, box=None if balc and i == 1 else list(flowers))]; wl[(i, 'l')] = [win(0, .8, 1.15, shutters=sh)]; wl[(i, 'r')] = [win(0, .8, 1.15, shutters=sh if i % 2 else None)]; wl[(i, 'b')] = [win(0, .8, 1.1)]
    y, _, _ = pblock(b, W, D, hs, wl, base=.3, frame=sh); yy = .3
    for h in hs[:-1]: yy += h; cornice(b, W, D, yy, .14, .07)
    cornice(b, W, D, y-.04, .22, .14)
    if balc: b.on((0, 0, F), balcony, 0, .3+hs[0]+.02, W*.86, 1.0, list(flowers))
    if roof == 'x': gabled(b, W, D, y, D*.24, frame=Paint(WOOD, '#a08468', slot=3), gstyle='none', ox=.3, oz=.4, tw=.52, te=.5, solid=False)
    elif roof == 'z': gabled(b, W, D, y, W*.30, frame=Paint(WOOD, '#a08468', slot=3), gstyle='none', ridge='z', gw=(win(0, .6, .75, y=.35), None), ox=.3, oz=.4, tw=.52, te=.5, solid=False)
    else: parapet(b, W-.05, D-.05, y); pergola(b, -W*.32, W*.32, -D*.3, D*.25, y, n=26)
    if stair: b.on((W/2+.62, 0, D/2-.4), outstair, 1.1, 2.4, 3.6, CO); b.on((W/2+.62, 0, -D/2+.62), lambda b: (b.box((0, 1.2, .2), (1.2, 2.4, 1.5), WALL, r=0, skip='y-'), b.floor(0, .2, .6, .75, 2.4), b.wall(0, 0, .6, .9, 0, -1, 2.2)))
    return y
@mesh('pt_house_a', pal=P2, warp=dict(H=11, wob=.05, flare=.06, w=6, sag=.05, eave=8, lean=(.0015, 0)), rays=40)
def _(b): tallhouse(b, 5.6, 6., [2.9, 2.6, 2.5], S_BL, 'z'); b.chimney(-1.5, -1, 8.6, 10.6, .5, .5, paint=Paint(PLA, WH, us=.6)); bougain(b, -2.7, .4, -2.1, 3.4, 3.08, 18)
@mesh('pt_house_b', pal=P2R, warp=dict(H=8, wob=.05, flare=.05, w=8, sag=.07, eave=6), rays=40)
def _(b): tallhouse(b, 7.6, 6., [2.9, 2.6], S_TE, 'x', stair=False, flowers=('#f4efe4', '#e0596a')); b.chimney(2.4, -1, 6., 7.8, .5, .5, paint=Paint(PLA, WH, us=.6))
@mesh('pt_house_c', pal={**P2R, 1: '#fff6e2'}, warp=dict(H=6, wob=.05, flare=.05, w=10, sag=.08, eave=4), rays=40)
def _(b):
    """網小屋。アーチが三つ、海を向く"""
    W, D = 10., 5.6; ar = [(-3.2, 2.4), (0, 2.4), (3.2, 2.4)]; y, _, _ = pblock(b, W, D, [3.4], {(0, 'f'): [gap(x, w, 2.7) for x, w in ar], (0, 'l'): [win(0, .9, 1.1, shutters=S_BL)], (0, 'r'): [win(0, .9, 1.1, shutters=S_BL)], (0, 'b'): [win(-3, .8, 1.), win(3, .8, 1.)]}, base=.2, frame=S_BL, solid=False); cornice(b, W, D, y-.04, .22, .14); gabled(b, W, D, y, 1.7, frame=Paint(WOOD, '#a08468', slot=3), gstyle='none', ox=.35, oz=.45, tw=.52, te=.5, solid=False)
    with b.at(0, 0, D/2):
        for x, w in ar: ring_arch(b, x, w, .2, 2.7); niche(b, x-w/2, x+w/2, .2, 2.9, 2.0, WALL)
        b.on((-3.4, .2, -1.1, .3), barrel); b.on((-2.7, .2, -1.3), barrel); b.on((.3, .2, -1.2, .1), crate, .7, .6, .6); b.on((-.5, .2, -1.3, .3), crate, .6, .5, .5); b.on((3.2, .2, -.9), netpile); b.lantern(-1.6, 2.4, .02); b.lantern(1.6, 2.4, .02)
    b.wall(0, -.2, W/2, D/2-.3, 0, -1, y+.8)
@mesh('pt_house_d', pal={**P2, 1: '#fbeee0'}, warp=dict(H=9, wob=.05, flare=.05, w=7, sag=.05, eave=6), rays=40)
def _(b):
    """角に円い塔のある家"""
    W, D = 6.6, 6.2; y = tallhouse(b, W, D, [3.0, 2.7], S_RD, 'flat', balc=False, stair=False, flowers=('#f2c14e', '#f4efe4'))
    with b.at(W/2-.2, 0, D/2-.4):
        b.lathe([(1.9, -1), (1.82, 1), (1.7, 3.2), (1.68, 7.4)], PLA2, seg=16, losg=8); b.lathe([(1.66, 7.2), (1.92, 7.35), (1.95, 7.55), (1.66, 7.6)], CO, seg=16, losg=8); b.lathe([(2.15, 7.45), (2.17, 7.6), (1.75, 8.1), (1.0, 8.9), (.3, 9.4), (.06, 9.9)], ROOF.but(us=.35), seg=16, losg=8); b.ball((0, 9.95, 0), .13, GOLD); b.post(0, 0, 1.8, -1, 8)
        for a, yy in ((0, 1.2), (.9, 1.2), (0, 4.4), (.9, 4.4), (1.8, 4.4)): b.on((1.70*np.sin(a), yy, 1.70*np.cos(a), a), lancet, 0, 0, .62, 1.4, CO)
def netpile(b, w=1.1):
    b.ball((0, .16, 0), (w*.6, .26, w*.45), Paint(FUR, '#8c9a7a', us=1.4), rough=.25); [b.ball((b.u(-.5, .5), .30+b.u(-.1, .1), b.u(-.35, .35)), .09, Paint(WOOD, b.pick(['#d8764f', '#e9dfca', '#4a80b0'])), sub=1) for _ in range(6 if not b.lo else 0)]

# ---------- 上級転職場(円堂)と闘技場 ----------
@mesh('pt_job', pal={2: BL}, rays=44, aod=3.)
def _(b):
    """丸屋根と色硝子の円堂。+z が入口"""
    R = 6.; T = Paint(ROC, '#f1e8d8', var=.04, us=.6, dirt=.3); MB = Paint(ROC, '#e2d3c0', var=.03, us=.5)
    for k, (r, y) in enumerate(((R+.8, .15), (R+.4, .30), (R, .45))): b.lathe([(r+.02, -.9), (r+.02, y-.03), (r, y), (r-.45, y+.001)], T.dim(.95+.03*(k % 2)), seg=36, sharp=20, losg=12)
    b.lathe([(R-.4, .452), (0, .452)], MB, seg=32, losg=12)
    if not b.lo:
        for q, c in ((1.5, GOLD), (1.62, None), (3.4, GOLD)): c and b.lathe([(q, .454), (q, .47), (q+.10, .47), (q+.10, .454)], c, seg=36, sharp=20)
        for i in range(16): a = i/16*TAU; b.on((2.5*np.cos(a), .454, 2.5*np.sin(a), -a+np.pi/2, -np.pi/2), 'prism', A([(0, .8), (-.24, 0), (0, -.35), (.24, 0)]), 0, .012, Paint(ROC, ['#b48ce0', '#e2b65c', '#7fb0ea', '#d8764f'][i % 4], gloss=.5, var=.05))
    for k in range(3): b.floor(0, 0, *[(R+.8-.4*k)*.92]*2, .15*(k+1)); b.floor(0, 0, *[(R+.8-.4*k)*.92]*2, .15*(k+1), a=np.pi/4)
    H = 4.5; n = 10
    for i in range(n):
        a = (i+.5)/n*TAU+np.pi/2; c, s = np.cos(a)*(R-.65), np.sin(a)*(R-.65); b.lathe([(.36, .45), (.38, .62), (.27, .72), (.25, .8), (.27, 2.0), (.22, H-.35), (.30, H-.25), (.36, H-.05), (.36, H)], T, seg=12, c=(c, 0, s), sharp=45); b.lathe([(.29, H-.26), (.32, H-.18), (.27, H-.12)], GOLD, seg=12, c=(c, 0, s)); b.post(c, s, .36, 0, H)
        if not b.lo:                                                            # 柱のあいだの弧
            U_ = np.linspace(0, 1, 11); low = H-.02-.78*np.abs(2*U_-1)**2.6; an = a+U_*TAU/n; ro = lambda r, y: [(r*np.cos(t), yy, r*np.sin(t)) for t, yy in zip(an, y)]; hi_ = np.full(11, H+.1)
            b.grid([ro(R-.44, low), ro(R-.44, hi_)], T, flip=True); b.grid([ro(R-.86, low), ro(R-.86, hi_)], T); b.grid([ro(R-.86, low), ro(R-.44, low)], T.dim(.85), flip=True)
    b.lathe([(R-.95, H), (R-.95, H+.12), (R-.30, H+.12), (R-.30, H)], T, seg=30, sharp=20, losg=12); b.lathe([(R-.35, H), (R-.30, H+.55), (R-.05, H+.70), (R-.05, H+.85), (R-1.3, H+.9)], T, seg=30, sharp=30, losg=12); b.lathe([(R-.95, H), (R-.9, H+.8), (R-1.4, H+1.2)], T.dim(.9), seg=30, sharp=30) if not b.lo else None
    r2 = R-1.35; b.lathe([(r2, H+.85), (r2, H+2.0), (r2+.22, H+2.1), (r2+.24, H+2.25), (r2, H+2.3)], T, seg=20, sharp=30, losg=10)
    for i in range(n*2): a = i/(n*2)*TAU; b.on(((r2+.01)*np.sin(a), H+1.0, (r2+.01)*np.cos(a), a), lancet, 0, 0, .72, .95, T, 0, 1., .07, .07, ['#c9a0ee', '#f0c46a', '#8fc0f0', '#ea8a68'][i % 4], False, False)
    dome = [(r2+.15, H+2.25), (r2*.97, H+3.0), (r2*.82, H+4.0), (r2*.55, H+4.9), (r2*.22, H+5.35), (.55, H+5.4)]; b.lathe(dome, Paint(TIL, '#ffffff', slot=2, us=.32, var=.03), seg=20, sharp=70, losg=10); b.lathe([(r2-.1, H+2.2), (r2*.8, H+3.8), (r2*.4, H+4.8), (.5, H+5.2)][::-1], Paint(PLA, '#3f5f8f', var=.05), seg=16, sharp=70) if not b.lo else None
    for i in range(10 if not b.lo else 0): a = i/10*TAU; b.tube([(x*np.cos(a)*1.01, y+.03, x*np.sin(a)*1.01) for x, y in dome[:-1]], .07, GOLD, seg=4)
    b.lathe([(.55, H+5.35), (.55, H+6.1), (.8, H+6.2), (.5, H+6.7), (.05, H+7.2)], GOLD, seg=10, sharp=40); b.ball((0, H+7.35, 0), .18, GOLD)
    b.light(0, 3.6, 0, '#ffd9a0', 2.2, 11); b.light(0, 6.6, 0, '#c9a0ee', 1.4, 10); b.on((0, .45, -3.6), lambda b: (b.lathe([(.42, 0), (.46, .1), (.22, .22), (.20, .8), (.36, .95)], T, seg=8), b.box((0, 1.05, .02), (.95, .08, .62), GOLD, r=.02, rot=rx(.35)), [b.box((q*.22, 1.12, .03), (.42, .05, .52), CREAM, r=.01, rot=rx(.35)) for q in (-1, 1)], b.wall(0, 0, .45, .35, 0, 0, 1.2)))
    b.mark('job', 0, .45, -2.5, 0); b.mark('job_c', 0, .45, 0-.3, np.pi); b.mark('ring', 0, .45, 0, 0)
@mesh('pt_arena', pal={4: '#d8764f', 3: WP}, rays=30, aod=3.)
def _(b):
    """闘技場。内径 20m の砂の舞台。入口は +x と -x"""
    R0, R1 = 10., 14.6; n = 28 if not b.lo else 14; S = Paint(STN, '#efe3cc', var=.05, us=.4, dirt=.4); T = Paint(ROC, '#f1e6d2', var=.04, us=.6); SAND = Paint(GRS, '#e6cf9a', var=.03, us=.3)
    b.lathe([(R0, .06), (R0*.6, .05), (0, .05)], SAND, seg=n, losg=12); w = 2.0
    for k in range(4): b.floor(0, 0, R0-.1 if k else R1+.6, 4.2 if k else w+.1, .05, a=k*np.pi/4)
    b.floor(0, 0, R0-.1, 4.2, .05)
    half = np.arcsin(w/R0); arcs = [(half, np.pi-half), (np.pi+half, TAU-half)]
    for a0, a1 in arcs:
        m = n//2; L = lambda r, y: (r, y); prof = [(R0, -.5), (R0, 1.15), (R0+.35, 1.2), (R0+.35, 1.0), (R0+1.4, 1.0), (R0+1.4, 1.5), (R0+2.5, 1.5), (R0+2.5, 2.0), (R0+3.6, 2.0), (R0+3.6, 2.6), (R1, 2.6)]; b.lathe(prof[::-1], S, seg=m, arc=a1-a0, start=a0, sharp=20, losg=7); b.lathe([(R1, -1), (R1, 4.6)], S, seg=m, arc=a1-a0, start=a0, losg=7); b.lathe([(R1, 4.6), (R1-.5, 4.6), (R1-.5, 2.6)], S, seg=m, arc=a1-a0, start=a0, sharp=20, losg=7); b.lathe([(R1-.02, 4.35), (R1+.2, 4.45), (R1+.22, 4.7), (R1-.62, 4.72)], T, seg=m, arc=a1-a0, start=a0, sharp=20, losg=7); b.lathe([(R0+.4, 1.22), (R0+.4, 1.28), (R0-.08, 1.27), (R0-.10, 1.08)], T, seg=m, arc=a1-a0, start=a0, sharp=20, losg=7)
        k = 9
        for i in range(k):
            a = a0+(a1-a0)*(i+.5)/k; an = np.pi/2-a
            b.on((R1*np.cos(a), 0, R1*np.sin(a), an), lambda b: (lancet(b, 0, .9, 1.5, 2.6, T, 0, .0, .10, .22, '#6b5a4c', False, False), b.box((1.75 if i < k-1 else 0, 2.2, .1), (.5, 5.2, .45), T, r=.05) if i < k-1 else None))
            if i % 2 == 0: b.tube([(R1*np.cos(a), 4.6, R1*np.sin(a)), (R1*np.cos(a), 7.6, R1*np.sin(a))], .05, OAK, seg=5); b.on((R1*np.cos(a), 7.4, R1*np.sin(a)), 'flag', 0, 0, 0, 1.7, .8, CLOTH if i % 4 == 0 else Paint(CLO, '#6fa0c8', var=.03), .7, .8)
            ln = (a1-a0)*R1/k/2; b.wall((R0+.55)*np.cos(a), (R0+.55)*np.sin(a), (a1-a0)*(R0+.55)/k/2+.1, .55, an, -1, 2.2); b.wall((R1-.4)*np.cos(a), (R1-.4)*np.sin(a), ln+.1, .5, an, -1, 5)
        if not b.lo:                                                           # 観客の敷物
            for _ in range(16): a = b.u(a0+.1, a1-.1); j = int(b.u(0, 3)); r = R0+.95+j*1.1; b.on((r*np.cos(a), 1.0+j*.5+.05, r*np.sin(a), np.pi/2-a), 'box', (0, 0, 0), (.55, .08, .55), Paint(CLO, b.pick(['#d8764f', '#4a80b0', '#e2b65c', '#f4efe4'])), .03)
    for q in (-1, 1):                                     # 門
        with b.at(q*(R0+R1)/2, 0, 0, q*np.pi/2):
            D = R1-R0; [b.box((s2*(w+.45), 2.4, 0), (.9, 6.0, D+.5), S, r=.06, skip='y-') for s2 in (-1, 1)]; [b.wall(s2*(w+.45), 0, .45, D/2+.25, 0, -1, 5.4) for s2 in (-1, 1)]; b.box((0, 4.7, 0), (2*w+1.8, 1.6, D+.5), S, r=.06); b.box((0, 5.6, 0), (2*w+2.2, .3, D+.9), T, r=.05)
            for zz in (D/2+.26, -D/2-.26): b.on((0, 0, zz, 0 if zz > 0 else np.pi), ring_arch, 0, 2*w, 0, 4.0, T)
            b.on((0, 5.75, D/2+.1), 'icon', 'swords', 1.5, GOLD, .08); [b.on((s2*(w+.45), 5.75, D/2-.2), brazier) for s2 in (-1, 1)]; [b.on((0, 0, D/2+.28), 'banner', s2*(w+.45), 4.1, .7, 2.4, CLOTH) for s2 in (-1, 1)]; b.quad((-w, .05, D/2+.4), (w, .05, D/2+.4), (w, .05, -D/2-.2), (-w, .05, -D/2-.2), SAND, n=(1, 3))

# ---------- 波止場 ----------
@mesh('pt_quay', low=-1.6, rays=36, aod=2.)
def _(b):
    """岸壁 12m。原点は上面の中央、海は +z"""
    S = Paint(STN, '#cbbfae', var=.05, us=.36, dirt=.0); T = Paint(ROC, '#d9cdb9', var=.06, us=.6); b.box((0, -2.6, 0), (12.02, 5.2, 9), S, r=0, skip='y- y+ z-'); b.quad((-6, 0, 3.9), (6, 0, 3.9), (6, 0, -4.5), (-6, 0, -4.5), Paint(STN, '#c4b8a6', var=.02, us=.42), n=(4, 3))
    for i in range(6): b.box((-5+i*2, -.06, 4.2), (1.97, .34, .95), T, r=.05, jit=.012)
    for i in range(6): b.box((-5+i*2, -.09, -4.62), (1.97, .20, .5), T, r=.04, jit=.012)
    b.floor(0, 0, 6.02, 4.7, 0.); b.lathe([(.24, 0), (.20, .10), (.16, .34), (.24, .44), (.22, .54), (0, .58)], IRON, seg=9, c=(3, 0, 4.0)); b.post(3, 4.0, .22, 0, .6); b.tube([(3.2*np.cos(t)*.09+3, .16+.02*t, 4.0+.28*np.sin(t)) for t in np.linspace(0, 12, 26)], .035, ROPE, seg=4) if not b.lo else None
    b.wall(0, 4.75, 6.02, .06, 0, -3, .05) if False else None
    if not b.lo:
        for x in (-4, 1): b.on((x, -1.2, 4.52), lambda b: b.tube([(.18*np.cos(t), .18*np.sin(t), .05) for t in np.arange(10)/10*TAU], .03, IRON, seg=4, closed=True))
@mesh('pt_pier', low=-1.5, pal={3: '#a08468'}, rays=36, aod=2.)
def _(b):
    """木の桟橋。+z へ 27m。上面 y=0"""
    L, W = 27., 3.4; n = int(L/.30) if not b.lo else 9
    for i in range(n): b.box((b.u(-.05, .05), -.05, L*(i+.5)/n), (W+b.u(-.08, .14), .10, L/n-.02), PALEWOOD.dim(b.u(.86, 1.04)), r=0, grain='x', skip='y-')
    for x in (-1.3, 1.3): b.beam((x, -.24, 0), (x, -.24, L), .2, .26, TIMB, r=0)
    for i in range(8):
        z = 1.2+i*(L-2)/7
        for q in (-1, 1): h = .85 if i % 2 else .35; b.tube([(q*(W/2+.02), -6.5, z), (q*(W/2+.02), h, z)], .15, TIMB.but(surf=BAR), seg=7); b.lathe([(.17, h-.24), (.175, h-.04), (0, h)], ROPE if i % 2 else IRON, seg=7, c=(q*(W/2+.02), 0, z)); b.post(q*(W/2+.02), z, .16, -5, h)
        if not b.lo: b.beam((-W/2, -.6, z), (W/2, -2.4, z), .10, .14, TIMB, r=0); b.beam((W/2, -.6, z), (-W/2, -2.4, z), .10, .14, TIMB, r=0)
    if not b.lo:
        for i in range(0, 6, 2):
            z0, z1 = 1.2+(i+1)*(L-2)/7, 1.2+(i+3 if i < 4 else i+1)*(L-2)/7
            for q in (-1, 1): z1 > z0 and b.tube([(q*(W/2+.05), .68-.55*np.sin(t*np.pi)*.7, lerp(z0, z1, t)) for t in np.linspace(0, 1, 8)], .022, ROPE, seg=4)
    b.floor(0, L/2, W/2+.05, L/2, 0.); b.box((W/2+.02, 1.6, L-.7), (.12, 2.4, .12), TIMB, r=.02); b.on((W/2+.02, 2.75, L-.7), 'lantern', 0, 0, 0, arm=0, post=True, size=1.4, k=2., rng=10)
def hull(b, L, W, H, paint, trim, ribs=False, inside=True, n=13):
    """舟の殻。舳先は +z。船底の高さ 0"""
    n = n if not b.lo else 6; Z = np.linspace(-1, 1, n); wz = lambda z: W/2*np.clip(1-np.abs(z)**(2.6 if z < 0 else 2.2)*(.42 if z < 0 else 1.), .03, 1); sh = lambda z: H*(1+.34*max(0, z)**2+.16*max(0, -z)**2); kl = lambda z: H*.42*max(0, abs(z)-.55)**1.6*2.2
    sec = lambda z, u: (wz(z)*np.sin(u*np.pi/2)**.75, kl(z)+(sh(z)-kl(z))*(1-np.cos(u*np.pi/2))**.9, z*L/2); us = np.linspace(0, 1, 6 if not b.lo else 3)
    for q in (-1, 1):
        P = np.array([[(q*sec(z, u)[0], sec(z, u)[1], sec(z, u)[2]) for z in Z] for u in us]); shd = [[1-.05*(j % 2)]*n for j in range(len(us))]; b.grid(P, paint, flip=q > 0, uv=[[(u*W*1.2, z*L/2) for z in Z] for u in us], shade=shd)
        if inside:      # 内がわの板: 外板から 4.5cm だけ内へ
            N = np.cross(np.gradient(P, axis=1), np.gradient(P, axis=0))*q; N /= np.linalg.norm(N, axis=2, keepdims=True)+1e-9; I = P+N*.045; I[0, :, 0] = 0; I[..., 0] = q*np.maximum(q*I[..., 0], 0); b.grid(I, paint.dim(.75), flip=q < 0, uv=[[(u*W*1.2, z*L/2) for z in Z] for u in us])
        b.rail([(q*wz(z), sh(z)+.02, z*L/2) for z in Z], .12, .10, trim, r=.02 if not b.lo else 0)
    b.box((0, sh(-1)*.62+.0, -L/2), (wz(-1)*2, sh(-1)*.8, .10), paint, r=0); b.beam((0, kl(1)-.05, L/2-.1), (0, sh(1)+.35, L/2+.12), .10, .16, trim, r=.02); return wz, sh, kl
def deck(b, L, H, w, y, z0, z1, paint, n=9):
    """船体の幅に合わせた甲板。w: hull の返り値、z0…z1 は -1(とも)…1(へさき)"""
    wz, sh, kl = w; Z = np.linspace(z0, z1, n if not b.lo else 5); k = np.array([np.clip((y-kl(z))/(sh(z)-kl(z)), 0, 1) for z in Z]); x = np.array([wz(z) for z in Z])*np.sin(np.arccos(1-k**(1/.9)))**.75-.03; b.grid([[(e*max(q, .02), y, z*L/2) for z, q in zip(Z, x)] for e in (-1, 0, 1)], paint, uv=[[(e*q, z*L/2) for z, q in zip(Z, x)] for e in (-1, 0, 1)])
@mesh('pt_boat', pal={4: '#4a80b0'}, rays=36, aod=1.5, seed=6)
def _(b):
    """小舟(喫水線が y=0)"""
    with b.at(0, -.32, 0):
        hull(b, 4.6, 1.6, .78, Paint(WOOD, '#ffffff', slot=4, var=.05, us=1.), PALEWOOD); [b.box((0, .52, z), (1.35, .05, .30), PALEWOOD, r=.01) for z in (-1.2, .2)]; b.on((0, .20, -1.8), netpile, .7); [b.beam((q*.35, .60, -1.7), (q*.27, .74, 1.42), .05, .05, OAK, r=0) for q in (-1, 1)]
@mesh('pt_boat2', pal={4: '#d8764f'}, rays=36, aod=2., seed=8)
def _(b):
    """帆掛けの漁船"""
    with b.at(0, -.55, 0):
        w = hull(b, 7.6, 2.5, 1.25, Paint(WOOD, '#ffffff', slot=1, var=.05, us=1.), Paint(WOOD, '#ffffff', slot=4)); deck(b, 7.6, 1.25, w, .62, -.97, .86, PALEWOOD); b.tube([(0, .5, .5), (0, 6.6, .4)], [.10, .05], OAK, seg=6); b.tube([(-.05, 2.0, .5), (.0, 2.2, -2.9)], .05, OAK, seg=5)
        G_ = [[(.35*np.sin(u*np.pi)*np.sin(v*np.pi*.9+.2), 2.15+v*3.9*(1-u*.0)-u*v*3.5, .42-u*3.2*(1-v*.55)) for u in np.linspace(0, 1, 5)] for v in np.linspace(0, 1, 5)]; b.grid(G_, Paint(CLO, '#f6ecd6', slot=FLAP, var=.03, us=.8), both=True, flap=[[.1*u*2 for u in np.linspace(0, 1, 5)]]*5); b.on((0, .65, -1.6), netpile, 1.); b.on((.5, .62, 1.6), barrel); b.on((-.4, .62, 1.7, .3), crate, .5, .4, .4); [b.tube([(q*1.1, 1.3, .4), (0, 6.2, .4)], .015, ROPE, seg=3) for q in (-1, 1)]
@mesh('pt_ship', pal={3: '#a08468'}, rays=36, aod=3., seed=12)
def _(b):
    """造船台の未完成の船。舳先は +z(海)。長さ 19m"""
    L, W, H = 19., 6., 4.2; NEW = Paint(WOOD, '#dcb887', var=.07, us=.8)
    with b.at(0, 1.0, 0, 0, .035):
        wz = lambda z: W/2*np.clip(1-abs(z)**(2.8 if z < 0 else 2.3)*(.40 if z < 0 else 1.), .02, 1); sh = lambda z: H*(1+.32*max(0, z)**2+.22*max(0, -z)**2); kl = lambda z: H*.40*max(0, abs(z)-.55)**1.6*2.2
        sec = lambda z, u, k=1.: (k*wz(z)*np.sin(u*np.pi/2)**.75, kl(z)+(sh(z)-kl(z))*(1-np.cos(u*np.pi/2))**.9, z*L/2)
        b.rail([(0, kl(z)-.18, z*L/2) for z in np.linspace(-1, 1, 13)], .34, .42, OAK, r=.03)
        for i in range(17 if not b.lo else 9):                                    # 肋骨
            z = -0.94+1.88*i/(16 if not b.lo else 8)
            for q in (-1, 1): P = [sec(z, u, .97) for u in np.linspace(0, 1, 7 if not b.lo else 4)]; e = b.u(.15, .55); P = [(q*p[0], p[1], p[2]) for p in P]; P.append((P[-1][0], P[-1][1]+e, P[-1][2])); b.rail(P, .16, .16, NEW, up=(0, 0, 1), r=.02 if not b.lo else 0)
        m = 11                                                                    # 外板(下から半分だけ張れている)
        for q in (-1, 1):
            for j in range(m):
                u0, u1 = .06+j*.086, .06+(j+1)*.086-.008; z1 = .97 if j < 5 else b.u(-.25, .6)*(1 if j < 8 else -.3); z0 = -.97
                if j > 8 and q > 0: continue
                zz = np.linspace(z0, max(z1, z0+.3), 12 if not b.lo else 5); b.grid([[(q*sec(z, u)[0]*1.01, sec(z, u)[1], sec(z, u)[2]) for z in zz] for u in (u0, u1)], NEW.but(col=NEW.col*b.u(.86, 1.06)), both=True, uv=[[(u*6, z*L/2*.8) for z in zz] for u in (u0, u1)])
        [b.beam((-wz(z)*.95, sh(z)*.78, z*L/2), (wz(z)*.95, sh(z)*.78, z*L/2), .18, .2, NEW, r=0) for z in np.linspace(-.8, .7, 7)]; b.beam((0, kl(1)-.1, L/2-.2), (0, sh(1)+1.0, L/2+.9), .3, .4, OAK, r=.04)
        b.tube([(0, .2, 1.0), (0, 8.6, .9)], [.24, .16], NEW, seg=8)
    for z in (-7, -3.5, 0, 3.5, 7): b.box((0, .35, z), (3.4, .7, .5), DARKWOOD, r=.03); [b.beam((q*3.6, -.2, z), (q*2.35, 2.5, z), .18, .18, OAK, r=0) for q in (-1, 1)]
    for q in (-1, 1): b.beam((q*1.3, .12, -10.2), (q*1.3, -1.0, 15), .4, .4, DARKWOOD, r=.03)
    # 足場(片側)
    X = -4.6
    for z in (-6, -2, 2, 6): [b.box((x, 2.2, z), (.13, 5.2, .13), TIMB, r=0) for x in (X-.7, X+.6)]; b.beam((X-.7, 1.0, z), (X+.6, 3.4, z), .08, .10, TIMB, r=0)
    for y in (1.9, 3.7): b.box((X, y, 0), (1.35, .08, 13), PALEWOOD, r=0, grain='z'); [b.beam((X-.7, y+.9, z), (X-.7, y+.9, z+4), .07, .07, TIMB, r=0) for z in (-6, -2, 2)]
    b.on((X, 0, 7.4, np.pi, -.2), ladder, 4.) if not b.lo else None; b.on((X, 1.95, -3, .3), crate, .5, .4, .4); b.on((X+.1, 3.75, 3), barrel, .22, .5)
    b.wall(0, 0, 3.0, 9.4, 0, -1, 6); b.wall(X, 0, .8, 6.3, 0, -1, 4.5)
    for i in range(5): b.box((5.0+.02*i, .10+.13*(i//2), -4+.32*(i % 2)), (.28, .11, 5.4), NEW, r=.01, grain='z')
    b.wall(5.0, -3.9, .5, 2.7, 0, -1, .5)
@mesh('pt_crane', pal={3: '#a08468'}, rays=36, aod=2.)
def _(b):
    """荷揚げの起重機"""
    b.lathe([(1.2, -.4), (1.2, .4), (1.0, .5), (0, .5)], BRICKS, seg=12); b.box((0, 3.0, 0), (.42, 5.4, .42), OAK, r=.05); b.beam((0, 1.6, .1), (0, 6.8, 4.2), .30, .34, OAK, r=.04); b.beam((0, 5.6, 0), (0, 5.4, 3.1), .18, .2, OAK, r=.03); b.tube([(0, 5.7, 0), (0, 6.8, 4.1)], .03, ROPE, seg=4); b.tube([(0, 6.75, 4.3), (0, 2.2, 4.3)], .03, ROPE, seg=4); b.on((0, 1.5, 4.3, .4), crate, .9, .7, .8); b.on((.36, 1.35, 0, np.pi/2), wheel, .55); b.post(0, 0, 1.15, -1, 6)
@mesh('pt_nets', pal={3: '#a08468'}, rays=30, aod=1.5)
def _(b):
    """網を干す棚"""
    for x in (-2, 0, 2): b.tube([(x, -.2, 0), (x, 2.2, 0)], .05, TIMB.but(surf=WOOD), seg=5); b.post(x, 0, .1, 0, 2)
    b.tube([(-2.2, 2.15, 0), (2.2, 2.15, 0)], .045, TIMB.but(surf=WOOD), seg=5)
    if not b.lo:
        for i in range(11): x = -1.9+i*.38; b.tube([(x+.05*np.sin(y*3+i), y, .08*np.sin(y*2+i)) for y in (2.15, 1.6, 1.1, .5+.12*(i % 3))], .012, ROPE, seg=3, cap=False)
        for j in range(5): b.tube([(-1.95+i*.55, 1.95-j*.34-.10*np.sin(i/7*np.pi), .06*np.sin(i*1.3+j)) for i in range(8)], .012, ROPE, seg=3, cap=False)
        for i in range(5): b.ball((-1.6+i*.8, .62+.08*(i % 2), .02), .09, Paint(WOOD, ['#d8764f', '#e9dfca', '#4a80b0'][i % 3]), sub=1)
@mesh('pt_mole', low=-2, rays=30, aod=2.)
def _(b):
    """突堤 15m。+z へ。上面 0"""
    S = Paint(STN, '#cbbfae', var=.05, us=.36); T = Paint(ROC, '#d9cdb9', var=.06, us=.6); b.box((0, -4, 7.5), (6.4, 8, 15.04), S, r=0, skip='y- y+', top=(.92, 1)); b.quad((-2.6, 0, 15), (2.6, 0, 15), (2.6, 0, 0), (-2.6, 0, 0), Paint(STN, '#c4b8a6', var=.02, us=.42), n=(2, 5)); b.floor(0, 7.5, 3.0, 7.55, 0.)
    for q in (-1, 1):
        for i in range(7): b.box((q*2.75, .03, 1.07+i*2.143), (.62, .36, 2.11), T, r=.05, jit=.015)
        b.wall(q*3.05, 7.5, .06, 7.5, 0, -4, .5)
        for i in range(8 if not b.lo else 3): b.rock((q*(3.9+b.u(-.3, .8)), -2.4+b.u(-.6, .5), b.u(0, 15)), (b.u(1.4, 2.4), b.u(1.2, 2.), b.u(1.4, 2.4)), Paint(ROC, '#a39b92', us=.4), sub=1)
@mesh('pt_molehead', low=-1.6, rays=30, aod=2.)
def _(b):
    """突堤の先の円い台(半径 9)"""
    S = Paint(STN, '#cbbfae', var=.05, us=.36); T = Paint(ROC, '#d9cdb9', var=.06, us=.6); b.lathe([(9.8, -9), (9.2, 0)], S, seg=28, losg=12); b.lathe([(8.7, 0), (4, .02), (0, .03)], Paint(STN, '#c4b8a6', var=.02, us=.42), seg=28, losg=12); b.lathe([(9.22, -.2), (9.24, .16), (9.1, .2), (8.6, .2), (8.55, .0)], T, seg=28, sharp=30, losg=12)
    for a in (0, np.pi/4): b.floor(0, 0, 8.0, 8.0, 0., a=a)
    for i in range(14):
        a = (i+.5)/14*TAU
        if abs((a+np.pi/2+np.pi) % TAU-np.pi) < .42: continue
        b.wall(9.05*np.cos(a), 9.05*np.sin(a), 2.05, .12, np.pi/2-a, -4, .6)
        if not b.lo: b.rock((10.4*np.cos(a), -2.6, 10.4*np.sin(a)), (2.4, 2., 2.2), Paint(ROC, '#a39b92', us=.4), sub=1)
@mesh('pt_fountain', rays=44, aod=2.)
def _(b):
    """魚の噴水"""
    T = Paint(ROC, '#e6dac6', var=.05, us=.7, dirt=.3); W = Paint(NON, '#4f8f98', slot=WATER, var=0); b.lathe([(2.5, -.4), (2.5, .1), (2.35, .16), (2.35, .52), (2.5, .58), (2.5, .68), (2.15, .68), (2.1, .3)], T, seg=20, sharp=35, losg=10); b.lathe([(2.12, .46), (0, .46)], W, seg=16); b.lathe([(.5, .3), (.42, .5), (.26, .9), (.34, 1.4), (.9, 1.62), (1.05, 1.76), (.98, 1.80), (.2, 1.70)], T, seg=14, sharp=45); b.lathe([(.96, 1.75), (0, 1.75)], W, seg=12)
    with b.at(0, 1.75, 0, .6, 0, .35): b.tube([(0, 0, 0), (.12, .45, 0), (-.02, .95, 0), (-.34, 1.18, 0)], [.10, .24, .20, .07], Paint(SCA, '#7fa8b8', gloss=.6, us=2.), seg=9); b.prism([(-.3, 1.15), (-.75, 1.5), (-.62, 1.12), (-.8, .86)], -.03, .03, Paint(SCA, '#7fa8b8', us=2.), back=True)
    if not b.lo:
        for i in range(6): t = i/6*TAU; P = [(q*np.cos(t), 1.75+.55*np.sin(u*np.pi*.62+.55)-u*1.2, q*np.sin(t)) for u, q in ((0, .9), (.35, 1.15), (.7, 1.45), (1., 1.7))]; b.tube(P, [.03, .028, .024, .02], Paint(NON, '#cfe8ee', em=.12, gloss=.9), seg=4)
    b.wall(0, 0, 2.3, 1.0, 0, -1, .7); b.wall(0, 0, 1.0, 2.3, 0, -1, .7); b.wall(0, 0, 1.75, 1.75, np.pi/4*0, -1, .7)
def mstall(b, W, D, goods, back=None):
    """市場の屋台。正面 +z"""
    for x in (-W/2, W/2):
        for z, h in ((-D/2, 2.35), (D/2, 2.55)): b.box((x, h/2, z), (.10, h, .10), TIMB, r=.015)
    b.on((0, 2.62, -D/2-.1), 'awning', W+.5, D+.7, .18, CLOTH, n=7, pole=False, sag=.10) if False else None
    n = 9; G_ = [[(x, 2.68-.32*abs(u*2-1)**1.5-.03*(i % 2), lerp(-D/2-.35, D/2+.45, u)) for i, x in enumerate(np.linspace(-W/2-.3, W/2+.3, n))] for u in (0, .25, .5, .75, 1)]
    for i in range(n-1): b.grid([[r[i], r[i+1]] for r in G_], CLOTH if i % 2 else CREAM, both=True); b.grid([[r for r in (G_[4][i], G_[4][i+1])], [(G_[4][i][0], G_[4][i][1]-.12, G_[4][i][2]+.02), (G_[4][i+1][0], G_[4][i+1][1]-.12, G_[4][i+1][2]+.02)]], CLOTH if i % 2 else CREAM, both=True)
    counter(b, -W/2+.08, W/2-.08, 0, z=D/2-.45, h=.82, d=.95, front='plank'); 
    if not b.lo:
        for i, g in enumerate(goods): b.on((lerp(-W/2+.42, W/2-.42, (i+.5)/len(goods)), .83, D/2-.42, 0, .16), g)
        if back: back(b)
    b.on((W/2-.25, 2.2, D/2-.1), 'lantern', 0, 0, 0, arm=0, post=True, size=1., k=1.6)
FISH = lambda b, n=5: [b.on((-.22+.11*i, .10, b.u(-.04, .04), 1.57+b.u(-.2, .2), 0, 0), 'ball', (0, 0, 0), (.17, .035, .055), Paint(SCA, b.pick(['#9fb8c8', '#c98a7a', '#8fa8a0', '#d9c08a']), gloss=.8, us=3.), 1) for i in range(n)]
def fishtray(b): b.box((0, .03, 0), (.66, .06, .60), PALEWOOD, r=.012); b.box((0, .065, 0), (.60, .02, .54), Paint(NON, '#e8f0f2'), r=0); FISH(b)
def potset(b): [b.on((-.2+.2*i, 0, .08*(i % 2)), jar, b.u(.2, .32), c) for i, c in enumerate(('#4a80b0', '#d8764f', '#e9dfca'))]
@mesh('pt_stall_fish', pal={3: WP, 4: '#4a80b0'}, rays=36)
def _(b): mstall(b, 3.4, 2., [fishtray, fishtray, fishtray, tray(['#e07a5f', '#d8764f'])], lambda b: (b.on((-1.1, 0, -.7), barrel, .28, .7, OAK, False, 3, 12, True), b.on((0, 0, -.7, .2), crate)))
@mesh('pt_stall_fruit', pal={3: WP, 4: '#6fa79b'}, rays=36)
def _(b): mstall(b, 3.4, 2., [tray(['#e0a13c', '#e8b04a']), tray(['#c9553d', '#d8674a']), tray(['#9fbf5a', '#7fa84a']), tray(['#e6d24a', '#f0dc6a'])], lambda b: (b.on((1.1, 0, -.6, .2), crate), b.on((.3, 0, -.6, -.2), sack)))
@mesh('pt_stall_pot', pal={3: WP, 4: '#d8764f'}, rays=36)
def _(b): mstall(b, 3.4, 2., [potset, lambda b: cloths(b, 4), potset, lambda b: cloths(b, 5)], lambda b: [b.on((-1+.7*i, 0, -.6), pot, .22, .5, CLAY) for i in range(4)])
@mesh('pt_gate', pal={**P2, 4: '#d8764f'}, warp=dict(H=8, wob=.03, flare=.02, w=10), rays=36, aod=3.)
def _(b):
    """町の門。通路は z 方向、幅 5.6m"""
    w = 2.8
    for q in (-1, 1): b.box((q*(w+1.1), 2.6, 0), (2.2, 7.2, 2.6), PLA2, r=0, skip='y-'); b.box((q*(w+1.1), .25, 0), (2.4, 1.1, 2.8), BRICKS, r=.05, skip='y-'); b.wall(q*(w+1.1), 0, 1.15, 1.35, 0, -1, 7)
    b.box((0, 5.45, 0), (2*w, 1.5, 2.6), PLA2, r=0)
    for z in (1.31, -1.31): b.on((0, 0, z, 0 if z > 0 else np.pi), ring_arch, 0, 2*w, 0, 4.72, CO)
    b.grid([[(w*np.cos(t), 4.72-w+w*np.sin(t), z) for t in np.linspace(0, np.pi, 11)] for z in (-1.3, 1.3)], PLA2.dim(.8), flip=False)
    b.box((0, 6.32, 0), (2*w+5, .26, 3.0), CO, r=.05); b.gable(2*w+4.4, 2.6, 6.45, 1.0, ox=.3, oz=.4, tw=.52, te=.5, rafters=False); b.on((0, 5.6, 1.32), 'icon', 'anchor', 1.0, GOLD, .06); b.on((0, 5.6, -1.32, np.pi), 'icon', 'anchor', 1.0, GOLD, .06)
    for q in (-1, 1): b.on((q*(w+1.1), 3.4, 1.32), 'lantern', 0, 0, 0, k=2., rng=9); b.on((q*(w+1.1), 3.4, -1.32, np.pi), 'lantern', 0, 0, 0, k=2., rng=9)
@mesh('pt_wall', pal=P2, rays=30, aod=1.6)
def _(b):
    """白い低い塀 4m(左端が原点)"""
    b.box((2, .45, 0), (4.02, 1.7, .34), PLA2, r=0, skip='y-'); b.box((2, 1.34, 0), (4.06, .12, .50), CO, r=.035); b.wall(2, 0, 2, .2, 0, -1, 1.4)
@mesh('pt_step', rays=30)
def _(b): [b.box((0, .06+.0*i, -.3+.6*i), (4.6, .2, .6), CO, r=.04) for i in range(1)]
@mesh('pt_desk', pal={3: WP, 4: '#d8764f'}, rays=36)
def _(b):
    """闘技場の受付"""
    counter(b, -1.1, 1.1, 0, z=0, h=.95, d=.6, cloth=CLOTH); [b.box((q*1.05, 1.3, -.35), (.09, 2.6, .09), TIMB, r=.015) for q in (-1, 1)]; b.on((0, 2.45, -.4), 'awning', 2.7, 1.3, .3, CLOTH, n=6); b.on((-.5, .96, 0), books, 3); b.on((.45, .96, 0), candle); b.mark('keep', 0, 0, -.85, 0); b.mark('cust', 0, 0, 1.15, np.pi)
