"""城下町: 切石の高い家並み、段のついた破風、張り出し窓、青い石板の急な屋根。城壁・門・学者の塔・黒い鏡の舞台"""
from arch_shop import *
from arch_house import *
from arch_mark import *
from arch_port import cornice
from arch_site import mesh
from arch_t1 import FLW
ASH = Paint(STN, '#827d76', slot=1, var=.03, hue=.012, us=.42, dirt=.55); ASHR = Paint(ROC, '#847f78', slot=1, var=.06, us=.6, dirt=.3); TRM = Paint(ROC, '#e4d6bd', var=.05, hue=.02, us=.6, dirt=.2); CWALL = Paint(STN, '#cbbfa9', var=.03, us=.34, dirt=.7)
P4 = {1: '#e8dabf', 2: '#5b7396', 3: '#6b4a3a', 4: '#35507a'}; SHI = Paint(WOOD, '#4d6888', var=.07); SHR = Paint(WOOD, '#94504a', var=.07); SHG = Paint(WOOD, '#5f7a62', var=.07); LILB = ['#b79adf', '#f4efe4']; REDB = ['#d8563f', '#f2c14e']

def stepgable(b, w, y, h, z, n=6, t=.42, paint=ASH, fin=True):
    """段々の破風。正面が z、上へ行くほど狭くなる"""
    if b.lo: b.prism([(-w/2, y-.3), (w/2, y-.3), (w/2, y+.5), (.5, y+h+.3), (-.5, y+h+.3), (-w/2, y+.5)], z-t, z, paint, back=True); return
    X = [w/2*(1-i/n)+.05 for i in range(n)]; Y = [y+h*(i+1)/n+.20 for i in range(n)]; R = [(w/2, y-.3)]; p = y-.3
    for x, q in zip(X, Y): R += [(x, p), (x, q)] if abs(x-w/2) > .06 else [(x, q)]; p = q
    b.prism(R+[(-a, c) for a, c in R[::-1]], z-t, z, paint, back=True)
    for i in range(n):
        x1 = X[i]; x0 = X[i+1] if i < n-1 else 0
        if i == n-1: b.box((0, Y[i]+.06, z-t/2), (x1*2+.14, .13, t+.18), TRM, r=.025); continue
        for q in (-1, 1): b.box((q*(x0+x1)/2, Y[i]+.06, z-t/2), (x1-x0+.14, .13, t+.18), TRM, r=.02)
    if fin: b.box((0, Y[-1]+.36, z-t/2), (.28, .5, .28), TRM, r=.04, top=(.6, .6)); b.ball((0, Y[-1]+.76, z-t/2), .16, TRM, sub=1)
def croof(b, W, D, y, h, ridge='z', n=6, ends=(1, 1), paint=None, win_=None, solid=True, oz=.42, tw=.74, te=.66):
    a = 0 if ridge == 'x' else np.pi/2; L, S = (W, D) if ridge == 'x' else (D, W)
    with b.at(yaw=a): b.gable(L, S, y, h, ox=-.16, oz=oz, kind='rect', paint=paint, rafters=False, tw=tw, te=te, moss=0, barge=.1)
    for q, e in ((1, ends[0]), (-1, ends[1])):
        with b.at(yaw=a+q*np.pi/2):
            if e: stepgable(b, S, y, h, L/2+.06, n)
            else: b.prism([(-S/2, y-.1), (S/2, y-.1), (0, y+h)], L/2-.4, L/2, ASH, back=True)
            if win_ and e: lancet(b, 0, y+h*.16, *win_, TRM, z=L/2+.06, em=.85); b.lo or b.ball((0, y+h*.74, L/2+.02), .26, TRM, sub=1)
    if solid:
        with b.at(yaw=a): b.wall(0, 0, L/2, S*.28, 0, y, y+h*.7)
def chouse(b, W, D, hs, walls, rh, ridge='z', base=.35, n=6, ends=(1, 1), win_=(.75, 1.5), solid=True, jet=0., **k):
    y, w2, d2 = block(b, W, D, hs, walls, base=base, style='none', corners=False, wall=ASH, frame=TRM, solid=solid, jet=jet); yy = base
    if not b.lo: b.quoins(W, D, base, y, paint=TRM, h=.62)
    for h in hs[:-1]: yy += h; cornice(b, W, D, yy, .16, .08)
    cornice(b, W, D, y-.06, .26, .15); croof(b, w2, d2, y, rh, ridge, n, ends, win_=win_, solid=solid, **k); return y
def oriel(b, x, y, w=2.1, h=2.3, d=.8, cut=.5, roof=ROOF, wall=ASH, cross=(1, 3), rh=1.3):
    """壁から張り出した窓。原点は壁の面"""
    F_ = [(-w/2, 0), (-w/2+cut, d), (w/2-cut, d), (w/2, 0)]
    with b.at(x, y, 0):
        if b.lo: b.box((0, h/2, d/2-.05), (w*.9, h, d), wall, r=0); b.box((0, h+.4, d/2-.1), (w, .8, d+.2), roof, r=0, top=(.3, .3)); b.box((0, h*.5, d*.52), (w*.6, h*.55, d), GLASS, r=0); return
        for i in range(3):
            a, c = F_[i], F_[i+1]; dx, dz = c[0]-a[0], c[1]-a[1]; L = np.hypot(dx, dz)
            with b.at((a[0]+c[0])/2, 0, (a[1]+c[1])/2, np.arctan2(-dz, dx)): ww = L-.36; b.panel(L, h, [b.window(0, .62, ww, h-1.0, paint=TRM, depth=.05, cross=(1 if ww > .7 else 0, cross[1]), sill=False, frame=.08, lit=True)], wall, y0=0, step=3, depth=.05)
        ring = lambda s_, yy: [(px*s_, yy, pz*s_) for px, pz in F_]; b.grid([ring(s_, yy) for s_, yy in ((.05, -1.15), (.45, -.80), (.84, -.32), (1.07, -.14), (1.07, .02), (1., .03))], TRM, both=True, crease=30); b.grid([ring(1.07, h-.06), ring(1.13, h+.10), ring(1.13, h+.14)], TRM, both=True, crease=30); b.grid([ring(1.15, h+.14), ring(.92, h+.36), ring(.5, h+rh*.62), ring(.04, h+rh)], roof.but(surf=TIL, us=.9), both=True, crease=25); b.box((0, .52, d*.55), (w*.8, .08, d*.9), TRM, r=.02)
def turret(b, x, z, r, y0, y1, rh=4.4, wins=(), flag=None):
    """角に張り出した小塔"""
    with b.at(x, 0, z):
        b.lathe([(.12, y0-1.9), (r*.55, y0-1.1), (r*.95, y0-.35), (r+.12, y0-.12), (r+.12, y0+.08), (r, y0+.1)], TRM, seg=12); b.lathe([(r, y0), (r, y1)], ASH, seg=12); b.lathe([(r-.02, y1-.35), (r+.2, y1-.12), (r+.22, y1+.05), (0, y1+.05)], TRM, seg=12)
        for a, yy, w, h in wins: b.on((r*.99*np.sin(np.radians(a)), yy, r*.99*np.cos(np.radians(a)), np.radians(a)), lambda b: lancet(b, 0, 0, w, h, TRM, proud=.10))
        spire(b, r+.18, rh, y1+.08, ROOF.but(surf=TIL, us=.8), seg=12, fin=.6, flag=flag, losg=6)

@mesh('cs_house_a', pal=P4, warp=dict(H=15, wob=.03, flare=.015, w=6, sag=.03, eave=9), rays=38)
def _(b):
    W, D = 6.4, 7.6
    y = chouse(b, W, D, [3.3, 2.9, 2.6], {(0, 'f'): [door(-1.6, 1.2, 2.45, arch=True, stone=TRM, lit=True, paint=SHI), win(1.35, 1.7, 1.55, y=.95, cross=(3, 1), box=LILB)], (1, 'f'): [gap(0, 1.6, 2.2, .2)], (2, 'f'): [win(-1.5, .9, 1.5, y=.6, cross=(1, 2)), win(1.5, .9, 1.5, y=.6, cross=(1, 2))], (1, 'l'): [win(0, .9, 1.4, cross=(1, 2))], (1, 'r'): [win(0, .9, 1.4, cross=(1, 2))], (2, 'l'): [win(1, .9, 1.3)], (0, 'b'): [win(0, 1, 1.2)], (1, 'b'): [win(0, 1, 1.2)]}, 6.2)
    with b.at(0, 0, D/2): oriel(b, 0, 4.0, 2.4, 2.5, .85); b.lantern(2.75, 2.6, .02, k=1.7)
    b.chimney(-1.9, -1.8, y+1.4, y+5.4, .7, .7, paint=ASH)
@mesh('cs_house_b', pal=P4, warp=dict(H=13, wob=.03, flare=.015, w=9, sag=.06, eave=7), rays=38)
def _(b):
    W, D = 9.2, 7.
    y = chouse(b, W, D, [3.3, 2.8], {(0, 'f'): [win(-3.1, 1.2, 1.5, cross=(1, 2), shutters=SHR), door(-.9, 1.2, 2.45, arch=True, stone=TRM, lit=True, paint=SHR), win(1.3, 1.2, 1.5, cross=(1, 2), shutters=SHR), win(3.4, 1., 1.5, cross=(1, 2))], (1, 'f'): [win(x, 1., 1.5, y=.75, cross=(1, 2), shutters=SHR, box=REDB if i % 2 == 0 else None) for i, x in enumerate((-3.1, -.9, 1.3, 3.4))], (1, 'l'): [win(0, 1, 1.4)], (1, 'r'): [win(0, 1, 1.4)], (0, 'b'): [win(-2, 1, 1.2), win(2, 1, 1.2)], (1, 'b'): [win(-2, 1, 1.2), win(2, 1, 1.2)]}, 5.0, ridge='x', win_=(.7, 1.3))
    for x in (-2.3, 2.3): dormer(b, x, D/2-.9, y+1.0, 1.3, 1.25, 2.3, 1.0, kind='rect', wall=ASH, frame=TRM, tw=.52, te=.5)
    b.chimney(-3.4, -1.2, y+1.6, y+5.4, .9, .7, paint=ASH); b.chimney(3.4, -1.2, y+1.6, y+5.2, .9, .7, paint=ASH)
@mesh('cs_house_c', pal=P4, warp=dict(H=14, wob=.03, flare=.015, w=8, sag=.05, eave=7), rays=38)
def _(b):
    """角の小塔のある家"""
    W, D = 7.6, 7.4
    y = chouse(b, W, D, [3.3, 2.9], {(0, 'f'): [win(-2.0, 1.6, 1.6, cross=(2, 2)), door(.6, 1.25, 2.45, arch=True, stone=TRM, lit=True, paint=SHG)], (1, 'f'): [win(-2.2, 1., 1.6, y=.7, cross=(1, 2), box=LILB), win(.2, 1., 1.6, y=.7, cross=(1, 2), box=LILB)], (0, 'r'): [win(-1.0, 1.2, 1.5, cross=(1, 2)), win(1.4, 1.2, 1.5, cross=(1, 2))], (1, 'r'): [win(1.2, 1, 1.5, y=.7, cross=(1, 2))], (1, 'l'): [win(0, 1, 1.4)], (0, 'b'): [win(0, 1, 1.2)], (1, 'b'): [win(0, 1, 1.2)]}, 5.4, ridge='x', win_=(.7, 1.3))
    turret(b, W/2-.25, D/2-.25, 1.45, 3.9, y+1.9, 5.0, wins=[(0, 4.5, .55, 1.5), (45, 4.5, .55, 1.5), (90, 4.5, .55, 1.5), (45, 7.1, .5, 1.1)], flag=CLOTH); dormer(b, -1.4, D/2-.9, y+1.0, 1.3, 1.25, 2.3, 1.0, kind='rect', wall=ASH, frame=TRM, tw=.52, te=.5); b.chimney(-2.6, -1.4, y+1.6, y+5.4, .8, .7, paint=ASH)
@mesh('cs_house_d', pal={**P4, 1: '#efe3ca'}, warp=dict(H=14, wob=.05, flare=.02, w=6, sag=.04, eave=8, lean=(.0018, 0)), rays=38)
def _(b):
    """下は切石、上は木組みの細い家"""
    W, D = 5.4, 7.2
    y, w2, d2 = block(b, W, D, [3.3, 2.7, 2.5], {(0, 'f'): [door(1.2, 1.15, 2.4, arch=True, stone=TRM, lit=True, paint=SHR), win(-1.1, 1.6, 1.5, cross=(2, 2), box=REDB)], (1, 'f'): [win(-1.3, 1., 1.3, y=.8, cross=(1, 2)), win(1.3, 1., 1.3, y=.8, cross=(1, 2))], (2, 'f'): [win(0, 1.9, 1.2, y=.75, cross=(3, 1), box=LILB)], (1, 'l'): [win(0, .9, 1.2)], (1, 'r'): [win(0, .9, 1.2)], (0, 'b'): [win(0, .9, 1.2)], (2, 'b'): [win(0, .9, 1.2)]}, base=.35, jet=.34, style='cross', stone=True, low=ASH.but(col=ASH.col*.93), wall=WALL)
    gabled(b, w2, d2, y, 5.4, ridge='z', gw=(win(0, .9, 1.2, y=1.1, cross=(1, 2)), win(0, .8, 1., y=1.)), gstyle='posts', kind='rect', tw=.72, te=.66, ox=.45, oz=.5, moss=0); b.chimney(1.7, -1.6, y+1.6, y+5.0, .6, .6, paint=ASH); b.lantern(-2.3, 2.7, D/2+.02, k=1.6)
@mesh('cs_inn', pal={**P4, 4: '#9a7fc8'}, warp=dict(H=14, wob=.03, flare=.015, w=13, sag=.10, eave=9), rays=38)
def _(b):
    W, D = 13., 8.; F = D/2
    y = chouse(b, W, D, [3.5, 2.8], {(0, 'f'): [gap(-4.0, 3.0, 2.5), win(-1.3, 1.1, 1.5, cross=(1, 2), box=LILB), door(1.4, 1.5, 2.65, arch=True, stone=TRM, lit=True, paint=SHI), win(4.2, 2.2, 1.6, cross=(3, 2), box=LILB)], (1, 'f'): [win(x, 1., 1.5, y=.7, cross=(1, 2), shutters=SHI, box=LILB) for x in (-5.0, -3.0, 3.6, 5.4)]+[gap(1.4, 1.6, 2.1, .2)], (0, 'l'): [win(1, 1, 1.4)], (1, 'l'): [win(1, 1, 1.4)], (0, 'r'): [win(1, 1, 1.4), win(-2, 1, 1.4)], (1, 'r'): [win(1, 1, 1.4)], (0, 'b'): [win(-3, 1, 1.2), win(3, 1, 1.2)], (1, 'b'): [win(-3, 1, 1.2), win(0, 1, 1.2), win(3, 1, 1.2)]}, 5.6, ridge='x', solid=False)
    with b.at(1.4, 0, F-1.6):                                   # 正面の高い破風
        b.panel(4.4, y+2.2, [b.window(0, y+.35, 1.7, 1.4, paint=TRM, cross=(3, 1), sill=True)], ASH, y0=y-.3, step=3) if False else None
        with b.at(0, 0, 1.6): b.box((0, y+.6, -1.0), (4.4, 2.6, 2.1), ASH, r=0, skip='y- z-'); lancet(b, 0, y+.35, 1.0, 1.7, TRM, z=.06); [b.box((q*2.2, y+.6, .02), (.4, 2.6, .3), TRM, r=.04) for q in (-1, 1)]; b.on((0, 0, -2.6), lambda b: croof(b, 4.4, 5.3, y+1.7, 3.3, 'z', 4, (1, 0), win_=None, solid=False))
    with b.at(0, 0, F): oriel(b, 1.4, 4.2, 2.4, 2.4, .85); stall(b, -5.5, -2.5, .35, 2.5, 2.2, goods=('mix', 'potion', 'jar'), front=[mug, candle, books], cz=1.3); b.on((-4.0, 3.05, .30), 'awning', 3.6, 1.4, .5, CLOTH, n=6, poleh=2.95); b.on((3.0, 3.4, .35), 'sign', 'bed', .8); b.on((4.2, .0, .55), bench, 1.8, .4, .42, True); b.wall(4.2, .55, .9, .2, 0, 0, .42)
    for x in (-4.6, 4.6): dormer(b, x, F-1.0, y+1.1, 1.3, 1.25, 2.4, 1.0, kind='rect', wall=ASH, frame=TRM, tw=.52, te=.5)
    b.chimney(-5.4, -1.4, y+1.6, y+6.0, .9, .8, paint=ASH); b.chimney(4.8, -1.4, y+1.6, y+6.0, .9, .8, paint=ASH); solidbox(b, W, D, 3.85, -5.5, -2.5, 2.2); b.wall(0, 0, W/2, D/2, 0, 3.75, y+.4); b.wall(0, 0, W/2, 2., 0, y, y+4)
def column(b, x, z, y0, y1, r=.32, paint=TRM):
    b.lathe([(r*1.5, y0), (r*1.5, y0+.16), (r*1.15, y0+.28), (r, y0+.42), (r*.86, y1-.42), (r*.95, y1-.36), (r*1.4, y1-.12), (r*1.45, y1)], paint, seg=12, c=(x, 0, z), sharp=50, losg=5); b.post(x, z, r*1.2, y0-1, y1)
@mesh('cs_bank', pal={**P4, 2: '#6b7f74', 4: '#c99a3f'}, warp=dict(H=12, wob=.015, w=11, sag=.02, eave=7), rays=38, aod=3.)
def _(b):
    """銀行。柱の並ぶ玄関、金貨の紋、鉄格子の窓"""
    W, D = 11., 8.4; F = D/2; bars = dict(cross=(3, 1), paint=IRON)
    y, _, _ = block(b, W, D, [4.0, 3.0], {(0, 'f'): [door(0, 1.6, 2.8, arch=True, stone=TRM, paint=Paint(WOOD, '#5a4438', var=.08)), win(-3.9, 1.1, 1.7, y=1.1, **bars), win(3.9, 1.1, 1.7, y=1.1, **bars)], (1, 'f'): [win(x, 1., 1.5, y=.7, **bars) for x in (-3.9, 0, 3.9)], (0, 'l'): [win(0, 1, 1.6, **bars)], (0, 'r'): [win(0, 1, 1.6, **bars)], (1, 'l'): [win(0, 1, 1.4)], (1, 'r'): [win(0, 1, 1.4)], (0, 'b'): [win(-2, 1, 1.4), win(2, 1, 1.4)], (1, 'b'): [win(0, 1, 1.4)]}, base=.75, style='none', corners=False, wall=ASH, frame=TRM)
    b.lo or b.quoins(W, D, .75, y, paint=TRM, h=.7); cornice(b, W, D, 4.75, .22, .14); cornice(b, W, D, y-.05, .4, .30); b.gable(W+.4, D+.4, y+.15, 3.4, ox=.1, oz=.15, kind='rect', rafters=False, tw=.72, te=.66, moss=0, hip=3.4)
    b.box((0, .30, F+1.35), (7.4, .90, 2.8), TRM, r=.05, skip='y-'); b.floor(0, F+1.35, 3.7, 1.4, .75); [b.box((0, .75-.19*(i+1)-.3, F+2.9+.32*i), (6.4+.3*i, .6, .34), TRM, r=.03, skip='y-') for i in range(3)]; b.floor(0, F+3.2, 3.2, .5, .75, 0.)
    for x in (-3.0, -1.95, 1.95, 3.0): column(b, x, F+2.35, .75, 4.55, .28)
    b.box((0, 4.85, F+1.4), (7.5, .62, 2.6), TRM, r=.05); b.prism([(-3.95, 5.16), (3.95, 5.16), (0, 6.9)], F+.1, F+2.65, ASH, back=True); [b.beam((q*4.1, 5.14, F+1.4), (0, 7.0, F+1.4), 2.9, .22, TRM, r=.03) for q in (-1, 1)]; b.on((0, 5.72, F+2.68), 'icon', 'coin', .85, GOLD, .06)
    b.lantern(-1.9, 3.1, F+.02, k=1.9); b.lantern(1.9, 3.1, F+.02, k=1.9); b.mark('door', 0, .75, F+1.15, 0); b.mark('door_c', 0, .75, F+2.6, np.pi)
    for q in (-1, 1): b.on((q*4.9, 0, F+1.6), planter)
def planter(b):
    b.box((0, .32, 0), (.95, .70, .95), TRM, r=.05, skip='y-', top=(1.08, 1.08)); b.box((0, .68, 0), (.80, .06, .80), SOIL, r=0); b.tube([(0, .6, 0), (.02, 1.5, 0)], .06, Paint(BAR, '#6f5a48'), seg=5); b.bush(0, 1.95, 0, .62, '#5c8a4c', n=40, h=1.); b.wall(0, 0, .5, .5, 0, -1, .8)
@mesh('cs_ware', pal={**P4, 1: '#dccbae', 4: '#94504a'}, warp=dict(H=15, wob=.03, w=12, sag=.06, eave=7), rays=38)
def _(b):
    """倉庫。大扉と吊り上げの梁"""
    W, D = 11.6, 9.; F = D/2; dr = Paint(WOOD, '#8a5a3c', var=.10)
    y = chouse(b, W, D, [4.2, 2.8], {(0, 'f'): [door(0, 3.0, 3.6, arch=True, stone=TRM, paint=dr), win(-4.2, 1.2, 1.2, y=1.9, cross=(2, 1), paint=IRON), win(4.2, 1.2, 1.2, y=1.9, cross=(2, 1), paint=IRON)], (1, 'f'): [door(0, 1.7, 2.1, arch=True, stone=TRM, paint=dr, step=False), win(-3.6, 1., 1.3, y=.7), win(3.6, 1., 1.3, y=.7)], (0, 'l'): [win(0, 1.2, 1.2, y=1.9)], (0, 'r'): [win(0, 1.2, 1.2, y=1.9)], (1, 'l'): [win(0, 1, 1.2)], (1, 'r'): [win(0, 1, 1.2)], (0, 'b'): [win(0, 1.2, 1.2, y=1.9)]}, 7.4, n=7, win_=(1.1, 2.0))
    with b.at(0, 0, F): b.beam((0, y+.3, -.3), (0, y+.35, 2.0), .26, .30, DARKWOOD, r=.03); b.on((0, y+.0, 1.75, np.pi/2), wheel, .26, .10, DARKWOOD, 5); b.tube([(0, y+.1, 1.98), (0, 3.6, 1.98)], .022, ROPE, seg=4); b.on((0, 2.7, 1.98, .3), crate, .9, .8, .8); b.lantern(-2.3, 3.2, .02, k=1.9); b.lantern(2.3, 3.2, .02, k=1.9); b.on((3.4, 0, .9, .2), crate, .9, .8, .8); b.on((4.4, 0, .8, -.1), crate, .8, .7, .7); b.on((3.7, .8, .9, .5), crate); b.wall(3.9, .85, 1., .5, 0, 0, 1.3); b.on((-3.8, 0, .7), barrel); b.on((-4.6, 0, .8), barrel); b.on((-4.2, 0, 1.4), barrel); b.wall(-4.2, .95, .8, .75, 0, 0, .85); b.on((0, 5.0, .25), 'sign', 'key', .0001) if False else b.on((2.2, 4.75, .22), 'icon', 'key', .9, GOLD, .05); b.mark('door', 0, 0, 1.3, 0); b.mark('door_c', 0, 0, 3.4, np.pi)
@mesh('cs_shop', pal={**P4, 4: '#6f8f7a'}, warp=dict(H=13, wob=.03, w=8, sag=.05, eave=7), rays=38)
def _(b):
    W, D = 8.4, 7.2; F = D/2
    y = chouse(b, W, D, [3.5, 2.8], {(0, 'f'): [gap(-1.4, 4.2, 2.6), door(2.8, 1.2, 2.45, arch=True, stone=TRM, paint=SHG)], (1, 'f'): [win(-2.6, 1., 1.5, y=.7, cross=(1, 2), box=REDB), gap(0, 1.5, 2.1, .2), win(2.6, 1., 1.5, y=.7, cross=(1, 2), box=REDB)], (1, 'l'): [win(0, 1, 1.4)], (1, 'r'): [win(0, 1, 1.4)], (0, 'b'): [win(0, 1, 1.3)], (1, 'b'): [win(0, 1, 1.3)]}, 5.8, solid=False)
    with b.at(0, 0, F): oriel(b, 0, 4.2, 2.3, 2.3, .8); stall(b, -3.5, .7, .35, 2.55, 2.1, goods=('potion', 'jar', 'mix', 'potion'), front=[tray(['#d86a4a', '#e0a13c']), lambda b: b.on((0, 0, 0), jar, .26, '#8fb3c9'), lambda b: books(b, 3), tray(['#9fbf5a', '#7fa84a'])], cz=1.35); b.on((-1.4, 3.1, .30), 'awning', 4.8, 1.5, .5, CLOTH, n=8, poleh=3.0); b.on((3.9, 3.3, .3), 'sign', 'bottle', .7); b.lantern(1.75, 2.8, .02, k=1.6)
    solidbox(b, W, D, 3.85, -3.5, .7, 2.1); b.wall(0, 0, W/2, D/2, 0, 3.75, y+.4); b.wall(0, 0, 2, D/2, 0, y, y+4)
@mesh('cs_tavern', pal={**P4, 1: '#ecdcbf', 2: '#7a5a5a', 4: '#b5503e'}, warp=dict(H=12, wob=.05, flare=.02, w=12, sag=.18, eave=6.5), rays=38)
def _(b):
    """酒場。灯りのもれる大きな窓と木組みの二階"""
    W, D = 12., 8.; F = D/2
    y, w2, d2 = block(b, W, D, [3.4, 2.7], {(0, 'f'): [win(-4.2, 2.0, 1.6, cross=(3, 1), y=.9), gap(-1.2, 2.6, 2.45), door(1.6, 1.5, 2.6, arch=True, stone=TRM, lit=True, paint=SHR), win(4.4, 2.0, 1.6, cross=(3, 1), y=.9)], (1, 'f'): [win(x, 1.1, 1.3, y=.8, cross=(1, 2), shutters=SHR, box=REDB) for x in (-4.4, -1.5, 1.5, 4.4)], (0, 'l'): [win(0, 1.4, 1.4)], (1, 'l'): [win(0, 1, 1.2)], (0, 'r'): [win(0, 1.4, 1.4)], (1, 'r'): [win(0, 1, 1.2)], (0, 'b'): [win(-3, 1, 1.2), win(3, 1, 1.2)], (1, 'b'): [win(-3, 1, 1.2), win(3, 1, 1.2)]}, base=.35, jet=.36, style='cross', stone=True, low=ASH, wall=WALL, solid=False)
    gabled(b, w2, d2, y, 4.8, gw=(win(0, 1., 1.2, y=1.), win(0, 1., 1.2, y=1.)), gstyle='fancy', kind='rect', tw=.72, te=.66, ox=.5, oz=.55, moss=.02, solid=False); [dormer(b, x, d2/2-.8, y+.9, 1.3, 1.1, 2.0, .95, kind='rect', tw=.52, te=.5) for x in (-3.2, 0, 3.2)]; b.chimney(-4.2, -1.4, y+1.8, y+5.6, 1., .8, paint=ASH)
    with b.at(0, 0, F):
        stall(b, -2.5, .1, .35, 2.45, 2.1, goods=('jar', 'potion', 'mix'), front=[mug, mug, candle, mug], cz=1.3); b.on((3.0, 3.3, .36), 'sign', 'mug', .85); b.lantern(-2.85, 2.7, .02, k=1.8); b.on((-5.6, 0, .55), barrel); b.on((-5.0, 0, 1.1), barrel, .28, .7); b.ivy(4.9, .4, 5.9, 5.4, 26, z=.05)
    solidbox(b, W, D, 3.75, -2.5, .1, 2.1); b.wall(0, 0, w2/2, d2/2, 0, 3.65, y+.4); b.wall(0, 0, w2/2, 1.9, 0, y, y+3.6)
@mesh('cs_library', pal={**P4, 2: '#5f8a84', 4: '#9a7fc8'}, rays=34, aod=3., warp=dict(H=34, wob=.02, w=8))
def _(b):
    """学者の塔。丸い書庫の塔と、本の見える低い棟。頂に天球儀"""
    b.tiny = .8; r = 4.1; T = TRM
    b.lathe([(r*1.16, -2), (r*1.10, 1.2), (r*1.02, 1.6), (r, 6), (r*.96, 21)], ASH, seg=22, losg=9); b.post(0, 0, r*1.1, -2, 24)
    for y in (1.5, 7.6, 14.2): b.lathe([(r-.1, y-.2), (r+.24, y-.12), (r+.26, y+.12), (r-.1, y+.22)], T, seg=22, losg=9)
    for i in range(9): a = np.radians(-50+i*52); y = 3.2+i*1.95; b.on((r*.985*np.sin(a), y, r*.985*np.cos(a), a), lambda b: lancet(b, 0, 0, .95, 2.5, T, proud=.18))
    b.lathe([(r*.96, 19.8), (r*1.12, 20.6), (r*1.34, 21.4), (r*1.36, 21.8), (r*1.28, 21.8), (r*1.28, 26.0), (r*1.42, 26.3), (r*1.42, 26.7), (0, 26.7)], ASH, seg=22, losg=9)
    for i in range(8): a = i/8*TAU+.2; b.on((r*1.275*np.sin(a), 22.4, r*1.275*np.cos(a), a), lambda b: lancet(b, 0, 0, 1.3, 2.9, T, proud=.16))
    b.lathe([(r*1.36, 26.6), (r*1.34, 27.6), (r*1.12, 29.6), (r*.72, 31.2), (r*.28, 32.1), (.35, 32.4), (.35, 33.2), (0, 33.2)], ROOF.but(surf=TIL, us=.5), seg=22, losg=9); [b.beam((r*1.37*np.sin(t), 27.0, r*1.37*np.cos(t)), (r*.3*np.sin(t), 32.15, r*.3*np.cos(t)), .14, .16, GOLD, r=0, bend=0) for t in ()]
    with b.at(0, 34.8, 0):                                       # 天球儀
        b.ball((0, 0, 0), .55, GOLD, sub=2 if not b.lo else 1)
        if not b.lo:
            for p, q in ((0, 0), (1.1, .3), (.5, 1.2)): b.on((0, 0, 0, p, q), lambda b: b.tube([(1.55*np.cos(t), 1.55*np.sin(t), 0) for t in np.arange(20)/20*TAU], .06, GOLD, seg=4, closed=True))
            b.tube([(0, -1.8, 0), (0, 1.9, 0)], .06, GOLD, seg=5)
    if not b.lo: b.on((r*1.2, 24.4, 1.6, 1.1, 0, .5), lambda b: (b.tube([(0, 0, 0), (0, 0, 2.6)], [.22, .28], BRASS, seg=8), b.tube([(0, 0, 2.6), (0, 0, 2.9)], [.33, .33], BRASS, seg=8)))
    with b.at(0, 0, 0):                                          # 低い棟(正面 +z)
        W, D, z0 = 9., 6.4, 5.2
        with b.at(0, 0, z0):
            y, _, _ = block(b, W, D, [4.2], {(0, 'f'): [door(0, 1.5, 2.8, arch=True, stone=T, lit=False, paint=SHI)]}, base=.35, style='none', corners=False, wall=ASH, frame=T); b.lo or b.quoins(W, D, .35, y, paint=T, h=.62); cornice(b, W, D, y-.06, .26, .16); croof(b, W, D, y, 3.6, 'x', 5, win_=(.8, 1.6), solid=False)
            for x in (-3.0, 3.0): lancet(b, x, 1.0, 1.5, 3.0, T, z=D/2)
            with b.at(0, 0, D/2): b.lantern(-1.5, 2.9, .02, k=2.); b.lantern(1.5, 2.9, .02, k=2.); b.on((0, 4.1, .1), 'icon', 'book', .95, GOLD, .06); [b.on((x, 0, .75, a), books, 6, .34) for x, a in ((2.2, .3), (2.7, 1.2))]; b.on((-2.6, 0, .6), bench, 1.7); b.wall(-2.6, .6, .9, .2, 0, 0, .42); b.mark('door', 0, 0, 1.35, 0); b.mark('door_c', 0, 0, 3.3, np.pi)
            for q in (-1, 1): b.on((0, 0, 0, q*np.pi/2), lambda b: [lancet(b, x, 1.2, 1., 2.4, T, z=W/2) for x in (-1.4, 1.4)])

# ---------- 城壁 ----------
@mesh('cs_wall', low=-1.2, pal={4: '#35507a'}, rays=26, aod=3.)
def _(b):
    """城壁 12m。+z が外"""
    L, H, T_ = 12., 8.4, 2.2; b.box((L/2, H/2-4, 0), (L+.02, H+8, T_), CWALL, r=0, skip='y- x- x+'); b.box((L/2, -2.2, T_/2+.25), (L+.02, 6.4, .7), CWALL, r=0, skip='y- x- x+ z-', top=(1, .3)); b.wall(L/2, 0, L/2+.05, T_/2+.05, 0, -9, H+1.4)
    if b.far: return
    b.box((L/2, H+.04, 0), (L+.02, .22, T_+.5), TRM, r=0 if b.lo else .05, skip='x- x+')
    if b.lo: b.box((L/2, H+.8, T_/2-.1), (L, 1.3, .5), CWALL, r=0, skip='y- x- x+'); return
    b.box((L/2, H+.45, T_/2-.05), (L+.02, .7, .42), CWALL, r=0, skip='y- x- x+'); b.box((L/2, H+.40, -T_/2+.05), (L+.02, .5, .26), CWALL, r=0, skip='y- x- x+')
    for i in range(6): b.box((1.+2.*i, H+1.25, T_/2-.05), (1.15, .95, .46), CWALL, r=.03, skip='y-'); b.box((1.+2.*i, H+1.76, T_/2-.05), (1.3, .12, .62), TRM, r=.03)
    for i in range(3):                                           # 内側の盲アーチと扶壁
        with b.at(2.+4*i, 0, -T_/2, np.pi): P_ = ogive(2.7, 5.2, 5); n = len(P_); V = np.concatenate([P_, np.full((n, 1), .02)], 1); b.emit(V, np.tile([0, 0, 1.], (n, 1)), P_, [(0, k, k+1) for k in range(1, n-1)], CWALL.dim(.70)); Q = ogive(3.3, 5.6, 5); q = lambda S_, z: np.concatenate([S_, np.full((n, 1), z)], 1); b.grid([q(P_, .02), q(P_, .16), q(Q, .16), q(Q, -.02)], TRM, flip=True, crease=30)
    for x in (0.02, 4., 8., 11.98): b.box((x, 2.7, -T_/2-.18), (.7, 6.6, .5), CWALL, r=.04, top=(.85, .4), skip='y-')
@mesh('cs_wtower', low=-1.5, pal={2: '#5b7396', 4: '#35507a'}, rays=28, aod=3.)
def _(b):
    b.tiny = .8; rtower(b, 0, 0, 3.9, -8, 12.2, CWALL, 8.6, wins=[(a, y, .7, 2.) for a, y in ((0, 5.6), (60, 8.6), (-60, 8.6), (120, 5.6), (-120, 5.6), (180, 8.6))], bands=(8.0,), seg=16, flag=CLOTH, paint=ROOF.but(surf=TIL, us=.45), trim=TRM, losg=8)
@mesh('cs_gate', pal=P4, rays=32, aod=3.5)
def _(b):
    """城門。+z が外。幅 6.4 の通り抜け"""
    b.tiny = .8; T = TRM; rp = ROOF.but(surf=TIL, us=.45)
    for q in (-1, 1): rtower(b, q*6.6, .6, 3.3, -6, 14.2, CWALL, 8.6, wins=[(0, 5.0, .7, 2.2), (0, 10.2, .8, 2.2), (180, 5.0, .7, 2.2), (180, 10.2, .8, 2.2), (q*90, 8, .7, 2.)], bands=(8.6,), seg=16, flag=CLOTH, paint=rp, trim=T, losg=8)
    w, h, d = 6.4, 6.6, 5.0
    if b.lo: b.box((0, 9.2, 0), (9, 5.6, d), CWALL, r=0); [b.box((q*3.6, 3, 0), (.9, 7, d), CWALL, r=0) for q in (-1, 1)]; b.box((0, 13.6, 0), (9, 3.4, d+.6), rp, r=0, top=(.8, .05)); return
    P_ = ogive(w, h, 8); n = len(P_); q_ = lambda S_, z: np.concatenate([S_, np.full((n, 1), z)], 1); b.grid([q_(P_, -d/2), q_(P_, 0), q_(P_, d/2)], CWALL.dim(.9), both=True)
    for s_ in (1, -1):                                            # 表と裏の面
        with b.at(0, 0, 0, 0 if s_ > 0 else np.pi):
            top = 12.0; Qo = A([(-4.4, 0)]+[(-4.4, top)]+[(4.4, top)]+[(4.4, 0)]); half = n//2; I_ = P_[::-1]                       # 門の口を残した壁
            b.emit(np.concatenate([q_(I_, d/2), np.stack([np.clip(I_[:, 0]*1.4, -4.4, 4.4), np.where(np.abs(I_[:, 0]) >= w/2-.01, I_[:, 1], top), np.full(n, d/2)], 1)]), np.tile([0, 0, 1.], (2*n, 1)), np.concatenate([I_, np.stack([I_[:, 0]*1.4, np.full(n, top)], 1)]), [f for i in range(n-1) for f in ((i, i+1, n+i+1), (i, n+i+1, n+i))], CWALL)
            Q = ogive(w+.9, h+.7, 8); b.grid([q_(P_, d/2-.3), q_(P_, d/2+.16), q_(Q, d/2+.16), q_(Q, d/2-.05)], T, flip=True, crease=30); [b.box((q*3.9, 5.8, d/2+.02), (1.05, 12, .3), CWALL, r=.03) for q in (-1, 1)]
            for x in (-1.5, 1.5): lancet(b, x, 8.7, .9, 2.1, T, z=d/2)
            b.on((0, 0, d/2), 'banner', 0, 8.2, 1.5, 3.6, CLOTH, z=.32, icon='star'); b.box((0, 11.6, d/2+.2), (9., .5, .7), T, r=.05)
            for i in range(5): b.box((-3.4+1.7*i, 11.2, d/2+.22), (.34, .7, .5), T, r=.04, top=(1, 1.3), skip='y+')
            b.on((q*0, 0, 0), lambda b: [b.lantern(q*3.45, 3.4, d/2+.18, k=2.4, rng=11, size=1.5) for q in (-1, 1)])
    b.box((0, 12.3, 0), (8.8, 1.2, d), CWALL, r=0, skip='y-'); croof(b, 8.8, d, 12.8, 3.6, 'x', 5, win_=None, solid=False, oz=.5)
    for i in range(9): b.box((-2.6+.65*i, h-1.0+.0*i, d/2-1.0), (.10, 1.9 if abs(i-4) < 3 else 1.2, .10), IRON, r=.01); b.box((-2.6+.65*i, h-2.0 if abs(i-4) < 3 else h-1.7, d/2-1.0), (.10, .3, .10), IRON, r=0, top=(.1, .1), rot=rx(np.pi))
    for yy in (h-.6, h-1.3): b.box((0, yy, d/2-1.0), (5.0, .09, .09), IRON, r=.01)
    for q in (-1, 1): b.wall(q*3.75, 0, .5, d/2, 0, -6, 13)
    b.wall(0, 0, 4.4, d/2, 0, 6.9, 14)

# ---------- 広場 ----------
def knight(b, S):
    """名のない銀の騎士の像"""
    b.lathe([(.62, 0), (.60, .5), (.44, 1.2), (.36, 1.75), (.40, 2.2), (.30, 2.5), (.13, 2.62), (.13, 2.7)], S, seg=14, sq=.8, sharp=70); b.lathe([(.20, 2.66), (.225, 2.85), (.20, 3.08), (.11, 3.2), (0, 3.24)], S, seg=12); b.box((0, 2.88, .2), (.26, .05, .06), INK, r=0); b.box((0, 3.18, -.03), (.05, .30, .30), S, r=.02)
    for q in (-1, 1): b.ball((q*.44, 2.36, 0), (.19, .16, .19), S, sub=1); b.tube([(q*.46, 2.3, .02), (q*.50, 1.9, .16), (q*.10, 1.72, .46)], [.12, .11, .09], S, seg=7)
    b.on((0, .02, .50), sword, 1.9, .13, S, S); b.grid([[(x, y, z) for x, z in ((-.42*k, -.10), (-.5*k, -.35*k), (0, -.46*k), (.5*k, -.35*k), (.42*k, -.10))] for y, k in ((2.42, .8), (1.6, 1.05), (.7, 1.3), (.02, 1.5))], S, both=True)
@mesh('cs_fountain', rays=36, aod=2.4)
def _(b):
    S = Paint(MET, '#c3cad6', gloss=.8, var=.03); T = TRM; oc = dict(seg=8, start=np.pi/8)
    b.lathe([(5.0, -.5), (5.0, .14), (4.55, .16), (4.55, .30), (4.2, .32)], T, seg=8, sharp=20); b.lathe([(4.2, .1), (4.25, .72), (4.42, .78), (4.42, .92), (3.95, .92), (3.95, .3), (0, .3)], T, seg=8, sharp=20); b.lathe([(3.96, .74), (0, .74)], Paint(NON, '#3f7f92', slot=WATER, var=0), seg=8)
    b.lathe([(1.1, .3), (.9, .5), (.55, 1.2), (.5, 1.7), (1.0, 2.0), (1.95, 2.3), (2.05, 2.48), (1.9, 2.48), (1.3, 2.32), (0, 2.3)], T, seg=16); b.lathe([(1.86, 2.42), (0, 2.42)], Paint(NON, '#4a8fa0', slot=WATER, var=0), seg=16); b.lathe([(.7, 2.3), (.72, 2.9), (.62, 3.0), (.62, 3.5), (.8, 3.6), (.8, 3.75), (0, 3.75)], T, seg=8, sharp=20); b.on((0, 3.75, 0), knight, S)
    b.box((0, 1.05, 1.02), (.95, .62, .10), GOLD, r=.02, rot=rx(-.25)); b.post(0, 0, 4.45, -1, 1.0); b.post(0, 0, 2.0, 1, 7)
    if not b.lo:
        for i in range(8): a = i/8*TAU+.39; b.tube([(1.9*np.cos(a), 2.5, 1.9*np.sin(a)), (2.4*np.cos(a), 2.45, 2.4*np.sin(a)), (2.75*np.cos(a), 1.7, 2.75*np.sin(a)), (2.9*np.cos(a), .74, 2.9*np.sin(a))], [.05, .045, .05, .08], Paint(NON, '#cfe6ee', em=.12, gloss=.9), seg=5, cap=False)
@mesh('cs_mirror', rays=30, aod=2.4, pal={4: '#5a4a90'})
def _(b):
    """影闘技の舞台。磨いた黒い鏡の円"""
    BK = Paint(ROC, '#3a3548', var=.05, gloss=.4, us=.5); R_ = 12.; b.lathe([(R_+1.5, -.6), (R_+1.5, .14), (R_+.8, .16), (R_+.8, .32), (R_, .34)], BK, seg=40, sharp=20, losg=14); b.lathe([(R_, .34), (R_-.35, .37), (R_-.5, .34)], GOLD, seg=40, losg=14); b.lathe([(R_-.45, .335), (0, .335)], Paint(NON, '#141021', slot=WATER, gloss=1., var=0), seg=40, losg=14); b.floor(0, 0, R_*.72, R_*.72, .33)
    for i in range(8): a = i/8*np.pi; b.floor(0, 0, R_*.985*np.cos(np.pi/16), R_*.985*np.sin(np.pi/16)+.0, .33, None, a)
    for i in range(16): a = i/16*TAU; b.floor((R_+.75)*np.sin(a), (R_+.75)*np.cos(a), 2.5, .8, .15, None, a)
    for i in range(8):
        a = (i+.5)/8*TAU
        with b.at((R_+.75)*np.sin(a), .1, (R_+.75)*np.cos(a), a): b.box((0, 1.55, 0), (.62, 3.0, .62), BK, r=.05, skip='y-', top=(.55, .55)); b.box((0, 3.2, 0), (.36, .42, .36), BK, r=.03, top=(.1, .1)); b.box((0, 1.9, -.265), (.14, 1.2, .06), Paint(NON, '#a58af0', slot=GLOW, em=.6), r=0, rot=rx(-.02)); b.wall(0, 0, .34, .34, 0, -1, 3); b.light(0, 2.0, -.7, '#a58af0', 1.5, 8, 0, 1)
@mesh('cs_shadow', rays=36, pal={4: '#4a3f7a', 3: '#4a3a44'})
def _(b):
    """影闘技の受付。黒い天幕と月の旗"""
    W, D, H = 3.6, 2.6, 2.5
    for x in (-1, 1):
        for z in (-1, 1): b.beam((x*W/2, 0, z*D/2), (x*W/2, H+(.4 if z < 0 else 0), z*D/2), .13, .13, TIMB, r=.02); b.post(x*W/2, z*D/2, .1, 0, 3)
    P = [[(x, H+.05+.9*(1-abs(x)/(W/2+.35))**1.3-(.25 if abs(z) > D/2 else 0)+.35*(-z/D+.5)*.6, z) for x in np.linspace(-W/2-.35, W/2+.35, 9)] for z in (-D/2-.3, 0, D/2+.3)]; b.grid(P, CLOTH, both=True); b.quad((-W/2, .1, -D/2), (W/2, .1, -D/2), (W/2, H+.3, -D/2), (-W/2, H+.3, -D/2), CLOTH.dim(.8), n=(5, 3), both=True); [b.quad((q*W/2, .1, -D/2), (q*W/2, .1, 0), (q*W/2, H+.2, 0), (q*W/2, H+.3, -D/2), CLOTH.dim(.9), n=(2, 3), both=True) for q in (-1, 1)]
    counter(b, -1.4, 1.4, 0, .55, .95, .6, cloth=CLOTH); b.on((-.7, .96, .55), candle); b.on((.7, .96, .55), candle, .2); b.on((0, .96, .55), books, 2); b.on((0, 2.95, D/2+.32), 'icon', 'moon', .7, GOLD, .04); b.on((-W/2+.1, 2.3, D/2+.1), 'lantern', 0, 0, 0, arm=0, post=True, col='#b79aff', k=1.8); b.mark('keep', 0, 0, -.35, 0); b.mark('cust', 0, 0, 1.85, np.pi); b.wall(0, -D/2, W/2, .1, 0, 0, 2.6)
@mesh('cs_lamp', rays=24)
def _(b):
    b.lathe([(.24, 0), (.24, .14), (.13, .30), (.09, .5), (.055, 1.0), (.05, 3.0), (.09, 3.1), (0, 3.12)], IRON, seg=8); b.post(0, 0, .2, 0, 3)
    for q in (-1, 1): b.tube([(0, 2.95, 0), (q*.25, 3.22, 0), (q*.55, 3.12, 0), (q*.56, 2.98, 0)], .026, IRON, seg=5); b.on((q*.56, 2.78, 0), 'lantern', 0, 0, 0, arm=0, post=True, k=1.5, rng=9, size=1.25)
@mesh('cs_planter', rays=24)
def _(b): planter(b)
@mesh('cs_banner', pal={4: '#9a7fc8'}, rays=20)
def _(b): b.lathe([(.5, -.3), (.5, .25), (.36, .32), (.2, .5), (.09, .7)], TRM, seg=8, sharp=30); b.tube([(0, .4, 0), (0, 7.4, 0)], [.08, .05], DARKWOOD, seg=6); b.ball((0, 7.5, 0), .14, GOLD, sub=1); b.tube([(-.9, 6.9, .06), (.9, 6.9, .06)], .035, GOLD, seg=5); b.banner(0, 3.2, 1.6, 3.6, CLOTH, z=.08, icon='star', rod=False) if False else b.on((0, 0, 0), 'banner', 0, 6.9, 1.6, 3.8, CLOTH, z=.10, icon='star', rod=False); b.post(0, 0, .3, -1, 6)
@mesh('cs_arcade', pal=P4, rays=34)
def _(b):
    """市の立つ柱廊(9m)"""
    W, D = 9.2, 4.2; n = 3
    for i in range(n+1): x = -W/2+.25+i*(W-.5)/n; b.box((x, 1.6, D/2-.3), (.6, 3.3, .6), TRM, r=.04, skip='y-'); b.wall(x, D/2-.3, .32, .32, 0, -1, 4)
    for i in range(n):
        x = -W/2+.25+(i+.5)*(W-.5)/n; w = (W-.5)/n-.6; P_ = ogive(w, 1.6, 6); P_[:, 1] += 2.2; m = len(P_); q = lambda S_, z: np.concatenate([S_, np.full((m, 1), z)], 1); I_ = P_[::-1]; top = 4.4
        for z, s_ in ((D/2-.02, 1.), (D/2-.58, -1.)): b.emit(np.concatenate([q(I_, z), np.stack([np.clip(I_[:, 0]*1.35, -w/2-.32, w/2+.32), np.where(np.abs(I_[:, 0]) >= w/2-.01, I_[:, 1], top), np.full(m, z)], 1)])+[x, 0, 0], np.tile([0, 0, s_], (2*m, 1)), np.concatenate([I_, I_*[1.35, 1.3]]), [f for k in range(m-1) for f in ((k, k+1, m+k+1), (k, m+k+1, m+k))], ASH)
        b.grid([q(P_, D/2-.58)+[x, 0, 0], q(P_, D/2-.02)+[x, 0, 0]], TRM, both=True)
    b.box((0, 2.1, -D/2+.2), (W, 4.5, .4), ASH, r=0, skip='y-'); b.wall(0, -D/2+.2, W/2, .25, 0, -1, 4.4); [b.box((q*(W/2-.15), 2.1, -.2), (.3, 4.5, D-.8), ASH, r=0, skip='y-') or b.wall(q*(W/2-.15), -.2, .2, D/2-.4, 0, -1, 4.4) for q in (-1, 1)]
    b.box((0, .03, 0), (W, .3, D), TRM, r=.03, skip='y-'); b.floor(0, 0, W/2, D/2, .18); cornice(b, W, D, 4.35, .24, .14); b.gable(W, D, 4.5, 1.9, ox=.15, oz=.4, kind='rect', rafters=False, tw=.52, te=.48, moss=0); [b.prism([(-D/2, 4.4), (D/2, 4.4), (0, 6.3)], W/2-.35, W/2+.02, ASH, back=True) if False else b.on((0, 0, 0, q*np.pi/2), 'prism', [(-D/2, 4.4), (D/2, 4.4), (0, 6.35)], W/2-.3, W/2, ASH) for q in (-1, 1)]
    for i in range(n): b.on((-W/2+.25+(i+.5)*(W-.5)/n, 3.35, 0), 'lantern', 0, 0, 0, arm=0, post=True, k=1.5, rng=8)
