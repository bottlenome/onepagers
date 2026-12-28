"""遠くからの目印: 終頁の塔・大樹・王城・灯台。遠景(lo)がいつも見えるので、近景より先に形を決める"""
from arch_site import *
from arch_house import *
from arch_props import *
from arch_ink import *
IVORY = Paint(STN, '#efe5d2', var=.04, us=.30, dirt=.25); IVORYR = Paint(ROC, '#f0e6d2', var=.04, us=.5); SLATEB = Paint(TIL, '#7488a8', slot=2, var=.05, us=.28); LEAD = Paint(MET, '#6f7f93', gloss=.5)
PAGE = Paint(PAP, '#fffdf8', var=.02, hue=.006, us=.35); PAGE2 = Paint(PAP, '#f1ebe0', var=.025, hue=.008, us=.35); INKP = Paint(PAP, '#1d1a26', var=.10, gloss=.45, us=.3); COVER = [Paint(LEA, c, var=.04, us=.3, gloss=.3) for c in ('#a894cf', '#5a7cab', '#cf6a52', '#dcb466', '#8a76b0')]

# ---------- 小さな部品 ----------
def ogive(w, h, n=5, y=0.):
    """とがり窓の輪郭(下左から時計と逆回り)"""
    r = w*1.05; ys = y+h-np.sqrt(max(r*r-(r-w/2)**2, 1e-6)); a1 = np.arccos((r-w/2)/r); R = [(-w/2+r-r*np.cos(a), ys+r*np.sin(a)) for a in np.linspace(0, a1, n)]; L = [(-x, q) for x, q in R[::-1][1:]]
    return A([(-w/2, y)] + R + L + [(w/2, y)])[::-1]
def lancet(b, x, y, w, h, stone=IVORYR, z=0., em=.9, proud=.14, rim=None, col=None, mull=True, sill=True):
    """壁に貼る縦長の窓。壁の厚みは石の縁で見せる"""
    g = GLASS if col is None else GLASS.but(col=col); g = g.but(em=em); rim = rim or max(.12, w*.16)
    with b.at(x, y, z):
        if b.lo: b.prism(ogive(w+rim, h+rim, 2), 0, .04, g.but(col=np.clip(g.col*.9, 0, 1))); return
        P = ogive(w, h, 5); Q = ogive(w+rim*2, h+rim*1.3, 5); Q[:, 1] = np.maximum(Q[:, 1], 0); n = len(P); uv = np.stack([P[:, 0]/w+.5, P[:, 1]/h], 1); V = np.concatenate([P, np.full((n, 1), .02)], 1); s = b; c = n//2; F = [(0, i, i+1) for i in range(1, n-1)]; s.emit(V, np.tile([0, 0, 1.], (n, 1)), uv, F, g, raw=True, var=0)
        q = lambda A_, zz: np.concatenate([A_, np.full((n, 1), zz)], 1)
        b.grid([q(P, .0), q(P, proud), q(Q, proud), q(Q, -.05)], stone, flip=True, crease=30)
        if mull and w > .5: b.box((0, h*.46, .05), (.06, h*.9, .06), stone.dim(.8), r=0, skip='z-'); [b.box((0, h*t, .05), (w*.96, .05, .05), stone.dim(.8), r=0, skip='z-') for t in (.3, .6)]
        if sill: b.box((0, -.08, proud*.8), (w+rim*2.6, .16, proud*2+.10), stone, r=.03)
def rose(b, x, y, r, stone=IVORYR, z=0., em=1.):
    """ばら窓: 放射の石桟と色硝子"""
    with b.at(x, y, z):
        N = 12; cols = ['#b48ce0', '#e2b65c', '#7fb0ea', '#d8563f']
        if b.lo: b.prism(A([(r*np.cos(t), r*np.sin(t)) for t in np.arange(8)/8*TAU]), 0, .05, GLASS.but(col='#c9a6e8', em=em)); return
        for k, (r0, r1) in enumerate(((0, r*.30), (r*.30, r*.68), (r*.68, r*.97))):
            for i in range(N if k else 1):
                a = np.linspace(i/N*TAU, (i+1)/N*TAU, 4) if k else np.linspace(0, TAU, 13); g = GLASS.but(col=cols[(i+k) % 4] if k else '#fff0c0', em=em); b.grid([[(q*np.cos(t), q*np.sin(t), .03) for t in a] for q in (r0, r1)], g, var=.05, N=np.tile([0, 0, 1.], (2, len(a), 1)), uv=np.full((2, len(a), 2), .5), raw=True, flip=False)
        for q in (r*.30, r*.68): b.tube([(q*np.cos(t), q*np.sin(t), .06) for t in np.arange(24)/24*TAU], .07, stone, seg=4, closed=True)
        for i in range(N): t = i/N*TAU; b.beam((r*.3*np.cos(t), r*.3*np.sin(t), .06), (r*np.cos(t), r*np.sin(t), .06), .10, .10, stone, r=0)
        for q, w in ((r*1.02, .16), (r*1.18, .12)): b.tube([(q*np.cos(t), q*np.sin(t), .10) for t in np.arange(32)/32*TAU], w, stone, seg=5, closed=True)
def spire(b, r, h, y, paint=SLATEB, seg=16, fin=1., flag=None, flare=1.22, losg=8, x=0, z=0):
    """とんがり屋根(軒が反る)と金の玉"""
    with b.at(x, y, z):
        b.lathe([(r*.9, -.25), (r*flare, -.18), (r*flare+.02, .0), (r*1.02, h*.09), (r*.80, h*.26), (r*.52, h*.52), (r*.25, h*.78), (.05*fin, h)], paint, seg=seg, sharp=50, losg=losg)
        if fin and not b.lo: b.ball((0, h+.12*fin, 0), .20*fin, GOLD, sub=1); b.tube([(0, h, 0), (0, h+1.5*fin, 0)], [.06*fin, .02], GOLD, seg=5); b.ball((0, h+1.0*fin, 0), .11*fin, GOLD, sub=1)
        elif fin: b.box((0, h+.5*fin, 0), (.16*fin, 1.3*fin, .16*fin), GOLD, r=0)
        if flag is not None: b.flag(0, h+1.5*fin, 0, 2.4*fin, 1.1*fin, flag)
def merlons(b, r, y, stone, n=None, h=.75, t=.4):
    """円い胸壁"""
    n = n or max(6, int(TAU*r/1.5)); b.lathe([(r-.05, y-1.5), (r+.10, y-1.1), (r+.42, y-.55), (r+.45, y), (r+.05, y), (r+.05, y-.05), (0, y-.05)], stone, seg=16, losg=8)
    for i in range(n): a = (i+.5)/n*TAU; b.box(((r+.22)*np.sin(a), y+h/2, (r+.22)*np.cos(a)), (TAU*r/n*.56, h, t), stone, r=.04 if not b.lo else 0, rot=ry(a), skip='y-')
def rtower(b, x, z, r, y0, y1, stone=IVORY, roof=12., top='spire', wins=(), bands=(), batter=.10, seg=20, flag=None, wall=True, paint=SLATEB, trim=IVORYR, losg=10):
    """円い塔。wins=[(角度°, 高さ, 幅, 丈)]"""
    with b.at(x, 0, z):
        b.lathe([(r*(1+batter), y0), (r*(1+batter*.35), y0+(y1-y0)*.18), (r, y0+(y1-y0)*.4), (r, y1)], stone, seg=seg, losg=losg)
        for q in bands: b.lathe([(r-.05, q-.22), (r+.16, q-.14), (r+.20, q+.10), (r-.05, q+.2)], trim, seg=seg, losg=losg) if not b.lo else None
        for a, y, w, h in wins: b.on((r*np.sin(np.radians(a))*.995, y, r*np.cos(np.radians(a))*.995, np.radians(a)), lambda b: lancet(b, 0, 0, w, h, trim, z=0, proud=.16))
        if top == 'spire':
            b.lathe([(r-.02, y1-1.1), (r+.14, y1-.7), (r+.42, y1-.25), (r+.45, y1+.05), (0, y1+.05)], trim, seg=seg, losg=losg); spire(b, r+.32, roof, y1+.15, paint, seg=seg, flag=flag, losg=losg)
        else: merlons(b, r, y1, trim)
        if wall: b.post(0, 0, r*(1+batter*.5), y0, y1)

# ---------- 王城 ----------
def hallroof(b, w, d, y, h, paint, ov=.5, trim=IVORYR, front=True):
    """棟が z 方向の大屋根(板石の質感を貼る)"""
    k = h/(w/2)
    for q in (-1, 1):
        n = 6 if not b.lo else 1; P = [[(q*((w/2+ov)*(1-j/n)), y-ov*k*(1-j/n)+h*j/n+.55*np.sin(j/n*np.pi)*-.5, z) for z in (d/2+.25, 0, -d/2-.25)] for j in range(n+1)]; b.grid(P, paint, flip=q > 0, uv=[[(zz*paint.us, j/n*np.hypot(h, w/2)*paint.us) for zz in (d/2, 0, -d/2)] for j in range(n+1)], raw=True)
        b.box((q*(w/2+ov*.6), y-ov*k-.1, 0), (.35, .4, d+.5), trim, r=0 if b.lo else .06)
    b.beam((0, y+h+.05, d/2+.3), (0, y+h+.05, -d/2-.3), .34, .34, LEAD, r=0 if b.lo else .06)
    if not b.lo:
        for i in range(int(d/1.7)): z = d/2-.6-i*1.7; b.prism(A([(-.16, 0), (.16, 0), (.07, .3), (.17, .46), (0, .72), (-.17, .46), (-.07, .3)]), -.05, .05, GOLD) if False else b.on((0, y+h+.2, z, np.pi/2), 'prism', A([(-.18, 0), (.18, 0), (.08, .28), (.18, .44), (0, .74), (-.18, .44), (-.08, .28)]), -.05, .05, GOLD, back=True)
def gablef(b, w, y, h, z, stone, t=.7, trim=IVORYR, side=1, top=1.0):
    """石の破風。段のついた縁飾り"""
    with b.at(0, 0, z, 0 if side > 0 else np.pi):
        b.prism(A([(-w/2, y), (w/2, y), (0, y+h)]), -t, 0, stone, back=True); L = np.hypot(w/2, h)
        for q in (-1, 1):
            b.beam((q*(w/2+.35), y-.5, -t/2+.05), (0, y+h+.35, -t/2+.05), t+.35, .42, trim, r=0 if b.lo else .06, up=(0, 0, 1)) if False else b.beam((q*(w/2+.35), y-.35, -t/2+.05), (0, y+h+.45, -t/2+.05), t+.35, .42, trim, r=0 if b.lo else .06)
            if not b.lo:
                for i in range(1, int(L/1.5)): f = i/int(L/1.5); b.on((q*(w/2)*(1-f)+q*.18, y+h*f+.55, -t/2), 'ball', (0, 0, 0), (.20, .30, .20), trim)
        if top: b.box((0, y+h+.7, -t/2), (.5, 1.0, .5), trim, r=.08); b.tube([(0, y+h+1.1, -t/2), (0, y+h+2.6, -t/2)], [.10, .03], GOLD, seg=5); b.ball((0, y+h+1.75, -t/2), .24, GOLD)
@mesh('ca_keep', low=-6.5, pal={2: '#73859f', 4: '#9a7fc8'}, lm=150, rays=34, aod=5.)
def _(b):
    """王城。正面は +z。y=0 は高台の面"""
    S, T, R = IVORY, IVORYR, SLATEB; b.tiny = 1.0; b.ground = -7
    # 台座
    b.box((0, -3.4, -2), (47, 8.0, 33), S.dim(.90), r=0 if b.lo else .25, skip='y-', top=(.965, .95)); b.box((0, .75, -2), (45.6, .5, 31.8), T, r=0 if b.lo else .10, skip='y-')
    b.wall(0, -2, 23.2, 16.2, 0, -7, .55); b.floor(0, -2, 22.8, 15.9, 1.0)
    b.box((0, -2.8, 17.0), (15, 7.5, 7.6), S.dim(.9), r=0 if b.lo else .2, skip='y- z-'); b.box((0, .75, 17.2), (15.4, .5, 7.6), T, r=0 if b.lo else .10, skip='y- z-'); b.floor(0, 17.2, 7.6, 3.8, 1.0)
    # 大階段(17.2+3.8=21 から下へ)
    n = 18 if not b.lo else 5; z0, z1, yb = 21., 33., -5.3
    for i in range(n): y1 = 1.0-(i+1)*(1.0-yb)/(n+1); dz = (z1-z0)/n; b.box((0, y1-1.4, z0+(i+.5)*dz), (12.4+i*.12*(18/n), 2.8, dz+.05), T.dim(.97), r=0 if b.lo else .045, skip='y- z-')
    b.floor(0, (z0+z1)/2, 6.6, (z1-z0)/2+.2, 1.0, yb)
    for q in (-1, 1):
        b.beam((q*7.4, .0, 20.6), (q*8.2, yb-.7, z1+.4), 1.0, 2.6, S, r=0 if b.lo else .08); b.wall(q*7.8, (z0+z1)/2, .5, (z1-z0)/2+.4, -q*.066*-1, -9, 1.6)
        for z, y in ((21.2, 1.0), (z1+.2, yb+.2)): b.box((q*(7.45 if z < 30 else 8.2), y-.6, z), (1.6, 4.4, 1.6), S, r=0 if b.lo else .1); b.box((q*(7.45 if z < 30 else 8.2), y+1.65, z), (1.9, .3, 1.9), T, r=0 if b.lo else .06); b.on((q*(7.45 if z < 30 else 8.2), y+1.8, z), brazier); b.wall(q*(7.45 if z < 30 else 8.2), z, .8, .8, 0, y-3, y+3)
        # 欄干
        for a, c in (((q*7.4, 1.0, 13.8), (q*7.4, 1.0, 20.4)), ((q*8.2, 1.0, 13.6), (q*22.4, 1.0, 13.6))): balustrade(b, a, c, T)
        b.wall(q*7.4, 17.2, .3, 3.6, 0, 0, 2.2); b.wall(q*15.3, 13.7, 7.2, .3, 0, 0, 2.2)
    # 大広間
    W, D, Y = 17., 25., 17.; zc = -.5; F = zc+D/2
    with b.at(0, 1.0, zc):
        b.box((0, Y/2-.5, 0), (W, Y+1, D), S, r=0, skip='y- y+'); hallroof(b, W, D, Y, 11.5, R); gablef(b, W, Y, 11.5, D/2+.3, S); gablef(b, W, Y, 11.5, -D/2-.3, S, side=-1)
        for y in (.9, 9.6, Y-.2): b.box((0, y, 0), (W+.5, .36, D+.5), T, r=0 if b.lo else .08, skip='')
        for q in (-1, 1):
            for i in range(4):
                z = -9+i*6.; b.box((q*(W/2+.7), 6.2, z), (1.5, 13.4, 1.25), S, r=0 if b.lo else .08, top=(.72, .9)); b.box((q*(W/2+.5), 13.6, z), (1.0, 2.4, .9), T, r=0 if b.lo else .06, top=(.4, .6)); b.on((q*(W/2+.02), 0, z+3., q*np.pi/2), lambda b: [lancet(b, 0, 10.6, 1.5, 4.4, T), lancet(b, 0, 2.6, 1.1, 3.2, T)]) if i < 3 else None
    b.wall(0, zc, W/2+.3, D/2+.1, 0, 0, 30)
    with b.at(0, 1.0, F+.32):
        rose(b, 0, 13.6, 2.7, T)
        for q in (-1, 1): lancet(b, q*5.4, 10.6, 1.3, 4.6, T); lancet(b, q*5.4, 3.0, 1.2, 4.0, T); b.on((0, 0, 0), 'banner', q*3.75, 9.2, 1.7, 6.2, CLOTH, z=.35, icon='star')
        portal(b, 3.2, 5.4, T)
    b.on((0, 1.0, zc), lambda b: [lancet(b, q*2.2, 18.8, .9, 3.2, T, z=D/2+.32) for q in (-1, 1)]); b.light(0, 5.6, F+3, '#ffc071', 2.6, 15); b.light(0, 15, F+4, '#c9a6ff', 1.6, 16)
    # 正面の双塔
    for q in (-1, 1): rtower(b, q*11.2, F-1.2, 3.1, -4, 30.5, S, 12.5, wins=[(0, 6, .9, 3), (q*35, 12, .8, 2.6), (0, 18.5, .9, 3), (q*40, 24.5, 1.0, 3), (0, 25, 1.0, 3)], bands=(10.6, 17.6, 23.4), flag=CLOTH.but(col='#e2b65c', slot=11) if q > 0 else CLOTH)
    # 両翼
    for q in (-1, 1):
        with b.at(q*15.2, 1.0, -3.5):
            b.box((0, 5, 0), (11.5, 11, 18), S, r=0, skip='y- y+'); b.wall(0, 0, 5.75, 9, 0, -1, 17)
            for y in (.7, 5.6, 10.4): b.box((0, y, 0), (11.9, .3, 18.4), T, r=0 if b.lo else .06)
            with b.at(0, 0, 0, np.pi/2): hallroof(b, 18, 11.5, 10.6, 6.5, R)
            for s2 in (-1, 1): b.on((0, 0, 0, s2*np.pi/2), lambda b: gablef(b, 18, 10.6, 6.5, 5.95, S, top=0) if s2 == q else None)
            for x in (-3, 0, 3): lancet(b, x, 1.6, 1.0, 2.8, T, z=9.02); lancet(b, x, 6.6, 1.0, 2.8, T, z=9.02)
            b.on((q*5.77, 0, 0, q*np.pi/2), lambda b: [lancet(b, x, y, 1.0, 2.8, T) for x in (-5, 0, 5) for y in (1.6, 6.6)] + [lancet(b, 0, 12.2, 1.2, 3, T, z=.3)])
            for x in (-2.6, 2.6): minidormer(b, x, 12.0, 6.55, R, S, T)
        rtower(b, q*21.2, 6.2, 2.2, -6, 17.5, S, 8.5, wins=[(q*20, 3, .7, 2.2), (q*20, 9, .7, 2.2), (0, 14, .7, 2.0), (q*90, 14, .7, 2)], bands=(8, 13), seg=16)
        rtower(b, q*21.2, -13.2, 2.2, -6, 15., S, 8., wins=[(q*90, 9, .7, 2.2)], bands=(8,), seg=14)
    # 中央の大塔
    with b.at(0, 1.0, -11.5):
        w = 10.4; b.box((0, 21, 0), (w, 44, w), S, r=0, skip='y-', top=(.93, .93)); b.wall(0, 0, w/2, w/2, 0, 0, 60)
        for y in (28.5, 36.2): b.box((0, y, 0), (w*.975, .5, w*.975), T, r=0 if b.lo else .1)
        for a in range(4):
            with b.at(0, 0, 0, a*np.pi/2):
                for x in (-2.2, 2.2): lancet(b, x, 30., 1.3, 5., T, z=w/2*.955)
                lancet(b, 0, 37.6, 1.9, 4.6, T, z=w/2*.94)
                b.box((0, 43.2, w/2*.93+.1), (w+.6, 1.0, .9), T, r=0 if b.lo else .10)
                for i in range(5): b.box((-4.2+i*2.1, 44.2, w/2*.93+.15), (1.1, 1.1, .5), T, r=0 if b.lo else .06)
                with b.at(w/2*.93, 0, w/2*.93): b.lathe([(.5, 37.0), (1.45, 39.8), (1.45, 46.4), (1.75, 46.8), (0, 46.8)], S, seg=12, losg=6); spire(b, 1.55, 6.5, 47.0, R, seg=12, fin=.8, losg=6)
        b.lathe([(3.9, 43.4), (3.9, 52.6), (4.3, 53.2), (4.3, 53.7), (0, 53.7)], S, seg=8, sharp=20, losg=8, start=TAU/16)
        for a in range(8): b.on((3.62*np.sin(a*TAU/8), 46.0, 3.62*np.cos(a*TAU/8), a*TAU/8), lambda b: lancet(b, 0, 0, 1.5, 5.2, T, em=1.))
        spire(b, 4.1, 19.5, 53.8, R, seg=8, fin=1.8, losg=8, flag=None); b.light(0, 48, 0, '#ffd08a', 2.2, 20)
        for a in range(8): b.on((3.3*np.sin((a+.5)*TAU/8), 57.0, 3.3*np.cos((a+.5)*TAU/8), (a+.5)*TAU/8), lambda b: b.box((.2, 0, .2), (.35, 3.2, .35), T, r=0, top=(.2, .2))) if not b.lo else None
    # 奥の細い塔(左右で高さが違う)
    rtower(b, -10.8, -15.0, 2.7, -5, 43., S, 14.5, wins=[(a, y, .8, 2.6) for a, y in ((-20, 27), (-70, 33), (30, 33), (-20, 39), (60, 39), (-110, 39))], bands=(30, 37), flag=CLOTH)
    rtower(b, 10.6, -16.2, 2.3, -5, 33.5, S, 12., wins=[(a, y, .7, 2.3) for a, y in ((20, 26), (75, 29.5), (-30, 29.5))], bands=(24.5,))
    # 塔と塔を結ぶ空の橋
    if True:
        P = [(-8.6+t*3.6, 35.2+.7*np.sin(t*np.pi), -14.2+t*1.2) for t in np.linspace(0, 1, 5)]; b.rail(P, 1.7, .5, T, r=0 if b.lo else .05); b.rail([(x, y+1., z+.75) for x, y, z in P], .2, .2, T, r=0)
def balustrade(b, a, c, T=IVORYR, h=1.05):
    a, c = A(a), A(c); L = np.linalg.norm(c-a); n = max(1, int(L/.62)); b.beam(a+[0, h, 0], c+[0, h, 0], .34, .2, T, r=0 if b.lo else .04); b.beam(a+[0, .1, 0], c+[0, .1, 0], .36, .2, T, r=0)
    if b.lo: b.beam(a+[0, .55, 0], c+[0, .55, 0], .14, .8, T.dim(.72), r=0); return
    for i in range(n): p = a+(c-a)*(i+.5)/n; b.lathe([(.08, .18), (.13, .38), (.05, .62), (.09, .92)], T, seg=5, c=tuple(p), sharp=80)
def portal(b, w, h, T, door='#6b4a36', steps=0):
    """重なる尖塔アーチの大扉"""
    P = ogive(w, h, 6)
    for k in range(3 if not b.lo else 1):
        Q0, Q1 = ogive(w+k*.62, h+k*.40, 6), ogive(w+(k+1)*.62, h+(k+1)*.40, 6); z0 = .16+k*.20; n = len(Q0); q = lambda S_, z: np.concatenate([S_, np.full((n, 1), z)], 1); b.grid([q(Q0, z0-.22), q(Q0, z0), q(Q1, z0), q(Q1, -.05)], T.dim(1-.05*k), flip=True, crease=30)
    n = len(P); D_ = Paint(WOOD, door, us=.8, var=.03); V = np.concatenate([P, np.full((n, 1), .05)], 1); b.emit(V, np.tile([0, 0, 1.], (n, 1)), P, [(0, i, i+1) for i in range(1, n-1)], D_)
    if not b.lo:
        b.box((0, h*.45, .08), (.08, h*.9, .06), DARKWOOD, r=0)
        for q in (-1, 1):
            for y in (h*.16, h*.42, h*.64): b.box((q*w*.25, y, .08), (w*.44, .12, .05), IRON, r=.01)
            b.tube([(q*.30+.13*np.cos(t), h*.36+.13*np.sin(t), .16) for t in np.arange(10)/10*TAU], .025, BRASS, seg=4, closed=True)
def minidormer(b, x, y, z, R, S, T, w=1.6, h=2.0):
    with b.at(x, y, z):
        b.box((0, h/2-.4, -.9), (w, h+.8, 2.4), S, r=0, skip='y- z-'); lancet(b, 0, .1, .7, h*.8, T, z=.32, proud=.10); b.prism(A([(-w/2-.12, h), (w/2+.12, h), (0, h+1.5)]), -2.6, .34, R, back=False) if False else None
        for q in (-1, 1): b.quad((q*(w/2+.2), h-.2, .45), (0, h+1.6, .45), (0, h+1.6, -3.2), (q*(w/2+.2), h-.2, -2.4), R, both=True)
        b.prism(A([(-w/2, h), (w/2, h), (0, h+1.45)]), 0, .32, S)

# ---------- 終頁の塔 ----------
TW_H = 268.
def tw_slab(i, n):
    """i 段目の (中心x, 中心z, 半幅x, 半幅z, 向き, 下端y, 上端y)"""
    t = i/n; y = lambda k: TW_H*(k/n)**.93*1.0; g = (1-t)**.85; hx = 6.2+15.5*g+1.6*np.sin(i*.9); hz = hx*.80; a = .126*max(0, i-4)**.92; q = (2.4*t+1.8*np.sin(i*.31))*min(1, max(0, i-3)/6); return q*np.cos(i*.24), q*np.sin(i*.24), hx, hz, a, y(i), y(i+1)
def sheet(b, w, h, bend, paint=PAGE, n=5, lines=True, flap=None):
    """反った一枚の頁(中心が原点、面は ±z)"""
    n = n if not b.lo else 2; P = [[(w*(u-.5), h*(v-.5), bend*(4*(u-.5)**2-.3)+bend*.4*(v-.5)) for u in np.linspace(0, 1, n+1)] for v in (0, .5, 1)]; b.grid(P, paint, both=True, flap=None if flap is None else np.full((3, n+1), flap))
    if lines and not b.lo:
        for k in range(5): v = .78-k*.13; L = b.u(.35, .74); q = [(w*(u-.5), h*(v-.5), bend*(4*(u-.5)**2-.3)+bend*.4*(v-.5)) for u in np.linspace(.12, .12+L, 4)]; [b.grid([[(x, y+h*.018, z+s2*.03) for x, y, z in q], [(x, y-h*.018, z+s2*.03) for x, y, z in q]], INKP.dim(1.6), flip=s2 > 0) for s2 in (1, -1)]
@mesh('tw_tower', lm=210, rays=30, aod=7., seed=11)
def _(b):
    """終頁の塔。正面(階段と門)は +z"""
    n = 74; r = b.r; b.tiny = 1.6 if b.lo else 0
    for i in range(n):
        x, z, hx, hz, a, y0, y1 = tw_slab(i, n); t = i/n; h = y1-y0
        gap = max(0, t-.86)*9; tilt = max(0, t-.84)*r.uniform(-.7, .7); cover = i in (6, 7, 19, 20, 33, 34, 47, 48, 59, 60)
        k = 1 if b.lo or t > .42 else 5 if t < .16 else 3; ink = np.clip((t-.62)/.33, 0, 1)
        with b.at(x, y0+gap*(i-n*.86)*.55, z, a, tilt*.5, tilt):
            if i % 13 == 6 and t < .85:               # 表紙: 色のついた薄い板が二枚
                C = COVER[(i//13) % 5]; b.box((0, h*.5, 0), (hx*2+1.5, h*.52, hz*2+1.3), C, r=0 if b.lo else .22)
                b.box((0, h*.5, 0), (hx*2+1.62, h*.10, hz*2+1.42), GOLD, r=0); continue
            for j in range(k):
                yy0, yy1 = h*j/k, h*(j+1)/k; dx, dz, da = (r.uniform(-.28, .28), r.uniform(-.28, .28), r.uniform(-.018, .018)) if k > 1 else (0, 0, 0)
                P = PAGE if (i+j) % 3 else PAGE2; c = 1-.10*((i*7+j*3) % 5)/5; sh = P.col*c; dark = 1-ink*r.uniform(0, .55)*(r.uniform() < .5+.4*ink)
                b.box((dx, (yy0+yy1)/2, dz), (hx*2, yy1-yy0-(.05 if k > 1 else 0), hz*2), P.but(col=sh*dark), r=0 if b.lo else min(.16, h*.1), rot=ry(da), jit=0 if b.lo else .05)
            if not b.lo and t < .30:                  # はみ出した頁の端
                for _ in range(5):
                    s4 = int(r.integers(4)); e = hz if s4 % 2 == 0 else hx; f = hx if s4 % 2 == 0 else hz
                    with b.at(0, r.uniform(.2, .9)*h, 0, s4*np.pi/2): u = r.uniform(-.7, .7)*f; w = r.uniform(1.2, 3.8); L = r.uniform(.4, 1.6); b.grid([[(u+q*w/2, -.02*0-dd*dd*.25*L, e-.3+(L+.3)*dd) for q in (-1, 0, 1)] for dd in (0, .5, 1)], PAGE, both=True)
            # 墨のしたたり
            if t > .34 and r.uniform() < (.35+.65*t):
                for _ in range(1 if t < .55 else 2 if t < .8 else 3):
                    s4 = int(r.integers(4)); e = hz if s4 % 2 == 0 else hx; f = hx if s4 % 2 == 0 else hz; w = r.uniform(.8, 2.2)*(1+t); L = r.uniform(3, 9)*(.5+t); u = r.uniform(-.75, .75)*f
                    if b.lo and w*L < 13: continue
                    with b.at(0, 0, 0, s4*np.pi/2): b.prism(A([(u-w/2, h*.98), (u-w*.34, h*.3), (u-w*.18, -L*.35), (u-.05, -L), (u+w*.12, -L*.45), (u+w*.30, h*.2), (u+w/2, h*.98)]), e-.4, e+.16, INKP)
    # 頂: ばらけた頁
    for i in range(46):
        t = i/46; a = i*2.0; q = 5+12*t+r.uniform(0, 5); s_ = r.uniform(2.6, 6.4)*(1-.4*t); y = TW_H+12+t*62+r.uniform(-5, 5)
        with b.at(q*np.cos(a), y, q*np.sin(a), r.uniform(0, 6), r.uniform(-1, 1), r.uniform(-1, 1)): sheet(b, s_, s_*1.35, r.uniform(-.9, .9), PAGE, lines=False, n=3)
    # しおり: 朱の長い帯が塔を巻いて垂れる
    m = 130 if not b.lo else 48; P = []; W = []
    for k in range(m+1):
        t = k/m; y = TW_H*.985-t*(TW_H*.80); i = np.clip((y/TW_H)**(1/.93)*n, 0, n-1.01); s0 = tw_slab(i, n); R_ = np.hypot(s0[2], s0[3])*(.985+.03*np.sin(t*23)); a = 2.2+t*13.; nn = A([np.cos(a), 0, np.sin(a)]); tn = A([-np.sin(a), 0, np.cos(a)]); w = 1.7+.7*np.sin(t*9)**2+t*1.1
        P.append(A([s0[0], y, s0[1]])+nn*(R_+.4+max(0, t-.86)**2*620)); W.append((A([0, .92, 0])-tn*.42)*w)
    P, W = A(P), A(W); fl = np.clip(np.linspace(-6, 1.6, m+1), 0, 1); b.grid([P-W, P, P+W], Paint(CLO, '#d8563f', slot=FLAP, var=.03, us=.12), both=True, flap=np.stack([fl]*3), shade=np.stack([np.full(m+1, .92), np.ones(m+1), np.full(m+1, .92)]))
    b.wall(0, 0, 20.5, 16.6, 0, -2, 60)
    tw_gate(b)
def tw_gate(b):
    """紙をひらいた門と、本を積んだ前庭、大階段"""
    r = b.r; yd = 5.6; N = 20 if not b.lo else 5; z0 = 38.; z1 = 55.; low = -1.4; n = 8 if not b.lo else 1; h = (yd+2)/n
    for i in range(n):                                        # 前庭: 厚い本を八段
        e = r.uniform(-.25, .25) if 0 < i < n-1 else .1; C = (PAGE, PAGE2, COVER[i % 5], PAGE2, PAGE)[i % 5] if n > 1 else PAGE2; b.box((r.uniform(-.1, .1), yd-h*(i+.5), 25.6), (22.6+e*2+(.5 if i % 5 == 2 else 0), h*(.95 if n > 1 else 1), 25+e), C, r=0 if b.lo else .07, skip='z-')
    b.floor(0, 27.8, 9.9, 10.3, yd); b.wall(0, 25.6, 11.3, 12.4, 0, -3, yd-.5)
    for i in range(N): dz = (z1-z0)/N; y = yd-(yd-low)*(i+1)/(N+1); b.box((r.uniform(-.14, .14), y-1.2, z0+(i+.5)*dz), (15.5+i*.34*20/N, 2.4, dz+.35), PAGE if i % 2 else PAGE2, r=0 if b.lo else .05, rot=ry(r.uniform(-.012, .012)), skip='y- z-')
    b.floor(0, (z0+z1)/2, 7.6, (z1-z0)/2+.25, yd, low)
    if not b.lo:
        with b.at(0, yd, 0):                                  # 敷かれた頁と、墨で書いた輪
            b.quad((-8.6, .012, 36.9), (8.6, .012, 36.9), (8.6, .012, 23.4), (-8.6, .012, 23.4), PAGE); [put_strokes(b, [Q], .02) for Q in ([(-8.4, 23.6), (8.4, 23.6), (8.4, 23.72), (-8.4, 23.72)], [(-8.4, 36.58), (8.4, 36.58), (8.4, 36.7), (-8.4, 36.7)], [(-8.4, 23.6), (-8.28, 23.6), (-8.28, 36.7), (-8.4, 36.7)], [(8.28, 23.6), (8.4, 23.6), (8.4, 36.7), (8.28, 36.7)])]
            with b.at(0, 0, 30.2): circle(b, 5.6, .10, .02); circle(b, 5.25, .035, .02); ringtext(b, 4.55, .78, .02, 31, skip=0); circle(b, 3.85, .05, .02); [put_strokes(b, [[A([np.cos(q-.05), np.sin(q-.05)])*1.3, A([np.cos(q), np.sin(q)])*3.6, A([np.cos(q+.05), np.sin(q+.05)])*1.3, A([np.cos(q), np.sin(q)])*1.1]], .02) for q in np.arange(8)/8*TAU]
            for q in (-1, 1):                                 # 本を並べた手すり
                z = 24.2
                while z < 37.2:
                    w, hh, d = r.uniform(.42, .95), r.uniform(.95, 1.45), r.uniform(.8, 1.0); t = r.uniform(-.05, .05) if r.uniform() < .8 else .22; C = COVER[r.integers(5)]
                    with b.at(q*10.55, 0, z+w/2, 0, t): b.box((0, hh/2, 0), (d, hh, w*.94), C, r=.04); b.box((-q*.03, hh/2+.012, 0), (d*.92, hh, w*.70), PAGE2, r=0, skip='y-'); [b.box((-q*d/2, hh*k, 0), (.03, .05, w*.95), GOLD, r=0) for k in (.2, .8)]
                    z += w
                b.wall(q*10.55, 30.7, .5, 6.6, 0, yd-1, yd+1.5)
    else: [b.box((q*10.55, yd+.55, 30.7), (.9, 1.1, 13), COVER[0 if q > 0 else 1], r=0) for q in (-1, 1)]
    for q in (-1, 1): b.on((q*9.7, yd, 38.6), tw_lantern, 3.6)
    with b.at(0, yd, 20.3):                                   # ひらいた本のように立つ二枚の頁
        for q in (-1, 1):
            H, W = 15.5, 9.0; m = 9 if not b.lo else 3; prof = [(q*(1.75+W*u), 2.2*np.sin(u*2.6)*(1-u*.2)-.9*u) for u in np.linspace(0, 1, m)]; top = [H*(1-.10*np.sin(u*np.pi)) for u in np.linspace(0, 1, m)]
            for th, P_ in ((0., PAGE), (-.45, PAGE2), (-.95, PAGE)): b.grid([[(x, 0, z+th) for x, z in prof], [(x, h*.5, z+th+.15) for (x, z), h in zip(prof, top)], [(x, h-abs(th)*.8, z+th-.1) for (x, z), h in zip(prof, top)]], P_, both=True)
            if not b.lo:
                for k in range(11):
                    y = 13.2-k*1.0
                    if k == 5: continue
                    u0, u1 = .12, b.u(.55, .93); L = [(q*(1.75+W*u), y, 2.2*np.sin(u*2.6)*(1-u*.2)-.9*u+.16) for u in np.linspace(u0, u1, 7)]; b.grid([[(x, y+.14, z) for x, y, z in L], [(x, y-.14, z) for x, y, z in L]], INKP.dim(1.4), flip=q > 0)
            b.wall(q*6.0, .4, 4.3, 1.0, 0, -1, 15)
        w, h = 3.5, 9.2; P = ogive(w, h, 6); n = len(P); V = np.concatenate([P, np.full((n, 1), -.55)], 1); b.emit(V, np.tile([0, 0, 1.], (n, 1)), P, [(0, i, i+1) for i in range(1, n-1)], INKP.dim(.6))
        Q = ogive(w+.5, h+.35, 6); q = lambda S_, z: np.concatenate([S_, np.full((n, 1), z)], 1); b.grid([q(P, -.6), q(P, .05), q(Q, .05), q(Q, -.6)], GOLD, flip=True, crease=30); b.grid([q(P*[.86, .93], -.50), q(P*[.95, .97], -.50)], Paint(NON, '#c9b0ff', slot=GLOW, em=.8, var=0), flip=True)
        b.light(0, 3.4, 2.2, '#c9b0ff', 1.6, 13, 0, 0); b.wall(0, -.8, 2.2, .5, 0, -1, 12)
    for q in (-1, 1): b.on((q*13.8, -.2, 48.5), quill, 12.5, -q*.16)
def tw_lantern(b, h=3.2, col='#c9b0ff'):
    """墨の細い柱に、紙を折った火袋"""
    b.lathe([(.46, -.4), (.42, .16), (.12, .30), (.07, .6), (.07, h-.7)], INKP, seg=8); b.lathe([(.10, h-.75), (.40, h-.45), (.50, h-.02), (.34, h+.36), (.10, h+.48)], Paint(PAP, col, slot=GLOW, em=.42, var=.03), seg=8, sharp=20); b.lathe([(.14, h+.46), (.08, h+.58), (0, h+.72)], INKP, seg=8); b.light(0, h, 0, col, 1.7, 11, 0, 1); b.post(0, 0, .26, -1, h)
def quill(b, H=11., lean=.1):
    """墨壺に立つ大きな羽根ペン"""
    b.lathe([(2.0, -.6), (2.1, .3), (2.05, 1.6), (1.5, 2.2), (.95, 2.4), (.95, 2.9), (1.2, 3.0), (1.2, 3.25), (.7, 3.25), (.6, 2.6), (0, 2.6)], Paint(MET, '#2b2740', gloss=.9, var=.02), seg=16); b.lathe([(2.12, .7), (2.16, .8), (2.12, .9)], GOLD, seg=16); b.lathe([(.72, 3.05), (0, 3.05)], INKP, seg=10); b.post(0, 0, 2.1, -1, 3.3)
    with b.at(0, 2.6, 0, 0, 0, lean):
        b.tube([(0, 0, 0), (.12, H*.5, 0), (.5, H, 0)], [.17, .13, .05], Paint(BON, '#e9dfca', gloss=.3), seg=6); L = 14 if not b.lo else 4 if b.far else 8
        for q in (-1, 1):
            P = [[(.12*2*t+.02+q*(1.45*np.sin(np.clip(t*1.05, 0, 1)**.7*np.pi)**.8*u+.05*u), H*(.26+.78*t)-u*.9*(1-t), .10*u*np.sin(t*9)) for u in (0, .5, 1)] for t in np.linspace(0, 1, L+1)]; b.grid(P, PAGE.but(col='#c9b7ea' if q > 0 else '#b79adf'), both=True, shade=np.array([[.8, .95, 1.05]]*(L+1)))
@mesh('tw_orbit', lm=900, rays=0, seed=5)
def _(b):
    """塔のまわりを漂う頁(ゆっくり回る)"""
    r = b.r
    for i in range(34):
        a = r.uniform(0, TAU); q = r.uniform(24, 58); s_ = r.uniform(2.2, 5.6)
        with b.at(q*np.cos(a), r.uniform(-34, 34)+12*np.sin(a*2), q*np.sin(a), r.uniform(0, 6), r.uniform(-1.2, 1.2), r.uniform(-1.2, 1.2)): sheet(b, s_, s_*1.35, r.uniform(-1., 1.), PAGE, lines=False, n=2)
@mesh('tw_page', seed=3)
def _(b):
    """地面に刺さった大きな頁の破片"""
    for x, z, a, w, h, t in ((0, 0, .2, 7, 9, .55), (3.4, 1.6, -.5, 5, 6.5, .9)):
        with b.at(x, h*.22, z, a, -t*.6, t*.35): sheet(b, w, h, .9, PAGE, n=7)
    b.wall(1, .4, 2.6, .8, 0, -1, 2.4)
@mesh('tw_books', seed=9)
def _(b):
    """崩れた本の山"""
    r = b.r; y = -.3
    for i in range(6):
        w, d, h = r.uniform(3.4, 5.2), r.uniform(2.6, 3.6), r.uniform(.5, .95)
        with b.at(r.uniform(-.4, .4), y, r.uniform(-.4, .4), r.uniform(-.5, .5), r.uniform(-.03, .03), r.uniform(-.03, .03)): tome(b, w, d, h, COVER[i % 5])
        y += h
    with b.at(3.6, .1, 1.6, .7, 0, -.9): tome(b, 4, 3, .7, COVER[2])
    b.wall(0, 0, 2.2, 1.6, 0, -1, y)
def tome(b, w, d, h, C):
    b.box((0, h*.07, 0), (w, h*.14, d), C, r=.05); b.box((0, h*.93, 0), (w, h*.14, d), C, r=.05); b.box((.06, h/2, 0), (w*.93, h*.74, d*.93), PAGE2, r=0, skip='y- y+'); b.box((-w/2+.05, h/2, 0), (.16, h*.9, d), C.dim(.9), r=.05)
    if not b.lo:
        for z in (-d*.3, d*.3): b.box((-w/2-.03, h/2, z), (.06, h*.92, .12), GOLD, r=0)

# ---------- 大樹 ----------
BARK = Paint(BAR, '#8a7561', var=.05, us=.10); MOSS = '#6f8a4c'
def limb(b, P, r0, r1, seg=10, paint=BARK): n = len(P); P = A(P); t = np.linspace(0, 1, n*3 if not b.lo else n); from_ = np.linspace(0, 1, n); Q = np.stack([np.interp(t, from_, P[:, k]) for k in range(3)], 1); Q[1:-1] = (Q[:-2]+Q[1:-1]*2+Q[2:])/4; Q[1:-1] = (Q[:-2]+Q[1:-1]*2+Q[2:])/4; b.tube(Q, r0+(r1-r0)*t**.8, paint, seg=seg, cap=False); return Q
@mesh('el_tree', lm=150, rays=30, aod=6., seed=21, leaf_lo=True)
def _(b):
    """大樹。幹の半径 6m、高さ 78m。根もとの正面が +z"""
    r = b.r; m, n = (44, 26) if not b.lo else (12, 7); b.ground = 0; b.tiny = 1.5
    ys = np.concatenate([[-3], np.linspace(0, 1, n)**1.25*40]); cx = lambda y: 2.2*np.sin(y*.075); cz = lambda y: -1.6*np.sin(y*.055+.4)+.6; th = np.arange(m)/m*TAU
    def rad(t, y): f = np.exp(-np.maximum(y, 0)/4.2); return (4.5-.030*y+4.0*np.exp(-np.maximum(y, 0)/2.9))*(1+(.06+.20*f)*np.cos(7*t+.6*np.sin(y*.1)+y*.03)+.05*np.cos(11*t+y*.09)+.04*np.sin(3*t-y*.06))
    P = [[(cx(y)+rad(t, y)*np.cos(t), y, cz(y)+rad(t, y)*np.sin(t)) for t in th] for y in ys]; g = A(P); moss = np.clip(1-ys/11, 0, 1)[:, None]*.75*np.clip(.6+.5*np.cos(5*th[None]+ys[:, None]*.4), 0, 1); col = hexc(MOSS)/BARK.col; sh = 1+(col-1)*moss[..., None]; cr = np.array([[1-.35*np.clip(np.cos(7*t+.6*np.sin(y*.1)+y*.03+np.pi), 0, 1)**2*np.exp(-max(y, 0)/12) for t in th] for y in ys]); b.grid(g, BARK, closed=True, flip=True, shade=sh*cr[..., None], uv=np.stack([np.tile(np.arange(m+1)/m*4, (len(ys), 1)), np.tile(ys[:, None]*.10, (1, m+1))], -1), raw=True) if False else b.grid(g, BARK, closed=True, flip=True, shade=sh*cr[..., None])
    for y0, y1, rr in ((-3, 5, 6.6), (5, 40, 4.4)): b.post(cx(y0+2), cz(y0+2), rr, y0, y1)
    # 根
    for i in range(9 if not b.lo else 6):
        a = i/9*TAU+.35+r.uniform(-.12, .12)
        if abs((a-np.pi/2+np.pi) % TAU-np.pi) < .30: a += .45
        L = r.uniform(9, 17); P = [(np.cos(a+.35*np.sin(t*4+i))*(4.6+L*t), 2.6*(1-t)**2.2+.55*np.sin(t*7+i)*(1-t)-.7*t, np.sin(a+.35*np.sin(t*4+i))*(4.6+L*t)) for t in np.linspace(0, 1, 6)]; limb(b, P, 1.5, .28, 8, BARK.but(col=BARK.col*.6+hexc(MOSS)*.4))
        for k in (1, 2, 3): p = P[k]; q = P[k+1]; b.wall((p[0]+q[0])/2, (p[2]+q[2])/2, np.hypot(q[0]-p[0], q[2]-p[2])/2, .9-.18*k, -np.arctan2(q[2]-p[2], q[0]-p[0]), -2, max(p[1], q[1])+.7) if max(p[1], q[1]) > .1 else None
    # 枝
    top = A([cx(38), 37, cz(38)]); C = []; limbs = [(.4, 31, 57, 2.4), (1.6, 29, 50, 2.2), (2.7, 33, 60, 2.5), (3.8, 30, 49, 2.1), (4.9, 31, 56, 2.3), (5.7, 17, 71, 2.6), (.2, 6, 75, 2.5), (2.2, 15, 70, 2.2)]
    for i, (a, q, y, r0) in enumerate(limbs):
        d = A([np.cos(a), 0, np.sin(a)]); s0 = top+[0, -9+i*1.2, 0]+d*1.4; e = top*[1, 0, 1]+d*q+[0, y, 0]; mid = (s0+e)/2+d*q*.16+[0, -3.5, 0]; Q = limb(b, [s0, s0*.6+mid*.4+[0, -.6, 0], mid, mid*.4+e*.6+[0, .6, 0], e], r0, .5, 9); C.append((e+[0, 3, 0], 11.5 if q > 10 else 12.5))
        for s2, f in ((-1, .55), (1, .72)):
            p = Q[int(f*(len(Q)-1))]; a2 = a+s2*.75; e2 = p+A([np.cos(a2), 0, np.sin(a2)])*q*.52+[0, 7+3*s2, 0]; limb(b, [p, (p+e2)/2+[0, -1.2, 0], e2], r0*.48, .3, 6); C.append((e2+[0, 1.5, 0], 9.))
    C += [(A([4, 66, -3]), 11.5), (A([-6, 62, 6]), 10.), (A([2, 56, 12]), 9.), (A([-10, 54, -8]), 9.), (A([12, 58, -10]), 9.5)]
    # 葉: 枝先ごとの丸い群れ
    cen = A([0, 50, 0]); gr = ['#7fa04a', '#6d9244', '#5d8440', '#93ac52', '#4f7a3f']
    for i, (c, R) in enumerate(C):
        k = int((150 if not b.lo else 21)*(R/9)**2); sz = 4.4 if not b.lo else 10.0; base = hexc(gr[i % 5])
        if b.lo or True: b.ball(tuple(c+[0, -.6, 0]), (R*.80, R*.54, R*.80), Paint(GRS, '#3f6236', var=.04, us=.2), sub=2 if not b.lo else 1, rough=.16)
        for j in range(k):
            y = 1-(j+.5)/k*1.62; q = np.sqrt(max(0, 1-y*y)); a = j*2.39996+i; d = A([q*np.cos(a), y, q*np.sin(a)]); s_ = 1+.13*np.sin(a*3+y*5); p = c+d*[R*s_, R*.70*s_, R*s_]*r.uniform(.86, 1.04); nn = unit(d*1.0+unit(p-cen)*.7+[0, .45, 0]); ao = float(np.clip(.52+.42*d[1]+.14*unit(p-cen)[1], .22, 1)); b.card(p, unit(nn+r.normal(0, .22, 3)), sz*r.uniform(.8, 1.2), sz*r.uniform(.8, 1.2), 0, base*r.uniform(.88, 1.14)*(1.0+.18*d[1]), roll=r.uniform(0, 6), ao=ao, sway=.6)
        if not b.lo:                                    # 垂れ枝と吊り灯籠
            for j in range(9): a = j/9*TAU+i; q = R*r.uniform(.45, .85); p = c+[q*np.cos(a), -R*.45, q*np.sin(a)]; L = r.uniform(5, 9); b.card(p, (np.cos(a), .1, np.sin(a)), 3.4, L, 5, base*.92, anchor=1., ao=.62, sway=1.)
    for i in range(22):
        c, R = C[(i*5) % len(C)]; a = i*2.4; p = c+[R*.6*np.cos(a), -R*.5, R*.6*np.sin(a)]; L = 5+(i*7 % 9); b.tube([p, p-[0, L, 0]], .03, ROPE, seg=3, cap=False) if not b.lo else None; b.ball(tuple(p-[0, L+.5, 0]), (.55, .70, .55) if not b.lo else (.8, .9, .8), Paint(NON, '#ffcf7a', slot=NIGHT, em=1., var=0), sub=1)

# ---------- 灯台 ----------
@mesh('pt_light', low=-1.3, pal={1: '#f6f1e6', 2: '#c9705c', 4: '#c9553d'}, lm=130, rays=40, aod=3.)
def _(b):
    """灯台。高さ 31m。戸口は +z"""
    W = Paint(PLA, '#f6f1e6', slot=1, var=.02, us=.4, dirt=.3); V = Paint(PLA, '#c9553d', slot=2, var=.02, us=.4); T = Paint(ROC, '#cfc6b6', var=.05, us=.6)
    b.tiny = .6; b.lathe([(5.4, -4), (5.4, .5), (5.1, .7), (4.5, .7)], T.but(surf=STN, us=.4), seg=24, sharp=30, losg=10); b.lathe([(4.5, .68), (0, .68)], T, seg=24, losg=10); b.floor(0, 0, 3.8, 3.8, .7); b.floor(0, 0, 3.8, 3.8, .7, a=np.pi/4)
    rr = lambda y: 3.45-1.25*(y/21.5)**.8
    for k, (y0, y1, P) in enumerate(((.7, 6.2, W), (6.2, 9.4, V), (9.4, 14.6, W), (14.6, 17.4, V), (17.4, 21.6, W))): b.lathe([(rr(y), y) for y in np.linspace(y0, y1, 3)], P, seg=24, sharp=60, losg=10)
    b.lathe([(rr(.7)+.12, .7), (rr(.7)+.22, 1.3), (rr(1.4), 1.5)], T, seg=24, losg=10); b.post(0, 0, 3.6, -2, 22)
    # 回廊
    b.lathe([(rr(20.6), 20.4), (2.7, 21.1), (3.3, 21.5), (3.35, 21.8), (0, 21.8)], T, seg=24, losg=10, sharp=30)
    for i in range(12 if not b.lo else 0): t = i/12*TAU; b.beam((2.35*np.cos(t), 20.3, 2.35*np.sin(t)), (3.05*np.cos(t), 21.4, 3.05*np.sin(t)), .16, .22, T, r=.02); b.tube([(3.2*np.cos(t), 21.8, 3.2*np.sin(t)), (3.2*np.cos(t), 22.9, 3.2*np.sin(t))], .035, IRON, seg=4)
    for y in (22.35, 22.9): b.tube([(3.2*np.cos(t), y, 3.2*np.sin(t)) for t in np.arange(24)/24*TAU], .04, IRON, seg=4, closed=True) if not b.lo else None
    # 灯室
    b.lathe([(1.75, 21.8), (1.8, 22.5), (1.7, 22.6)], W, seg=12, losg=8); b.lathe([(1.62, 22.6), (1.62, 25.2)], Paint(NON, '#ffe2a0', slot=NIGHT, em=1., var=0), seg=12, sharp=20, losg=8); b.lathe([(.5, 22.6), (.62, 23.8), (.5, 25.)], Paint(NON, '#fff0c0', slot=GLOW, em=.35, var=0), seg=10)
    for i in range(12 if not b.lo else 6): t = i/(12 if not b.lo else 6)*TAU; b.beam((1.68*np.cos(t), 22.6, 1.68*np.sin(t)), (1.68*np.cos(t), 25.2, 1.68*np.sin(t)), .09, .09, IRON, r=0)
    b.lathe([(2.2, 25.1), (2.25, 25.3), (1.9, 26.0), (1.2, 27.0), (.35, 27.7), (.2, 28.2), (.32, 28.5), (.1, 29.0), (.03, 30.6)], V, seg=16, losg=8); b.on((0, 30.2, 0, .9), 'icon', 'fish', 1.5, GOLD); b.light(0, 23.8, 0, '#ffdf9a', 3., 26)
    # 戸と窓
    with b.at(0, .7, rr(1.2)-.12): b.door(0, 1.1, 2.3, paint=Paint(WOOD, '#4a6c86', us=1.4), arch=True, stone=T)
    for a, y in ((20, 5.0), (-50, 8.4), (70, 11.6), (-10, 13.4), (140, 7.5), (-120, 12), (30, 18.6), (-140, 18)): t = np.radians(a); b.on((rr(y+.5)*np.sin(t), y, rr(y+.5)*np.cos(t), t), lambda b: lancet(b, 0, 0, .62, 1.3, T, proud=.12))
@mesh('shaft_beam', rays=0, lm=900)
def _(b):
    """灯台の光(夜だけ)"""
    P = Paint(NON, '#ffe6ae', slot=SHAFT, var=0)
    for q in (1, -1):
        k = 10; G_ = [[(x*q, h*np.sin(t), h*2.0*np.cos(t)) for t in np.arange(k+1)/k*TAU] for x, h in ((1.8, .7), (20, 1.7), (48, 3.0), (80, 4.6))]; b.grid(G_, P, both=False, raw=True, uv=[[(i/k*3, x/40) for i in range(k+1)] for x in (1.8, 20, 48, 80)], N=[[(0, np.sin(t), np.cos(t)) for t in np.arange(k+1)/k*TAU]]*4)
    b.fade = lambda P: np.clip(1-np.abs(P[:, 0])/80, 0, 1)**1.3*.55
