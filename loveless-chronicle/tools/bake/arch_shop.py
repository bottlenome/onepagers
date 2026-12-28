"""店先: 壁にあけた売り場、売り台、棚、品物(瓶・本・剣・盾・鎧・弓・布・パン…)"""
from arch_props import *

GLASSC = ['#4f8f86', '#b8574a', '#6c68b0', '#c99a3f', '#5d8a4a', '#8fb3c9']
def bottle(b, h=.24, col='#4f8f86', fat=1.):
    r = h*.26*fat; g = Paint(NON, col, gloss=.95, var=.12); b.lathe([(r*.88, 0), (r, h*.42), (r*.36, h*.68), (r*.40, h*.93), (0, h*.94)], g, seg=6, sharp=70); b.lathe([(r*.30, h*.92), (0, h*1.05)], OAK, seg=4)
def jar(b, h=.20, col='#c9a27a'): r = h*.42; b.lathe([(r*.7, 0), (r, h*.45), (r*.74, h*.88), (r*.82, h*.95), (0, h*.96)], Paint(PLA, col, gloss=.35, us=1.5), seg=6, sharp=70)
def bread(b, k=1.): b.ball((0, .05*k, 0), (.13*k, .065*k, .075*k), BREAD, sub=1, rough=.05)
def bookup(b, n=5, h=.24):
    x = 0
    for i in range(n): t = b.u(.03, .055); hh = h*b.u(.8, 1.05); b.box((x+t/2, hh/2, 0), (t-.002, hh, .16), Paint(LEA, b.pick(['#7b3a34', '#35507a', '#5b6b3f', '#6a4a7a', '#8a6a3a', '#3f5a5a']), var=.1, us=2), r=.005); x += t
    return x
def cloths(b, n=3):
    y = 0
    for i in range(n): b.box((0, y+.03, 0), (.34*b.u(.9, 1.05), .055, .24), Paint(CLO, b.pick(['#a85c4a', '#35507a', '#c99a3f', '#5b7a5a', '#8a6a9a', '#e4d6b8']), var=.08), r=.014, rot=ry(b.u(-.1, .1))); y += .056
STEEL = Paint(MET, '#aab0bc', gloss=.85, var=.05); BRONZE = Paint(MET, '#a9793f', gloss=.7, var=.06)
def sword(b, L=.95, w=.06, hilt=GOLD, steel=STEEL):
    """切っ先を下に向けて立つ剣(原点は切っ先)"""
    b.prism([(0, 0), (w/2, .10), (w/2, L*.74), (-w/2, L*.74), (-w/2, .10)], -.008, .008, steel, r=.006, back=True); b.box((0, L*.755, 0), (w*4.0, .035, .045), hilt, r=.01); b.tube([(0, L*.76, 0), (0, L*.96, 0)], .017, Paint(LEA, '#4a3428', us=3), seg=6); b.ball((0, L*.985, 0), .032, hilt, sub=1)
def axe(b, L=.9): b.tube([(0, 0, 0), (0, L, 0)], .018, OAK, seg=5); b.prism([(.0, -.08), (.12, -.17), (.20, -.10), (.22, .02), (.19, .12), (.11, .17), (.0, .07)], -.012, .012, STEEL, r=.01, back=True) if False else None; b.on((0, L-.14, 0), 'prism', [(.0, -.07), (.12, -.16), (.19, -.09), (.21, .02), (.18, .11), (.11, .16), (.0, .06)], -.012, .012, STEEL, r=.010, back=True)
def spear(b, L=2.): b.tube([(0, 0, 0), (0, L-.2, 0)], .017, OAK, seg=5); b.on((0, L-.24, 0), 'prism', [(-.02, 0), (.02, 0), (.05, .08), (0, .28), (-.05, .08)], -.009, .009, STEEL, r=.006, back=True)
def shield(b, s=.62, face='#35507a', icon='star', round_=False):
    """正面 +z、中心が原点"""
    if round_: b.prism(circ(.5*s, 16), -.02, .02, Paint(WOOD, face, var=.06, us=1.6), r=.012, back=True); b.lathe([(s*.47, -.01), (s*.52, .0), (s*.52, .03), (s*.47, .035)], IRON, seg=16) if False else b.tube([(s*.49*np.cos(t), s*.49*np.sin(t), .01) for t in np.arange(16)/16*TAU], .022, IRON, seg=5, closed=True); b.ball((0, 0, .03), (s*.13, s*.13, .05), BRASS, sub=1)
    else: P = A(ICON['shield'][0])*s*1.12; b.prism(P, -.02, .012, IRON, r=.01, back=True); b.prism(P*.88, .01, .035, Paint(WOOD, face, var=.06, us=1.6), r=.014); b.on((0, .02, .035), 'icon', icon, s*.44, GOLD, .014)
circ = lambda r, n: [(r*np.cos(t), r*np.sin(t)) for t in np.arange(n)/n*TAU]
def bow(b, L=1.25, col='#8a5a34'):
    """縦に掛けた弓。中心が原点"""
    P = [(.24*(1-(t*2-1)**2)**1.0-.02*np.cos((t*2-1)*np.pi), (t-.5)*L, 0) for t in np.linspace(0, 1, 9)]; b.tube(P, [.010, .015, .018, .020, .024, .020, .018, .015, .010], Paint(WOOD, col, us=2), seg=6); b.tube([P[0], P[-1]], .004, CREAM, seg=3, cap=False)
def armor(b, col='#8d95a6', trim=GOLD, helm=True, cloth='#35507a'):
    """木の台に着せた胴よろい"""
    m = Paint(MET, col, gloss=.7, var=.05); b.tube([(0, 0, 0), (0, 1.55, 0)], .035, OAK, seg=6); b.box((0, .03, 0), (.55, .06, .12), OAK, r=.014); b.box((0, .03, 0), (.12, .06, .55), OAK, r=.014); b.lathe([(.18, .84), (.165, .98), (.20, 1.16), (.225, 1.32), (.17, 1.45), (.075, 1.49)], m, seg=12, sq=.72, sharp=50); b.lathe([(.26, .62), (.245, .70), (.185, .86)], Paint(CLO, cloth), seg=12, sq=.78); b.lathe([(.188, .86), (.196, .89), (.182, .92)], Paint(LEA, '#5a3f30'), seg=12, sq=.76)
    for q in (-1, 1): b.ball((q*.255, 1.38, 0), (.10, .085, .105), m, sub=1); b.tube([(q*.20, 1.30, .10), (q*.02, 1.10, .16)], .012, trim, seg=4)
    if helm: b.lathe([(.115, 1.56), (.125, 1.66), (.115, 1.77), (.07, 1.85), (0, 1.88)], m, seg=10, sharp=60); b.box((0, 1.67, .115), (.17, .03, .03), INK, r=.004); b.box((0, 1.75, .09), (.03, .20, .06), trim, r=.008)
def niche(b, x0, x1, y0, y1, dep=2.0, wall=WALL, floor=None, back=None):
    """壁の穴の奥の部屋(正面 z=0 から -dep)"""
    w = wall.dim(.86); fl = floor or PLANK
    if b.lo: b.quad((x0, y0, -.35), (x1, y0, -.35), (x1, y1, -.35), (x0, y1, -.35), wall.dim(.42), var=0); return
    b.quad((x0, y0, -dep), (x1, y0, -dep), (x1, y1, -dep), (x0, y1, -dep), back or w, n=(3, 2)); b.quad((x0, y0, 0), (x0, y0, -dep), (x0, y1, -dep), (x0, y1, 0), w, n=(2, 2)); b.quad((x1, y0, -dep), (x1, y0, 0), (x1, y1, 0), (x1, y1, -dep), w, n=(2, 2)); b.quad((x0, y0, 0), (x1, y0, 0), (x1, y0, -dep), (x0, y0, -dep), fl, n=(3, 2)); b.quad((x0, y1, -dep), (x1, y1, -dep), (x1, y1, 0), (x0, y1, 0), TIMB.dim(.7), n=(3, 2))
    for i in range(int((x1-x0)/.7)+1): X = lerp(x0+.06, x1-.06, i/max(1, int((x1-x0)/.7))); b.box((X, y1-.07, -dep/2), (.11, .14, dep), TIMB, r=.014, skip='y+ z+ z-')
def counter(b, x0, x1, y, z=.08, h=.95, d=.55, cloth=None, front='plank', paint=TIMB, solid=True):
    """売り台。上面の高さは y+h"""
    w = x1-x0; c = (x0+x1)/2; b.box((c, y+h-.035, z), (w+.12, .07, d+.10), paint, r=.018, grain='x')
    if b.lo: b.box((c, y+h/2-.04, z), (w, h-.07, d-.04), paint.dim(.9), r=0); return
    n = max(3, int(w/.26)); b.box((c, y+h/2-.05, z-.04), (w, h-.10, d-.14), paint.dim(.6), r=0, skip='y+ y-')
    for i in range(n): b.box((x0+w*(i+.5)/n, y+h/2-.03, z+d/2-.05), (w/n-.012, h-.08, .04), paint.but(col=paint.col*1.12), r=.010, jit=.004, grain='y')
    for yy in (.12, h-.16): b.box((c, y+yy, z+d/2-.015), (w+.02, .10, .045), paint, r=.012, grain='x')
    if cloth is not None:
        k = 6; P = [[(lerp(x0+.02, x1-.02, i/(k*2)), y+h+.004, z-d*.5), ] for i in range(k*2+1)]; P = np.stack([[(lerp(x0+.04, x1-.04, i/(k*2)), y+h+.006, z-d*.45) for i in range(k*2+1)], [(lerp(x0+.04, x1-.04, i/(k*2)), y+h+.008, z+d*.5+.06) for i in range(k*2+1)], [(lerp(x0+.04, x1-.04, i/(k*2)), y+h-.16-.10*(i % 2), z+d*.5+.085) for i in range(k*2+1)]]); b.grid(P, cloth, flip=True, both=True)
    if solid: b.wall(c, z, w/2+.05, d/2+.03, 0, y-1.2, y+h)
def shelf(b, x0, x1, y, z, d=.30, fill=None, gap=.30, paint=TIMB, br=True):
    """壁の棚板。fill(b,i) を品物ごとに呼ぶ"""
    b.box(((x0+x1)/2, y-.02, z), (x1-x0, .04, d), paint, r=.008, grain='x')
    if b.lo: return
    if br:
        for x in (x0+.12, x1-.12): b.beam((x, y-.26, z-d/2+.02), (x, y-.04, z+d*.3), .04, .04, paint, r=.006)
    if fill:
        n = max(1, int((x1-x0-.1)/gap))
        for i in range(n):
            if b.u() < .08: continue
            with b.at(x0+.05+(x1-x0-.1)*(i+.5)/n+b.u(-.03, .03), y, z+b.u(-.03, .03), b.u(-.3, .3)): fill(b, i)
def g_potion(b, i): bottle(b, b.u(.18, .27), b.pick(GLASSC), b.u(.85, 1.3))
def g_jar(b, i): jar(b, b.u(.16, .24), b.pick(['#c9a27a', '#8fa3a8', '#b9694a', '#d9c9a8']))
def g_mix(b, i): (g_potion if i % 3 == 0 else g_jar if i % 3 == 1 else (lambda b, i: books(b, 3, .2)))(b, i)
def g_book(b, i): bookup(b, 5)
def g_cloth(b, i): cloths(b, 3)
def g_bread(b, i): bread(b, b.u(.9, 1.2))
def g_helm(b, i): m = Paint(MET, b.pick(['#8d95a6', '#a9793f', '#6f7686']), gloss=.7); b.lathe([(.12, 0), (.13, .10), (.12, .20), (.07, .28), (0, .31)], m, seg=9, sharp=60); b.box((0, .11, .12), (.17, .028, .03), INK, r=.003)
SHELF = dict(potion=(g_potion, .19), jar=(g_jar, .26), mix=(g_mix, .27), book=(g_book, .30), cloth=(g_cloth, .42), bread=(g_bread, .30), helm=(g_helm, .38))
def solidbox(b, W, D, y1, x0, x1, dep, y0=-1.2, zc=0.):
    """売り場(x0..x1、奥行 dep)を残して建物を固める"""
    f = zc+D/2
    if x0+W/2 > .05: b.wall((-W/2+x0)/2, zc, (x0+W/2)/2, D/2, 0, y0, y1)
    if W/2-x1 > .05: b.wall((x1+W/2)/2, zc, (W/2-x1)/2, D/2, 0, y0, y1)
    b.wall((x0+x1)/2, zc-dep/2, (x1-x0)/2, (D-dep)/2, 0, y0, y1)
def stall(b, x0, x1, y, h, dep=1.95, goods=('potion', 'jar', 'mix'), cloth=None, wall=WALL, front=(), hang=None, light=True, counterh=None, marks=True, zc=.10, cz=1.15, floor=None, porch=False, at=None):
    """売り場ひとそろい(壁面 z=0)。店の人は奥、客は通り側。印 keep / cust(まんなかに柱が立つ店では at で x をずらす)。
    客が通りに立つ店では、店の人も通りと同じ高さに立ち、売り台の上面を 1.08m にそろえる。porch: 客も店の床と同じ高さの縁側に立つ"""
    counterh = (.95 if porch or y < .13 else 1.08-y) if counterh is None else counterh
    niche(b, x0, x1, y, y+h, dep, wall, floor=floor); counter(b, x0+.02, x1-.02, y, zc, counterh, cloth=cloth); w = x1-x0; c = (x0+x1)/2
    if not b.lo:
        for j, g in enumerate(goods):
            yy = y+.62+j*.52
            if yy > y+h-.30: break
            f, gp = SHELF[g]; shelf(b, x0+.10, x1-.10, yy, -dep+.17, .30, f, gp)
        t = y+counterh+.006
        for i, g in enumerate(front):
            X = lerp(x0+.22, x1-.22, (i+.5)/len(front))
            with b.at(X, t, zc+.05): g(b)
        if hang: hang(b, x0, x1, y+h, dep)
        if light: b.lantern(c-w*.28, y+h-.42, -.35, arm=0, post=True, k=1.8, rng=7, size=1.05); b.tube([(c-w*.28, y+h, -.35), (c-w*.28, y+h-.22, -.35)], .010, IRON, seg=3)
    if porch: b.floor(c, -.72, w/2, .62, y)
    if marks: m = c if at is None else at; b.mark('keep', m, y if porch else 0, -.72, 0); b.mark('cust', m, 0, cz, np.pi)
def tray(cols, w=.42, d=.36):
    def f(b): crate(b, w, .12, d, open=True, fill=None); heap(b, w-.08, d-.08, .10, cols, r=.045, layers=1)
    return f
def rack(b, w=1.6, kind='sword', n=6, paint=TIMB):
    """立てかけた武器の台(壁ぎわ)"""
    for y, z in ((.28, .12), (.80, .02)): b.box((0, y, z), (w, .07, .08), paint, r=.012, grain='x')
    for x in (-1, 1): b.box((x*(w/2-.03), .45, .05), (.07, .9, .10), paint, r=.014)
    b.box((0, .04, .12), (w, .06, .22), paint, r=.012, grain='x')
    if b.lo: return
    for i in range(n):
        x = lerp(-w/2+.14, w/2-.14, i/max(1, n-1)); k = kind if isinstance(kind, str) else kind[i % len(kind)]
        with b.at(x, .07, .14, b.u(-.15, .15), -.13): {'sword': lambda: sword(b, b.u(.85, 1.1), b.u(.05, .085), b.pick([GOLD, BRONZE, IRON])), 'axe': lambda: axe(b, .95), 'spear': lambda: spear(b, 1.9), 'staff': lambda: (b.tube([(0, 0, 0), (.02, .7, 0), (0, 1.4, 0)], [.016, .02, .022], OAK, seg=6), b.ball((0, 1.46, 0), .055, Paint(NON, b.pick(['#8fd0e8', '#c9b0ff', '#e8b0a0']), slot=GLOW, em=.35, gloss=.9), sub=1))}[k]()
    b.wall(0, .08, w/2, .16, 0, 0, .95)
