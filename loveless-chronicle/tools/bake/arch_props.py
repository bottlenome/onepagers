"""小道具: 樽・木箱・荷車・卓・腰かけ・灯籠・井戸・柵・道しるべ・市場の品…"""
from arch_house import *
from arch_site import mesh

BREAD = Paint(PLA, '#c98f4e', var=.10, us=1.5); RED = '#d8563f'
FRUIT = ['#c8452f', '#d9822f', '#8fae3f', '#e0b23c', '#7a3f6a']

def barrel(b, r=.30, h=.85, paint=OAK, lid=True, hoops=3, seg=12, water=False):
    pr = [(r*.80, 0), (r*.95, h*.2), (r, h*.5), (r*.95, h*.8), (r*.82, h)]; b.lathe(pr, paint.but(us=1.6), seg=seg)
    if b.lo: b.lathe([(r*.82, h), (0, h)], paint, seg=seg); return
    for y in (np.array([.09, .30, .72, .92]) if hoops > 2 else np.array([.14, .86]))*h: q = np.interp(y, [p[1] for p in pr], [p[0] for p in pr]); b.lathe([(q+.004, y-.028), (q+.016, y-.022), (q+.016, y+.022), (q+.004, y+.028)], IRON, seg=seg, sharp=60)
    if lid: b.lathe([(r*.82, h), (r*.74, h), (r*.72, h-.045), (0, h-.045)], paint.but(us=2.4), seg=seg)
    if water: b.lathe([(r*.74, h-.10), (0, h-.10)], Paint(NON, '#4f7f86', slot=WATER, var=0), seg=seg)
def crate(b, s=.62, h=.52, d=None, open=False, paint=PLANK, fill=None):
    d = d or s; b.box((0, h/2, 0), (s-.05, h-.03, d-.05), paint, r=.006, skip='y-' + (' y+' if open else ''), grain='x')
    if b.lo: return
    for x in (-1, 1):
        for z in (-1, 1): b.box((x*(s/2-.03), h/2, z*(d/2-.03)), (.07, h, .07), paint.dim(.86), r=.012, jit=.004)
    for y in (.05, h-.05):
        for z in (-1, 1): b.box((0, y, z*(d/2-.012)), (s-.02, .085, .035), paint.dim(.94), r=.01, grain='x')
        for x in (-1, 1): b.box((x*(s/2-.012), y, 0), (.035, .085, d-.02), paint.dim(.94), r=.01, grain='z')
    if not open:
        for z in (-1, 1): b.beam((-s/2+.07, .10, z*(d/2-.012)), (s/2-.07, h-.10, z*(d/2-.012)), .07, .03, paint.dim(.9), r=.008, up=(0, 0, 1))
    elif fill: heap(b, s-.12, d-.12, h-.10, fill)
def heap(b, w, d, y, cols, r=.075, n=None, layers=2):
    """丸い品物を盛る"""
    cols = cols if isinstance(cols, (list, tuple)) else [cols]; b.box((0, y-.03, 0), (w, .06, d), Paint(NON, cols[0]).dim(.45), r=0, skip='y-')
    for l in range(layers if not b.lo else 1):
        k = 1-l*.28; nx = max(1, int(w*k/(r*2))); nz = max(1, int(d*k/(r*2)))
        for i in range(nx):
            for j in range(nz): b.ball(((i+.5-nx/2)*r*2.02+b.u(-.01, .01), y+r*.55+l*r*1.25, (j+.5-nz/2)*r*2.02+b.u(-.01, .01)), r*b.u(.88, 1.08), Paint(PLA, b.pick(cols), gloss=.35, var=.10, us=.8), sub=1 if r > .05 else 0)
def sack(b, r=.24, h=.52, col='#b9a27c', lean=0.):
    p = Paint(CLO, col, var=.07); b.lathe([(r*.72, 0), (r*1.0, h*.14), (r*1.06, h*.40), (r*.90, h*.68), (r*.42, h*.84), (r*.34, h*.88)], p, seg=9, sharp=80); b.lathe([(r*.34, h*.88), (r*.62, h*1.02), (r*.50, h*1.03), (r*.1, h*.94)], p, seg=9, sharp=80); b.lathe([(r*.37, h*.83), (r*.40, h*.86), (r*.37, h*.89)], ROPE, seg=8, sharp=80)
def pot(b, r=.20, h=.36, paint=CLAY, plant=None, seg=10):
    b.lathe([(r*.55, 0), (r*.92, h*.36), (r*1.0, h*.62), (r*.86, h*.86), (r*1.02, h*.93), (r*1.02, h), (r*.84, h), (r*.80, h*.88), (0, h*.88)], paint, seg=seg, sharp=50)
    if plant: b.bush(0, h+r*.35, 0, r*1.35, flower=plant, n=9)
def bench(b, w=1.5, d=.40, h=.42, back=False, paint=TIMB):
    for z in (-1, 1): b.box((0, h-.035, z*d*.26), (w, .065, d*.47), paint, r=.014, jit=.005, grain='x')
    for x in (-1, 1): b.box((x*(w/2-.17), h/2-.05, 0), (.10, h-.02, d*.86), paint, r=.018, top=(1, .8), skip='y+')
    if not b.lo: b.box((0, h*.42, 0), (w-.4, .07, .06), paint, r=.012, grain='x')
    if back:
        for y in (h+.26, h+.44): b.box((0, y, -d/2+.02), (w, .13, .035), paint, r=.012, rot=rx(-.14), grain='x', jit=.004)
        for x in (-1, 1): b.beam((x*(w/2-.20), h-.08, -d/2+.05), (x*(w/2-.20), h+.54, -d/2-.03), .06, .07, paint, r=.012)
def rx(a): c, s = np.cos(a), np.sin(a); return np.array([[1, 0, 0], [0, c, -s], [0, s, c]])
def ry(a): c, s = np.cos(a), np.sin(a); return np.array([[c, 0, s], [0, 1, 0], [-s, 0, c]])
def rz(a): c, s = np.cos(a), np.sin(a); return np.array([[c, -s, 0], [s, c, 0], [0, 0, 1]])
def table(b, w=1.4, d=.8, h=.74, paint=TIMB, round_=False, cloth=None):
    if round_: b.lathe([(w/2-.02, h-.07), (w/2, h-.05), (w/2, h-.01), (w/2-.015, h), (0, h)], paint.but(us=1.4), seg=14); b.lathe([(.26, 0), (.24, .06), (.07, .12), (.06, h-.2), (.16, h-.07)], paint, seg=8)
    else:
        n = max(2, int(d/.24));
        for i in range(n): b.box((0, h-.03, (i+.5)*d/n-d/2), (w, .06, d/n-.01), paint, r=.012, jit=.004, grain='x')
        for x in (-1, 1): b.beam((x*(w/2-.18), 0, -d*.42), (x*(w/2-.18), h-.05, d*.30), .08, .09, paint, r=.014, up=(1, 0, 0)); b.beam((x*(w/2-.18), 0, d*.42), (x*(w/2-.18), h-.05, -d*.30), .08, .09, paint, r=.014, up=(1, 0, 0))
        b.box((0, h*.45, 0), (w-.4, .07, .07), paint, r=.012, grain='x', skip='x- x+')
    if cloth is not None: q = w/2+.02 if round_ else w/2; b.box((0, h+.004, 0), (w*.42, .012, d*1.02 if not round_ else w*1.01), cloth, r=.003)
def mug(b, col='#8b5f3f'): b.lathe([(.045, 0), (.05, .01), (.047, .11), (.040, .11), (.038, .02), (0, .02)], Paint(WOOD, col, us=2), seg=8); b.tube([(.045, .09, 0), (.085, .085, 0), (.085, .035, 0), (.046, .025, 0)], .009, IRON, seg=4, cap=False)
def plate(b, food=None):
    b.lathe([(.05, 0), (.115, .018), (.12, .024), (.10, .020), (0, .012)], Paint(PLA, '#e9dfca', gloss=.4), seg=12)
    if food: b.ball((0, .05, 0), (.065, .045, .05), Paint(PLA, food, us=1.5), sub=1, rough=.15)
def candle(b, h=.14, light=True): b.lathe([(.028, 0), (.026, h), (0, h)], Paint(NON, '#f1e6cc'), seg=6); b.lathe([(0, h), (.014, h+.025), (.0, h+.075)], FLAME, seg=5); light and b.light(0, h+.1, 0, '#ffb765', .7, 4.5, 1, 1)
def books(b, n=4, w=.24):
    y = 0
    for i in range(n): t = b.u(.035, .06); b.box((b.u(-.01, .01), y+t/2, 0), (w*b.u(.85, 1), t, w*.72), Paint(LEA, b.pick(['#7b3a34', '#35507a', '#5b6b3f', '#6a4a7a', '#8a6a3a']), var=.1, us=2), r=.006, rot=ry(b.u(-.25, .25))); y += t
def lamppost(b, h=2.9, paint=TIMB, arm=.55, both=False, wood=True):
    if wood: b.box((0, h/2-.3, 0), (.16, h+.6, .16), paint, r=.03, jit=.02, top=(.8, .8), skip='y-'); b.box((0, .12, 0), (.34, .5, .34), STONE, r=.05, jit=.02)
    for q in (1, -1) if both else (1,):
        with b.at(yaw=0 if q > 0 else np.pi): b.beam((0, h-.22, 0), (0, h-.10, arm), .07, .08, paint, r=.014); b.beam((0, h-.68, .04), (0, h-.18, arm*.62), .05, .06, paint, r=.012, bend=-.05); b.tube([(0, h-.16, arm-.05), (0, h-.30, arm-.05)], .010, IRON, seg=3); b.lantern(0, h-.52, 0, arm=arm-.05, post=True, k=2.2, rng=11, size=1.25)
    b.post(0, 0, .14, -.5, h)
def fence(b, L=3., h=1.0, rails=2, picket=None, paint=TIMB, wall=True):
    """木の柵。原点が左端、x 方向へ L"""
    n = max(1, int(round(L/1.55)))
    for i in range(n+1): x = L*i/n; b.box((x, h*.5-.15, 0), (.12, h+.34, .12), paint, r=.022, jit=.02, top=(.86, .86), skip='y-')
    for j in range(rails):
        y = h*(.42+.42*j/max(1, rails-1)) if rails > 1 else h*.7
        for i in range(n): b.beam((L*i/n-.04, y+b.u(-.03, .03), .05), (L*(i+1)/n+.04, y+b.u(-.03, .03), .05), .05, .11, paint, r=.014, jit=.008, up=(0, 1, 0))
    if picket and not b.lo:
        m = int(L/picket)
        for i in range(m): hh = h*b.u(.86, 1.02); b.box((L*(i+.5)/m, hh/2+.05, .085), (.10, hh-.05, .028), paint, r=.008, jit=.010, skip='y- z-')
    if wall: b.wall(L/2, 0, L/2, .10, 0, -.8, h+.15)
def stonewall(b, L=3., h=.85, w=.42, paint=STONE, cap=False, wall=True):
    """低い石垣。原点が左端"""
    x = 0; b.box((L/2, h*.40-.2, 0), (L-.06, h*.8+.4, w*.7), paint.dim(.6), r=0, skip='y-')
    rows = max(1, int(round(h/.36))) if not b.lo else 1
    for j in range(rows):
        x = -.02 - (.2 if j % 2 else 0); hh = h/rows
        while x < L-.05:
            q = b.u(.42, .86) if not b.lo else 9.; a = max(x, -.02); c = min(x+q, L+.02)
            if c-a > .12: b.box(((a+c)/2, hh*(j+.5), 0), (c-a-.02, hh-.012, w*b.u(.90, 1.1)*(1-.06*j)), paint, r=.05, jit=.022, skip='y-' if j else '')
            x += q
    if wall: b.wall(L/2, 0, L/2, w/2, 0, -.8, h)
def ladder(b, h=3., w=.42):
    for x in (-1, 1): b.beam((x*w/2, 0, 0), (x*w/2*.85, h, 0), .055, .07, OAK, r=.012)
    for i in range(int(h/.32)): b.beam((-w/2, .25+i*.32, 0), (w/2, .25+i*.32, 0), .035, .035, OAK, r=.006, up=(0, 0, 1))
def wheel(b, r=.48, w=.09, paint=OAK, spokes=8):
    """車輪。軸は x"""
    seg = 14 if not b.lo else 8
    with b.at(roll=-np.pi/2):
        b.lathe([(r-.075, -w/2), (r, -w/2), (r, w/2), (r-.075, w/2), (r-.075, -w/2)], paint, seg=seg, sharp=30); b.lathe([(r+.001, -w/2-.004), (r+.014, -w/2), (r+.014, w/2), (r+.001, w/2+.004)], IRON, seg=seg); b.lathe([(0, -w*.8), (.075, -w*.8), (.09, 0), (.075, w*.8), (0, w*.8)], paint.dim(.85), seg=8)
    for i in range(spokes if not b.lo else 4): t = i/(spokes if not b.lo else 4)*np.pi*2; b.beam((0, .05*np.sin(t), .05*np.cos(t)), (0, (r-.05)*np.sin(t), (r-.05)*np.cos(t)), .045, .05, paint, r=.01, up=(1, 0, 0))

@mesh('barrel', pal={3: '#7a5a40'})
def _(b): barrel(b); b.post(0, 0, .30, 0, .85)
@mesh('barrels', aod=1.6)
def _(b):
    barrel(b);
    with b.at(.66, 0, .10, .6): barrel(b, .29, .82)
    with b.at(.34, 0, -.56, 1.2): barrel(b, .27, .80, lid=False, water=True)
    b.post(0, 0, .3, 0, .9); b.post(.66, .1, .3, 0, .9); b.post(.34, -.56, .28, 0, .9)
@mesh('crate')
def _(b): crate(b, .66, .56); b.wall(0, 0, .33, .33, 0, 0, .56)
@mesh('crates', aod=1.6)
def _(b):
    crate(b, .70, .60)
    with b.at(.78, 0, .06, .25): crate(b, .62, .50, open=True, fill=FRUIT[0:1])
    with b.at(.10, .60, -.03, .35): crate(b, .52, .42)
    with b.at(.30, 0, -.74, -.2): sack(b)
    b.wall(.05, 0, .36, .36, 0, 0, 1.0); b.wall(.78, .06, .33, .33, .25, 0, .55); b.post(.30, -.74, .24, 0, .5)
@mesh('sacks')
def _(b):
    sack(b)
    with b.at(.46, 0, .12, 1.): sack(b, .22, .46, '#c4ac82')
    with b.at(.20, 0, -.40, 2.): sack(b, .25, .50, '#a98f6a')
    with b.at(.24, .42, -.12, 2.4, pitch=.25): sack(b, .20, .42, '#c0a67c')
    b.post(.2, -.08, .42, 0, .6)
@mesh('pots')
def _(b):
    pot(b, .22, .40, plant='#e07a8a')
    with b.at(.46, 0, .10): pot(b, .16, .28, plant='#f0c050')
    with b.at(.22, 0, .36): pot(b, .13, .22, plant='#b79adf')
    b.post(.15, .1, .32, 0, .4)
@mesh('bench', pal={3: '#9a7452'})
def _(b): bench(b, 1.7); b.wall(0, 0, .85, .2, 0, 0, .42)
@mesh('benchback', pal={3: '#9a7452'})
def _(b): bench(b, 1.7, back=True); b.wall(0, 0, .85, .22, 0, 0, .42)
@mesh('tableset', pal={3: '#a07a52', 4: '#c85a44'})
def _(b):
    """卓と二つの腰かけ。腰かけは z=±.78"""
    table(b, 1.7, .82, cloth=CLOTH)
    for q in (-1, 1):
        with b.at(0, 0, q*.80): bench(b, 1.6, .36)
    if not b.lo:
        for x, z, f in ((-.45, .16, '#b9713c'), (.42, -.18, None)):
            with b.at(x, .74, z): plate(b, f)
        for x, z in ((-.12, .22), (.2, .1), (-.35, -.22)):
            with b.at(x, .74, z, b.u(0, 6)): mug(b)
        with b.at(.02, .75, -.06): candle(b)
    b.wall(0, 0, .85, .41, 0, 0, .8)
@mesh('roundtable', pal={3: '#a07a52', 4: '#d9c08a'})
def _(b):
    table(b, 1.1, round_=True, h=.72, cloth=CLOTH)
    if not b.lo:
        with b.at(.18, .73, .1): mug(b, '#9a6a4a')
        with b.at(-.2, .73, -.05): plate(b, '#b9713c')
        with b.at(.0, .73, -.22): candle(b)
    b.post(0, 0, .55, 0, .74)
@mesh('stand', lo=False)
def _(b): b.floor(0, -.1, .72, .55, 0)      # 目に見えない台。坂の途中の店で、店の人の足もとを客とそろえる
@mesh('stool', pal={3: '#9a7452'})
def _(b): b.lathe([(.17, .38), (.18, .39), (.18, .42), (.165, .43), (0, .43)], TIMB, seg=10); [b.beam((.15*np.cos(t), 0, .15*np.sin(t)), (.10*np.cos(t), .39, .10*np.sin(t)), .04, .04, TIMB, r=.01) for t in (0.5, 2.6, 4.7)]
@mesh('lamppost', pal={3: '#7a5c46'})
def _(b): lamppost(b)
@mesh('lamppost2', pal={3: '#7a5c46'})
def _(b): lamppost(b, both=True)
@mesh('fence', pal={3: '#a88a68'})
def _(b): fence(b, 3.1)
@mesh('picket', pal={3: '#cbb290'})
def _(b): fence(b, 3.0, .95, picket=.19)
@mesh('lowwall')
def _(b): stonewall(b, 3.0)
@mesh('hedge')
def _(b): b.hedge(3.0, 1.0, .7, flower=None); b.wall(0, 0, 1.5, .3, 0, 0, 1.0)
@mesh('hedgeflower')
def _(b): b.hedge(3.0, .9, .7, flower='#e58aa0'); b.wall(0, 0, 1.5, .3, 0, 0, .9)
@mesh('flowerbed')
def _(b):
    for i in range(9): t = i/9*TAU; b.box((1.0*np.cos(t), .06, .62*np.sin(t)), (.36, .26, .24), STONE, r=.06, rot=ry(-t+np.pi/2), jit=.02)
    b.lathe([(.98, .10), (0, .16)], SOIL, seg=12, sq=.62)
    for i in range(20 if not b.lo else 5): a = b.u(0, TAU); q = b.u()**.5*.8; b.card((q*np.cos(a), .30+b.u(0, .1), q*.6*np.sin(a)), (0, .8, .6), .5, .5, 2, b.pick(['#e0596a', '#f2c14e', '#f4efe4', '#b79adf']), roll=b.u(0, 6), bb=True, sway=.25)
@mesh('woodpile', pal={3: '#a5825c'})
def _(b):
    n = 7
    for j in range(5):
        for i in range(n-j % 2): x = (i-(n-1-j % 2)/2)*.20; z0 = b.u(-.05, .05); L = .75; b.tube([(x, .10+j*.175, z0-L/2), (x, .10+j*.175, z0+L/2)], .098*b.u(.85, 1.05), Paint(BAR, '#7a5a40', var=.12, us=.9), seg=6, cap=False); [b.lathe([(.095, 0), (0, .001)], Paint(WOOD, '#caa678', var=.12, us=1.3), seg=6, c=(0, 0, 0)) if False else b.emit([(x, .10+j*.175, z0+q*L/2)]+[(x+.092*np.cos(t), .10+j*.175+.092*np.sin(t), z0+q*L/2) for t in np.arange(6)/6*TAU], [(0, 0, q)]*7, [(0, 0)]+[(np.cos(t)*.1, np.sin(t)*.1) for t in np.arange(6)/6*TAU], [(0, 1+k, 1+(k+1) % 6) for k in range(6)], Paint(WOOD, '#caa678', var=.12)) for q in (-1, 1)]
    for x in (-1, 1): b.box((x*.80, .5, 0), (.09, 1.15, .09), TIMB, r=.016, jit=.01)
    b.wall(0, 0, .82, .38, 0, 0, 1.0)
@mesh('haystack')
def _(b): b.lathe([(1.15, 0), (1.28, .35), (1.18, .95), (.72, 1.6), (.20, 1.98), (0, 2.05)], HAY, seg=14, sharp=80); b.tube([(0, 1.6, 0), (.03, 2.5, 0)], .035, OAK, seg=5); b.post(0, 0, 1.2, 0, 1.8); [b.card((1.2*np.cos(t), .25, 1.2*np.sin(t)), (np.cos(t), .4, np.sin(t)), .9, .6, 3, '#d8b560', sway=.05) for t in np.arange(11)/11*TAU]
@mesh('cart', pal={3: '#a98058'}, warp=None)
def cart(b):
    """二輪の荷車。引き手は +z"""
    for x in (-1, 1):
        with b.at(x*.78, .52, -.10): wheel(b, .52)
    b.beam((-.86, .52, -.10), (.86, .52, -.10), .08, .08, OAK, r=.012)
    for i in range(5): b.box(((i-2)*.25, .68, -.15), (.24, .05, 2.0), TIMB, r=.01, jit=.004, grain='z')
    for x in (-1, 1): b.beam((x*.52, .62, -1.15), (x*.40, .72, 2.35), .08, .10, TIMB, r=.016); b.box((x*.62, .92, -.15), (.045, .34, 2.0), TIMB, r=.01, grain='z', jit=.006); [b.box((x*.66, .84, z), (.06, .52, .07), TIMB, r=.012) for z in (-1.0, -.15, .7)]
    b.box((0, .90, -1.13), (1.22, .30, .045), TIMB, r=.01, grain='x'); b.beam((-.42, .74, 2.25), (.42, .74, 2.25), .07, .07, TIMB, r=.014)
    for x in (-1, 1): b.beam((x*.45, 0, 1.0), (x*.45, .66, 1.0), .07, .07, TIMB, r=.012)
    b.wall(0, -.15, .8, 1.1, 0, 0, 1.1); b.wall(0, 1.6, .45, .7, 0, 0, .75)
@mesh('cartload', pal={3: '#a98058'})
def _(b):
    cart(b)
    with b.at(-.28, .70, -.55, .1): crate(b, .56, .44, open=True, fill=['#8fae3f'])
    with b.at(.30, .70, -.50, -.1): crate(b, .52, .44, open=True, fill=['#d9822f'])
    with b.at(-.22, .70, .20): sack(b, .22, .46)
    with b.at(.28, .70, .22, 1.): sack(b, .23, .50, '#c4ac82')
@mesh('signpost', pal={3: '#9a7452'})
def _(b):
    b.box((0, 1.05, 0), (.15, 2.5, .15), TIMB, r=.03, jit=.02, skip='y-', top=(.85, .85))
    for y, a, L in ((1.95, .3, .95), (1.62, -1.2, .85), (1.30, 2.2, .75)):
        with b.at(0, y, 0, a): b.prism([(-.12, -.12), (L-.18, -.12), (L, 0), (L-.18, .12), (-.12, .12)], .07, .12, Paint(WOOD, '#b08a5c', var=.08), r=.012, back=True); [b.box((x, 0, .125), (.10 if i % 2 else .16, .022, .01), INK, r=0) for i, x in enumerate(np.linspace(.05, L-.35, 3))]
    b.post(0, 0, .14, 0, 2.3)
@mesh('well', pal={2: '#b9603f', 3: '#8a6448'}, warp=dict(H=3.4, wob=.02, flare=.02, sag=.06, w=3))
def _(b):
    n = 11
    if b.lo: b.lathe([(1.08, -.3), (1.08, .9), (.8, .9), (.75, .3)], STONE, seg=8)
    for j in range(3 if not b.lo else 0):
        for i in range(n): t = (i+.5*(j % 2))/n*TAU; b.box((.92*np.cos(t), .15+j*.27, .92*np.sin(t)), (.56, .285, .32), STONE, r=.05, rot=ry(-t+np.pi/2), jit=.018)
    b.lathe([(.80, .0), (.80, .75)], STONE.dim(.5), seg=14, start=0) if False else None
    b.lathe([(.98, .80), (1.10, .82), (1.12, .92), (1.06, .96), (.78, .96), (.74, .90), (.74, .2)], STONE, seg=16, sharp=40); b.lathe([(.76, .34), (0, .34)], Paint(NON, '#2f5560', slot=WATER, var=0), seg=14)
    for x in (-1, 1): b.box((x*1.02, 1.45, 0), (.17, 2.3, .17), TIMB, r=.03, jit=.012); b.beam((x*1.02, 1.95, 0), (x*1.02, 2.55, .62), .09, .10, TIMB, r=.015); b.beam((x*1.02, 1.95, 0), (x*1.02, 2.55, -.62), .09, .10, TIMB, r=.015)
    b.tube([(-1.15, 1.72, 0), (1.32, 1.72, 0)], .075, TIMB, seg=8); b.tube([(1.32, 1.72, 0), (1.34, 1.50, .10), (1.52, 1.48, .10)], .022, IRON, seg=5); b.tube([(-.30, 1.72, 0), (.28, 1.72, 0)], .105, ROPE, seg=8)
    b.tube([(.05, 1.68, .09), (.05, 1.28, .10)], .014, ROPE, seg=4)
    with b.at(.05, .97, .10): b.lathe([(.12, 0), (.155, .26), (.135, .26), (.11, .04), (0, .04)], OAK, seg=9); b.tube([(-.15, .24, 0), (0, .34, 0), (.15, .24, 0)], .010, IRON, seg=4)
    with b.at(0, 0, 0): b.gable(2.3, 1.5, 2.55, .85, ox=.22, oz=.22, tw=.30, te=.28, rafters=False, th=.04, barge=.14, moss=.35)
    b.post(0, 0, 1.12, -.5, 1.0); b.lantern(1.02, 2.10, .05, arm=.25, k=1.6); b.meta['r'] = 1.12
@mesh('laundry', pal={3: '#9a7452'})
def _(b):
    """物干し(x 方向 4m)"""
    for x in (-2, 2): b.box((x, 1.0, 0), (.10, 2.3, .10), TIMB, r=.02, jit=.02); b.beam((x, 1.98, -.35), (x, 1.98, .35), .06, .06, TIMB, r=.01); b.post(x, 0, .1, 0, 2)
    for z in (-.3, .3): b.tube([(x, 1.98-.10*(1-(x/2)**2), z) for x in np.linspace(-2, 2, 7)], .008, ROPE, seg=3, cap=False)
    for z, L in ((-.3, [('#efe7d6', .9, 1.0), ('#b9cbd8', .55, .7), ('#d98f7a', .6, .8)]), (.3, [('#e8dcc0', .6, .75), ('#efe7d6', 1.0, 1.05), ('#8fa58a', .5, .7)])):
        x = -1.6
        for c, w, h in L:
            if b.lo: b.quad((x, 1.9-h, z), (x+w, 1.9-h, z), (x+w, 1.9, z), (x, 1.9, z), Paint(CLO, c), both=True); x += w+.12; continue
            k = 5; P = []; fl = []
            for j in range(k): t = j/(k-1); P.append([(x+w*i/4, 1.96-.10*(1-((x+w*i/4)/2)**2)-h*t, z+.015*np.sin(i*2.1+j)) for i in range(5)]); fl.append([t*.55]*5)
            b.grid(P, Paint(CLO, c, slot=FLAP, var=.03), flip=True, both=True, flap=np.array(fl)); x += w+b.u(.15, .4)
@mesh('campfire')
def campfire(b, r=.62, light=True):
    for i in range(10): t = i/10*TAU; b.box((r*np.cos(t), .06, r*np.sin(t)), (.26, .22, .20), STONE.dim(.8), r=.06, rot=ry(-t), jit=.03)
    for i in range(5): t = i/5*TAU+.3; b.tube([(.42*np.cos(t), .06, .42*np.sin(t)), (.05*np.cos(t+.5), .30, .05*np.sin(t+.5))], .055, Paint(BAR, '#4a382c', us=.9), seg=6)
    fire(b, 0, .10, 0, 1.); light and b.light(0, .8, 0, '#ff9a48', 3.4, 15, 1, 0)
def fire(b, x, y, z, k=1., n=7):
    """炎(紙を切ったような形)"""
    if b.lo:
        for a in (.4, 2.): b.on((x, y, z, a), 'prism', [(-.16*k, 0), (.16*k, 0), (0, .75*k)], -.01, .01, FLAME.but(col='#ffc24a'))
        return
    for i in range(n if not b.lo else 3):
        t = i/n*TAU; q = .13*k if i else 0; h = (.75 if not i else b.u(.32, .55))*k; w = (.26 if not i else .18)*k; c = (x+q*np.cos(t), y, z+q*np.sin(t)); p = [(-w*.35, 0), (-w*.5, h*.28), (-w*.2, h*.52), (-w*.28, h*.72), (.02, h), (w*.18, h*.70), (w*.10, h*.55), (w*.5, h*.30), (w*.32, 0)]
        with b.at(*c, yaw=t+.4): b.prism(p, -.01, .01, FLAME.but(col='#ffc24a' if not i else '#ff8a34'), back=True)
        if not i:
            with b.at(*c, yaw=t+.4+np.pi/2): b.prism(p, -.01, .01, FLAME.but(col='#ffd36a'), back=True)
def brazier(b, k=1.9): b.lathe([(.12, 0), (.16, .05), (.30, .18), (.34, .28), (.28, .28), (.0, .2)], BRASS, seg=10); fire(b, 0, .2, 0, .75, 5); b.light(0, .7, 0, '#ffae5c', k, 10, 1, 1)
@mesh('logseat')
def _(b): b.tube([(-.85, .20, 0), (0, .21, .03), (.85, .20, 0)], .21, Paint(BAR, '#6d5442', us=.8), seg=9); [b.box((x, .04, 0), (.14, .16, .5), STONE.dim(.8), r=.04) for x in (-.5, .5)]; b.wall(0, 0, .85, .2, 0, 0, .42)
@mesh('standing', aod=2., pal={}, warp=None)
def standing(b, glow='#c9b0ff'):
    """記録の石: 年代記の頁を刻んだ立石。白い筋が光る"""
    for i in range(7): t = i/7*TAU+.2; b.box((.72*np.cos(t), .06, .72*np.sin(t)), (.62, .30, .40), STONE, r=.06, rot=ry(-t+np.pi/2), jit=.03)
    b.lathe([(.62, .0), (.60, .22), (.50, .26), (0, .26)], STONE.dim(.92), seg=12)
    pr = [(-.36, .22), (.36, .22), (.40, .9), (.37, 1.7), (.24, 2.12), (.02, 2.26), (-.22, 2.14), (-.36, 1.7), (-.41, .9)]
    with b.at(0, 0, 0, .0): b.prism(pr, -.17, .17, Paint(ROC, '#b9b3b0', var=.03, us=.7), r=.06, back=True)
    g = Paint(NON, glow, slot=GLOW, em=.8, var=0)
    for q in (1, -1):
        with b.at(0, 1.36, .172 if q > 0 else -.172, 0 if q > 0 else np.pi):
            b.prism([(-.02, -.22), (-.22, -.17), (-.22, .20), (-.02, .15)], -.01, .012, g); b.prism([(.02, -.22), (.02, .15), (.22, .20), (.22, -.17)], -.01, .012, g); [b.box((0, y, .0), (w, .022, .02), g, r=0) for y, w in ((-.40, .34), (-.48, .22), (-.56, .28), (.34, .20))]
            b.prism([(0, .42), (.05, .50), (0, .58), (-.05, .50)], -.01, .012, g)
    b.post(0, 0, .62, 0, 2.2); b.light(0, 1.5, .5, glow, 1.1, 6, 0, 1)
@mesh('questboard', pal={2: '#8f5a3f', 3: '#8a6448'})
def _(b):
    """依頼板。正面 +z"""
    for x in (-1, 1): b.box((x*1.15, 1.15, 0), (.17, 2.9, .17), TIMB, r=.03, jit=.015, skip='y-')
    n = 5
    for i in range(n): b.box((0, .95+i*.255, 0), (2.25, .25, .06), Paint(WOOD, '#a27d54', var=.08), r=.012, jit=.004, grain='x')
    for y in (.80, 2.25): b.box((0, y, .02), (2.5, .12, .14), TIMB, r=.02)
    b.gable(2.6, .5, 2.42, .36, ox=.10, oz=.20, tw=.26, te=.24, rafters=False, th=.035, barge=.12)
    if not b.lo:
        for i in range(13):
            x, y = -.92+(i % 5)*.46+b.u(-.05, .05), 1.02+(i//5)*.40+b.u(-.05, .05); w, h = b.u(.22, .32), b.u(.28, .36); a = b.u(-.12, .12)
            with b.at(x, y, .038+i*.0012, roll=a):
                c = b.pick(['#f1e6cc', '#e9dcb8', '#f6efe0', '#e4d3b0']); b.quad((-w/2, -h/2, 0), (w/2, -h/2, 0), (w/2, h/2, .012), (-w/2, h/2, .012), Paint(PAP, c, var=.04), both=True); [b.box((b.u(-.02, .02), h*.28-k*.045, .012), (w*b.u(.45, .72), .010, .002), INK, r=0) for k in range(5)]; b.ball((0, h/2-.03, .022), .014, Paint(NON, RED, gloss=.5), sub=0)
    b.wall(0, 0, 1.25, .1, 0, 0, 2.5); b.lantern(1.15, 2.05, .08, arm=.22)
@mesh('trough')
def _(b): b.box((0, .30, 0), (1.5, .50, .55), Paint(WOOD, '#8a6a4a'), r=.03, skip='y+'); b.box((0, .50, .235), (1.5, .10, .08), OAK, r=.015); b.box((0, .50, -.235), (1.5, .10, .08), OAK, r=.015); [b.box((x*.71, .50, 0), (.08, .10, .40), OAK, r=.015) for x in (-1, 1)]; b.quad((-.68, .47, .2), (.68, .47, .2), (.68, .47, -.2), (-.68, .47, -.2), Paint(NON, '#4f7f86', slot=WATER, var=0)); b.wall(0, 0, .75, .28, 0, 0, .55)
@mesh('rocks')
def _(b): b.rock((0, .12, 0), (1.1, .8, .9)); b.rock((.75, .05, .3), (.6, .45, .55)); b.rock((-.55, .02, .45), (.42, .34, .4)); b.post(0, 0, .5, 0, .5)
@mesh('swing', pal={3: '#9a7452'})
def _(b):
    """横木に吊ったぶらんこ"""
    for x in (-1, 1): b.beam((x*1.25, -.3, -.55), (x*1.1, 2.5, 0), .13, .13, TIMB, r=.025); b.beam((x*1.25, -.3, .55), (x*1.1, 2.5, 0), .13, .13, TIMB, r=.025); b.post(x*1.2, 0, .35, 0, 2)
    b.tube([(-1.45, 2.5, 0), (0, 2.46, 0), (1.45, 2.5, 0)], .085, TIMB, seg=7)
    for x in (-.28, .28): b.tube([(x, 2.45, 0), (x, .5, .12)], .014, ROPE, seg=4, cap=False)
    b.box((0, .48, .12), (.72, .05, .26), OAK, r=.012, rot=rx(.06))

from arch_site import MESH
for _n in ('barrel', 'barrels', 'crate', 'crates', 'sacks', 'pots', 'bench', 'benchback', 'tableset', 'roundtable', 'stool', 'flowerbed', 'trough', 'logseat', 'campfire', 'rocks'): MESH[_n][1]['lo'] = False

@mesh('mn_brazier', rays=30)
def _(b):
    """鉄籠の火"""
    [b.beam((.42*np.cos(a), -.05, .42*np.sin(a)), (.22*np.cos(a), .75, .22*np.sin(a)), .05, .05, IRON, r=0) for a in (0, TAU/3, 2*TAU/3)]; b.lathe([(.22, .42), (.40, .55), (.46, .85), (.40, .85), (.30, .6), (0, .55)], IRON, seg=10); [b.beam((-.3*np.cos(a), .72, -.3*np.sin(a)), (.3*np.cos(a), .78, .3*np.sin(a)), .11, .11, Paint(BAR, '#5a3f30'), r=0) for a in (0, 1.1, 2.2)]; fire(b, 0, .70, 0, 1.15, 7); b.light(0, 1.4, 0, '#ff9a48', 2.8, 12, 1, 0); b.post(0, 0, .5, 0, 1)
