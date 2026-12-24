"""終頁の塔の中: 年代記の内側。墨の闇に浮かぶ紙の広間を、頁の階段がらせんに結ぶ。奥には切り紙の舞台"""
from arch_hall import *
from arch_mark import sheet, tome, quill, limb, PAGE, PAGE2, INKP
from arch_castle import planter
from arch_ink import *

WHITE = Paint(PAP, '#efe6d4', var=.02, us=.35); CREAMP = Paint(PAP, '#e3d6bd', var=.03, us=.35); INKW = Paint(PAP, '#2b2640', var=.05, us=.3); LILP = Paint(PAP, '#b79adf', var=.03); RIB = Paint(CLO, '#a63a3f', var=.03)
def cut(b, P, z, col, t=.05, side=PAGE, curve_=0, em=0., slot=0):
    """切り紙の板(紙の厚みは白)"""
    Q = smooth(P, curve_) if curve_ else A(P); b.prism(Q, z-t, z, Paint(PAP, col, var=.03, us=.6, em=em, slot=slot), r=0, side=side, back=True)
def string(b, x, y, z, L=13): b.tube([(x, y, z), (x, y+L, z)], .011, Paint(NON, '#8a84a4'), seg=3, cap=False)
def hills(b, z, w, h, col, seed, base=0.):
    g = np.random.default_rng(seed); x = np.linspace(-w/2, w/2, 26); y = h*(.55+.30*np.sin(x*TAU/w*1.4+g.uniform(0, 6))+.15*np.sin(x*TAU/w*3.1+g.uniform(0, 6)))*np.sqrt(np.clip(1-(2*x/w)**4, 0, 1))+.1; cut(b, np.concatenate([[(-w/2, base)], np.stack([x, y+base], 1), [(w/2, base)]]), z, col)
def cloud(b, x, y, z, s, col='#e9e2ee'):
    P = []
    for cx, cy, r, a0, a1 in ((-.9, 0, .34, 1.5, .5), (-.45, .28, .42, 1.05, .15), (.15, .36, .5, .85, .1), (.72, .12, .40, .6, -.4)): P += [(cx+r*np.cos(a*np.pi), cy+r*np.sin(a*np.pi)) for a in np.linspace(a0, a1, 6)]
    P += [(1.0, -.24), (-.95, -.30)]; cut(b, A(P)*s+[x, y], z, col); string(b, x-.4*s, y+.3*s, z-.03); string(b, x+.5*s, y+.3*s, z-.03)
def disc_(b, x, y, z, r, col, em=.0, n=28, st=True): cut(b, oval(x, y, r, r, n), z, col, em=em, slot=GLOW if em else 0); st and string(b, x, y+r, z-.03)
def fence_(b, x0, x1, z, col='#cbbfae', h=.75):
    n = max(2, int(abs(x1-x0)/.34)); [cut(b, [(x-.06, 0), (x+.06, 0), (x+.06, h*.86), (x, h), (x-.06, h*.86)], z, col, .035) for x in np.linspace(x0, x1, n)]; cut(b, [(min(x0, x1), h*.35), (max(x0, x1), h*.35), (max(x0, x1), h*.45), (min(x0, x1), h*.45)], z-.036, col, .02)
def housecut(b, x, z, w, h, rf, col, roof, win='#3b3654', em=0., door=True, seed=0):
    """町並みの切り紙(一枚の家)"""
    g = np.random.default_rng(seed); cut(b, [(x-w/2, 0), (x+w/2, 0), (x+w/2, h), (x-w/2, h)], z, col, .05); cut(b, [(x-w/2-.18, h-.06), (x+w/2+.18, h-.06), (x+w*.14, h+rf), (x-w*.14, h+rf)] if g.random() < .5 else [(x-w/2-.18, h-.06), (x+w/2+.18, h-.06), (x, h+rf)], z+.03, roof, .05)
    for i in range(2 if w > 1.8 else 1):
        for j in range(max(1, int((h-1.6)/1.35))):
            cx = x+((i-.5)*w*.46 if w > 1.8 else 0); cy = 2.35+j*1.35
            if cy+.45 < h: b.prism(A([(cx-.24, cy-.36), (cx+.24, cy-.36), (cx+.24, cy+.30), (cx, cy+.42), (cx-.24, cy+.30)]), z+.0, z+.035, Paint(NON, win, em=em, slot=GLOW if em else 0, var=.05), r=0); b.box((cx, cy, z+.045), (.03, .66, .02), Paint(PAP, col).dim(.8), r=0); b.box((cx, cy-.40, z+.05), (.62, .06, .08), Paint(PAP, roof), r=0)
    door and b.prism(curve(.86, 1.9, 'round', 4)*[1, 1]+[x+(.0 if w < 1.8 else w*.2), 0], z, z+.04, Paint(PAP, roof).dim(.8), r=0)

# ---------- 紙の床 ----------
def pagehall(b, r, seed, tint='#efe6d4', text=2, gaps=()):
    """円い広間の床。厚い頁の束の上に、字の輪。gaps: 階段のつく向き(ラジアン、局所の atan2(z,x))"""
    g = np.random.default_rng(seed); m = max(40, int(TAU*r/1.5)); th = np.arange(m)/m*TAU; near = lambda a, w: any(abs((a-q+np.pi) % TAU-np.pi) < w for q in gaps); W = np.array([0 if near(a, .5) else 1. for a in th]); edge = r+.34+W*(.20*np.sin(th*3+seed)+.14*np.sin(th*7+seed*2)); E = np.stack([np.cos(th), np.sin(th)], 1); n = max(4, int(r/1.7)); rows = [np.zeros((m, 2))]+[E*(edge[:, None]*k/n) for k in range(1, n+1)]; P = np.stack([np.concatenate([q[:, :1], np.zeros((m, 1)), q[:, 1:]], 1) for q in rows]); tc = lerp(A(hexc(tint)), A(hexc('#efe6d4')), sstep(.35, .8, np.linspace(0, 1, n+1))[:, None])[:, None, :]*np.ones((1, m, 1)); b.grid(P, Paint(PAP, '#ffffff', var=.015, us=.35), closed=True, N=np.tile(up, (n+1, m, 1)), shade=tc)
    y = 0
    for i in range(7):                                                # 縁に見える頁の重なり
        h = g.uniform(.10, .22); k0 = edge-.05*i-g.uniform(0, .10); b.grid([np.c_[E[:, 0]*k0, np.full(m, y), E[:, 1]*k0], np.c_[E[:, 0]*k0, np.full(m, y-h), E[:, 1]*k0]], (PAGE, PAGE2, WHITE)[i % 3].dim(1-.06*i), closed=True, flip=False); y -= h
    for i in range(6):                                                # 角のある大きな頁が下から突き出す
        s_ = r*g.uniform(1.62, 1.86); a = seed+i*.42; h = g.uniform(.35, .8); b.on((g.uniform(-.6, .6), y-h/2, g.uniform(-.6, .6), a), slab, (0, 0, 0), (s_, h, s_*.86), (PAGE2, PAGE, CREAMP)[i % 3].dim(.98-.05*i), 6.); i == 2 and b.on((0, y-h*.5, 0, a), 'box', (0, 0, 0), (s_+.5, h*.34, s_*.86+.5), Paint(LEA, ['#6d4a8a', '#8a3a3f', '#35507a', '#4f6b52', '#8a6a3a', '#46406a'][seed % 6]), r=.0); y -= h
    circle(b, r-.55, .07, .012); circle(b, r-.75, .025, .012)
    for k in range(text): ringtext(b, r-1.35-k*.72, .46, .012, seed*7+k)
    circle(b, r-1.0-text*.72-.05, .04, .012)
def curl(b, r, a0, a1, h=1.6, seed=0):
    """床の縁がめくれ上がった所"""
    n = max(4, int((a1-a0)*r/.9)); a = np.linspace(a0, a1, n+1); k = np.sin(np.linspace(0, np.pi, n+1))**.6; prof_ = ((0, 0), (.55, .10), (1.05, .42), (1.25, .85), (1.12, 1.18), (.82, 1.30), (.60, 1.15)); b.grid([np.c_[(r+.2+q*h*.8*k)*np.cos(a), v*h*k, (r+.2+q*h*.8*k)*np.sin(a)] for q, v in prof_], WHITE, both=True)
def inkwall(b, r, half, H, seed):
    """墨を刷いた曲がった壁。上はかすれた筆あと。局所 -z を中心に ±half"""
    g = np.random.default_rng(seed); n = int(2*half*r/.62); a = -np.pi/2+np.linspace(-half, half, n+1); top = H*(.80+.12*np.sin(a*5+seed)+.08*np.sin(a*13+seed))*np.clip(1.25-np.abs(np.linspace(-1, 1, n+1))**3*.62, .3, 1.1); Y = np.linspace(0, 1, 7); P = np.stack([np.stack([r*np.cos(a), -.35+(top+.35)*v, r*np.sin(a)], 1) for v in Y]); sh = 1+.35*g.uniform(-1, 1, (1, n+1, 1))*np.linspace(.2, 1, 7)[:, None, None]; b.grid(P, INKW, both=True, shade=np.broadcast_to(sh, (7, n+1, 1))*np.ones((1, 1, 3)))
    for i in range(n):                                                # 刷毛のかすれ
        for _ in range(2):
            t = g.uniform(0, 1); q = a[i]+(a[i+1]-a[i])*t; y0 = lerp(top[i], top[i+1], t)-.1; h = g.uniform(.3, 1.7); w = g.uniform(.03, .10)/r; b.grid([[((r+.01)*np.cos(q+s*w), y0+v*h, (r+.01)*np.sin(q+s*w)) for s in (-1, 1)] for v in (0, 1)], INKW.dim(g.uniform(.8, 1.3)), both=True)
def chalk(b, r, L, w=.035, col='#cfc6e6'):
    """墨の壁に白い線で絵をかく。L=[ [(角度°,高さ),…], …] 角度 0 は真ん中"""
    p = Paint(NON, col, var=0, em=.25)
    for l in L:
        A_ = [(np.radians(-90+q[0]), q[1]) for q in l]; Q = np.array([((r-.05)*np.cos(a), y, (r-.05)*np.sin(a)) for a, y in A_]); T = np.gradient(Q, axis=0); T /= np.linalg.norm(T, axis=1)[:, None]+1e-9; nn = np.stack([-Q[:, 0], np.zeros(len(Q)), -Q[:, 2]], 1); nn /= np.linalg.norm(nn, axis=1)[:, None]; s = np.cross(T, nn)*w/2; b.grid([Q-s, Q+s], p, both=True, N=np.stack([nn, nn]), var=0)
def stars(b, r, n, a=60, y0=4., y1=9., seed=0): g = np.random.default_rng(seed); L = [(g.uniform(-a, a), g.uniform(y0, y1), g.uniform(.5, 1.2)) for _ in range(n)]; chalk(b, r, [[(x-.25*s, y), (x+.25*s, y)] for x, y, s in L]+[[(x, y-.055*s), (x, y+.055*s)] for x, y, s in L], .035)
def ribbon(b, x, y, z, L=7., seed=0, w=.34): g = np.random.default_rng(seed); t = np.linspace(0, 1, 9); p = g.uniform(0, 6); b.grid([[(x+q*w/2+.4*np.sin(k*4+p)*k, y-L*k, z+.35*np.sin(k*5+p*2)*k) for q in (-1, 1)] for k in t], RIB, both=True)

# ---------- 舞台(局所: mem が原点、人は z>=.8 に立つ。奥が -z) ----------
def sapling(b, h=1.5, col='#b79adf'):
    """植えたばかりの若木。紙の葉"""
    T = Paint(BAR, '#6a5160', var=.04, us=.8); b.tube([(0, 0, 0), (.04, h*.45, .01), (-.02, h*.8, 0), (.01, h, 0)], [.040, .030, .020, .010], T, seg=6); g = np.random.default_rng(3); E = []
    for i, (y, a, L) in enumerate(((.50, .4, .42), (.58, 3.3, .46), (.68, 1.9, .38), (.74, 5.0, .40), (.84, .9, .30), (.88, 3.9, .28))): p = A([0, h*y, 0]); d = A([np.cos(a), .75, np.sin(a)*.8]); q = p+d*L; b.tube([p, p+d*L*.55+[0, -.02, 0], q], [.016, .012, .006], T, seg=4, cap=False); E += [(q, d, a), (p+d*L*.6, d, a+.8)]
    E += [(A([.01, h, 0]), A([.2, 1, .1]), .3), (A([.01, h*.97, 0]), A([-.3, 1, .2]), 2.4)]
    for i, (p, d, a) in enumerate(E):
        for k in range(3): t = a+(k-1)*.95+g.uniform(-.2, .2); e = unit(A([np.cos(t), .35+.35*(k == 1), np.sin(t)])); s_ = unit(np.cross(e, [0, 1., 0])); n = np.cross(s_, e); L = g.uniform(.17, .25); w = L*.36; c = Paint(PAP, ('#9cc07f', '#b6d08c', col, '#86ad74')[(i+k) % 4], var=.06); [b.grid([[p, p+e*L*.45+s_*q*w+n*.02, p+e*L], [p, p+e*L*.5, p+e*L]], c, both=True) for q in (-1, 1)]
def set1(b):
    for i, (rx_, rz_, c) in enumerate(((1.55, .95, '#94a27f'), (1.12, .68, '#adb992'), (.70, .42, '#c7cfab'))): b.on((0, .07*i, -.30, 0, -np.pi/2), 'prism', oval(0, 0, rx_, rz_, 22), 0, .07, Paint(PAP, c, var=.02), 0, False, PAGE)
    b.on((0, .20, -.25), sapling, 1.55); b.tube([(.17, .15, -.25), (.17, 1.25, -.25)], .018, Paint(WOOD, '#9a7650'), seg=5); b.box((.09, .86, -.25), (.22, .07, .07), RIB, r=0)
    b.on((1.5, 0, -.5, .4, -.35), lambda b: (b.tube([(0, .1, 0), (0, 1.15, 0)], .02, OAK, seg=5), b.prism([(-.11, .32), (.11, .32), (.10, .08), (0, 0), (-.10, .08)], -.01, .01, INKP, r=0, back=True))); b.on((-1.55, 0, -.55, .5), lambda b: (b.lathe([(.14, 0), (.16, .24), (.13, .25), (0, .2)], Paint(PAP, '#8d9bb8'), seg=10), b.tube([(.12, .08, 0), (.34, .30, 0)], .02, Paint(PAP, '#8d9bb8'), seg=5), b.tube([(-.13, .06, 0), (-.27, .15, 0), (-.13, .24, 0)], .014, Paint(PAP, '#8d9bb8'), seg=4)))
    hills(b, -2.3, 9.5, 1.5, '#8f9b86', 4); hills(b, -3.6, 13, 2.5, '#a29fb4', 8); hills(b, -5.2, 15.5, 3.6, '#c0b7d0', 12); disc_(b, 3.3, 5.9, -4.6, .95, '#f0cd78', .45); [cut(b, A([(-.10, 1.12), (.10, 1.12), (0, 1.42)]) @ A([[np.cos(a), np.sin(a)], [-np.sin(a), np.cos(a)]])+[3.3, 5.9], -4.62, '#e2b65c', .03) for a in np.arange(12)/12*TAU]; cloud(b, -3.4, 5.6, -3.0, 1.0); cloud(b, 1.0, 7.0, -5.0, 1.3, '#d5cce4'); cloud(b, 5.4, 4.2, -4.2, .7)
    for x, y in ((-1.0, 4.6), (-.4, 4.9), (.3, 4.5)): cut(b, [(x-.30, y+.10), (x, y-.02), (x+.30, y+.10), (x, y+.05)], -3.2, '#3a3450', .02); string(b, x, y, -3.22)
    fence_(b, -6.6, -2.4, -1.5); fence_(b, 2.6, 6.6, -1.5); b.wall(0, -.3, 1.1, .55, 0, 0, .5); b.wall(0, -2.4, 6.5, .5, 0, 0, 2)
def set2(b):
    c = Paint(NON, '#b79adf', slot=GLOW, em=.55, var=0)
    with b.at(0, 0, .8): circle(b, 2.55, .06, .016, c); circle(b, 2.2, .03, .016, c); ringtext(b, 1.86, .36, .016, 3, paint=c, skip=.0); circle(b, 1.5, .03, .016, c); [put_strokes(b, [[A([np.cos(a), np.sin(a)])*1.5, A([np.cos(a+.012), np.sin(a+.012)])*1.5, A([np.cos(a+2.094+.012), np.sin(a+2.094+.012)])*1.5, A([np.cos(a+2.094), np.sin(a+2.094)])*1.5]], .015, c) for a in np.arange(6)/6*TAU]
    b.on((0, 0, -1.55), lambda b: (b.lathe([(1.15, 0), (1.15, .14), (.95, .16), (.95, .30), (.55, .36), (.42, .5), (.40, .85), (.62, 1.0), (.62, 1.08), (0, 1.08)], WHITE, seg=8, sharp=20, start=np.pi/8), b.on((0, 1.10, .05, 0, .25), openbook, .52), b.light(0, 2.0, .4, '#c9a6ff', 1.0, 7, 1))); b.wall(0, -1.55, .9, .9, 0, 0, 1.1)
    for i, (x, ic, col) in enumerate(((-4.4, 'sword', '#6d3a4a'), (-2.3, 'book', '#35507a'), (2.3, 'key', '#4c6a55'), (4.4, 'shield', '#6a5330'))):
        z = -2.6-.5*(abs(x) < 3); cut(b, ogive(1.7, 4.8, 5)+[x, 0], z, '#e9dfcb', .06); cut(b, ogive(1.40, 4.4, 5)+[x, .15], z+.04, col, .03); b.on((x, 2.75, z+.06), 'icon', ic, 1.05, GOLD, .04); b.wall(x, z, .85, .12, 0, 0, 4)
    [cut(b, [(3.5*np.cos(a), 5+3.5*np.sin(a)), (3.5*np.cos(a+.158), 5+3.5*np.sin(a+.158)), (3.18*np.cos(a+.158), 5+3.18*np.sin(a+.158)), (3.18*np.cos(a), 5+3.18*np.sin(a))], -4.4, '#e2b65c', .04) for a in np.arange(40)/40*TAU]
    for a in np.arange(12)/12*TAU: disc_(b, 3.34*np.sin(a), 5+3.34*np.cos(a), -4.33, .34, '#2f2942', st=False); b.on((3.34*np.sin(a), 5+3.34*np.cos(a), -4.31), 'icon', ('sword', 'book', 'moon', 'star', 'shield', 'bow')[int(a*2) % 6], .36, GOLD, .02)
    string(b, -2.4, 7.4, -4.4); string(b, 2.4, 7.4, -4.4); disc_(b, 0, 5.0, -4.6, 1.5, '#cbb7ea', .35, st=False); hills(b, -5.6, 14, 2.2, '#6d6590', 5)
    for x, z in ((-1.9, -1.2), (1.9, -1.2), (-3.4, -1.7), (3.4, -1.7)): b.on((x, 0, z), candelabra, 1.35, 3, .0, 1., False, GOLD, True)
def set3(b):
    W, HH = 6.6, 3.0; z = -.75; col = Paint(PAP, '#e6d6b8', var=.03, us=.6); rf = '#9a4a45'
    with b.at(0, 0, z):
        b.panel(W, HH, [(-.62, 0, .62, 2.2), (-2.5, 1.05, -1.4, 2.15), (1.4, 1.05, 2.5, 2.15)], col, y0=0., step=1.2, depth=.12); opening(b, 0, 0, 1.24, 2.2, .14, col, PAGE, 'round', .12, .03)
        with b.at(0, 0, -.15, np.pi): b.panel(W, HH, [(-.62, 0, .62, 2.2)], PAGE.dim(.86), y0=0., step=1.2, depth=0)          # 裏は、塗っていない紙
        [b.box((q*(W/2-.01), HH/2, -.075), (.02, HH, .15), PAGE.dim(.95), r=0) for q in (-1, 1)]
        cut(b, [(-W/2-.55, HH-.10), (W/2+.55, HH-.10), (W*.30, HH+2.0), (-W*.30, HH+2.0)], .14, rf, .10); [cut(b, [(-W/2-.5+.42*j, HH+.02+.4*j), (W/2+.5-.42*j, HH+.02+.4*j), (W/2+.46-.42*j, HH+.10+.4*j), (-W/2-.46+.42*j, HH+.10+.4*j)], .17, '#7d3a3a', .03) for j in range(5)]; cut(b, [(1.5, HH+1.2), (2.15, HH+1.2), (2.15, HH+2.75), (1.5, HH+2.75)], .02, '#b9ab98', .3); cut(b, [(1.4, HH+2.75), (2.25, HH+2.75), (2.25, HH+2.92), (1.4, HH+2.92)], .05, '#8f8274', .36)
        for i, (x, y, s_) in enumerate(((1.9, 6.4, .34), (2.2, 7.0, .46), (2.0, 7.8, .6))): cut(b, oval(x, y, s_*1.2, s_, 16), .0-.04*i, '#ded6e6', .03); i == 2 and string(b, x, y+s_, -.09)
        for x in (-1.95, 1.95):                                         # 灯のともる窓
            b.quad((x-.55, 1.05, -.12), (x+.55, 1.05, -.12), (x+.55, 2.15, -.12), (x-.55, 2.15, -.12), Paint(NON, '#ffc468', slot=GLOW, em=.42, var=.05)); b.box((x, 1.6, -.06), (.05, 1.1, .04), PAGE, r=0); b.box((x, 1.6, -.06), (1.1, .05, .04), PAGE, r=0); b.box((x, 1.0, .08), (1.36, .16, .22), Paint(PAP, '#8a6248'), r=0); [b.ball((x-.5+.2*i, 1.14, .10), .09, Paint(PAP, ('#d8707a', '#e2b65c', '#b79adf')[i % 3]), sub=1) for i in range(6)]; [cut(b, [(x+s*.62, 1.02), (x+s*.98, 1.02), (x+s*.98, 2.18), (x+s*.62, 2.18)], .05, '#6f8f8a', .03) for s in (-1, 1)]
        # 戸の奥: 灯の部屋
        b.quad((-1.5, 0, -1.2), (1.5, 0, -1.2), (1.5, 2.8, -1.2), (-1.5, 2.8, -1.2), Paint(NON, '#ffb85c', slot=GLOW, em=.30, var=.04)); b.quad((1.5, 0, -1.22), (-1.5, 0, -1.22), (-1.5, 2.8, -1.22), (1.5, 2.8, -1.22), PAGE.dim(.86), n=(2, 2)); cut(b, [(-.5, 0), (.5, 0), (.5, .68), (-.5, .68)], -1.0, '#7a5240', .03); cut(b, [(-.22, .68), (.22, .68), (.27, .95), (-.27, .95)], -.98, '#4a3a4a', .03); cut(b, smooth([(-.06, 1.0), (.10, 1.2), (-.04, 1.42), (.08, 1.62), (.14, 1.6), (.05, 1.42), (.18, 1.2), (.04, 1.0)], 2), -.97, '#fff0d8', .02)
        with b.at(-.62, 0, .0, -1.9): b.box((.60, 1.05, 0), (1.18, 2.1, .06), Paint(WOOD, '#8a5a40'), r=.02); b.ball((1.05, 1.0, .05), .045, GOLD, sub=1)
        b.on((1.0, 1.9, .16), lambda b: (b.box((0, 0, 0), (.16, .22, .16), Paint(NON, '#ffcf7a', slot=GLOW, em=.8), r=.02), b.box((0, .14, 0), (.22, .05, .22), IRON, r=.01), b.light(0, 0, .45, '#ffb35c', 1.35, 9, 1)))
        [b.wall(q*2.0, 0, 1.35, .2, 0, 0, 3) for q in (-1, 1)]; b.wall(0, -.6, .7, .5, 0, 0, 3)
    for i in range(7): b.on((.18*np.sin(i*2.1), .012, .35+i*.78, i*.7), 'box', (0, 0, 0), (.62, .03, .44), Paint(PAP, '#c9bfae'), r=.01)
    fence_(b, -6.4, -1.5, 1.4, '#e9e0cf', .8); fence_(b, 1.7, 6.4, 1.4, '#e9e0cf', .8); [b.wall(q*4.0, 1.38, 2.4, .08, 0, 0, .8) for q in (-1, 1)]; hills(b, -4.0, 14, 2.6, '#6a6f94', 3); hills(b, -5.4, 15.5, 3.6, '#8d87b2', 9); disc_(b, -4.2, 6.8, -5.6, .8, '#f4ead0', .5)
    for x, z, h in ((-4.6, -1.9, 3.6), (4.9, -2.2, 4.2), (-6.0, -2.8, 3.0)): cut(b, np.concatenate([[(x-.09, 0), (x+.09, 0), (x+.07, h*.4)], smooth([(x+h*.16, h*.38), (x+h*.24, h*.62), (x+h*.12, h*.92), (x, h), (x-h*.14, h*.9), (x-h*.24, h*.60), (x-h*.15, h*.38)], 2), [(x-.07, h*.4)]]), z, '#5d7a68', .05)
def set4(b):
    P = [('#4a4262', '#2f2944'), ('#6a6284', '#4a4264'), ('#8a83a2', '#6a6288'), ('#aaa4bc', '#8a84a4')]
    for k in range(4):
        z = -.9-1.75*k; x = 4.0-.72*k; s_ = 1-.15*k; c, r_ = P[k]
        for q in (-1, 1): housecut(b, q*(x+.1), z, 2.6*s_, (4.6+.5*((k+q) % 2))*s_, 1.5*s_, c, r_, '#1f1a30', 0., k < 3, k*2+(q > 0)); housecut(b, q*(x+2.5*s_), z-.4, 2.4*s_, (5.4-.6*((k+q) % 2))*s_, 1.4*s_, c, r_, '#1f1a30', 0., False, k*2+9+(q > 0)) if k < 3 else None
        b.wall(4.0, -.95, 1.35, .15, 0, 0, 4) if k == 0 else None; b.wall(-4.0, -.95, 1.35, .15, 0, 0, 4) if k == 0 else None
    disc_(b, .3, 4.9, -7.35, 1.5, '#dfe3f2', .5, st=False); cloud(b, -2.0, 6.6, -5.0, .8, '#8d88a8'); cloud(b, 2.6, 7.4, -6.0, 1.0, '#a5a0bc')
    for i in range(7): z = .9-1.1*i; w = 2.7*(1-.10*i); put_strokes(b, [[(-w, z), (w, z), (w, z-.03), (-w, z-.03)]], .012); [put_strokes(b, [[(x*w, z), (x*w+.03, z), (x*w*.91+.03, z-1.1), (x*w*.91, z-1.1)]], .012) for x in (-1, -.6, -.2, .2, .6, 1)]
    b.on((-2.35, 0, .15, np.pi/2-.3), bench, 1.5, .4, .44, True, Paint(PAP, '#5a5274')); b.wall(-2.35, .15, .3, .8, -.3, 0, .5); b.on((2.5, 0, -.1), lambda b: (b.tube([(0, 0, 0), (0, 3.2, 0)], .05, INKP, seg=6), b.box((0, 3.4, 0), (.3, .42, .3), Paint(PAP, '#6a6488'), r=.02), b.lathe([(.26, 3.62), (0, 3.86)], INKP, seg=6), b.lathe([(.18, 0), (.10, .25)], INKP, seg=8))); b.post(2.5, -.1, .16, 0, 3)
    b.on((1.4, .02, .3, .5), 'box', (0, 0, 0), (.3, .01, .4), WHITE, r=0)
def set5(b):
    for i, (rx_, rz_, c) in enumerate(((4.9, 3.3, '#767a94'), (4.0, 2.65, '#8a8da4'), (3.1, 2.0, '#a0a2b4'), (2.1, 1.35, '#b6b6c4'))): b.on((.3, .20*i-.0, -3.3-.12*i, 0, -np.pi/2), 'prism', oval(0, 0, rx_, rz_, 34), 0, .20, Paint(PAP, c, var=.02), 0, False, PAGE)
    b.on((0, 0, -.12), lambda b: (b.box((0, .06, 0), (1.05, .12, .52), Paint(ROC, '#a9a4b8'), r=.02), b.prism(np.concatenate([[(-.36, 0)], curve(.72, 1.02, 'round', 6), [(.36, 0)]])[::-1]+[0, .1], -.09, .09, Paint(ROC, '#cfcad8', var=.04, us=.9), r=.03, back=True), put_front(b, .62), b.on((.42, .14, .28, .6), lambda b: [b.tube([(0, 0, 0), (.24+.03*i, .03+.02*i, .05*(i-1))], .008, Paint(NON, '#6f8f4a'), seg=3) or b.ball((.27+.03*i, .05+.02*i, .05*(i-1)), .045, Paint(PAP, '#c9b2f0'), sub=1) for i in range(3)]))); b.wall(0, -.12, .5, .2, 0, 0, 1.)
    b.wall(.3, -3.3, 3.6, 2.4, 0, 0, 1.2)
    with b.at(.8, .75, -3.5):                                           # 大きくなった木
        T = Paint(BAR, '#4a3f58', var=.05, us=.6); limb(b, [(0, -.5, 0), (.12, .8, .05), (-.10, 1.7, .05), (.05, 2.6, 0)], .58, .34, 10, T); ends = []
        for P_ in ([(-.1, 1.3, .1), (-1.2, 2.2, .5), (-2.5, 2.7, .7), (-3.9, 2.55, .9)], [(.0, 1.7, 0), (1.3, 2.5, .5), (2.7, 2.9, .5), (4.1, 2.7, .8)], [(-.05, 2.1, 0), (-1.0, 3.5, .1), (-2.1, 4.6, 0), (-2.9, 5.3, .1)], [(.05, 2.4, 0), (.7, 3.8, -.2), (1.7, 5.0, 0), (2.4, 5.9, 0)], [(0, 2.2, 0), (.1, 3.7, .2), (-.3, 5.2, .3), (.1, 6.6, .2)], [(0, 1.9, .1), (.5, 2.7, 1.1), (.8, 3.2, 1.9), (.7, 3.2, 2.7)]): Q = limb(b, P_, .24, .05, 7, T); ends += [Q[-1], Q[len(Q)*2//3], (Q[-1]+Q[len(Q)//2])/2+[0, .5, 0]]
        for i, e in enumerate(ends): b.bush(e[0], e[1]+.15, e[2], 1.0+.22*((i*7) % 3), '#8f7cb0', flower='#cdb2f0', n=20, h=.70)
        g = np.random.default_rng(12)
        for i in range(34):                                                       # しだれる花の房
            e = ends[i % len(ends)]; x, z = e[0]+g.uniform(-.9, .9), e[2]+g.uniform(-.5, .8); y = e[1]-g.uniform(.0, .35); L = g.uniform(.5, 1.15); m = 5; t = np.linspace(0, 1, m); [b.card((x+.05*np.sin(i+q*3), y-L*q, z), (np.sin(i*1.7), 0, np.cos(i*1.7)), .46*(1-.55*q), L/m*1.7, 2, ('#cdb2f0', '#b79adf', '#e2d2f8')[(i+int(q*4)) % 3], g.uniform(0, 6), sway=.4) for q in t]
    disc_(b, -3.6, 6.4, -6.9, 1.7, '#efe2ea', .42, st=False); hills(b, -7.0, 13, 2.4, '#5d5880', 6); g = np.random.default_rng(4)
    for _ in range(46): a, q = g.uniform(0, TAU), 1.4+3.6*np.sqrt(g.uniform()); x, z = .4+q*np.cos(a), -1.0+q*np.sin(a)*.9; z > -.4 and put_strokes(b, [[(x, z), (x+.08, z+.02), (x+.10, z+.10), (x+.01, z+.08)]], .014, Paint(PAP, '#c3a9e6', var=0))
    fence_(b, -6.6, -3.4, -.4, '#8a84a4', .7); fence_(b, 4.0, 6.6, -.4, '#8a84a4', .7)
def put_front(b, y0):
    """読めない墓碑の字(正面 z=.09)"""
    g = np.random.default_rng(8); p = Paint(NON, '#6f6a84', var=0)
    for r_ in range(2):
        for i in range(4 if r_ == 0 else 3):
            x0 = -.22+i*.115+(0 if r_ == 0 else .055); y = y0+.12-r_*.17
            for q in GLY[g.integers(len(GLY))]: P = np.c_[x0+q[:, 0]*.10, y+q[:, 1]*.11, np.full(4, .096)]; P = P if np.cross(P[1]-P[0], P[2]-P[0])[2] > 0 else P[::-1]; b.emit(P, np.tile([0, 0, 1.], (4, 1)), P[:, :2], [(0, 1, 2), (0, 2, 3)], p, var=0)

def pagestair(I, p, q, w, ya, yb, n, seed=0, ribbon_=True):
    """頁の階段。p→q は (x,z)。一段ずつ少しずれて浮く"""
    b = I.b; p, q = A(p), A(q); d = q-p; L = np.linalg.norm(d); yaw = np.arctan2(d[0], d[1]); g = np.random.default_rng(seed); T = L/n
    with b.at(p[0], ya, p[1], yaw):
        for i in range(n):
            y = (yb-ya)*(i+1)/n; a = g.uniform(-.022, .022); ww = w+g.uniform(.1, .75); x = g.uniform(-.16, .16); b.on((x, y-.06, (i+.5)*T+.06, a), 'box', (0, 0, 0), (ww, .12, T*1.45), (WHITE, PAGE, CREAMP)[i % 3], r=0); b.on((x, y+.004, (i+.0)*T-.02, a), lambda b: put_strokes(b, [[(-ww/2+.12, 0), (ww/2-.12, 0), (ww/2-.12, .035), (-ww/2+.12, .035)]], .003, INKD.dim(1.6)))
            if i % 4 == 1: b.on((x, y-.20-.05*(i % 3), (i+.5)*T, g.uniform(-.25, .25)), 'box', (0, 0, 0), (ww*.86, .10, T*3.0), PAGE2.dim(.85), r=0)
            if ribbon_ and i % 7 == 3: ribbon(b, (1 if i % 2 else -1)*(w/2+.1), y-.1, (i+.5)*T, 5+3*g.random(), i+seed)

# ---------- 塔 ----------
def tower():
    I = Inner('tower', Plan(hard=True), seed=51, cell=.3, open=True); I.clear = I.bare = True; I.voidy = True; I.rays = 28; b = I.b; b.aod = 2.4; g = np.random.default_rng(77)
    R, RH, RP, RE, RS = 58., 13., 9., 10., 29.; ang = [15., 75., 135., 195., 255., 315.]; yy = [0., 6., 12., 18., 24., 30.]; YT = 38.; C = [(R*np.sin(np.radians(a)), R*np.cos(np.radians(a))) for a in ang]; D = []; S = []
    disc = lambda x, z, r, y: (D.append((x, z, r, y)), I.plan.room(x, z, r, y, 30.))
    for i, (x, z) in enumerate(C): disc(x, z, RE if i == 0 else RH, yy[i])
    def strip_(p, q, w, ya, yb, n): p, q = A(p), A(q); u = (q-p)/np.linalg.norm(q-p); S.append((p, u, np.linalg.norm(q-p), w, ya, yb, n)); I.plan.hall([(*(p-u*.6), ya), (*(q+u*.6), yb)], w/2, 30.)
    links = {i: [] for i in range(6)}
    for i in range(5):
        a, c = A(C[i]), A(C[i+1]); u = (c-a)/np.linalg.norm(c-a); m = (a+c)/2; ym = (yy[i]+yy[i+1])/2; r0 = RE if i == 0 else RH; disc(m[0], m[1], RP, ym); th = (np.arctan2(u[1], u[0]), np.arctan2(-u[1], -u[0]))
        p0, p1, p2, p3 = a+u*r0, m-u*RP, m+u*RP, c-u*RH; n1 = max(15, int(np.linalg.norm(p1-p0)/.47)); n2 = 15; strip_(p0, p1, 5.4, yy[i], ym, n1); strip_(p2, p3, 5.4, ym, yy[i+1], n2); pagestair(I, p0, p1, 5.4, yy[i], ym, n1, i*3); pagestair(I, p2, p3, 5.4, ym, yy[i+1], n2, i*3+1); links[i].append(u); links[i+1].append(-u)
        with b.at(m[0], ym, m[1]): pagehall(b, RP, 20+i, '#ded0ea' if i % 2 else '#efdcc0', 1, th); b.on((0, .012, 0), lambda b: (circle(b, 3.1, .06, 0), circle(b, 2.8, .025, 0), [put_strokes(b, [[A([np.cos(q-.05), np.sin(q-.05)])*2.8, A([np.cos(q), np.sin(q)])*5.2, A([np.cos(q+.05), np.sin(q+.05)])*2.8, A([np.cos(q), np.sin(q)])*2.6]], 0, INKD) for q in np.arange(8)/8*TAU]))
        for q in (1.0, -1.0): e = np.arctan2(u[1], u[0])+q*np.pi/2; b.on((m[0], ym, m[1]), curl, RP, e-.55, e+.55, 1.5)
        I.room(f'p{i+1}', m[0], m[1], RP, 26+i+(i > 3), True); v = A([-u[1], u[0]]); v = v if v @ m > 0 else -v
        for k, q in enumerate((-.9, .9)): p = m+v*RP*.80*np.cos(q*.8)+u*RP*.80*np.sin(q*.8); b.on((p[0], ym, p[1]), paperlamp, 1.7, '#ffcf8a' if i % 2 else '#cdb0ff', 1.6, 10., k == 0)
        if i in (1, 3): p = m+v*RP*.76; I.chests.append([r2v(p[0]), r2v(ym), r2v(p[1]), round(float(np.arctan2(-v[0], -v[1])), 3)])
    # 頂上へ: いちばん大きな階段
    a = A(C[5]); u = -a/np.linalg.norm(a); p0, p1 = a+u*RH, u*-RS; strip_(p0, p1, 9.0, yy[5], YT, 40); pagestair(I, p0, p1, 9.0, yy[5], YT, 40, 40); links[5].append(u); disc(0, 0, RS, YT)
    def heights(x, z, y):
        o = np.array(y, float, copy=True)
        for p, u, L, w, ya, yb, n in S: dx, dz = x-p[0], z-p[1]; s_ = dx*u[0]+dz*u[1]; t = -dx*u[1]+dz*u[0]; o = np.where((np.abs(t) <= w/2+.4) & (s_ >= -.7) & (s_ <= L+.7), ya+(yb-ya)*np.clip(np.floor(np.clip(s_/L, 0, 1)*n+1), 0, n)/n, o)
        for cx, cz, r, yv in D: o = np.where(np.hypot(x-cx, z-cz) <= r+.12, yv, o)
        return o
    I.tops.append(heights)
    # ===== 広間 =====
    tint = ['#e9dcc4', '#dcd3ee', '#e6d4e8', '#f3dfbe', '#cdd3e6', '#d9cdea']; frames = []
    for i, (x, z) in enumerate(C):
        th = np.radians(ang[i])+np.pi; c, s_ = np.cos(th), np.sin(th); W = lambda lx, lz, c=c, s_=s_, x=x, z=z: (x+lx*c+lz*s_, z-lx*s_+lz*c); frames.append(W); r = RE if i == 0 else RH; gp = [np.arctan2(v[0]*s_+v[1]*c, v[0]*c-v[1]*s_) for v in links[i]]
        with b.at(x, yy[i], z, th):
            pagehall(b, r, i+1, tint[i], 1 if i == 0 else 2, gp)
            if i: inkwall(b, r+.55, 1.22, 9.5+i*.4, i*5+2)
            if i: [b.on((0, 0, 0), curl, r, q-.32, q+.32, 1.5) for q in ((np.pi/2,) if i < 5 else ())]
    # 入口: 本の表紙の扉
    with b.at(C[0][0], 0, C[0][1], np.radians(ang[0])+np.pi):
        z = -9.1; [b.on((q*2.1, 0, z+.35, q*.42), 'box', (q*1.9, 4.2, 0), (3.8, 8.4, .34), Paint(LEA, '#54407a', var=.04, us=.5), r=.08) for q in (-1, 1)]; [b.on((q*2.1, 0, z+.35, q*.42), lambda b: (b.box((q*1.9, 4.2, .19), (3.3, 7.8, .05), Paint(LEA, '#6b549a', var=.04), r=.02), b.on((q*1.9, 4.6, .23), 'icon', 'star' if q < 0 else 'leaf', 1.5, GOLD, .05), [b.box((q*1.9+sx*1.5, 4.2+sy*3.75, .22), (.5, .5, .10), GOLD, r=.03) for sx in (-1, 1) for sy in (-1, 1)])) for q in (-1, 1)]
        for k in range(5): b.quad((-2.0-.02*k, 0, z-.25*k), (2.0+.02*k, 0, z-.25*k), (1.9, 7.9-.1*k, z-.12-.25*k), (-1.9, 7.9-.1*k, z-.12-.25*k), Paint(NON, '#fff6e4', slot=GLOW, em=.5+.05*k) if k == 0 else WHITE)
        linetext(b, -5.2, 5.2, -5.0, 4.6, 12, .52, .012, 5); [b.on((q*4.3, 0, -6.2), paperlamp, 1.9, '#ffcf8a', 1.7, 10., True) for q in (-1, 1)]; b.on((6.6, 0, 1.0, -.6), lambda b: (tome(b, 1.7, 1.2, .34, Paint(LEA, '#8a3a3f')), b.on((.1, .34, .05, .3), tome, 1.5, 1.1, .30, Paint(LEA, '#35507a'))))
    W = frames[0]; I.spot('exit', *W(0, -7.4), ang[0]+180); I.spot('entry', *W(0, -4.6), ang[0]+180); I.light(*[W(0, -6.5)[0], 4.5, W(0, -6.5)[1]], '#fff0d8', 1.6, 14, dyn=False)
    # 舞台
    sets = [None, set1, set2, set3, set4, set5]; acc = [None, '#d9c2ff', '#c9a6ff', '#ffbe78', '#aebcf0', '#dcb8ff']; MZ = -4.6
    for i in range(1, 6):
        W = frames[i]; mx, mz = W(0, MZ); yw = ang[i]+180; y = yy[i]
        with b.at(mx, y, mz, np.radians(yw)): sets[i](b)
        I.spot(f'mem{i}', mx, mz, yw); px, sgn = (-4.4, 1) if i != 2 else (4.4, -1); cx, cz = W(px, MZ+6.0); tx, tz = W(0, MZ+.6); I.spot(f'mem{i}_c', cx, cz, np.degrees(np.arctan2(tx-cx, tz-cz))); I.room(f'mem{i}', *C[i], RH, 26+i, False)
        lx, lz = W(1.5, MZ+3.6); I.light(lx, y+10.5, lz, '#fff1da', (0, 4.6, 2.6, 3.4, 4.2, 4.6)[i], 26, size=.8, dyn=False); lx, lz = W(0, MZ-1.2); I.light(lx, y+4.8, lz, acc[i], 1.9 if i != 3 else 1.2, 13, size=.5, dyn=False)
        for q in (-1, 1): lx, lz = W(q*9.6, 4.6 if i < 5 else 3.4); b.on((lx, y, lz), paperlamp, 1.8, acc[i], 1.3, 9., q > 0)
        o = A([mx, y, mz]); f_ = A([W(0, MZ+1)[0]-mx, 0, W(0, MZ+1)[1]-mz])
        def cone(k, o=o, f_=f_, c=acc[i]): [k.grid([[tuple(o+f_*.6+A([0, h, 0])+A([np.cos(a), 0, np.sin(a)])*(4.2-(4.2-.8)*h/15)*s2-f_*h*.10) for a in np.arange(16)/16*TAU] for h in np.linspace(0, 15, 8)], Paint(NON, c, var=0), closed=True, flip=True) for s2 in (1., .6)]
        I.shafts.append((f'm{i}', cone, lambda P, y=y: .05*sstep(0, 3, P[:, 1]-y)*sstep(15, 7, P[:, 1]-y)))
    LW = [None, [[(-46, 6.6), (-42, 7.0), (-38, 6.8)], [(-42, 7.0), (-41.6, 7.5)]]+[[(a, 5.4+.5*np.sin(a*.3)) for a in np.arange(s, s+14, 2)] for s in (-60, 34, 44)], [[(q*18+5*np.cos(t), 6.2+1.1*np.sin(t)) for t in np.linspace(0, TAU, 14)] for q in (-2.4, 2.4)], None, [[(a, 8.6-(a % 7)*.2), (a-1.1, 6.6-(a % 5)*.5)] for a in np.arange(-64, 65, 4.1)], [[(-22+q*np.cos(t)*1.0, 6.4+q*.235*np.sin(t)) for t in np.linspace(0, TAU, 20)] for q in (9.5, 12., 14.5)]]
    for i in range(1, 6):
        with b.at(C[i][0], yy[i], C[i][1], np.radians(ang[i])+np.pi): LW[i] and chalk(b, RH+.55, LW[i], .04); stars(b, RH+.55, 26 if i in (3, 5) else 10, 62, 4.6, 8.8, i)
    for p in ((2.2, 6.6), (-7.4, 3.6)): I.flower(*frames[5](*p))
    I.flower(*frames[1](6.6, 7.2)); I.chests.append([*(lambda q: (r2v(q[0]), yy[3], r2v(q[1])))(frames[3](8.6, -4.6)), round(float(np.radians(ang[3]+180-60)), 3)])
    # ===== まんなかの柱: 頁の束が、ねじれながら積みあがる =====
    y = -58.; i = 0; an = .3
    while y < YT-2.2:
        h = g.uniform(1.8, 3.4); h = min(h, YT-1.6-y); hx = 21.5+2.6*np.sin(i*.8)+1.5*np.sin(i*2.1); hz = hx*.80; an += .135; ox, oz = 1.2*np.sin(i*.7), 1.2*np.cos(i*.9)
        with b.at(ox, y, oz, an):
            if i % 6 == 3: b.box((0, h/2, 0), (hx*2+1.4, h*.6, hz*2+1.2), Paint(LEA, ['#54407a', '#7a3036', '#2f4a72', '#7a5f34'][i//6 % 4], var=.03, us=.2), r=0); b.box((0, h/2, 0), (hx*2+1.5, h*.12, hz*2+1.3), GOLD, r=0)
            else:
                k = 4
                for j in range(k): e = g.uniform(-.4, .4); b.on((g.uniform(-.3, .3), h*(j+.5)/k, g.uniform(-.3, .3), g.uniform(-.03, .03)), slab, (0, 0, 0), (hx*2+e, h/k*.95, hz*2+e), (PAGE, PAGE2, WHITE)[(i+j) % 3])
            if i % 3 == 1: q = g.choice([-1, 1]); ribbon(b, q*hx*.5, 0, q*(hz+.2), 9+5*g.random(), i, .9)
        y += h; i += 1
    # ===== 頂上: ひらいた年代記。破られた頁のあとが残る =====
    yb = np.radians(135.); NE = A([np.sin(yb), np.cos(yb)])
    with b.at(0, YT, 0, yb):                                          # 局所 +z = 北東(裂け目のほう)
        for q in (-1, 1):
            nx, nz = 12, 22; X = np.linspace(0, 33.5, nx+1); Z = np.linspace(-31, 31, nz+1); P = np.array([[(q*xx, .02-.0*xx if np.hypot(xx, zz) < 30 else .02+(.045*(np.hypot(xx, zz)-30))**1*1.2, zz) for zz in Z] for xx in X]); b.grid(P, Paint(PAP, '#ffffff', var=.02, us=.35), shade=np.broadcast_to(A(hexc('#efe6d4')), P.shape)*(1-.10*np.exp(-X/1.2))[:, None, None], flip=q < 0)
            for k in range(6): h = .28; e = .25*k+g.uniform(0, .2); slab(b, (q*(16.8+e*.2), -.02-h*(k+.5), 0), (33.6+e, h*.96, 62.2+e), (PAGE, PAGE2, WHITE)[k % 3].dim(.98-.03*k), 7., 'y+')
            b.box((q*17.4, -1.98, 0), (35.4, .42, 64.4), Paint(LEA, '#54407a', var=.03, us=.2), r=.06); [b.box((q*34.2, -1.96, s*31.3), (2.6, .50, 2.6), GOLD, r=.05) for s in (-1, 1)]
            linetext(b, *((3.0, 25.5) if q > 0 else (-25.5, -3.0)), -25, 25, 21, 1.05, .03, 60+q, INKD.dim(1.7), lambda x, z: np.hypot(x, z) < 27.6 and np.hypot(x, z-8.) > 6.6 and np.hypot(x, z+4) > 3.2 and not (abs(x) < 7 and z < -20))
        put_strokes(b, [[(-.05, z0), (.05, z0), (.05, z0+4.0), (-.05, z0+4.0)] for z0 in np.arange(-30, 30, 4.05)], .035, INKD); [b.box((0, .03, z0), (.9, .05, .10), RIB, r=0) for z0 in np.arange(-27, 15, 3.4)]
        with b.at(0, 0, 8.): circle(b, 6.0, .12, .035); circle(b, 5.5, .04, .035); ringtext(b, 4.75, .78, .035, 91, skip=.0); circle(b, 4.0, .05, .035)
        n = 15; zz = np.linspace(15.5, 30.5, n); hh = .5+1.5*g.uniform(.2, 1, n); P = [[(.05, 0, v) for v in zz], [(.12, h*.55, v+.05) for h, v in zip(hh, zz)], [(-.10, h, v+g.uniform(-.3, .3)) for h, v in zip(hh, zz)]]; b.grid(P, WHITE, both=True); b.grid([[(x+.18, y*.7, z_+.1) for x, y, z_ in r_] for r_ in P], PAGE2, both=True); b.wall(0, 23, .35, 7.6, 0, 0, 1.6)       # 破り取られた頁の、残った根もと
        for a_, H_, l in ((62, 11.5, -.16), (118, 10., .14), (-62, 12.5, .18), (-112, 9.5, -.12), (160, 9., .1), (-158, 10.5, -.1)): t = np.radians(a_); b.on((26.6*np.sin(t), 0, 26.6*np.cos(t), t), quill, H_, l)
        for a_, w, h, bn in ((84, 8, 10, 1.4), (-86, 9, 11, 1.6), (38, 6, 7.5, 1.1), (-40, 6.5, 8, 1.2), (138, 7, 8, 1.2), (-134, 7, 9, 1.3)): t = np.radians(a_); b.on((29.4*np.sin(t), h*.42, 29.4*np.cos(t), t+np.pi, .16), sheet, w, h, bn, WHITE, 7)
        for a_, s in ((100, 1.), (-100, 1.2), (48, .9), (-50, 1.), (146, .8)): t = np.radians(a_); b.on((25.4*np.sin(t), 0, 25.4*np.cos(t), t+.5), lambda b: (tome(b, 3.*s, 2.2*s, .62*s, Paint(LEA, '#7a3036')), b.on((.2, .62*s, .1, .35), tome, 2.6*s, 1.9*s, .5*s, Paint(LEA, '#2f4a72')), b.on((-.1, 1.12*s, 0, -.2), tome, 2.1*s, 1.5*s, .42*s, Paint(LEA, '#7a5f34')), b.wall(0, 0, 1.5*s, 1.1*s, 0, 0, 1.4)))
        for k in range(46): t = k/46; a_ = k*.78; q = 34+16*t+5*np.sin(k); b.on((q*np.sin(a_)*(1-.55*t), 4+62*t+4*np.sin(k*1.7), q*np.cos(a_)*(1-.55*t)+46*t, k, g.uniform(-1.1, 1.1), g.uniform(-1.1, 1.1)), sheet, *(lambda s: (s, s*1.35))(g.uniform(1.6, 3.6)), g.uniform(-.7, .7), PAGE, 2, False)
    B = NE*8.; BC = -NE*4.; I.spot('boss', *B, -45); I.spot('boss_c', *BC, 135); I.room('top', 0, 0, RS, 33, False)
    # ===== 墨の闇: はるかな頁の壁と、漂う紙 =====
    far = Paint(PAP, '#5a5478', var=.04, us=.05); farl = Paint(NON, '#2c2742', var=0)
    for a0 in np.radians([20, 80, 140, 200, 260, 320]):
        n = 8; aa = a0+np.linspace(-.44, .44, n+1); q = 124+10*np.sin(np.linspace(0, np.pi, n+1)); Y = np.linspace(-62, 70, 5); P = np.stack([np.stack([q*np.sin(aa), np.full(n+1, v)+6*np.sin(aa*3), q*np.cos(aa)], 1) for v in Y]); b.grid(P, far, both=True)
        v = 60.; k = 0
        while v > -52:                                                  # 段落のある、行の並び
            m = n if k % 6 else max(3, int(g.uniform(.45, .9)*n)); w = .42; Pa = [[(qq*.994*np.sin(t), v+6*np.sin(t*3)+dy, qq*.994*np.cos(t)) for qq, t in zip(q[1:m], aa[1:m])] for dy in (-w, w)]; len(Pa[0]) > 1 and b.grid(Pa, farl, both=True, var=0); v -= 2.9 if k % 6 else 6.2; k += 1
    for k in range(120):
        a_ = g.uniform(0, TAU); q = g.uniform(34, 41) if k % 4 == 0 else g.uniform(76, 104); v = g.uniform(-34, 34 if k % 4 == 0 else 62); s = g.uniform(1.4, 3.8); b.on((q*np.sin(a_), v, q*np.cos(a_), g.uniform(0, 6), g.uniform(-1.2, 1.2), g.uniform(-1.2, 1.2)), sheet, s, s*1.35, g.uniform(-.7, .7), PAGE, 2, False)
    # ===== 光 =====
    sd = unit(A([.62, .56, -.62])); col = slin(hexc('#ffe2c6'))*1.75; I.sun = [(sd, lambda P: np.where(P[:, 1:2] > YT-3.5, 1., 0.)*col*sstep(YT-3.5, YT-.5, P[:, 1:2]), .03)]; I.sky = tuple(slin(hexc('#9c96cc'))*.62); I.bounce = 1.15
    I.ceilf = lambda XX, ZZ, D_, Y, H: np.full(XX.shape, 999.)
    I.zones = [dict(x=0, z=0, r=30, f=13, air=dict(up='#b9aed6', dn='#9a8aa0', amb=.30, fog='#c9a9b4', d=.0022, max=.5, sky='#4d5190', stars=.55, cloud='#ffdccb', cloud2='#7a74a8', glow='#ffe6d8', glowk=.5, keyk=.9))]
    I.air = dict(up='#8f86ba', dn='#5a5078', amb=.20, body=1.9, fog='#221d38', d=.0052, max=.82, key='#fff1da', keyk=.6, keyd=[.50, .80, -.36], shadow=.6, sky='#0e0c1a', stars=.25, glow='#5a4a8a', glowk=.5, cloud='#2e2848', cloud2='#15121f', far=230)
    return I.finish((-74, -74, 74, 74), 20.)
def slab(b, c, size, paint, step=8., skip=''):
    """大きな紙の板。K.box より粗く割る(面を食わないように)"""
    h = A(size)/2; c = A(c); P, N, U, F = [], [], [], []; o = 0
    for ax in range(3):
        for sg in (-1, 1):
            if 'xyz'[ax]+('+' if sg > 0 else '-') in skip.split(): continue
            a, d = (ax+1) % 3, (ax+2) % 3; na = max(1, int(np.ceil(2*h[a]/step))); nd = max(1, int(np.ceil(2*h[d]/step))); u, v = np.meshgrid(np.linspace(-1, 1, na+1), np.linspace(-1, 1, nd+1)); u, v = u.ravel(), v.ravel(); Q = np.zeros((len(u), 3)); Q[:, ax] = sg*h[ax]; Q[:, a] = u*h[a]; Q[:, d] = v*h[d]; n = np.zeros(3); n[ax] = sg; i = (np.arange(nd)[:, None]*(na+1)+np.arange(na)).ravel()+o; P.append(Q+c); N.append(np.tile(n, (len(u), 1))); U.append(np.stack([Q[:, a], Q[:, d]], 1)); F.append(np.concatenate([np.stack([i, i+1, i+na+2], 1), np.stack([i, i+na+2, i+na+1], 1)])); o += len(u)
    b.emit(np.concatenate(P), np.concatenate(N), np.concatenate(U), np.concatenate(F), paint)
def r2v(v): return round(float(v), 2)
def paperlamp(b, h=1.8, col='#ffcf8a', k=1.4, rng=9., dyn=False):
    """紙の灯籠(墨の細い柱に、折り紙の火袋)"""
    b.lathe([(.22, 0), (.20, .05), (.05, .12), (.028, .3), (.028, h-.42)], INKP, seg=8); b.lathe([(.05, h-.44), (.20, h-.28), (.24, h-.05), (.17, h+.16), (.05, h+.22)], Paint(PAP, col, slot=GLOW, em=.55, var=.03), seg=8, sharp=20); b.lathe([(.07, h+.21), (.05, h+.27), (0, h+.30)], INKP, seg=8); b.light(0, h, 0, col, k, rng, 1, 0 if dyn else 2); b.post(0, 0, .2, 0, h)
