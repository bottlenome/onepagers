"""エルフの里: 根と枝に抱かれた木の実の家。笠はうろこの木片、灯りは釣鐘の花のかたち。
家は「殻(回転体)+笠+抱く根」、店と宿は木の実を縦に切った断面に売り場を開ける"""
from arch_shop import *
from arch_mark import *
from arch_root import spl, root, twine, carve, tag, CORD, TAG
from arch_site import mesh
SHELL = Paint(WOOD, slot=1, gloss=.18, var=.02, hue=.01, us=.36); SCALE = Paint(WOOD, slot=2, gloss=.12, var=.15, hue=.035, us=1.1); FLESH = Paint(PLA, '#ecd7ae', var=.02, us=.5)
TW = Paint(BAR, '#a98d6e', var=.06, us=.40); TWD = TW.dim(.72); MOS = Paint(GRS, '#7d9a4c', var=.05, us=.6); LEAFP = Paint(GRS, '#86a850', var=.05, us=.5); PETAL = Paint(NON, '#ffe0a0', slot=GLOW, em=.24, var=.03); COPPER = Paint(MET, '#c07a4e', gloss=.85, var=.06); DK = Paint(WOOD, '#a48a6c', var=.14, us=2.); MSTONE = Paint(ROC, '#9aa08c', var=.10, hue=.03, us=.6, dirt=.5)
EP = {1: '#d3a76c', 2: '#7f8a4c', 3: '#a07a55', 4: '#4f8f86'}
rot2 = lambda a: (np.sin(a), np.cos(a))

def prof_fn(Q): Q = A(Q); o = np.argsort(Q[:, 1]); return lambda y: float(np.interp(y, Q[o, 1], Q[o, 0]))
def shell(b, prof, zf=None, rib=15, m=36, tone=1.):
    """木の実の殻。prof=[(半径,高さ)] 下から。zf: この面で前を切り落とす。半径を返す関数 r(y) を返す"""
    n = 11 if not b.lo else 5 if not b.far else 4; Q = spl(prof, n); f = prof_fn(spl(prof, 40)); m = m if not b.lo else 14 if not b.far else 10; pt = SHELL.but(us=.36 if not b.lo else .12)
    P = []; S = []
    for i, (r, y) in enumerate(Q):
        a = np.arccos(np.clip(zf/r, -1, 1)) if zf is not None and r > zf else 0.; t = np.linspace(a, TAU-a, m+1) if zf is not None else np.arange(m)/m*TAU; w = 1+(.016*np.cos(rib*t) if not b.lo else 0)
        if zf is not None: w = np.where((np.arange(m+1) == 0) | (np.arange(m+1) == m), 1, w)
        P.append(np.stack([r*w*np.sin(t), np.full(len(t), y), r*w*np.cos(t)], 1)); S.append(tone*(1-.13*(.5-.5*np.cos(rib*t))*(0 if b.lo else 1))*(.84+.16*sstep(0, 1.6, y))*(1+.05*np.sin(3*t+y*1.3)))
    b.grid(P, pt, closed=zf is None, shade=A(S)); return f
def cap(b, prof, rb, tw=.82, te=.68, th=.078, moss=.35, seg=20, seed=0, soffit=True, beams=12, paint=SCALE):
    """木の実の笠。prof=[(半径,高さ)] 下のふち→頂。うろこの木片を下から重ねる。rb: 軒裏の内側の半径"""
    Q = spl(prof, 48); s = np.concatenate([[0], np.cumsum(np.linalg.norm(np.diff(Q, axis=0), axis=1))]); L = s[-1]; r0, y0 = prof[0]; R = lambda t: np.interp(t, s, Q[:, 0]); Y = lambda t: np.interp(t, s, Q[:, 1])
    if soffit: b.lathe([(rb, y0+.30), (r0*.97, y0+.02)], TIMB.dim(.55), seg=seg, losg=10, sharp=80)
    if b.lo: b.lathe([tuple(p) for p in spl(prof, 7 if not b.far else 5)], paint.but(surf=TIL, var=.03), seg=12, losg=12 if not b.far else 9, sharp=80); return
    tg = np.gradient(Q, axis=0); tg /= np.linalg.norm(tg, axis=1)[:, None]+1e-9; sag = np.abs(np.gradient(np.unwrap(np.arctan2(tg[:, 1], tg[:, 0])), s))*(te*1.5)**2/8; q = np.linspace(0, len(Q)-1, 11).astype(int); base = Q-np.stack([tg[:, 1], -tg[:, 0]], 1)*np.clip(.035+sag*1.25, .05, .20)[:, None]          # 下地は、まっすぐなうろこの下にかくれる深さへ
    b.lathe([(r0*.97, y0+.02)]+[(max(r, 0), y) for r, y in base[q[1:]]], paint.dim(.62), seg=seg, sharp=80); g = np.random.default_rng(seed+5)
    if soffit and beams:
        for i in range(beams): a = (i+.5)/beams*TAU; b.beam((rb*np.sin(a), y0+.24, rb*np.cos(a)), (r0*.95*np.sin(a), y0-.02, r0*.95*np.cos(a)), .10, .11, TIMB, r=0, skip='y+ y-')
    rows = int(L/te); T = []
    for j in range(rows):
        t0 = j*te; r = R(t0)
        if r < .42: break
        k = max(6, int(round(TAU*r/tw))); a = (np.arange(k)+.5*(j % 2)+g.uniform(-.06, .06, k))/k*TAU; T.append(np.stack([a, np.full(k, np.pi/k*1.08), np.full(k, t0), np.full(k, min(L, t0+te*1.5)), np.full(k, j)], 1))
    a, h, t0, t1, row = np.concatenate(T).T; k = len(a); bot = th*(1+g.uniform(-.25, .5, k)); dt = g.uniform(-.05, .05, k); cor = te*.27
    dR = np.gradient(Q[:, 0], s); dY = np.gradient(Q[:, 1], s)
    def pt(A_, t, el): nr, ny = np.interp(t, s, dY), -np.interp(t, s, dR); q = np.maximum(np.hypot(nr, ny), 1e-6); r = R(t)+nr/q*el; return np.stack([r*np.sin(A_), Y(t)+ny/q*el, r*np.cos(A_)], 1)
    tm = (t0+t1)/2; nr, ny = np.interp(tm, s, dY), -np.interp(tm, s, dR); n = unit(np.stack([nr*np.sin(a), ny, nr*np.cos(a)], 1)); dn = -unit(np.stack([np.interp(tm, s, dR)*np.sin(a), np.interp(tm, s, dY), np.interp(tm, s, dR)*np.cos(a)], 1)); tn = unit(n+g.normal(0, .06, (k, 3))+dn*.10); ln = unit(dn+n*.25); z = np.zeros(k)
    V = [pt(a-h, t1, z+.012), pt(a+h, t1, z+.012), pt(a+h*.97, t0+cor+dt, bot), pt(a, t0+dt, bot*1.1), pt(a-h*.97, t0+cor+dt, bot)]; W = [pt(a+h*.97, t0+cor+dt+.01, z), pt(a, t0+dt+.01, z), pt(a-h*.97, t0+cor+dt+.01, z)]
    VV = np.stack(V+W, 1).reshape(-1, 3); NN = np.stack([tn]*2+[unit(tn+ln*.35)]*3+[ln]*3, 1).reshape(-1, 3); uo = g.uniform(0, 1, (k, 1, 2)); UU = (np.array([(-.5, 1), (.5, 1), (.5, .25), (0, 0), (-.5, .25), (.5, .2), (0, -.05), (-.5, .2)])[None]*[tw, te]*paint.us*.9+uo).reshape(-1, 2)
    f = np.array([(0, 1, 2), (0, 2, 3), (0, 3, 4), (2, 3, 6), (2, 6, 5), (3, 4, 7), (3, 7, 6)]); F = (f[None]+np.arange(k)[:, None, None]*8).reshape(-1, 3); cl = (1+g.uniform(-paint.var, paint.var, k)*1.3)[:, None]*(1+g.uniform(-paint.hue, paint.hue, (k, 3))); cl[g.uniform(size=k) < .08] *= .76
    q = np.clip(np.sin(a*2+seed)*.35+np.cos(a*3.1+row*.7+seed)*.3+moss*1.5-.55+g.normal(0, .12, k), 0, 1)[:, None]*.8; cl = cl*(1-q)+cl*np.array([.78, 1.12, .52])*q; sh = np.repeat(cl, 8, 0)*np.tile([.80, .80, 1., 1.05, 1., .42, .42, .42], k)[:, None]; b.emit(VV, NN, UU, F, paint, raw=True, shade=sh, var=0, lift=.10)
def bigleaf(b, p, a, L=1.5, W=1.0, rise=.35, droop=.7, paint=LEAFP, fold=.16):
    """一枚の大きな葉。p から a の向きへのび、先が垂れる"""
    n = 6 if not b.lo else 3; s, c = rot2(a); G = []
    for i in range(n+1): t = i/n; w = W/2*np.sin(np.pi*min(1, t**.75*.97+.03))**.8*(1 if t < 1 else .05); y = rise*np.sin(t*np.pi*.62)-droop*t**2.4; x = L*t*(1-.10*t); G.append([(p[0]+s*x+c*u*w, p[1]+y+abs(u)*w*fold*2-.05*(u == 0), p[2]+c*x-s*u*w) for u in (-1, 0, 1)])
    b.grid(G, paint, both=True, shade=A([[1., .80, 1.]]*(n+1)), flip=False)
def bell(b, x, y, z, k=1., cord=.35, light=0, col='#ffd48a'):
    """釣鐘の花の灯り。x,y,z=つるす点"""
    if cord: b.tube([(x, y, z), (x+.02, y-cord*.5, z), (x, y-cord, z)], .012*k, TWD, seg=3, cap=False)
    y -= cord; b.lathe([(.19*k, -.36*k), (.155*k, -.25*k), (.135*k, -.12*k), (.07*k, -.02*k), (0, 0)], PETAL, seg=7, c=(x, y, z), losg=5); b.lathe([(.0, -.20*k), (.13*k, -.27*k)], PETAL.but(em=.55), seg=6, c=(x, y, z)); b.lathe([(.075*k, -.05*k), (.05*k, .02*k), (0, .06*k)], LEAFP.dim(.8), seg=5, c=(x, y, z))
    if light: b.light(x, y-.3*k, z, col, light, 7.5, 0, 0)
def rwin(b, f, a, y, r=.46, lit=None, sill=None, cross=True):
    """殻の面に沿う丸窓。f: 半径の関数 a: 正面からの角"""
    e = .2; dr = (f(y+e)-f(y-e))/(2*e); q = np.hypot(1, dr); s, c = rot2(a); Z = A([s, -dr, c])/q; X = A([c, 0, -s]); M = np.eye(4); M[:3, 0] = X; M[:3, 1] = np.cross(Z, X); M[:3, 2] = Z; M[:3, 3] = (f(y)*s, y, f(y)*c); g = GLASS if (lit if lit is not None else b.u() < .85) else DARKGLASS
    with b.mat(M):
        n = 12 if not b.lo else 8; b.prism([(r*np.cos(t), r*np.sin(t)) for t in np.arange(n)/n*TAU], -.12, .045, g)
        if b.far: return
        if b.lo: b.prism([(r*1.22*np.cos(t), r*1.22*np.sin(t)) for t in np.arange(8)/8*TAU], -.12, .02, TIMB); return
        b.tube([((r+.03)*np.cos(t)*(1+.03*np.sin(3*t+a)), (r+.03)*np.sin(t), .06) for t in np.arange(12)/12*TAU], .085, TIMB, seg=6, closed=True)
        if cross: b.box((0, 0, .06), (.05, r*2, .05), TIMB, r=0, skip='y+ y- z-'); b.box((0, 0, .06), (r*2, .05, .05), TIMB, r=0, skip='x+ x- z-')
        if sill: b.box((0, -r-.12, .16), (r*1.9, .16, .30), TIMB, r=.03); [b.card((x*r*.9, -r+.08+b.u(-.04, .06), .24), (b.u(-.4, .4), .5, 1), .36, .36, 2 if i % 3 else 1, sill if i % 3 else '#6f9448', roll=b.u(0, 6), sway=.15, ao=.9) for i, x in enumerate(np.linspace(-1, 1, 6))]
def bay(b, z0, z1, w=1.3, h=2.35, col='#7f5a48', hood=True, light=1.3, side=1):
    """殻から前へ出る戸口。丸い戸と、ひさしの大きな葉"""
    k = w/2+.30; ys = h-w/2; o = [(k*np.cos(t)*(1.05 if t < .1 or t > 3. else 1), max(ys+(k)*np.sin(t), 0)) for t in np.linspace(0, np.pi, 11)]; P = [(k*1.08, -.5)]+o+[(-k*1.08, -.5)]
    b.prism(P, z0, z1, SHELL.dim(.93)); b.wall(0, (z0+z1)/2, k, (z1-z0)/2, 0, -1, h+.2)
    if b.far: b.quad((-w/2, 0, z1+.03), (w/2, 0, z1+.03), (w/2, h*.9, z1+.03), (-w/2, h*.9, z1+.03), Paint(WOOD, col)); return
    with b.at(0, 0, z1): b.door(0, w, h, Paint(WOOD, col, var=.10), arch=True, depth=.02, step=False, side=side, y=0) if not b.lo else b.prism([(w/2, 0)]+[(w/2*np.cos(t), ys+w/2*np.sin(t)) for t in np.linspace(0, np.pi, 6)]+[(-w/2, 0)], 0, .05, Paint(WOOD, col))
    if b.lo: return
    root(b, [(-k*1.05, -.3, z1+.02), (-k*1.02, 1.0, z1+.06), (-k*.92, ys+.35, z1+.06), (-.1, ys+k*1.02, z1+.10), (k*.9, ys+.4, z1+.06), (k*1.08, 1.1, z1+.04), (k*1.12, -.3, z1+.10)], .13, .10, 6, .03, int(w*70), TW, n=13)
    if hood: [bigleaf(b, (q*.34, ys+k+.02, z1-.10), q*.62, 1.55, 1.05, .22, .62, LEAFP.but(col=LEAFP.col*(.92+.1*q))) for q in (-1, 1)]; bigleaf(b, (0, ys+k+.10, z1-.12), 0, 1.35, .95, .30, .45, LEAFP)
    b.rock((0, -.02, z1+.55), (1.9, .30, 1.1), MSTONE, sub=1, yaw=0.); light and bell(b, side*(k+.20), ys+.42, z1+.18, .95, .22, light)
def cradle(b, f, R0, angs, y1=2.8, over=None, seed=0, w=.24, reach=2.2, paint=TW):
    """殻を抱く根。angs=[度]。over=(r(t) の点列) を渡すと、笠のふちを越える根もつくる"""
    for i, d in enumerate(angs):
        a = np.radians(d); dr = .28*np.sin(i*2.1+seed); q = lambda r, y, e: (r*np.sin(a+dr*e), y, r*np.cos(a+dr*e)); H = y1*(.72+.28*np.sin(i*1.7+seed)**2)
        pts = [q(R0+reach, -.45, 1.3), q(R0+reach*.52, .10, .9), q(f(.7)+.20, .62, .45), q(f(H*.6)+.13, H*.6, .1), q(f(H)+.09, H, -.25)]
        if over and i % 2 == 0: pts += [q(over[0][0]+.07, over[0][1]-.05, -.4), q(over[1][0]+.10, over[1][1], -.6), q(over[2][0]+.06, over[2][1], -.9)]
        root(b, pts, w*(1+.25*np.sin(i*3.3)), .035, 7, .05, seed*11+i, paint)
def mossring(b, R, h=.30, out=.75, gap=0.): b.lathe([(R+out, -.25), (R+out*.55, h*.35), (R+.05, h), (R-.4, h*1.1)], MOS, seg=18, sharp=80, losg=8, arc=TAU-2*np.radians(gap), start=np.pi/2+np.radians(gap))
def frond(b, R, n, seed=0, skip=None, k=.7):
    """足もとの羊歯と花"""
    if b.lo: return
    g = np.random.default_rng(seed)
    for i in range(n):
        a = g.uniform(0, TAU)
        if skip and any(abs((a-np.radians(s)+np.pi) % TAU-np.pi) < np.radians(w) for s, w in skip): continue
        r = R+g.uniform(.1, .9); fl = i % 4 == 0; b.card((r*np.sin(a), .22 if not fl else .30, r*np.cos(a)), (np.sin(a), .5, np.cos(a)), k*g.uniform(.8, 1.3)*(1 if not fl else .55), k*g.uniform(.8, 1.2)*(1 if not fl else .55), 1 if not fl else 2, ['#6f9448', '#82a552', '#5d8542'][i % 3] if not fl else ['#f3e9f6', '#f6d38a', '#c9b0e6'][i % 3], roll=g.uniform(-.4, .4), sway=.2, ao=.85)
def stem(b, y, r=.20, L=1.5, a=.6, smoke=True, curl=1.):
    """笠の先の柄。煙ぬき"""
    s, c = rot2(a); Q = root(b, [(0, y-.35, 0), (s*.05, y+L*.35, c*.05), (s*.35*curl, y+L*.78, c*.35*curl), (s*.95*curl, y+L, c*.95*curl)], r*1.25, r*.8, 7, .02, 3, TWD, n=7 if not b.lo else 4); b.lathe([(r*.62, -.02), (r*1.0, .03), (r*.7, .10), (0, .08)], TWD, seg=7, c=tuple(Q[-1])) if not b.lo else None
    if smoke: p = b.pt(Q[-1]+[0, .15, 0]); b.smoke.append([*p])

# ---------- 住まい ----------
@mesh('ev_nut_a', pal=EP, rays=34, aod=3.)
def _(b):
    """どんぐりの家"""
    C = [(4.05, 2.95), (4.16, 3.35), (3.75, 4.45), (2.75, 5.55), (1.45, 6.25), (.22, 6.60)]; f = shell(b, [(2.45, -.6), (2.85, .35), (3.18, 1.5), (3.20, 2.5), (3.02, 3.45)]); cap(b, C, 2.95, seed=1); bay(b, 2.2, 3.65, col='#7a4f45')
    for a, y, s in ((62, 1.62, '#f0b9c4'), (118, 1.75, None), (200, 1.6, None), (298, 1.62, '#f6d38a')): rwin(b, f, np.radians(a), y, .48, sill=s)
    cradle(b, f, 3.1, (34, 92, 150, 236, 268, 326), 2.7, C, 1); mossring(b, 2.95); frond(b, 3.3, 26, 1, ((0, 26),)); stem(b, 6.5, .20, 1.5, .8); b.post(0, 0, 3.25, -1, 3.4)
@mesh('ev_nut_b', pal={**EP, 1: '#dcb888', 2: '#a5603f'}, rays=34, aod=3.)
def _(b):
    """はしばみの塔の家。二階に小さな張り出し"""
    C = [(3.35, 5.05), (3.42, 5.45), (2.85, 6.75), (1.75, 8.1), (.75, 9.1), (.18, 9.75)]; f = shell(b, [(2.2, -.6), (2.55, .4), (2.72, 1.8), (2.62, 3.6), (2.45, 5.5)], rib=13); cap(b, C, 2.4, seed=2, moss=.15); bay(b, 1.8, 3.15, w=1.25, h=2.3, col='#4f6d63')
    for a, y, r, s in ((0, 4.05, .50, None), (70, 1.7, .42, '#c9b0e6'), (105, 4.0, .42, None), (180, 2.4, .42, None), (255, 4.0, .42, None), (292, 1.7, .42, '#f0b9c4')): rwin(b, f, np.radians(a), y, r, sill=s)
    b.lathe([(2.5, 3.02), (3.45, 3.06), (3.45, 3.16), (2.5, 3.18)], TIMB, seg=9, arc=np.radians(100), start=np.radians(40), losg=5)
    if not b.lo:
        for i in range(6): a = np.radians(-46+i*92/5); s, c = rot2(a); b.tube([(3.36*s, 3.1, 3.36*c), (3.40*s, 3.95, 3.40*c)], .035, TW, seg=5, cap=False)
        b.tube([(3.42*np.sin(a), 3.97+.03*np.sin(a*9), 3.42*np.cos(a)) for a in np.radians(np.linspace(-48, 48, 9))], .05, TW, seg=5); [root(b, [(q*1.7, .9, 2.35), (q*2.05, 1.9, 2.6), (q*2.0, 3.0, 2.72)], .13, .07, 6, .03, 5+q, TW) for q in (-1, 1)]
    cradle(b, f, 2.7, (42, 88, 142, 208, 262, 318), 3.6, None, 2); mossring(b, 2.6); frond(b, 2.95, 22, 2, ((0, 28),)); stem(b, 9.6, .15, 1.3, -.9); b.post(0, 0, 2.8, -1, 5.4)
@mesh('ev_nut_c', pal={**EP, 1: '#c1905c', 2: '#8d9a55'}, rays=34, aod=3.)
def _(b):
    """半分うまった胡桃の家。上は苔と花"""
    f = shell(b, [(4.05, -.6), (4.15, .5), (3.85, 1.7), (3.0, 2.9), (1.6, 3.65), (.02, 3.92)], rib=11, m=40); bay(b, 2.6, 4.55, w=1.35, h=2.3, col='#8a5a3c')
    C = [(3.30, 2.62), (2.95, 3.08), (2.1, 3.62), (1.0, 3.98), (.02, 4.10)]; b.lathe([(r, y) for r, y in spl(C, 6 if not b.lo else 4)], MOS, seg=18, sharp=80, losg=9)
    for a, y, r, s in ((58, 1.35, .46, '#f6d38a'), (100, 1.4, .42, None), (300, 1.35, .46, '#c9b0e6'), (250, 1.4, .42, None)): rwin(b, f, np.radians(a), y, r, sill=s)
    if not b.lo:
        for i in range(34): a = i*2.4; r = 3.1*np.sqrt((i+.5)/34); y = np.interp(r, [0, 1, 2.1, 3.0, 3.3], [4.1, 3.98, 3.62, 3.02, 2.62]); b.card((r*np.sin(a), y+.12, r*np.cos(a)), (np.sin(a)*r/4, 1, np.cos(a)*r/4+.3), b.u(.35, .7), b.u(.35, .7), 2 if i % 3 == 0 else 1, ['#f3e9f6', '#f6d38a', '#f0b9c4'][i % 9//3] if i % 3 == 0 else '#7d9f4c', roll=b.u(0, 6), sway=.2, ao=.95)
    cradle(b, f, 4.0, (38, 80, 128, 180, 226, 278, 324), 2.4, None, 3, .28); mossring(b, 4.05, .28, .8); frond(b, 4.4, 24, 3, ((0, 24),)); b.chimney(1.5, -1.3, 2.9, 5.0, .5, .5, MSTONE); b.post(0, 0, 4.0, -1, 2.9)
@mesh('ev_pod', pal={**EP, 1: '#dcb47c', 2: '#6d7f86'}, rays=30, aod=2.6)
def _(b):
    """わらび形の枝からさがる木の実の小屋"""
    Q = twine(b, [(0, -1.2, -2.0), (.3, 2.4, -2.5), (.2, 5.6, -2.2), (0, 8.2, -.6), (0, 8.6, 1.2), (0, 7.4, 2.2), (0, 6.6, 1.2)], 3, .20, .05, .26, .07, 1.6, 7, 4, TW); b.post(0, -2.2, .7, -1, 4)
    if not b.lo: [root(b, [(.2*np.sin(a), .9, -2.1+.2*np.cos(a)), (1.1*np.sin(a), .1, -2.1+1.1*np.cos(a)), (2.1*np.sin(a+.4), -.4, -2.1+2.1*np.cos(a+.4))], .24, .06, 6, .08, 60+i, TW) for i, a in enumerate((.5, 1.9, 3.1, 4.4, 5.6))]; [bigleaf(b, p, a, 1.3, .8, .3, .6) for p, a in (((.1, 8.2, -.9), 2.4), ((.1, 8.5, .2), 1.2), ((-.1, 8.4, .6), -1.4), ((0, 6.8, -1.5), 3.6))]
    with b.at(0, 2.75, 1.1):
        C = [(1.85, 1.72), (1.92, 2.0), (1.55, 2.75), (.8, 3.35), (.10, 3.62)]; f = shell(b, [(.10, -1.0), (.85, -.70), (1.42, .15), (1.55, 1.05), (1.42, 2.0)], rib=11, m=24); cap(b, C, 1.35, .62, .54, .06, .1, 14, 4, beams=0); b.tube([(0, 3.5, 0), (0, 4.6, 0)], .05, CORD, seg=5, cap=False)
        rwin(b, f, 0., .85, .44, True, '#f0b9c4'); rwin(b, f, np.radians(120), .85, .34); rwin(b, f, np.radians(240), .85, .34); bell(b, 0, -.95, 0, 1.1, .25, 1.2)
        if not b.lo:                                            # 縄ばしご
            for q in (-1, 1): b.tube([(1.45+.0, .3, q*.2), (1.62, -1.2, q*.2), (1.7, -2.7, q*.22)], .018, CORD, seg=3, cap=False)
            for i in range(7): y = .1-i*.42; b.tube([(1.50+.03*i, y, -.24), (1.50+.03*i, y, .24)], .024, TW, seg=4)

# ---------- 店 ----------
def cutnut(b, prof, C, zf, x0, x1, h, rb, seed, rib=15, soff=2.75):
    """前を縦に切った木の実。切り口に売り場の口をあける"""
    f = shell(b, prof, zf, rib); X = lambda y: np.sqrt(max(f(y)**2-zf*zf, .01)); ys = np.linspace(-.4, prof[-1][1], 9); out = [(X(y), y) for y in ys]; w = (x1-x0)/2; c = (x0+x1)/2; r = min(w, .9); ih = [(c+w, -.4), (c+w, h-r*.7)]+[(c+w-r+r*np.cos(t), h-r*.7+r*.7*np.sin(t)) for t in np.linspace(.4, np.pi/2, 4)]; il = [(2*c-x, y) for x, y in ih][::-1]
    P = out+[(-x, y) for x, y in out[::-1]]+il[::-1]+ih[::-1]; b.prism(P, zf-.22, zf, FLESH, side=FLESH.dim(.8), shade=None)
    if not b.lo:                                                # 切り口の輪と、口のふち
        root(b, [(x+.02, y, zf+.02) for x, y in out], .10, .09, 6, .0, seed, TW, n=12); root(b, [(-x-.02, y, zf+.02) for x, y in out], .10, .09, 6, .0, seed+1, TW, n=12)
        E = [(x, y, zf+.03) for x, y in il[::-1]+ih[::-1]]; root(b, E, .085, .085, 6, .0, seed+2, TWD, n=18)
    cap(b, C, rb, seed=seed, seg=24, beams=16); a = np.arccos(np.clip(zf/f(1.4), -1, 1)); n = 7
    for i in range(n): t = lerp(a+.25, TAU-a-.25, (i+.5)/n); s, k = rot2(t); b.wall((f(1.4)-.18)*s, (f(1.4)-.18)*k, f(1.4)*np.tan((TAU-2*a)/n/2)*.95, .22, t, -1, prof[-1][1])
    if x0 > -X(1.4)+.35: b.wall((-X(1.)+x0)/2, zf-.1, max((x0+X(1.))/2, .1), .14, 0, -1, 3)
    if x1 < X(1.4)-.35: b.wall((X(1.)+x1)/2, zf-.1, max((X(1.)-x1)/2, .1), .14, 0, -1, 3)
    return f
def props2(b, x, z, C, seed):
    """笠のふちを支える、ねじれた二本の枝"""
    for q in (-1, 1): twine(b, [(q*(x+.35), -.6, z+.1), (q*(x+.05), 1.1, z), (q*(x-.02), 2.2, z-.05), (q*(x-.18), C[0][1]+.25, z-.45)], 2 if not b.lo else 1, .07, .06, .115, .08, 2.2, 6, seed+q, TW); b.post(q*(x+.05), z, .18, -1, 3); b.lo or bell(b, q*(x-.35), C[0][1]-.05, z-.35, 1., .25, 1.15 if q > 0 else 0)
SP = [(2.75, -.6), (3.2, .4), (3.52, 1.6), (3.50, 2.7), (3.28, 3.75)]; SC = [(4.50, 3.12), (4.62, 3.55), (4.15, 4.8), (3.0, 6.0), (1.6, 6.75), (.25, 7.10)]
def shop(b, goods, front, sign, seed, extra=None, hang=None):
    f = cutnut(b, SP, SC, 2.05, -1.95, 1.95, 2.62, 3.2, seed)
    with b.at(0, 0, 2.05): stall(b, -1.95, 1.95, .05, 2.6, 2.0, goods=goods, wall=FLESH, front=front, cz=1.35, hang=hang, floor=PLANK, counterh=.98)
    props2(b, 3.2, 2.95, SC, seed); b.lo or b.on((-2.35, 2.62, 3.62, -.45), hangsign, sign); [rwin(b, f, np.radians(a), 1.7, .44, sill=s) for a, s in ((104, '#f6d38a'), (180, None), (256, '#c9b0e6'))]
    cradle(b, f, 3.4, (76, 128, 158, 206, 232, 284), 2.8, SC, seed, .25); mossring(b, 3.3, gap=50); frond(b, 3.7, 24, seed, ((0, 62),)); stem(b, 7.0, .20, 1.6, .7+seed); extra and extra(b)
def hangsign(b, icon):
    """笠のふちからさがる、葉のかたちの絵看板"""
    P = [(0, .46), (.30, .30), (.44, .02), (.34, -.28), (0, -.56), (-.34, -.28), (-.44, .02), (-.30, .30)]; [b.tube([(q*.2, .34, 0), (q*.2, .72, -.04)], .012, CORD, seg=3, cap=False) for q in (-1, 1)]; b.prism(P, -.03, .03, Paint(WOOD, '#6d5140', var=.05, us=1.4), r=.02, back=True); [b.on((0, -.03, .03 if q > 0 else -.03, 0 if q > 0 else np.pi), 'icon', icon, .50, GOLD, .022) for q in (1, -1)]
def bows(b, x0, x1, y, dep):
    for i in range(4): b.on((lerp(x0+.5, x1-.5, i/3), 1.72, -dep+.36, 0, 0, .16*(-1)**i), bow, 1.25, ['#8a5a34', '#6d4a5a', '#a8763c', '#55703f'][i])
@mesh('ev_weapon', pal={**EP, 1: '#c9975c', 2: '#a5603f', 4: '#a5533a'}, rays=34, aod=3.)
def _(b):
    """弓の店"""
    def ex(b):
        if not b.lo: b.on((-3.9, 0, 2.35, .7), rack, 1.5, ('spear', 'staff'), 5); b.on((3.75, 0, 2.55), barrel, .27, .7); [b.on((3.75+.12*np.cos(i*2.4), .5, 2.55+.12*np.sin(i*2.4), i, .10*np.sin(i), .1*np.cos(i)), arrow) for i in range(8)]
        b.post(3.75, 2.55, .3, 0, .9)
    shop(b, ('mix',), [lambda b: [b.on((-.3+.12*i, .03, 0, .1*i-.2, np.pi/2), arrow, .7) for i in range(5)], lambda b: b.on((0, .05, 0, .5, np.pi/2), bow, 1.0), lambda b: cloths(b, 2), candle], 'bow', 11, ex, bows)
def arrow(b, L=.8): b.tube([(0, 0, 0), (0, L, 0)], .008, PALEWOOD, seg=3, cap=False); [b.on((0, L-.09, 0, q*np.pi/2), 'box', (0, 0, 0), (.055, .13, .004), Paint(CLO, '#e8dcc6' if q else '#c9553d'), r=0) for q in (0, 1)]
def loom(b):
    """小さな機"""
    for q in (-1, 1): b.box((q*.62, .85, 0), (.09, 1.7, .10), TIMB, r=.015); b.box((q*.62, .05, .05), (.10, .10, .9), TIMB, r=.015)
    for y in (.42, 1.62): b.tube([(-.68, y, .02), (.68, y, .02)], .05, OAK, seg=6)
    if b.lo: return
    b.quad((-.5, .46, .06), (.5, .46, .06), (.5, 1.05, .06), (-.5, 1.05, .06), Paint(CLO, '#4f8f86', var=0), n=(2, 2), both=True); b.quad((-.5, .72, .063), (.5, .72, .063), (.5, .80, .063), (-.5, .80, .063), GOLD.but(surf=CLO, gloss=.2)); [b.tube([(x, 1.05, .06), (x, 1.6, .06)], .005, CREAM, seg=3, cap=False) for x in np.linspace(-.48, .48, 13)]; b.box((0, 1.08, .09), (1.1, .05, .05), OAK, r=.01)
def cloaks(b, x0, x1, y, dep):
    for i in range(3):
        x = lerp(x0+.75, x1-.75, i/2); c = ['#4f7f6d', '#b79adf', '#c99a3f'][i]; b.grid([[(x+u*w, yy, -dep+.42+.05*np.cos(u*7)) for u in np.linspace(-1, 1, 7)] for w, yy in ((.12, 2.28), (.30, 2.10), (.36, 1.55), (.46, 1.12))], Paint(CLO, c, var=.02, us=1.2), flip=True)
@mesh('ev_armor', pal={**EP, 1: '#d8b07a', 2: '#4f7f78', 4: '#b79adf'}, rays=34, aod=3.)
def _(b):
    """織り手の店"""
    def ex(b): b.on((3.95, 0, 2.5, -.6), loom); b.post(3.95, 2.5, .6, 0, 1.6); b.lo or b.on((-3.8, 0, 2.5, .5), armor, '#8fa39a', GOLD, True, '#4f7f6d'); b.post(-3.8, 2.5, .32, 0, 1.6)
    shop(b, ('cloth',), [lambda b: cloths(b, 4), lambda b: b.on((0, .0, 0), g_helm, 0), lambda b: cloths(b, 3)], 'shield', 12, ex, cloaks)
def herbs(b, x0, x1, y, dep):
    for i in range(9):
        x = lerp(x0+.3, x1-.3, i/8); z = -dep*.42+.5*np.sin(i*2.2); L = .38+.1*np.sin(i*3); b.tube([(x, y, z), (x, y-.16, z)], .008, CORD, seg=3, cap=False); [b.card((x, y-.16-L/2, z), (np.sin(q), .1, np.cos(q)), .30, L, 5 if i % 3 else 3, ['#7fa04a', '#a5b96a', '#b79adf', '#d9b862'][i % 4], roll=np.pi if i % 3 == 0 else 0, sway=.08, ao=.8) for q in (0, 1.6)]
@mesh('ev_item', pal={**EP, 1: '#dfc08c', 2: '#7f8a4c', 4: '#c99a3f'}, rays=34, aod=3.)
def _(b):
    """薬草の店"""
    def ex(b):
        if not b.lo: b.on((3.7, 0, 2.7), pot, .26, .42, CLAY, '#7fa04a'); b.on((4.2, 0, 2.2), pot, .2, .34, MSTONE, '#b79adf'); b.on((-3.7, 0, 2.6, .4), crate, .6, .4, None, True); heap_(b)
        b.post(3.8, 2.6, .35, 0, .6); b.post(-3.7, 2.6, .4, 0, .5)
    def heap_(b): b.on((-3.7, .22, 2.6, .4), heap, .5, .5, .1, ['#c8452f', '#d8674a', '#e0a13c'], .09, 7, 1)
    shop(b, ('potion', 'jar', 'mix'), [tray(['#9fbf5a', '#7fa84a']), lambda b: [b.on((q*.13, 0, 0), bottle, .24, GLASSC[(q+1) % len(GLASSC)]) for q in (-1, 0, 1)], lambda b: b.lathe([(.05, 0), (.11, .02), (.13, .12), (.11, .12), (.06, .04), (0, .04)], MSTONE, seg=9), tray(['#d9b0e0', '#b79adf'])], 'bottle', 13, ex, herbs)
@mesh('ev_inn', pal={**EP, 1: '#d3a76c', 2: '#7a5a78', 4: '#35507a'}, rays=36, aod=3.4)
def _(b):
    """木の実の宿。二階だての大きな実と、枝にさがる寝室ふたつ"""
    P = [(3.5, -.6), (4.05, .5), (4.42, 2.0), (4.38, 3.6), (4.05, 5.3), (3.8, 6.2)]; C = [(4.95, 5.55), (5.08, 6.05), (4.55, 7.5), (3.3, 8.9), (1.7, 9.8), (.28, 10.25)]; f = cutnut(b, P, C, 2.9, -2.0, 2.0, 2.62, 3.75, 14, 17)
    with b.at(0, 0, 2.9): stall(b, -2.0, 2.0, .05, 2.6, 2.0, goods=('mix', 'jar', 'book'), wall=FLESH, front=[lambda b: bookup(b, 3), candle, mug, mug], cz=1.35, floor=PLANK, counterh=.98)
    # 店先のひさし: 小さな笠を半分かぶせる
    H = [(2.72, 3.02), (2.78, 3.25), (2.2, 3.85), (1.2, 4.25), (.12, 4.42)]
    with b.at(0, 0, 3.0): cap(b, H, .3, .56, .5, .06, .25, 16, 9, soffit=False); b.lathe([(.02, 3.55), (2.66, 3.02)], TIMB.dim(.6), seg=16, losg=8, sharp=80)
    props2(b, 2.45, 4.3, H, 14); b.lo or b.on((-1.55, 2.55, 5.05, -.4), hangsign, 'bed')
    for a, y, r, s in ((-24, 4.75, .42, None), (24, 4.75, .42, None), (66, 4.5, .50, '#f0b9c4'), (112, 4.5, .46, None), (160, 4.5, .46, None), (248, 4.5, .46, None), (294, 4.5, .50, '#f0b9c4'), (78, 1.7, .46, '#f6d38a'), (150, 1.7, .46, None), (285, 1.7, .46, '#f6d38a')): rwin(b, f, np.radians(a), y, r, sill=s)
    for q, L, y in ((1, 6.6, 3.1), (-1, 6.0, 2.5)):              # 枝の腕にさがる小部屋
        Q = twine(b, [(q*3.6, 4.6, -.6), (q*4.9, 7.0, -.2), (q*6.1, 8.0, .2), (q*L, 7.5, .5), (q*(L+.1), 6.9, .6)], 2 if not b.lo else 1, .10, .04, .17, .06, 1.2, 6, 30+q, TW)
        with b.at(q*L, y, .6, q*.25):
            K_ = [(1.62, 1.42), (1.68, 1.68), (1.32, 2.35), (.65, 2.88), (.09, 3.1)]; g = shell(b, [(.09, -1.0), (.78, -.72), (1.28, .05), (1.38, .85), (1.25, 1.7)], rib=11, m=22); cap(b, K_, 1.2, .58, .52, .055, .1, 14, 20+q, beams=0); b.tube([(0, 3.0, 0), (0, 7.3-y, 0)], .05, CORD, seg=5, cap=False); rwin(b, g, 0., .75, .40, True, '#c9b0e6'); rwin(b, g, np.radians(180), .75, .32); bell(b, 0, -.95, 0, 1.05, .22, 1.1)
    cradle(b, f, 4.25, (52, 86, 128, 170, 212, 262, 306), 4.4, C, 5, .30, 2.6); mossring(b, 4.1, gap=42); frond(b, 4.5, 30, 5, ((0, 46),)); stem(b, 10.1, .24, 1.9, 2.2)
    if not b.lo: b.on((-3.35, 0, 4.15, .35), bench, 1.6, .4, .42, True); b.on((3.4, 0, 4.0), pot, .26, .42, CLAY, '#7fa04a')
    b.wall(-3.35, 4.15, .8, .22, .35, 0, .42)

# ---------- 工房と祭壇 ----------
def openpav(b, C, rb, n, R, seed, a0=0., gap=()):
    """ねじれた柱にのった笠だけの東屋"""
    for i in range(n):
        d = a0+i/n*360; a = np.radians(d); s, c = rot2(a)
        if any(abs((d-g+180) % 360-180) < 8 for g in gap): continue
        twine(b, [((R+.45)*s, -.6, (R+.45)*c), ((R+.08)*s, 1.0, (R+.08)*c), (R*s, 2.3, R*c), ((R-.25)*s, C[0][1]+.35, (R-.25)*c)], 2 if not b.lo else 1, .08, .06, .13, .09, 2., 6, seed+i, TW); b.post((R+.05)*s, (R+.05)*c, .22, -1, 3.2)
    cap(b, C, rb, seed=seed, seg=24, beams=18, moss=.45); b.lathe([(0, C[0][1]+1.5), (rb*.5, C[0][1]+1.1), (rb+.05, C[0][1]+.30)], TIMB.dim(.5), seg=18, losg=8, sharp=80)
@mesh('ev_synth', pal={**EP, 2: '#8f6a9a', 4: '#4f8f86'}, rays=34, aod=3.)
def _(b):
    """調合の東屋。左に大釜、右に蒸留器"""
    C = [(4.15, 3.25), (4.28, 3.65), (3.75, 4.75), (2.7, 5.7), (1.4, 6.3), (.22, 6.6)]; openpav(b, C, 1.2, 7, 3.45, 21, 180/7*2-.1, ()); b.lathe([(3.55, -.3), (3.5, .05), (0, .05)], MSTONE, seg=22, losg=10); b.floor(0, 0, 2.6, 2.6, .05); b.floor(0, 0, 2.6, 2.6, .05, a=np.pi/4)
    # 大釜
    with b.at(-1.75, .05, .15):
        for i in range(7): a = i/7*TAU; b.lo or b.rock((.62*np.cos(a), .10, .62*np.sin(a)), (.42, .30, .36), MSTONE, sub=1)
        b.lathe([(.18, .26), (.52, .34), (.72, .62), (.70, .88), (.60, 1.0), (.68, 1.07), (.62, 1.08), (.56, .96)], Paint(MET, '#57565f', gloss=.5, var=.05), seg=14, losg=8); b.lathe([(.60, .95), (0, .97)], Paint(NON, '#8fd0a0', slot=GLOW, em=.35, var=0), seg=12)
        if not b.lo: fire(b, 0, .05, 0, .55, 5); [b.ball((.3*np.cos(i*2.1), .99, .3*np.sin(i*2.1)), .05+.02*(i % 3), Paint(NON, '#c6f0c0', slot=GLOW, em=.4), sub=1) for i in range(6)]; b.tube([(.1, .9, -.1), (.5, 1.7, -.35)], .025, OAK, seg=5)
        b.post(0, 0, .74, 0, 1.08); b.light(0, 1.4, .1, '#a8e6b0', 1.2, 6, 1, 0)
    # 蒸留器: 銅の壺、つる首、らせんの管、受けの瓶
    with b.at(1.75, .05, .10):
        b.lathe([(.55, 0), (.58, .5), (.50, .56), (0, .56)], MSTONE.but(surf=STN), seg=12, losg=8); b.lathe([(.36, .56), (.50, .74), (.48, 1.02), (.26, 1.24), (.14, 1.36), (.16, 1.58), (.0, 1.72)], COPPER, seg=14, losg=8)
        if not b.lo: b.prism([(-.17, .08), (.17, .08), (.17, .34), (-.17, .34)], .50, .565, Paint(NON, '#ff9a48', slot=FIRE, em=.8)); b.tube([(0, 1.62, 0), (.30, 1.86, .0), (.62, 1.70, .05), (.78, 1.30, .1)]+[(.78+.13*np.sin(t), 1.22-.045*t, .1+.13*np.cos(t)) for t in np.linspace(0, 13, 22)]+[(.80, .52, .1)], .026, COPPER, seg=5); b.on((.80, .28, .1), bottle, .3, '#d8a0e0', 1.4); b.on((.80, 0, .1), 'box', (0, .13, 0), (.36, .26, .36), OAK, r=.03)
        b.post(0, 0, .6, 0, 1.7); b.wall(.8, .1, .22, .22, 0, 0, 1.6)
    # 前の台と奥の棚
    with b.at(0, .05, 0):
        b.on((0, 0, 1.15), table, 1.5, .6, .88); b.wall(0, 1.15, .78, .32, 0, 0, .9)
        if not b.lo: [b.on((x, .88, 1.15+z), f, *a) for x, z, f, a in ((-.55, .05, bottle, (.26, '#c9553d', 1.2)), (-.38, -.08, bottle, (.2, '#4f8f86', 1.)), (.52, 0, jar, (.2, '#c9a27a')), (.05, .05, books, (2, .22)))]; b.on((.28, .89, 1.12), 'lathe', [(.05, 0), (.10, .02), (.12, .11), (.10, .11), (.05, .03), (0, .03)], MSTONE, seg=9)
        for a in (150, 180, 210):
            with b.at(2.75*np.sin(np.radians(a)), 0, 2.75*np.cos(np.radians(a)), np.radians(a+180)):
                b.box((0, 1.05, -.18), (1.34, 2.1, .05), TIMB.dim(.8), r=0); [shelf(b, -.66, .66, y, 0, .30, SHELF[g][0], .27, br=False) for y, g in ((.55, 'jar'), (1.05, 'potion'), (1.55, 'mix'), (2.05, 'book'))]; [b.box((q*.67, 1.05, 0), (.06, 2.1, .36), TIMB, r=.012) for q in (-1, 1)]; b.wall(0, 0, .70, .22, 0, 0, 2.1)
        bell(b, 0, 3.4, .2, 1.3, .45, 1.6)
    if not b.lo: b.on((-1.75, 2.72, 3.55, -.4), hangsign, 'flask'); [b.on((x, 3.30, z), herbbunch, i) for i, (x, z) in enumerate(((-2.2, 1.9), (-1.2, 2.5), (1.3, 2.5), (2.2, 1.8)))]
    frond(b, 3.7, 26, 21, ((0, 34),)); stem(b, 6.5, .2, 1.5, -.7); b.mark('keep', 0, .05, .25, 0); b.mark('cust', 0, .05, 2.45, np.pi)
def herbbunch(b, i): b.tube([(0, .1, 0), (0, -.1, 0)], .01, CORD, seg=3, cap=False); [b.card((0, -.32, 0), (np.sin(q), .1, np.cos(q)), .32, .46, 5, ['#7fa04a', '#b79adf', '#a5b96a', '#d9b862'][i % 4], sway=.1, ao=.85) for q in (0, 1.6)]
@mesh('ev_altar', pal=EP, rays=36, aod=3.)
def _(b):
    """光る水盤の祭壇。二本の根が頭の上で組み、水晶がさがる"""
    AQ = Paint(NON, '#9fe0e6', slot=GLOW, em=.42, var=.02); b.lathe([(3.5, -.4), (3.45, .06), (3.2, .10), (0, .10)], MSTONE.but(surf=STN, us=.4), seg=26, losg=12); b.floor(0, 0, 2.55, 2.55, .10); b.floor(0, 0, 2.55, 2.55, .10, a=np.pi/4)
    b.lathe([(.62, .10), (.50, .22), (.26, .40), (.24, .62), (.50, .82), (.98, .95), (1.04, 1.06), (.94, 1.07), (.80, .97)], MSTONE.dim(1.05), seg=18, losg=9, sharp=50); b.lathe([(.90, 1.0), (0, 1.01)], AQ, seg=16, losg=8); b.post(0, 0, 1.0, 0, 1.08); b.light(0, 1.7, 0, '#9fe6ee', 1.9, 8.5, 0, 0)
    for q in (-1, 1): twine(b, [(q*3.3, -.8, -1.6), (q*3.25, 1.6, -1.8), (q*2.5, 3.8, -1.7), (q*.9, 5.2, -1.2), (-q*.9, 5.5, -.7), (-q*2.1, 5.0, -.4)], 3 if not b.lo else 1, .16, .05, .20, .05, 1.8, 7, 40+q, TW); b.post(q*3.25, -1.75, .45, -1, 3)
    if not b.lo:
        for i, (x, y, z, L, k) in enumerate(((0, 5.2, -.9, 1.5, 1.3), (-.8, 5.3, -.7, .9, .9), (.8, 5.2, -.9, 1.1, 1.), (-1.6, 4.9, -.7, .6, .7), (1.5, 4.9, -1., .7, .8))): b.tube([(x, y, z), (x, y-L, z)], .010, CORD, seg=3, cap=False); b.lathe([(0, -.42*k), (.10*k, -.18*k), (.07*k, 0), (0, .06*k)], AQ.but(col='#c9e8f6' if i % 2 else '#cdb8f0', em=.35), seg=6, c=(x, y-L, z), sharp=20)
        from arch_ink import ringtext, circle
        circle(b, 1.62, .045, .112, AQ.but(em=.22)); circle(b, 2.42, .045, .112, AQ.but(em=.22)); ringtext(b, 2.02, .42, .112, 6, paint=AQ.but(em=.26)); [b.on((r*np.sin(a), .1, r*np.cos(a)), crystals, k, i) for i, (r, a, k) in enumerate(((2.85, 2.2, .9), (2.95, 4.2, 1.1), (3.0, 3.1, .7)))]; [bigleaf(b, (q*2.4, 3.8, -1.6), q*1.2, 1.2, .8) for q in (-1, 1)]; b.tube([(q, 1.12+.0*q, 0) for q in (-.2, .2)], .01, GOLD, seg=3)
    frond(b, 3.5, 30, 22, ((0, 40),)); b.mark('keep', 0, .10, -1.42, 0); b.mark('cust', 0, .10, 1.62, np.pi)
def crystals(b, k=1., i=0):
    for j in range(4): a = j*1.7+i; h = k*(.7-.12*j); b.on((.16*k*np.cos(a)*(j > 0), 0, .16*k*np.sin(a)*(j > 0), a, .25*(j > 0)), 'lathe', [(.09*k, -.1), (.11*k, h*.7), (0, h)], Paint(NON, ['#a8e0ea', '#cdb8f0'][(i+j) % 2], slot=GLOW, em=.22, gloss=.9), seg=5, sharp=10)
# ---------- 大樹の根もとと広場 ----------
@mesh('ev_seat', pal=EP, rays=34, aod=2.6)
def _(b):
    """長老の席。根がそのまま椅子になった"""
    root(b, [(-1.6, -.3, -.9), (-.8, .30, -.55), (0, .38, -.45), (.8, .30, -.55), (1.7, -.3, -1.0)], .26, .24, 9, .02, 1, TW); b.box((0, .36, -.42), (1.25, .14, .62), TW.but(surf=WOOD, us=.8), r=.05); b.box((0, .47, -.40), (1.0, .10, .52), Paint(CLO, '#4f7f6d', var=.02), r=.045)
    for i in range(7 if not b.lo else 3): u = (i-3)/3 if not b.lo else i-1; root(b, [(u*.55, .2, -.75), (u*.72, 1.0, -.92), (u*(.95+.1*np.sin(i)), 1.75, -1.02), (u*1.5, 2.55-.5*abs(u), -.92)], .11, .03, 6, .03, 10+i, TW)
    for q in (-1, 1): root(b, [(q*.72, .0, -.1), (q*.74, .62, -.2), (q*.66, .80, -.55), (q*.62, .95, -.9)], .10, .07, 6, .02, 20+q, TW)
    if not b.lo:
        [b.card((u*1.5, 2.6-.45*abs(u), -.88), (u, .4, 1), .55, .55, 0, '#86a850', roll=u*3, sway=.2) for u in np.linspace(-1, 1, 7)]; bell(b, -1.12, 2.2, -.62, 1., .2, 1.2); bell(b, 1.18, 2.05, -.62, .9, .2)
        b.on((1.65, 0, .0), stump, .34, .5); b.on((1.65, .5, .0), books, 3, .24); b.on((1.55, .5, .22), candle, .1, False)
    b.wall(0, -.55, .85, .40, 0, 0, 1.6); b.post(1.65, 0, .36, 0, .5)
def stump(b, r=.4, h=.45): b.lathe([(r*1.35, -.1), (r*1.06, h*.3), (r, h-.03)], TW, seg=11, losg=7); b.lathe([(r, h-.03), (r*.94, h), (0, h)], Paint(WOOD, '#d8b98a', var=.03, us=1.), seg=11, losg=7)
@mesh('ev_table', pal=EP, rays=34)
def _(b):
    """切り株の卓と腰かけ。木札を彫る道具"""
    stump(b, .58, .74); b.post(0, 0, .6, 0, .74)
    for i, a in enumerate((.6, 2.7, 4.6)): b.on((1.12*np.sin(a), 0, 1.12*np.cos(a)), stump, .24, .42); b.post(1.12*np.sin(a), 1.12*np.cos(a), .25, 0, .42)
    if not b.lo: [b.on((x, .75, z, a, np.pi/2), 'prism', [(-.08, -.16), (.08, -.16), (.08, .12), (.04, .16), (-.04, .16), (-.08, .12)], 0, .02, TAG) for x, z, a in ((-.2, .1, .3), (.05, .22, -.5), (.24, -.1, 1.2), (.22, -.08, .8))]; b.on((-.18, .74, -.22), candle, .12, False); b.on((.34, .74, .2), mug)
@mesh('ev_names', pal=EP, rays=34, aod=2.6, lm=0)
def _(b):
    """名の柱。木札が何百と下がり、風に鳴る"""
    g = np.random.default_rng(5); lo = b.lo; T = Paint(WOOD, '#d3b88e', var=.10)
    twine(b, [(0, -.8, 0), (.1, 2.2, .05), (-.08, 4.6, 0), (.1, 6.6, 0), (.6, 7.6, .1)], 4 if not lo else 1, .17, .06, .20, .06, 2.2, 7, 3, TW); b.post(0, 0, .5, -1, 4)
    arms = [(2.75, .3, 2.0), (2.95, 2.4, 2.1), (3.1, 4.4, 1.9), (4.2, 1.3, 1.9), (4.4, 3.4, 1.8), (4.3, 5.5, 1.9), (5.6, .4, 1.5), (5.7, 2.6, 1.4), (5.5, 4.7, 1.5)]; Pt = []; Nn = []; F = []; Fl = []
    for i, (y, a, L) in enumerate(arms):
        s, c = rot2(a); Q = root(b, [(0, y-.35, 0), (s*L*.45, y+.12, c*L*.45), (s*L*.85, y+.28, c*L*.85), (s*L*1.05, y+.62, c*L*1.05)], .10, .03, 6, .03, 50+i, TW)
        if b.far: continue
        for k in range(9 if not lo else 4):
            t = .22+.74*k/(8 if not lo else 3); p = Q[min(len(Q)-1, int(t*(len(Q)-1)))]; L2 = g.uniform(.25, 1.1); w = g.uniform(.10, .14)*(1 if not lo else 1.7); h = g.uniform(.40, .54); e = g.uniform(0, np.pi); X = A([np.cos(e), 0, -np.sin(e)]); N = A([np.sin(e), 0, np.cos(e)]); o = p-[0, L2, 0]
            if not lo: b.emit([p-X*.008, p+X*.008, o+X*.008, o-X*.008]*1+[p-X*.008, p+X*.008, o+X*.008, o-X*.008], [N]*4+[-N]*4, [(0, 0)]*8, [(0, 1, 2), (0, 2, 3), (4, 6, 5), (4, 7, 6)], CORD.but(slot=FLAP), flap=[0, 0, .05, .05]*2)
            V = [o+X*x+[0, yy, 0]+N*.012*sg for sg in (1, -1) for x, yy in ((-w, -h), (w, -h), (w, -.06), (w*.45, .03), (-w*.45, .03), (-w, -.06))]; f = [(0, 1, 2), (0, 2, 5), (5, 2, 3), (5, 3, 4)]; b.emit(V, [N]*6+[-N]*6, [(v[0]*2+v[2]*2, v[1]) for v in V], f+[(x+6, z+6, y_+6) for x, y_, z in f], T.but(slot=FLAP, col=T.col*g.uniform(.8, 1.25)), flap=[.10, .10, .05, .05, .05, .05]*2)
            if not lo:
                for q in range(3): y0 = -.12-q*.10; ww = w*g.uniform(.4, .72); m = o+[0, y0, 0]+N*.0145; b.emit([m-X*ww-[0, .022, 0], m+X*ww-[0, .022, 0], m+X*ww+[0, .022, 0], m-X*ww+[0, .022, 0]], [N]*4, [(0, 0)]*4, [(0, 1, 2), (0, 2, 3)], Paint(NON, '#4a3a34', slot=FLAP, var=0), flap=[.07]*4)
    if not lo: [root(b, [(.2*np.sin(a), .8, .2*np.cos(a)), (.9*np.sin(a), .12, .9*np.cos(a)), (1.7*np.sin(a+.4), -.35, 1.7*np.cos(a+.4))], .20, .05, 6, .05, 70+i, TW) for i, a in enumerate((.2, 1.5, 2.8, 4.1, 5.3))]; bell(b, .62, 7.5, .1, 1.5, .3, 1.5); b.on((.02, 1.55, .36), carve, -.16, .20, -.5, .5, 5, .17, 0, 3, Paint(NON, '#4a3a34', var=0)); frond(b, .7, 14, 9)
@mesh('ev_spring', pal=EP, rays=32, aod=2.4)
def _(b):
    """根のすき間から湧く泉"""
    g = np.random.default_rng(8); R = 2.5; b.lathe([(R+.1, .30), (0, .30)], Paint(NON, '#4f9a94', slot=WATER, gloss=.9), seg=20, losg=10); b.lathe([(R+.9, -.3), (R+.5, .16), (R+.1, .34), (R-.1, .22)], MOS, seg=20, losg=10, sharp=80)
    for i in range(17 if not b.lo else 8):
        n = 17 if not b.lo else 8; a = i/n*TAU+g.uniform(-.06, .06); s = g.uniform(.62, 1.05)*(1 if not b.lo else 1.8); y = .22+(.5 if abs((a-np.pi+np.pi) % TAU-np.pi) < 1.2 else 0)*g.uniform(.6, 1.2); b.rock(((R+.18)*np.sin(a), y, (R+.18)*np.cos(a)), (s, s*.72+(y-.22), s*.8), MSTONE, sub=1 if i % 2 else 2, yaw=a)
    for i, (x, z, k) in enumerate(((-1.5, -3.0, 1.9), (.9, -3.2, 2.3), (2.4, -2.3, 1.5))): b.rock((x, .5*k*.5, z), (k*1.1, k*1.1, k*.9), MSTONE, sub=2 if not b.lo else 1, yaw=i)
    root(b, [(2.6, .8, -4.2), (1.5, 2.3, -3.7), (.35, 2.05, -2.9), (.05, 1.62, -2.35)], .36, .17, 8, .05, 4, TW); root(b, [(-2.4, -.2, -3.9), (-1.6, 1.7, -3.6), (-.3, 2.3, -3.2), (1.2, 1.5, -3.3), (2.6, -.3, -3.2)], .26, .12, 7, .08, 5, TW)
    if not b.lo:
        WT = Paint(NON, '#cfeef0', slot=GLOW, em=.05, gloss=.9, var=0); b.grid([[(.05+u*w, y, -2.32+z) for u in (-1, 0, 1)] for w, y, z in ((.10, 1.55, .0), (.10, 1.45, .16), (.09, 1.05, .30), (.12, .32, .38))], WT, both=True, flip=True)
        for i, (x, z, r) in enumerate(((-1.2, .7, .34), (-.7, 1.2, .26), (1.3, .3, .30), (1.0, 1.0, .22), (-1.5, -.4, .24))): b.prism([(x+r*np.sin(t), -(z+r*np.cos(t))) for t in np.linspace(.3, TAU-.1, 9)]+[(x, -z)], .0, .015, LEAFP) if False else b.lathe([(r, .315), (0, .33)], LEAFP, seg=9, arc=TAU*.92, start=i, c=(x, 0, z)); i % 2 == 0 and b.card((x+.1, .42, z), (0, .8, .6), .34, .34, 2, '#f6eefc', sway=.05, em=.1)
        b.on((2.25, .42, 1.75, .5), 'lathe', [(.16, 0), (.19, .28), (.17, .28), (.15, .04), (0, .04)], PALEWOOD, seg=10); mush(b, -2.5, 1.7, 1.); mush(b, 2.9, -.8, 1.3); frond(b, R+.7, 26, 11, ((0, 40),))
    b.post(0, 0, R+.35, -1, .62); b.wall(.5, -3.2, 2.2, .7, 0, -1, 2); b.light(0, 1.2, -.4, '#a8e2e6', 1.1, 7, 0, 0)
def mush(b, x, z, k=1.):
    """ほのかに光る茸"""
    for i, (dx, dz, h, r) in enumerate(((0, 0, .62, .30), (.34, .12, .40, .20), (-.24, .22, .30, .16))): b.tube([(x+dx*k, -.05, z+dz*k), (x+dx*k+.03, h*.6*k, z+dz*k), (x+dx*k, h*k, z+dz*k)], [.07*k, .05*k, .05*k], Paint(NON, '#efe4d0'), seg=6, cap=False); b.lathe([(r*k, h*k-.03), (r*.92*k, h*k+.07), (r*.5*k, h*k+.17), (0, h*k+.2)], Paint(NON, '#c79ae0' if i % 2 else '#8fcfd0', slot=GLOW, em=.16, var=.05), seg=9, c=(x+dx*k, 0, z+dz*k)); b.lathe([(.04*k, h*k+.01), (r*k, h*k-.03)], Paint(NON, '#fff0d8', slot=GLOW, em=.3), seg=9, c=(x+dx*k, 0, z+dz*k))
@mesh('ev_mush', pal=EP, rays=26)
def _(b): mush(b, 0, 0, 1.6 if not b.lo else 1.6); b.post(0, 0, .2, 0, 1.)
@mesh('ev_lamp', pal=EP, rays=28)
def _(b):
    """すずらんの街灯"""
    Q = root(b, [(0, -.4, 0), (-.05, 1.3, 0), (.05, 2.6, 0), (.45, 3.45, 0), (1.05, 3.55, 0), (1.45, 3.2, 0)], .11, .035, 6, .03, 2, TW, n=11 if not b.lo else 6)
    for i, (f, k) in enumerate(((.66, .9), (.80, 1.1), (.97, 1.25))): p = Q[int(f*(len(Q)-1))]; bell(b, p[0], p[1], p[2], k*1.25, .22, 1.7 if i == 1 else 0)
    if not b.lo: bigleaf(b, (0, .35, 0), 2.6, .9, .42, .55, .25); bigleaf(b, (0, .3, 0), -.7, .8, .40, .5, .25)
    b.post(0, 0, .16, 0, 3)
# ---------- 門・見張りの木・吊り橋 ----------
def crown(b, C, sz=1.7, k=1., seed=0, cols=('#7fa04a', '#93ac52', '#6d9244')):
    """枝先の葉のかたまり C=[((x,y,z),R)]"""
    g = np.random.default_rng(seed); cen = A([c for c, _ in C]).mean(0)
    for i, (c, R) in enumerate(C):
        c = A(c); b.ball(tuple(c+[0, -.2, 0]), (R*.78, R*.52, R*.78), Paint(GRS, '#466b38', var=.04, us=.4), sub=1, rough=.14); n = int((30 if not b.lo else 7)*(R/1.8)**2*k)+3
        for j in range(n): y = 1-(j+.5)/n*1.6; q = np.sqrt(max(0, 1-y*y)); a = j*2.39996+i; d = A([q*np.cos(a), y, q*np.sin(a)]); p = c+d*[R, R*.72, R]*g.uniform(.86, 1.05); nn = unit(d+unit(p-cen+1e-6)*.5+[0, .4, 0]); s = sz*g.uniform(.8, 1.2)*(1 if not b.lo else 1.9); b.card(p, unit(nn+g.normal(0, .22, 3)), s, s, 0, hexc(cols[(i+j//5) % 3])*g.uniform(.88, 1.12)*(1+.16*d[1]), roll=g.uniform(0, 6), ao=float(np.clip(.55+.40*d[1], .3, 1)), sway=.4)
@mesh('ev_gate', pal=EP, rays=30, aod=3., lm=0)
def _(b):
    """二本の若木が手をつないだ門(道幅 6m)"""
    for q in (-1, 1):
        twine(b, [(q*4.3, -1.2, 0), (q*4.35, 2.4, q*.15), (q*3.9, 4.9, q*.25), (q*2.3, 6.8, q*.35), (-q*.2, 7.5, q*.45), (-q*2.2, 7.1, q*.55)], 3 if not b.lo else 1, .24, .07, .27, .07, 1.7, 7, 5+q, TW); b.post(q*4.32, 0, .62, -2, 4)
        if not b.lo: [root(b, [(q*4.3, .8, 0), (q*4.3+1.0*np.sin(a), .1, 1.0*np.cos(a)), (q*4.3+1.9*np.sin(a+.4), -.5, 1.9*np.cos(a+.4))], .28, .07, 6, .08, 80+i+q*9, TW) for i, a in enumerate((.6, 1.9, 3.3, 4.7))]
    crown(b, [((-4.7, 6.2, .1), 1.7), ((-2.9, 7.9, .3), 1.8), ((-.3, 8.5, 0), 1.9), ((2.6, 8.0, -.3), 1.8), ((4.8, 6.4, 0), 1.7)], 1.55, 1., 4)
    if not b.lo: [bell(b, x, y, z, k, L, l) for x, y, z, k, L, l in ((-2.1, 6.7, -.2, 1.6, .7, 0), (-.7, 7.2, .0, 1.9, .9, 1.9), (.8, 7.2, .1, 1.6, .5, 0), (2.2, 6.7, .2, 1.7, .9, 0))]; [tag(b, x, y, z, L, .3, 1.4) for x, y, z, L in ((-2.9, 6.2, .1, .8), (-1.4, 6.9, .2, .5), (1.5, 6.9, -.1, .7), (3.0, 6.1, .1, 1.0))]
def deck(b, R, y, r0, a0, a1, rail=True):
    """幹をめぐる板の台(度)"""
    n = max(4, int((a1-a0)/22)) if not b.lo else max(3, int((a1-a0)/50)); T = np.radians(np.linspace(a0, a1, n+1)); g = lambda r, y: [(r*np.sin(t), y, r*np.cos(t)) for t in T]
    b.grid([g(r0, y), g(R, y)], DK, flip=False); b.grid([g(R, y), g(R, y-.16)], TIMB, flip=False); b.grid([g(R, y-.16), g(r0, y-.16)], TIMB.dim(.55), flip=False)
    if b.lo or not rail: return
    for t in T: s, c = rot2(t); b.tube([(R*.96*s, y, R*.96*c), (R*.98*s, y+.92, R*.98*c)], .035, TW, seg=4, cap=False); b.beam((r0*.9*s, y-1.0, r0*.9*c), (R*.9*s, y-.14, R*.9*c), .09, .09, TIMB, r=0, skip='y+ y-')
    b.tube([(R*.98*np.sin(t), y+.92+.03*np.sin(i*2), R*.98*np.cos(t)) for i, t in enumerate(T)], .042, TW, seg=5); b.tube([(R*.97*np.sin(t), y+.5, R*.97*np.cos(t)) for t in T], .018, CORD, seg=3, cap=False)
@mesh('ev_perch', pal={**EP, 1: '#d8b07a', 2: '#5d7f6a'}, rays=30, aod=3.)
def _(b):
    """見張りの木。五メートルの台に小さな木の実の家"""
    Q = root(b, [(0, -1.2, 0), (.1, 2.5, .1), (-.15, 5.5, -.1), (.1, 9.0, .1), (.5, 12.2, .3)], .98, .30, 11, .06, 1, TW, n=12 if not b.lo else 6); b.post(0, 0, 1.0, -1, 5)
    for i, a in enumerate((.4, 1.5, 2.7, 3.9, 5.2)): root(b, [(.6*np.sin(a), 1.5, .6*np.cos(a)), (1.6*np.sin(a), .22, 1.6*np.cos(a)), (3.1*np.sin(a+.3), -.45, 3.1*np.cos(a+.3))], .48, .10, 7, .06, 20+i, TW)
    deck(b, 2.75, 5.6, .8, 0, 360)
    with b.at(1.15, 5.6, -.55, .6):
        C = [(1.72, 1.75), (1.80, 2.02), (1.45, 2.75), (.75, 3.3), (.09, 3.6)]; f = shell(b, [(1.05, -.15), (1.28, .5), (1.38, 1.2), (1.26, 2.05)], rib=11, m=22); cap(b, C, 1.2, .62, .54, .06, .4, 14, 30, beams=0); b.prism([(.42, 0), (.42, 1.15), (.26, 1.5), (0, 1.64), (-.26, 1.5), (-.42, 1.15), (-.42, 0)], .9, 1.40, Paint(WOOD, '#6d5140', var=.05)); rwin(b, f, np.radians(75), 1.1, .30, True); rwin(b, f, np.radians(-75), 1.1, .30, True); rwin(b, f, np.radians(180), 1.1, .30, True)
    E = [((3.0, 10.6, 1.4), 2.3), ((-2.8, 10.9, 1.2), 2.4), ((-.6, 11.0, -3.0), 2.3), ((.6, 13.2, .4), 2.7), ((2.4, 12.2, -1.9), 2.0)]; [root(b, [tuple(Q[int(len(Q)*.62)]), tuple((A(Q[int(len(Q)*.62)])+A(c))/2+[0, .35, 0]), tuple(A(c)-[0, .4, 0])], .24, .07, 6, .08, 40+i, TW) for i, (c, _) in enumerate(E)]; crown(b, E, 1.9, 1., 6)
    if not b.lo: [bell(b, 2.6*np.sin(a), 5.42, 2.6*np.cos(a), 1.3, .35, l) for a, l in ((.3, 1.5), (2.4, 0), (4.4, 0))]
@mesh('ev_bridge', low=-6.8, pal=EP, rays=22, aod=2.)
def _(b):
    """吊り橋。長さ 14m(+z へ)、両はしの高さ 0、まん中が 1.1m たるむ"""
    n = 26 if not b.lo else 8; y = lambda t: -1.1*4*t*(1-t); T = np.linspace(0, 1, n+1)
    if b.lo: b.grid([[(q*.55, y(t), t*14) for q in (-1, 1)] for t in T], DK, both=True); [b.grid([[(q*.62, y(t)+h, t*14) for h in (.72, .95)] for t in T], CORD, both=True) for q in (-1, 1)]; return
    for i in range(n): t = (i+.5)/n; b.box((b.u(-.03, .03), y(t), t*14), (1.12+b.u(-.08, .08), .05, 14/n-.09), DK, r=0, rot=rx(np.arctan(-1.1*4*(1-2*t)/14)*-1), skip='x+ x-' if False else '')
    for q in (-1, 1):
        for h, r in ((0, .028), (.95, .034)): b.tube([(q*(.56+.07*(h > 0)), y(t)+h*(1-.12*np.sin(t*np.pi)), t*14) for t in np.linspace(0, 1, 15)], r, CORD, seg=4, cap=False)
        for i in range(14): t = (i+.5)/14; b.tube([(q*.56, y(t), t*14), (q*.63, y(t)+.95*(1-.12*np.sin(t*np.pi)), t*14)], .012, CORD, seg=3, cap=False)
    for t, k, l in ((.22, 1.2, 0), (.5, 1.5, 1.4), (.78, 1.2, 0)): bell(b, .3*np.sin(t*9), y(t)-.02, t*14, k, .4, l)
@mesh('ev_ledge', pal=EP, rays=26, aod=2.6)
def _(b):
    """大樹の幹をめぐる台(根もとの正面が +z)"""
    deck(b, 6.9, 5.6, 4.2, -128, -62); deck(b, 6.9, 5.6, 4.2, 38, 104)
    if not b.lo: [bell(b, 6.7*np.sin(np.radians(a)), 5.42, 6.7*np.cos(np.radians(a)), 1.4, .35, l) for a, l in ((-120, 0), (-95, 1.4), (-70, 0), (46, 0), (70, 1.4), (96, 0))]
