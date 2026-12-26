"""魔の森の奥: ねじれた根の玉座、名札の石板の輪、一本だけ白い花の木(妃の木)"""
from arch_shop import *
from arch_mark import *
from arch_ink import GLY
from arch_site import mesh
ROOT = Paint(BAR, '#76676c', var=.07, hue=.02, us=.24); ROOTL = Paint(BAR, '#94817f', var=.07, us=.30); ROOTD = ROOT.dim(.62); SLB = Paint(ROC, '#8f8a99', var=.05, hue=.01, us=.55, dirt=.4); CARV = Paint(NON, '#3b3448', var=0); VIO = Paint(NON, '#b79adf', slot=GLOW, em=.42, var=0); TAG = Paint(WOOD, '#a98f6a', var=.10); CORD = Paint(FUR, '#8d7b62', var=.05)

def spl(pts, n):
    """なめらかな曲線(Catmull-Rom)"""
    P = A(pts); Q = np.concatenate([[2*P[0]-P[1]], P, [2*P[-1]-P[-2]]]); t = np.linspace(0, len(P)-1-1e-6, n); i = t.astype(int); f = (t-i)[:, None]; a, c, d, e = Q[i], Q[i+1], Q[i+2], Q[i+3]; return .5*(2*c+(d-a)*f+(2*a-5*c+4*d-e)*f*f+(3*c-a-3*d+e)*f**3)
def frames(P):
    T = unit(np.gradient(P, axis=0)); x = np.cross(T[0], [.2, .1, 1.]); X = [unit(x)]
    for i in range(1, len(P)): x = X[-1]-T[i]*(X[-1] @ T[i]); X.append(unit(x))
    X = A(X); return X, np.cross(T, X)
def root(b, pts, r0, r1, seg=8, wig=.12, seed=0, paint=ROOT, n=None, p=.8):
    """こぶのある一本の根"""
    L = float(np.linalg.norm(np.diff(A(pts), axis=0), axis=1).sum()); n = n or max(5, int(L/(.75 if not b.lo else 2.6))); P = spl(pts, n); X, Y = frames(P); t = np.linspace(0, 1, n); g = np.random.default_rng(seed+77); f = g.uniform(1.5, 3., 2); q = g.uniform(0, TAU, 2)
    P = P+X*(np.sin(t*f[0]*TAU+q[0])*wig*np.sin(t*np.pi))[:, None]+Y*(np.sin(t*f[1]*TAU+q[1])*wig*np.sin(t*np.pi))[:, None]; R = (r0+(r1-r0)*t**p)*(1+(.13*np.sin(t*L*2.1+q[0])+.07*np.sin(t*L*4.7+q[1]) if not b.lo else 0)); b.tube(P, R, paint, seg=seg, cap=False); return P
def twine(b, pts, k, R0, R1, r0, r1, turns=1., seg=7, seed=0, paint=ROOT):
    """より合わさった根の束"""
    L = float(np.linalg.norm(np.diff(A(pts), axis=0), axis=1).sum()); n = max(6, int(L/(.62 if not b.lo else 2.6))); C = spl(pts, n); X, Y = frames(C); t = np.linspace(0, 1, n); g = np.random.default_rng(seed+13)
    if b.lo: b.tube(C, (R0+r0)*(1-t)+(R1+r1)*t, paint, seg=5, cap=False); return C
    for i in range(k):
        a = i/k*TAU+g.uniform(-.3, .3)+turns*TAU*t+.35*np.sin(t*5+i); R = (R0+(R1-R0)*t)*(1+.18*np.sin(t*7+i*2)); P = C+X*(R*np.cos(a))[:, None]+Y*(R*np.sin(a))[:, None]; q = (r0+(r1-r0)*t**.8)*g.uniform(.8, 1.2)*(1+.12*np.sin(t*L*2.3+i)); b.tube(P, q, paint.but(col=paint.col*g.uniform(.86, 1.14)), seg=seg, cap=False)
    return C
def carve(b, x0, x1, y0, y1, rows, h, z, seed=0, paint=CARV, fill=.88):
    """石板(xy 面)に彫った字"""
    g = np.random.default_rng(seed); P = []; F = []
    for j in range(rows):
        y = lerp(y1, y0, (j+.5)/rows); x = x0; e = lerp(x0, x1, g.uniform(.6, 1.))
        while x+h*.9 < e:
            if g.uniform() < fill:
                for s in GLY[g.integers(len(GLY))]: k = len(P); P += [(x+p[0]*h*.9, y+(p[1]-.5)*h, z) for p in s]; F += [(k, k+1, k+2), (k, k+2, k+3)]
            x += h*1.08
    if P: b.emit(P, np.tile([0, 0, 1.], (len(P), 1)), A(P)[:, :2], F, paint, var=0)
def tag(b, x, y, z, L=.7, a=0., s=1.):
    """ひもで下がる木の名札"""
    b.tube([(x, y, z), (x, y-L, z)], .010, CORD, seg=3, cap=False)
    with b.at(x, y-L, z, a): b.prism([(-.09*s, -.40*s), (.09*s, -.40*s), (.09*s, -.04*s), (.045*s, .02*s), (-.045*s, .02*s), (-.09*s, -.04*s)], -.012, .012, TAG, back=True); carve(b, -.055*s, .06*s, -.36*s, -.06*s, 3, .085*s, .015, int(abs(x*50+y*7)) % 97)

@mesh('dm_throne', lm=170, rays=36, aod=4.5)
def _(b):
    """根の玉座(+z が正面)。背の根は扇のようにひらき、忘れた名の札が下がる"""
    b.tiny = .5 if b.lo else 0; g = np.random.default_rng(12); lo = b.lo
    P = [[(q*np.cos(a)*(1+.08*np.sin(3*a+1)), y, q*np.sin(a)*(1+.08*np.sin(3*a+1))-1.0) for a in np.arange(18 if not lo else 8)/(18 if not lo else 8)*TAU] for q, y in ((4.4, -.5), (3.6, .22), (2.9, .62), (2.2, .86), (0.01, .92))]; b.grid(P, ROOTD, closed=True, flip=True)
    if not lo:
        for i, (y, z, r) in enumerate(((.95, .72, .20), (1.06, .30, .24), (1.05, -.18, .24), (1.10, -.62, .22), (.62, .86, .22))): root(b, [(-1.9, y-.45, z-.15), (-1.0, y+.02, z), (0, y-.03, z+.03), (1.0, y+.02, z), (1.9, y-.45, z-.15)], r, r*.9, 8, .03, i, ROOTL)
        for q in (-1, 1): twine(b, [(q*2.0, -.2, 1.15), (q*1.62, 1.0, 1.25), (q*1.48, 1.75, .95), (q*1.55, 1.95, .1), (q*1.7, 2.5, -1.0)], 3, .15, .12, .17, .12, 1.4, 6, 20+q, ROOTL); b.ball((q*1.50, 1.86, 1.02), (.30, .24, .30), ROOTL, sub=1, rough=.1)
    # 背: 扇のようにひらき、先で枝わかれする根。鹿の角にも、孔雀の尾にも見える
    n = 13 if not lo else 9; tips = []
    for i in range(n):
        u = (i-(n-1)/2)/((n-1)/2); al = u*1.32; H = 11.8-5.0*abs(u)**1.7+(1.1 if i % 2 else 0); s, c = np.sin(al), np.cos(al); w = 1.15 if abs(u) < .45 else .9; j = .45*np.sin(i*2.3)
        pts = [(s*1.5+u*.7, -.5, -1.9), (s*2.0, 1.9, -2.0), (s*3.3, 2.0+c*3.4, -2.5+.3*np.sin(i*2)), (s*5.0+j, 2.2+c*(H-2.2)*.62, -2.7+.3*np.cos(i*2)), (s*6.6-j, 2.2+c*(H-2.2)*.86, -2.3), (s*7.6+j*1.6, 2.1+c*(H-2.1), -1.5+.5*np.sin(i))]
        C = twine(b, pts, 3 if i % 2 == 0 else 2, .27*w, .05, .30*w, .05, 1.5, 7, i)
        if lo: continue
        for k, (f, q, L) in enumerate(((.58, 1, 2.6), (.74, -1, 2.2), (.88, 1, 1.5))):         # 枝わかれ
            p = C[int(f*(len(C)-1))]; d = unit(C[-1]-C[len(C)//2]); sd = A([d[1], -d[0], .15*q])*q; e = p+d*L*.75+sd*L*.62; Q = root(b, [p-d*.2, p+d*L*.30+sd*L*.34, e, e+d*L*.42-sd*L*.05], .15*w*(1.1-f*.5), .022, 6, .05, 100+i*3+k); tips.append(Q[-1])
    if not lo:
        for j, (rr, y0, w) in enumerate(((2.7, 1.8, .20), (4.1, 2.0, .17), (5.6, 2.1, .13))):    # 横に編む根
            pts = [(rr*np.sin(a), y0+rr*np.cos(a)*1.02+.28*np.cos(k*np.pi), -2.15-.10*j+.30*np.cos(k*np.pi+j)) for k, a in enumerate(np.linspace(-1.35, 1.35, 11))]; root(b, pts, w, w*.7, 6, .06, 40+j, ROOTL)
            for k in range(3+2*j): a = lerp(-1.05, 1.05, (k+.5+g.uniform(-.2, .2))/(3+2*j)); tag(b, rr*np.sin(a), y0+rr*np.cos(a)*1.02-.12, -1.80, g.uniform(.4, 1.0), g.uniform(-.4, .4), g.uniform(1.1, 1.6))
        for i, p in enumerate(tips): i % 4 == 1 and p[1] > 4 and tag(b, p[0], p[1], p[2], g.uniform(.8, 1.8), g.uniform(-.6, .6), 1.5)
        for k in range(7): a = lerp(-.8, .8, k/6); b.on((2.2*np.sin(a), 2.4+1.8*np.cos(a), -1.62, 0, 0, -a), carve, -.35, .4, -.2, .2, 1, .30, .02, k, VIO, 1.)
    # わきの大きな弧。左右でかたちが違う
    for q, X, Y, Z, zz in ((-1, 10.4, 6.6, 2.6, -1.6), (-1, 7.2, 3.6, 5.6, -.4), (1, 9.0, 5.0, 4.6, -1.0), (1, 12.0, 4.0, -3.4, -2.8)): twine(b, [(q*2.2, .1, zz-.8), (q*3.6, Y*.66, zz-.5), (q*X*.55, Y, lerp(zz, Z, .3)), (q*X*.85, Y*.74, lerp(zz, Z, .7)), (q*X, Y*.22, Z), (q*(X+.5), -1.0, Z+.4)], 3, .30, .15, .29, .15, 1.8, 7, int(60+X)); b.post(q*(X+.1), Z, .55, -1, 1.8)
    # 地をはう根
    for i in range(15 if not lo else 6):
        a = i/15*TAU+g.uniform(-.1, .1) if not lo else i/6*TAU
        if abs((a-np.pi/2+np.pi) % TAU-np.pi) < .42: continue
        L = g.uniform(6, 11.5); w = g.uniform(-.5, .5); pts = [(np.cos(a+w*t*t)*(2.6+L*t), 1.0*(1-t)**1.8+.35*np.sin(t*9+i)*(1-t)*t*3-.55*t*t, np.sin(a+w*t*t)*(2.6+L*t)-1.0) for t in np.linspace(0, 1, 6)]; root(b, pts, g.uniform(.42, .62), .09, 7, .2, 80+i)
    b.wall(0, -.75, 2.1, 1.75, 0, -1, 1.2); b.wall(0, -2.3, 3.6, .9, 0, -1, 7); [b.wall(q*1.65, .3, .3, 1.1, 0, -1, 2.1) for q in (-1, 1)]; b.wall(0, -2.9, 5.4, .5, 0, -1, 5)
    b.light(0, 3.4, 2.4, '#b79af0', 2.1, 13, 0, 0); b.light(0, 7.4, .6, '#cdb8ff', 1.5, 12, 0, 0)
@mesh('dm_myrtle', lm=130, rays=36, aod=3., leaf_lo=True)
def _(b):
    """妃の木。低くねじれた幹、つやのある葉、白い小花"""
    g = np.random.default_rng(4); BK = Paint(BAR, '#a48d7c', var=.05, us=.5); lo = b.lo; C = []
    for i, (a, L, H) in enumerate(((.3, 1.9, 3.9), (1.6, 1.5, 4.6), (2.7, 2.1, 3.7), (3.9, 1.4, 4.9), (5.1, 2.2, 3.9))):
        d = A([np.cos(a), 0, np.sin(a)]); pts = [d*.10+[0, -.3, 0], d*.20+[0, .55, 0], d*.55+[.12*np.sin(i), 1.35, .1], d*L*.62+[0, 2.4, .1*np.cos(i)], d*L+[0, H, 0]]; root(b, pts, .24, .06, 7, .10, i, BK); e = A(pts[-1]); C.append((e+[0, .35, 0], 1.55+.15*np.sin(i*2)))
        if not lo:
            for s in (-1, 1): p = A(pts[3]); a2 = a+s*.9; e2 = p+[np.cos(a2)*1.5, .9+.3*s, np.sin(a2)*1.5]; root(b, [p, (p+e2)/2+[0, .15, 0], e2], .09, .03, 5, .05, 20+i*2+s, BK); s > 0 and C.append((e2+[0, .1, 0], 1.15))
    C.append((A([0, 5.55, 0]), 1.6)); cen = A([0, 3.9, 0])
    for i, (c, R) in enumerate(C):
        if not lo: b.ball(tuple(c+[0, -.1, 0]), (R*.66, R*.46, R*.66), Paint(GRS, '#3d5a3c', var=.04, us=.6), sub=1, rough=.15)
        else: b.ball(tuple(c), (R*.95, R*.72, R*.95), Paint(GRS, '#c9ccc4', var=.03, us=.4), sub=1); continue
        k = int(30*R*R*1.12)
        for j in range(k):
            y = 1-(j+.5)/k*1.66; q = np.sqrt(max(0, 1-y*y)); a = j*2.39996+i; d = A([q*np.cos(a), y, q*np.sin(a)]); p = c+d*[R, R*.74, R]*g.uniform(.86, 1.05); nn = unit(d+unit(p-cen)*.6+[0, .3, 0]); ao = float(np.clip(.60+.34*d[1]+.1*unit(p-cen)[1], .35, 1)); s_ = g.uniform(.50, .74); fl = g.uniform() < .56
            if fl: b.card(p+nn*.07, unit(nn+g.normal(0, .25, 3)), s_*.88, s_*.88, 2, ['#fffaf2', '#f6eefc', '#fff4ea'][j % 3], roll=g.uniform(0, 6), ao=max(ao, .74), sway=.16, em=.14)
            else: b.card(p, unit(nn+g.normal(0, .3, 3)), s_*1.15, s_*1.15, 0, hexc(['#4f7348', '#5f8452', '#426440'][j % 3]), roll=g.uniform(0, 6), ao=ao, sway=.16)
    if not lo:
        for i in range(70): q = 4.6*np.sqrt(g.uniform()); a = g.uniform(0, TAU); b.card((q*np.cos(a), .035+g.uniform(0, .02), q*np.sin(a)), (g.uniform(-.15, .15), 1, g.uniform(-.15, .15)), g.uniform(.16, .30), g.uniform(.16, .30), 2, '#fdf6f0', roll=g.uniform(0, 6), ao=.9, sway=0.)
        for i in range(6): a = i/6*TAU+.4; root(b, [(np.cos(a)*.15, .25, np.sin(a)*.15), (np.cos(a)*.6, .08, np.sin(a)*.6), (np.cos(a+.3)*1.3, -.08, np.sin(a+.3)*1.3)], .13, .04, 5, .03, 50+i, BK)
    b.post(0, 0, .42, -1, 2.2); b.light(0, 2.6, 1.6, '#efe9ff', .95, 8.5, 0, 0)

@mesh('dm_laurel', lm=130, rays=36, aod=3., leaf_lo=True)
def _(b):
    """王の木(育ちきった形・7m)。細い幹が三本、妃の木(+x 4.2, +z 1)のほうへ少し傾き、枝の一本がその花に触れている"""
    g = np.random.default_rng(12); BK = Paint(BAR, '#7d7468', var=.05, us=.5); lo = b.lo
    TR = (([(0, -.3, 0), (-.02, 1.0, .02), (.22, 2.7, .02), (.70, 4.6, .16), (1.12, 6.5, .30)], .155, .035), ([(.10, -.3, -.12), (-.06, 1.0, -.30), (-.26, 2.4, -.58), (-.08, 3.9, -.78), (.30, 5.2, -.74)], .115, .03), ([(-.10, -.3, .10), (-.34, .9, .28), (-.46, 2.2, .66), (-.14, 3.5, .98), (.26, 4.7, 1.06)], .105, .03))
    T = [root(b, p, r0, r1, 6 if not lo else 4, .05, i*3, BK, n=11 if not lo else 5) for i, (p, r0, r1) in enumerate(TR)]
    C = [((.42, 3.55, .06), .86, 1.0), ((.66, 4.65, .16), 1.0, 1.15), ((.94, 5.75, .25), .80, 1.05), ((1.12, 6.65, .30), .48, .80), ((-.18, 3.35, -.76), .74, .85), ((.05, 4.40, -.80), .72, .90), ((.30, 5.35, -.74), .46, .72), ((-.34, 3.10, .86), .70, .80), ((-.02, 4.10, 1.04), .70, .85), ((.28, 4.95, 1.08), .44, .66)]
    arm = [(.24, 2.75, .04), (.72, 3.16, .40), (1.34, 3.42, .84), (2.02, 3.62, 1.26), (2.46, 3.86, 1.52)]; P = root(b, arm, .062, .014, 5 if not lo else 3, .03, 40, BK, n=9 if not lo else 4); cen = A([.35, 4.3, .1])
    if not lo:
        for i, (q, d, L) in enumerate(((T[0][5], (.5, .7, -.6), 1.0), (T[0][6], (.9, .6, .3), .9), (T[1][5], (-.8, .6, -.4), .9), (T[2][5], (-.8, .6, .5), .9), (T[0][4], (-.7, .8, .2), .8))): d = unit(A(d)); root(b, [q, q+d*L*.5+[0, .05, 0], q+d*L+[0, .18, 0]], .04, .012, 4, .03, 60+i, BK)
        for i in range(6): a = i/6*TAU+.2; root(b, [(np.cos(a)*.10, .22, np.sin(a)*.10), (np.cos(a)*.42, .06, np.sin(a)*.42), (np.cos(a+.3)*.95, -.10, np.sin(a+.3)*.95)], .085, .025, 5, .03, 50+i, BK)
    LC = ['#456b4c', '#527a58', '#3a5c44']
    def leaf(p, n, s, ao): b.card(p, unit(n+g.normal(0, .26, 3)), s, s, 8, hexc(LC[g.integers(3)]), roll=g.uniform(0, 6), ao=ao, sway=.18, em=.045)
    for i, (c, R, H) in enumerate(C):
        c = A(c); S = A([R, H, R])
        if lo: b.ball(tuple(c), tuple(S*[.98, .92, .98]), Paint(GRS, '#64806e', var=.04, us=.4), sub=1); continue
        b.ball(tuple(c+[0, -.06, 0]), tuple(S*[.62, .66, .62]), Paint(GRS, '#243a2c', var=.04, us=.6), sub=1, rough=.15); k = int(46*R*H)
        for j in range(k): y = 1-(j+.5)/k*1.80; q = np.sqrt(max(0, 1-y*y)); a = j*2.39996+i; d = A([q*np.cos(a), y, q*np.sin(a)]); p = c+d*S*g.uniform(.84, 1.06); leaf(p, unit(d/S)+unit(p-cen)*.5+[0, .35, 0], g.uniform(.56, .80), float(np.clip(.60+.34*d[1]+.12*unit(p-cen)[1], .36, 1)))
    for q, k in ((P[-1], 5), (P[-2], 4), (P[-3], 3)):              # 触れる枝の葉
        for j in range(k if not lo else 1): d = unit(g.normal(0, 1, 3)+[.2, .5, .1]); leaf(q+d*.14, d, g.uniform(.40, .56), .92)
    b.post(0, 0, .5, -1, 2.4)
def slab_(b, w, h, seed, lean=.06, broke=None, glow=True):
    """名札のかたちの大きな石板。上の穴にひもの切れはし"""
    g = np.random.default_rng(seed); c = w*.26; T = .30
    with b.at(0, -.35, 0, 0, -lean, g.uniform(-.05, .05)):
        O = [(-w/2, 0), (w/2, 0), (w/2, h-c), (w/2-c, h), (-w/2+c, h), (-w/2, h-c)] if not broke else [(-w/2, 0), (w/2, 0), (w/2, h*.52), (w*.22, h*.60), (w*.05, h*.50), (-w*.20, h*.70), (-w/2, h*.62)]
        b.prism(O, -T/2, T/2, SLB, r=.045 if not b.lo else 0, back=True)
        if not b.lo:
            top = h-c-.35 if not broke else h*.48; carve(b, -w*.38, w*.40, .75, top, max(2, int((top-.75)/.34)), .25, T/2+.012, seed); glow and carve(b, -w*.30, w*.36, top*.55, top*.55+.34, 1, .30, T/2+.018, seed+5, VIO, 1.)
            if not broke: b.prism([(.13*np.cos(a), h-.36+.13*np.sin(a)) for a in np.arange(8)/8*TAU], T/2-.02, T/2+.012, CARV); b.tube([(0, h-.36, T/2+.03), (.14, h-.62, T/2+.14), (.10, h-1.25, T/2+.10), (.22, h-1.6, T/2+.12)], .032, CORD, seg=4); b.tube([(0, h-.36, T/2), (0, h-.05, .05), (0, h-.36, -T/2-.05)], .032, CORD, seg=4)
    if not b.lo:
        for i in range(4): a = g.uniform(0, TAU); root(b, [(np.cos(a)*1.5, -.15, np.sin(a)*1.1), (np.cos(a+.5)*.75, .16, np.sin(a+.5)*.5), (g.uniform(-.4, .4), g.uniform(.4, 1.2), T/2+.08 if np.sin(a) > 0 else -T/2-.08)], .10, .035, 5, .06, seed*7+i)
    b.wall(0, 0, w/2+.05, .30, 0, -1, h-.4)
@mesh('dm_slab_a', rays=30, aod=2.2)
def _(b): slab_(b, 1.55, 3.1, 1, .07)
@mesh('dm_slab_b', rays=30, aod=2.2)
def _(b): slab_(b, 1.85, 2.6, 2, -.05)
@mesh('dm_slab_c', rays=30, aod=2.2)
def _(b): slab_(b, 1.6, 3.4, 3, .16, broke=True); b.lo or b.on((1.1, .12, .9, .7, 1.45), 'prism', [(-.6, -.5), (.6, -.5), (.62, .25), (.2, .62), (-.35, .5), (-.55, .1)], -.13, .13, SLB, r=.04, back=True)
@mesh('dm_slab_d', rays=30, aod=2.2)
def _(b): slab_(b, 1.35, 3.8, 4, .03)
@mesh('dm_arch', rays=28, aod=3.)
def _(b):
    """地面から出て、また地面へもどる大きな根"""
    twine(b, [(-7.6, -1.4, .4), (-6.6, 3.2, .2), (-3.4, 7.8, -.4), (1.2, 9.0, .3), (5.2, 6.4, .8), (7.2, 2.0, .5), (7.8, -1.4, .2)], 4, .62, .42, .52, .30, 2.0, 7, 1); b.post(-7.4, .3, 1.15, -2, 3); b.post(7.5, .4, .9, -2, 3)
    if not b.lo:
        for i, x in enumerate((-4.2, -1.4, 1.6, 4.0)): root(b, [(x, 8.2-.18*x*x*.35, 0), (x+.3, 6.6-.1*x*x, .3), (x+.1, 5.0-.1*x*x, .1)], .12, .02, 5, .1, i, ROOTL)
        [tag(b, x, y, .2, L, .3*x, 1.5) for x, y, L in ((-2.6, 7.7, 1.2), (.4, 8.2, .8), (2.8, 7.4, 1.4))]
@mesh('dm_claw', rays=28, aod=3.)
def _(b):
    """かぎ爪のように空へのびる根"""
    twine(b, [(0, -1.4, 0), (-.5, 3., .2), (.6, 7.2, .2), (3.6, 10.8, .4), (7.0, 11.4, .8), (8.8, 9.4, 1.1), (8.4, 7.6, 1.2)], 4, .70, .06, .62, .06, 1.7, 7, 2); b.post(0, 0, 1.3, -2, 4)
    if not b.lo:
        root(b, [(-.3, 4.6, .2), (-2.2, 7.0, -.4), (-3.4, 9.6, .2), (-2.6, 11.0, .6)], .34, .04, 6, .15, 3); root(b, [(1.6, 8.6, .3), (2.0, 10.8, 1.2), (3.2, 12.8, 1.4)], .24, .03, 6, .12, 4)
        for i in range(5): a = i/5*TAU; root(b, [(np.cos(a)*.6, .8, np.sin(a)*.6), (np.cos(a)*1.8, .15, np.sin(a)*1.8), (np.cos(a+.4)*3.4, -.35, np.sin(a+.4)*3.4)], .42, .10, 6, .12, 10+i)
@mesh('dm_knot', rays=28, aod=2.)
def _(b):
    """低くからみあった根の垣(7m)"""
    g = np.random.default_rng(6)
    for i in range(8 if not b.lo else 3): x0 = g.uniform(-3.6, -1.6); x1 = g.uniform(1.6, 3.6); root(b, [(x0, -.5, g.uniform(-.7, .7)), (lerp(x0, x1, .25), g.uniform(.5, 1.7), g.uniform(-.6, .6)), (lerp(x0, x1, .6), g.uniform(.5, 1.9), g.uniform(-.6, .6)), (x1, -.5, g.uniform(-.7, .7))], g.uniform(.2, .36), g.uniform(.12, .2), 6, .16, i)
    b.wall(0, 0, 3.0, .7, 0, -1, 1.6)
@mesh('dm_gate', rays=28, aod=3.)
def _(b):
    """入口。二本の根が頭の上で組みあう(道幅 6m)"""
    for q in (-1, 1): twine(b, [(q*4.6, -1.2, 0), (q*4.7, 2.6, q*.2), (q*3.6, 5.4, q*.3), (q*.6, 7.2, q*.5), (-q*2.6, 7.6, q*.7), (-q*4.6, 6.6, q*.9)], 3, .42, .10, .38, .08, 1.5, 7, 5+q); b.post(q*4.65, 0, .85, -2, 4)
    if not b.lo: [tag(b, x, y, z, L, .2, 1.6) for x, y, z, L in ((-1.8, 6.6, .3, .8), (-.4, 7.0, -.2, 1.3), (1.1, 6.9, .4, .6), (2.2, 6.3, -.3, 1.1))]; [root(b, [(q*4.6, .6, 0), (q*(5.8+k), .1, 1.2*(k*2-1)), (q*(7.4+k), -.4, 2.0*(k*2-1))], .34, .08, 6, .12, 30+k+q) for q in (-1, 1) for k in (0, 1)]
