"""かぶりもの・飾り。頭の中心を原点にした座標(+y 上, +z 前)で作り、gear_<名>.bin に置く。色はかぶる人の衣装の配色枠をそのまま使う。
   cut=[y0, かたむき, k, ぼかし]: この面 (y > y0 + z*かたむき) より上の髪を、頭の楕円体の k 倍までおさえる"""
import sys, os, time
from tailor import *
from sdf import write_bin
import hairs as HR
from scipy.interpolate import CubicSpline
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../assets/models/people'); C0 = A((0, .024, -.012)); R0 = A((.0790, .0965, .0985)); GEAR = {}
def gear(cut=None, hide=(), veil=0):
    def d(fn): GEAR[fn.__name__.strip('_')] = (fn, cut, hide, veil); return fn
    return d
class Hat(Fit):
    def __init__(s, seed=3):
        s.kind = 'A'; s.h = s.b = s.ka = s.kl = 1.; s.f = False; s.P = Part(); s.rng = np.random.default_rng(seed); s.meta = {}; s.occ = []; s.tiles = []; s.px = PX; s.wt = s.wk = s.wl = s.rigid('head')
    def reg(s, *a, **k): pass
    def one(s, p, W=None): return s.wt
    def E(s, a, e, k=1.13):                 # 頭の楕円体の k 倍の面。a=向き e=高さの角度
        a, e, k = np.broadcast_arrays(A(a), A(e), A(k)); d = np.stack([np.sin(D2(a))*np.cos(D2(e)), np.sin(D2(e)), np.cos(D2(a))*np.cos(D2(e))], -1); return C0+d*R0*k[..., None], unit(d/R0)
    def Y(s, a, y, k=1.13):                 # 同じ面を、高さ y で引く
        a, y, k = np.broadcast_arrays(A(a), A(y), A(k)); return s.E(a, np.degrees(np.arcsin(np.clip((y-C0[1])/(R0[1]*k), -1, 1))), k)
    def dome(s, y0, k=1.13, a0=None, a1=None, top=90, nu=36, nv=9, kf=None, **kw):          # 面 y0(a) から頭のてっぺん(e=top)まで
        cl = a0 is None; a = np.linspace(-180, 180, nu+1) if cl else np.linspace(a0, a1, nu+1); yl = fcall(y0)(a); K0 = k if kf is None else kf(a, 0*a); e0 = np.degrees(np.arcsin(np.clip((yl-C0[1])/(R0[1]*K0), -1, 1))); t = np.linspace(0, 1, nv); ee = e0[None]+(top-e0[None])*t[:, None]; aa = np.repeat(a[None], nv, 0); G, _ = s.E(aa, ee, k if kf is None else kf(aa, t[:, None]*np.ones_like(aa))); return s.sheet(G, cl, s.wt, out=C0, solid=False, **{'ink': None, **kw})
    def rev(s, prof, nu=36, c=(0, 0, -.012), sx=.92, fn=None, **kw):          # まわしてできる面。prof=[(半径, y)…] 下から上へ
        a = np.linspace(-180, 180, nu+1); p = A(prof); aa = np.repeat(a[None], len(p), 0); G = np.stack([p[:, :1]*np.sin(D2(aa))*sx, np.repeat(p[:, 1:], nu+1, 1), p[:, :1]*np.cos(D2(aa))], -1)+A(c); G = G if fn is None else fn(G, aa, np.linspace(0, 1, len(p))[:, None]*np.ones_like(aa)); return s.sheet(G, True, s.wt, solid=False, **{'ink': None, **kw})
    def ring(s, y, k=1.13, w=.02, th=.003, lift=.0005, n=40, a0=-180, a1=180, slot='trim', **kw): cl = a1-a0 > 359; yf = fcall(y); return s.strap(lambda t: s.Y(a0+(a1-a0)*t, yf(a0+(a1-a0)*t), k), w, th, lift, slot=slot, n=n, closed=cl, weight=s.wt, **kw)
    def tube(s, P, R, slot='leather', layer='wood', tone=1., k=6, n=None, gloss=0., bump=.0, tag=None):
        P = A(P); n = n or max(6, len(P)*4); t = np.linspace(0, 1, n); T = np.linspace(0, 1, len(P)); Q = np.stack([CubicSpline(T, P[:, j])(t) for j in range(3)], 1) if len(P) > 2 else P[0]+(P[-1]-P[0])*t[:, None]; r = np.interp(t, np.linspace(0, 1, len(np.atleast_1d(R))), np.atleast_1d(A(R)).astype(float)) if np.ndim(R) else np.full(n, R); T_ = unit(np.gradient(Q, axis=0)); u = np.cross(T_, (0, 0, 1.)); u = unit(np.where(np.linalg.norm(u, axis=1, keepdims=True) < .15, np.cross(T_, (1., 0, 0)), u)); b = np.cross(T_, u); a = np.arange(k+1)/k*TAU; nn = np.cos(a)[:, None, None]*u+np.sin(a)[:, None, None]*b; G = Q[None]+nn*(r*(1+bump*np.sin(t*n*2.1)))[None, :, None]; v = G.reshape(-1, 3); m = nn.reshape(-1, 3); s.add(v, orient(v, quads(n-1, k), m), m, tone=.5*tone, slot=slot, layer=layer, gloss=gloss, w=s.wt, wid=.7, tag=tag); return Q
    def face(s, a, y, l, types=('girl', 'boy', 'man', 'oldm')):          # どの顔でも突き抜けない、顔の前の面
        r = [];
        for t in types: HR.HD.append(t); r.append(HR.sf(a, y, l)); HR.HD.pop()
        r = np.stack(r); d = np.hypot(r[..., 0], r[..., 2]-HR.AXZ).max(0); a, y = np.broadcast_arrays(A(a), A(y)); return HR.cy(a, y, d)

@gear(cut=(.052, .26, 1.08, .03))
def hat_mage(f):
    """折り紙のような三角帽子。広いつばと、折れた先"""
    ln = lambda z: .058+.26*z; c = lambda G, a, t: G
    def brim(G, a, t): x, z = G[..., 0], G[..., 2]; u = 1-t; G[..., 1] = ln(z)+.004+u*(.012*np.cos(D2(a*2+25))-.030*(1-.55*np.cos(D2(a)))+.011*np.sin(D2(a*3+40)))-u*u*.012; return G
    B = f.rev([(.235, 0), (.205, 0), (.168, 0), (.132, 0), (.1135, 0)], 40, fn=brim, slot='main', inner='sub', in_tone=.95, lip='b', th=.004, out=(0, -.5, -.012)); B.band('b', .012, slot='trim')
    P = A([(0, .060, -.013), (0, .100, -.016), (0, .145, -.024), (-.006, .192, -.036), (-.030, .236, -.056), (-.074, .262, -.078), (-.120, .256, -.098), (-.152, .226, -.112)]); r = [.1105, .1020, .0850, .0650, .0460, .0300, .0170, .0050]; n = 17; t = np.linspace(0, 1, n); T = np.linspace(0, 1, len(P)); Q = np.stack([CubicSpline(T, P[:, j])(t) for j in range(3)], 1); R = np.interp(t, T, r); tg = unit(np.gradient(Q, axis=0)); X = [A((1., 0, 0))]; [X.append(unit(X[-1]-tg[i]*(X[-1] @ tg[i]))) for i in range(1, n)]; X = A(X); Z = np.cross(X, tg); a = D2(np.linspace(-180, 180, 37)); crease = 1+.10*(np.abs(((t*7.5) % 2)-1)-.5)*ss(.16, .34, t)*ss(1, .85, t); G = Q[:, None]+X[:, None]*(np.sin(a)[None, :, None]*(R*crease)[:, None, None]*.90)+Z[:, None]*(np.cos(a)[None, :, None]*(R*crease)[:, None, None]); G[0, :, 1] = ln(G[0, :, 2])+.004; f.sheet(G, True, f.wt, slot='main', solid=False, lip='', out=(0, .10, -.02), ink=None)
    f.strap(lambda q: (lambda aa: (np.stack([np.sin(aa)*.1015, ln(-.012+np.cos(aa)*.1125)+.020, -.012+np.cos(aa)*.1125], -1), unit(np.stack([np.sin(aa), 0*aa+.25, np.cos(aa)], -1))))(q*TAU), .030, .003, .0008, slot='sub', layer='cloth', n=41, closed=True, weight=f.wt, pat=8, pslot='trim'); p = A((.054, ln(.080)+.021, .086)); n_ = unit(A((.55, .2, .8))); f.gem(p, n_, .013, .016, .009, em=.5)
    f.blade(p+A((.012, -.002, -.010)), (.55, .75, -.65), (.9, .1, .35), .190, .046, 'feather', slot='sub', bend=-.6, nu=4, nv=9, fold=.1, ink=None); f.blade(p+A((.014, -.006, -.014)), (.75, .50, -.75), (.8, .3, .3), .140, .036, 'feather', slot='trim', bend=-.5, nu=4, nv=8, fold=.1, ink=None)
    e = P[-1]; f.tube([e, e+A((.004, -.030, -.006)), e+A((.004, -.058, -.004))], .0016, 'trim', 'metal', k=4, gloss=.9); o = e+A((.004, -.078, -.004))
    for i in range(5): b = i*TAU/5; f.blade(o, (np.sin(b), np.cos(b), 0), (0, 0, 1), .024, .016, 'leaf', slot='trim', layer='metal', gloss=.9, nu=2, nv=3, ink=None, fold=.3)

@gear(cut=(.060, .22, 1.07, .03))
def cap_priest(f):
    """前とうしろが高くとがる白い帽子。金の日輪と、うしろの二すじの帯"""
    ln = lambda a: .064+.018*np.cos(D2(a)); a = np.linspace(-180, 180, 49); nv = 9; t = np.linspace(0, 1, nv); aa, tt = np.meshgrid(a, t); c, s_ = np.cos(D2(aa)), np.sin(D2(aa)); pk = np.abs(c)**1.5*np.exp(-(np.abs(s_)/.80)**4); H = .062+np.where(c > 0, .100, .078)*pk; R = 1+.10*np.sin(np.pi*np.minimum(tt*1.1, 1))-.10*tt**2; dz = np.where(c > 0, 1-.50*tt**1.6, 1-.55*tt**1.6); sx = 1-.18*tt**2; G = np.stack([s_*.1015*R*sx, ln(aa)+H*tt, -.012+c*.1115*R*dz], -1)
    S = f.sheet(G, True, f.wt, slot='main', inner='sub', in_tone=.8, lip='bt', th=.003, out=(0, .08, -.012), ink=None, solid=False); S.band('t', .0065, slot='trim', layer='metal', gloss=.9); S.band('b', .032, slot='sub', pat=6, pslot='trim'); S.band('b', .005, slot='trim')
    top = G[-1]; fl = np.stack([top*A((.97, 1, .97))-A((0, .010, 0)), np.stack([top[:, 0]*.45, np.full(49, ln(90.)+.052), -.012+(top[:, 2]+.012)*.30], -1)]); f.sheet(fl, True, f.wt, slot='sub', lip='', out=(0, 0, -.012), ink=None, solid=False, tone=.8); f.dome(lambda a: .115+.0*a, 1.02, nu=24, nv=4, slot='sub', lip='', tone=.75)
    p = A((0, ln(0.)+.082, -.012+.1115*1.045*(1-.5*.50**1.6)+.0035)); n = unit(A((0, .26, 1)))
    for i in range(12): b = i*TAU/12; f.blade(p, (np.sin(b), np.cos(b), 0), n, .034 if i % 3 == 0 else .022, .0095, 'leaf', slot='trim', layer='metal', gloss=.9, nu=2, nv=3, ink=None, fold=.2)
    f.gem(p+n*.001, n, .0105, .0105, .008, em=.4)
    for sd in (1, -1): t = np.linspace(1, 0, 8); u = np.linspace(-1, 1, 4); uu, tt = np.meshgrid(u, t); G = np.stack([sd*(.026+.016*tt)+uu*.0165*(1+.35*tt), .062-.215*tt, -.128-.012*np.sin(tt*2.6)-.006*uu*uu], -1); S = f.sheet(G, False, f.wt, slot='sub', inner='sub', lip='blr', th=.002, out=(0, 0, 0), ink=None, solid=False); S.band('b', .022, slot='trim', pat=6, pslot='sub'); S.band('l', .004); S.band('r', .004)

@gear(cut=(.045, .30, 1.26, .030, 1))
def circlet(f):
    """細い金の輪。ひたいに雫の石"""
    y = lambda a: .046+.034*np.cos(D2(a)); f.ring(y, 1.225, .0085, .0032, slot='trim', layer='metal', gloss=.95, n=49); p, n = f.Y(A([0.]), A([.076]), 1.235); p, n = p[0], n[0]; f.gem(p+n*.001, n, .0085, .0125, .008, em=.5); [f.blade(p, (sd*1., q, 0), n, L, .012, 'leaf', slot='trim', layer='metal', gloss=.95, nu=2, nv=5, ink=None, fold=.2, bend=.5) for sd in (1, -1) for q, L in ((.32, .046), (-.12, .034), (.75, .030))]; f.stud(p-A((0, .019, -.001)), n, .0035, .003, slot='trim'); q, m = f.Y(A([0.]), A([.046]), 1.25); f.gem(q[0]+A((0, .004, .002)), m[0], .0042, .0062, .005, em=.5)

def shell(f, tone=1., slot='metal', rslot='trim', k=1.20, plume=None, eyes=True, neck=1.):          # 面頬つきの兜
    kw = dict(layer='metal', gloss=.9); D = f.dome(lambda a: .040-.085*ss(70, 118, np.abs(a)), k, nu=40, nv=10, slot=slot, tone=tone, lip='b', th=.004, **kw); D.band('b', .009, slot=rslot, **kw)
    t = np.linspace(0, 1, 17); q = lambda t: 62-128*t
    f.strap(lambda t: (lambda e: f.E(np.where(e <= 90, 0., 180.), np.where(e <= 90, e, 180-e), k))(30+128*t), .020, .0075, .0, slot=rslot, layer='metal', gloss=.9, n=18, weight=f.wt)          # 中央の稜
    inn, _ = f.E(*np.meshgrid(np.linspace(-95, 95, 13), np.linspace(-62, 30, 8)), 1.09); f.sheet(inn, False, f.wt, slot='raw', tone=A((.045, .04, .055)), layer='none', lip='', out=C0, ink=None, solid=False)
    bump = lambda a, y: .040*np.exp(-(a/46)**2)*np.exp(-((y+.022)/.050)**2)+.013*np.exp(-(a/12)**2)*np.exp(-((y+.028)/.045)**2)
    def vis(ylo, yhi, a1, nv, nu=30):
        a = np.linspace(-a1, a1, nu+1); t = np.linspace(0, 1, nv); aa = np.repeat(a[None], nv, 0); yy = fcall(ylo)(a)[None]*(1-t[:, None])+fcall(yhi)(a)[None]*t[:, None]; r = np.stack([R0[0]*k*np.ones_like(aa), R0[2]*k*np.ones_like(aa)], -1); lowr = np.sqrt(np.clip(1-((np.minimum(yy, .024)-.024)/(R0[1]*k*1.42))**2, .1, 1)); up = np.sqrt(np.clip(1-((np.maximum(yy, .024)-.024)/(R0[1]*k))**2, .05, 1)); m = lowr*up*1.025; G = np.stack([np.sin(D2(aa))*r[..., 0]*m, yy, C0[2]+np.cos(D2(aa))*r[..., 1]*m+bump(aa, yy)], -1); S = f.sheet(G, False, f.wt, slot=slot, tone=tone*1.04, lip='btlr', th=.004, out=C0, ink=None, solid=False, inner=None, **kw); return S
    V1 = vis(lambda a: .0105-.010*(np.abs(a)/70)**2, lambda a: .056-.018*(np.abs(a)/78)**2, 82, 5); V1.band('t', .007, slot=rslot, **kw); V1.band('b', .004, slot=rslot, **kw)
    V2 = vis(lambda a: -.096+.030*(np.abs(a)/80)**2, lambda a: -.0065-.008*(np.abs(a)/70)**2, 86, 9); V2.band('t', .004, slot=rslot, **kw); V2.band('b', .007, slot=rslot, **kw)
    for sd in (1, -1):
        for i in range(5): a = sd*(13+7.5*i); y0 = -.028-.002*i; aa = np.full(5, a); yy = np.linspace(y0, y0-.030+.003*i, 5); m = np.sqrt(np.clip(1-((yy-.024)/(R0[1]*k*1.42))**2, .1, 1))*1.025; P = np.stack([np.sin(D2(aa))*R0[0]*k*m, yy, C0[2]+np.cos(D2(aa))*R0[2]*k*m+bump(aa, yy)], -1); f.strap(lambda t, P=P, a=a: (np.stack([np.interp(t, np.linspace(0, 1, 5), P[:, j]) for j in range(3)], 1), np.repeat(unit(A((np.sin(D2(a)), -.1, np.cos(D2(a)))))[None], len(t), 0)), .0040, .0008, .0004, slot='raw', tone=A((.05, .045, .06))*2, layer='none', gloss=0., n=5, weight=f.wt)          # 息ぬきの穴
        p, n = f.Y(A([sd*86.]), A([.018]), k*1.03); f.stud(p[0], n[0], .013, .007, slot=rslot, tone=1.05)
        if eyes: q, m = f.Y(A([sd*20.]), A([.0015]), 1.105); f.blade(q[0]-A((sd*.017, .0015, 0)), (sd, .16, 0), m[0], .034, .0085, 'leaf', slot='glow', layer='none', em=1., nu=2, nv=4, ink=None)
    for i in range(3): y0 = -.050-.022*i; a = np.linspace(82, 278, 21); t = np.linspace(0, 1, 3); aa, tt = np.meshgrid(a, t); yy = y0-.030+.034*tt; rr = 1+.05*i+.10*(1-tt)*(-np.cos(D2(aa))*.6+.4); m = np.sqrt(np.clip(1-((y0+.04-.024)/(R0[1]*k*1.5))**2, .2, 1)); G = np.stack([np.sin(D2(aa))*R0[0]*k*m*rr, yy, C0[2]+np.cos(D2(aa))*R0[2]*k*m*rr], -1); S = f.sheet(G, False, f.wt, slot=slot, tone=tone*.95, lip='blr', th=.003, out=(0, y0, -.012), ink=None, solid=False, inner=slot, in_tone=.5, **kw); S.band('b', .005, slot=rslot, **kw)          # うなじの重ね板
    if plume:                      # 稜にそって立ち、うしろへ流れる房
        rg = np.random.default_rng(4); m = 15
        for i in range(m):
            t = i/(m-1); e = 58+104*t; q, n = f.E(A([0. if e <= 90 else 180.]), A([e if e <= 90 else 180-e]), k*1.04); L = .120+.130*np.sin(np.pi*min(t*.62+.22, 1)); d = unit(n[0]*(1-.35*t)+A((0, .30, -.55-.5*t)))
            for x in (0, .010, -.010): j = rg.uniform(-.06, .06); f.blade(q[0]+A((x*.7, -.004, 0)), unit(d+A((x*7+j, j, 0))), A((0, -d[2], d[1])), L*(1.05 if x == 0 else .86), .030, 'feather', slot=plume, bend=.95+.25*t, nu=2, nv=8, fold=-.25, ink=None, tone=(1.10, .96, 1.02)[i % 3]*(1 if x == 0 else .93))
        f.strap(lambda t: (lambda e: f.E(np.where(e <= 90, 0., 180.), np.where(e <= 90, e, 180-e), k*1.03))(50+118*t), .016, .012, 0., slot=rslot, layer='metal', gloss=.9, n=16, weight=f.wt)
    if neck:                       # 首をおおう鎖かたびら
        a = np.linspace(-180, 180, 31); t = np.linspace(0, 1, 6); aa, tt = np.meshgrid(a, t); r = np.interp(tt, [0, .22, .45, 1], [.094*neck, .078*neck, .0715*neck, .086]); G = np.stack([np.sin(D2(aa))*r*1.02, -.186+.134*tt, -.014-.010*(1-tt)+np.cos(D2(aa))*r], -1); f.sheet(G, True, f.wt, slot='metal', layer='scale', tone=.50, lip='b', th=.003, out=(0, -.1, -.014), ink=None, solid=False, inner='metal', in_tone=.25, gloss=.5)

@gear(hide=('hair', 'face'))
def helm_knight(f): shell(f, plume='main', eyes=False)
@gear(hide=('hair', 'face'))
def helm_dark(f):
    shell(f, tone=.86)
    for sd in (1, -1):
        p, n = f.E(A([sd*66.]), A([34.]), 1.20); q = A((sd, 1, 1)); b = p[0]; f.tube([b, b+A((.038, .026, .006))*q, b+A((.080, .070, .014))*q, b+A((.094, .130, .004))*q, b+A((.076, .185, -.020))*q], [.0225, .0200, .0160, .0095, .0015], 'trim', 'bone', k=9, n=18, tone=.92, bump=.05); f.tube([b-n[0]*.004, b+n[0]*.010], [.030, .026], 'metal', 'metal', k=10, n=4, gloss=.9)
    for i in range(5): e = 44+27*i; q, n = f.E(A([0. if e <= 90 else 180.]), A([e if e <= 90 else 180-e]), 1.225); f.blade(q[0]-n[0]*.006, unit(n[0]*.55+A((0, .35, -.9))), A((1, 0, 0)), (.075, .100, .110, .095, .070)[i], .042, 'leaf', slot='metal', layer='metal', gloss=.9, nu=2, nv=5, ink=None, fold=.06, th=.005, tone=.86)
@gear(hide=('hair', 'face'))
def helm_heath(f):
    """錆びた王冠のような兜。ヒースがひと枝"""
    shell(f, tone=.88, k=1.24, neck=1.22); f.ring(.066, 1.265, .022, .005, slot='trim', layer='metal', gloss=.8, n=41)
    for i in range(12): a = i*30.; p, n = f.Y(A([a]), A([.070]), 1.27); L = (.118, .062, .084, .062)[i % 4] if i else .150; f.blade(p[0]-n[0]*.003, A((np.sin(D2(a))*.16, 1, np.cos(D2(a))*.16)), n[0], L, .024, 'leaf', slot='trim', layer='metal', gloss=.8, nu=2, nv=5, ink=None, fold=.3, th=.004, tone=.95)
    rg = np.random.default_rng(3)
    for a, L, dx in ((68, .13, .5), (84, .16, .9), (100, .11, 1.2), (56, .10, .2)):
        p, n = f.Y(A([a*1.]), A([.060]), 1.29); o = p[0]; d = unit(A((dx*.6, 1, -.1))); B = [o, o+d*L*.5+n[0]*.010, o+d*L]; f.tube(B, .0022, 'leather', 'cloth', k=4, n=6)
        for i in range(int(L/.0085)): t = .20+.80*i/(L/.0085); c = o+d*L*t+n[0]*.010*np.sin(np.pi*t); m = unit(np.cross(d, n[0])); b = i*2.4; e = unit(m*np.cos(b)+n[0]*np.sin(b)+d*.35); q = c+e*.0080; v, tt, _ = lathe([(0, .0072), (.0052, .004), (.0060, -.003), (.003, -.0068)], 5, q, e); f.add(v, orient(v, tt, unit(v-q)), unit(v-q), slot='main', layer='cloth', tone=.5*rg.uniform(1.25, 1.75)*A((1.08, .92, 1.10)), w=f.wt)

@gear(cut=(.018, .10, 1.06, .02))
def helm_kettle(f):
    """つばの広い鉄の帽子"""
    kw = dict(layer='metal', gloss=.85); D = f.dome(lambda a: .040+.0*a, 1.16, nu=36, nv=8, slot='metal', lip='', kf=lambda a, t: 1.16+.06*t**2, **kw); B = f.rev([(.176, .016), (.172, .020), (.150, .032), (.125, .042), (.1125, .046)], 36, fn=lambda G, a, t: np.stack([G[..., 0], G[..., 1]-.010*(1-t)*np.cos(D2(a))**2, G[..., 2]], -1), slot='metal', inner='metal', in_tone=.42, lip='b', th=.004, out=(0, -.4, -.012), **kw); B.band('b', .008, slot='metal', tone=1.1, **kw); f.ring(.052, 1.165, .018, .0035, slot='trim', layer='metal', gloss=.9, n=37); [f.stud(p, n, .0052, .004, slot='metal', tone=1.1) for p, n in zip(*f.Y(np.arange(12)*30.+15, np.full(12, .052), 1.205))]; f.strap(lambda t: (lambda e: f.E(np.where(e <= 90, 0., 180.), np.where(e <= 90, e, 180-e), 1.17+.055*np.sin(D2(np.clip(e, 0, 180)))**4))(18+144*t), .014, .006, .0, slot='metal', layer='metal', gloss=.9, n=16, weight=f.wt, tone=1.08)
    P = [f.face(A([a]), A([y]), 3.5)[0] for a, y in ((92, .030), (88, -.010), (76, -.042), (58, -.070), (30, -.0925), (0, -.1035))]; T = np.linspace(0, 1, 6); Q = np.stack([CubicSpline(T, A(P)[:, j])(np.linspace(0, 1, 14)) for j in range(3)], 1); [f.strap(lambda t: (np.stack([np.interp(t, np.linspace(0, 1, 14), (Q*A((sd, 1, 1)))[:, j]) for j in range(3)], 1), unit(np.stack([np.interp(t, np.linspace(0, 1, 14), (Q*A((sd, 1, 1)))[:, j]) for j in range(3)], 1)*A((1, .6, 1)))), .014, .003, 0., n=14, weight=f.wt) for sd in (1, -1)]

@gear(cut=(.062, .12, 1.08, .03))
def crown(f):
    """八つの飾りをもつ金の冠"""
    y0 = lambda a: .058+.010*np.cos(D2(a)); kw = dict(layer='metal', gloss=.95); a = np.linspace(-180, 180, 65); t = np.linspace(0, 1, 6); aa, tt = np.meshgrid(a, t); ph = np.abs(((aa/45+.5) % 1)*2-1); top = .030+.046*(1-ph)**1.6*(1+.25*(np.abs(aa) < 23)); yy = y0(aa)+top*tt; r = 1.05+.17*tt*.6; G = np.stack([np.sin(D2(aa))*.0945*r, yy, C0[2]+np.cos(D2(aa))*.1150*r], -1); S = f.sheet(G, True, f.wt, slot='trim', inner='trim', in_tone=.7, lip='bt', th=.0035, out=(0, .08, -.012), ink=None, solid=False, **kw); S.band('b', .009, slot='trim', tone=1.05, **kw); f.strap(lambda q: (lambda b: (np.stack([np.sin(D2(b))*.0945*1.085, y0(b)+.024, C0[2]+np.cos(D2(b))*.1150*1.085], -1), unit(np.stack([np.sin(D2(b)), 0*b, np.cos(D2(b))], -1))))(q*360-180), .005, .0025, .0004, slot='trim', n=49, closed=True, weight=f.wt, tone=1.08, **kw)
    for i in range(8):
        b = i*45.; big = i == 0; q = A((np.sin(D2(b))*.0945*1.155, y0(b)+.078*(1.12 if big else 1.), C0[2]+np.cos(D2(b))*.1150*1.155)); n = unit(A((np.sin(D2(b)), .1, np.cos(D2(b))))); f.stud(q+A((0, .004, 0)), (0, 1, 0), .0068, .011, slot='trim', m=8); f.stud(q+A((0, .004, 0)), (0, -1, 0), .0068, .005, slot='trim', m=8); g = A((np.sin(D2(b))*.0945*1.095, y0(b)+.040, C0[2]+np.cos(D2(b))*.1150*1.095)); f.gem(g, n, .0105 if big else .0072, .0135 if big else .0090, .007, slot='glow' if big else 'main', em=.4 if big else .05)
        b2 = b+22.5; g = A((np.sin(D2(b2))*.0945*1.07, y0(b2)+.0145, C0[2]+np.cos(D2(b2))*.1150*1.07)); f.stud(g, unit(A((np.sin(D2(b2)), 0, np.cos(D2(b2))))), .0040, .003, slot='sub', layer='none')
    f.dome(lambda a: .070+.0*a, 1.12, nu=28, nv=6, slot='main', kf=lambda a, t: 1.12+.12*np.sin(np.pi*np.clip(t*1.0, 0, 1))*(1+.10*np.cos(D2(a*8))), lip='', tone=.95)
@gear(cut=(.060, .14, 1.22, .034, 1))
def crown_laurel(f):
    """枝を編んだ冠。葉がしげり、小枝が角のように伸びる"""
    gr = (A((.46, .58, .34)), A((.38, .50, .30)), A((.56, .62, .36))); rg = np.random.default_rng(5); P = lambda a, k=1.20, dy=0.: f.Y(A(a), .066+.018*np.cos(D2(A(a)))+dy, k)[0]
    for j in range(3): a = np.linspace(-180, 180, 25); q = P(a, 1.20+.022*np.sin(D2(a*3+j*120)), .0085*np.cos(D2(a*3+j*120))); q[-1] = q[0]; f.tube(q, .0062, 'leather', 'wood', k=5, n=49, tone=.9+.1*j, bump=.08)
    for sd in (1, -1):
        for a, L, bx in ((28, .085, .3), (62, .150, .6), (104, .120, .8), (150, .080, .7)): o = P([sd*a*1.], 1.21)[0]; d = unit(A((sd*bx*.8, 1.05, .12-.004*a))); x = A((sd*.03, .02, -.03)); f.tube([o, o+d*L*.35, o+d*L*.7+x*.4, o+d*L+x], [.0068, .0050, .0036, .0010], 'leather', 'wood', k=5, n=9); e = o+d*L*.55+x*.2; f.tube([e, e+A((sd*.028, .030, .016)), e+A((sd*.034, .062, .020))], [.0040, .0028, .0008], 'leather', 'wood', k=4, n=6)
    for i in range(44): a = -170+340*(i+rg.uniform(-.3, .3))/43; o = P([a], 1.235, rg.uniform(-.010, .012))[0]; n = unit(A((np.sin(D2(a)), .15, np.cos(D2(a))))); s_ = 1 if a > 0 else -1; d = unit(A((np.cos(D2(a))*-s_*.9, rg.uniform(.25, 1.1), np.sin(D2(a))*s_*.9))+n*rg.uniform(.15, .6)); f.blade(o, d, n, rg.uniform(.036, .058), .019, 'leaf', slot='raw', tone=gr[i % 3]*rg.uniform(.9, 1.15), nu=2, nv=5, ink=None, fold=.22, bend=-.4)
    p = P([0.], 1.24)[0]; f.gem(p+A((0, .002, .004)), (0, .1, 1), .010, .014, .009, em=.7)

@gear(cut=(.066, .12, 1.07, .03))
def cap_(f):
    """羽根をさした、ななめの丸帽子"""
    R = lambda G: np.stack([G[..., 0]*np.cos(.17)-(G[..., 1]-.07)*np.sin(.17), .07+G[..., 0]*np.sin(.17)*.9+(G[..., 1]-.07)*np.cos(.17), G[..., 2]], -1); wob = lambda a, t: 1+.045*np.cos(D2(a*7+20))*ss(.25, .55, t)*ss(1, .75, t); B = f.rev([(.1115, .066), (.1140, .082), (.1300, .092), (.1440, .106), (.1420, .124), (.1180, .138), (.075, .145), (.001, .147)], 40, sx=.93, fn=lambda G, a, t: R(np.stack([G[..., 0]*wob(a, t)-.010*t, G[..., 1]+.012*np.cos(D2(a))*(1-t), (G[..., 2]+.012)*wob(a, t)-.012-.010*t], -1)), slot='main', lip='b', out=(0, .09, -.012)); B.band('b', .018, slot='trim', d0=.001, tone=.95); p = A((.088, .090, .052)); f.blade(p, (.35, .75, -.85), (.95, .1, .4), .185, .040, 'feather', slot='sub', bend=-.55, nu=4, nv=9, fold=.1, ink=None); f.gem(p+A((.004, -.002, .004)), (.8, .1, .6), .009, .009, .007, slot='trim', em=0.)
@gear(cut=(.050, .22, 1.07, .025))
def bandana(f):
    """頭に巻いた布。うしろで結ぶ"""
    y = lambda a: .046+.030*np.cos(D2(a)); D = f.dome(y, 1.12, nu=44, nv=10, slot='main', lip='b', kf=lambda a, t: 1.12+.016*np.sin(D2(a*2)+t*9)*np.sin(np.pi*t)+.012*np.exp(-((np.abs(a)-150)/20)**2)*(1-t)*np.sin(t*24)); D.band('b', .024, slot='main', tone=1.10, th=.004, pat=2, pslot='trim'); c = f.Y(A([180.]), A([.016]), 1.15)[0][0]; f.bow(c+A((0, .004, -.004)), (0, .1, -1), L=.030, w=.030, slot='main', knot=1.3, weight=f.wt)
    for sd, L, z in ((1, .150, -.02), (-1, .120, -.035)): f.blade(c+A((sd*.004, -.002, -.008)), (sd*.30, -1, z*4), (0, .1, -1), L, .044, 'slab', slot='main', bend=.35, nu=4, nv=8, twist=sd*.5, ink=None, tone=1.04)
@gear(cut=(.064, .86, 1.09, .03))
def kerchief(f):
    """三角の布で髪をおおう"""
    y = lambda a: np.interp(np.abs(A(a)), [0, 20, 50, 80, 110, 150, 180], [.108, .104, .078, .030, -.030, -.066, -.070]); a = np.linspace(-180, 180, 49); nv = 11; t = np.linspace(0, 1, nv); k = 1.145; low = y(a); aa = np.repeat(a[None], nv, 0); e0 = np.degrees(np.arcsin(np.clip((np.maximum(low, C0[1]-.02)-C0[1])/(R0[1]*k), -1, 1))); yy = np.zeros((nv, 49)); G = np.zeros((nv, 49, 3))
    for j in range(nv): u = t[j]; lo = low*(1-u)+.1345*u; m = np.sqrt(np.clip(1-((np.maximum(lo, .024)-.024)/(R0[1]*k))**2, 0, 1))*np.where(lo < .024, np.interp(lo, [-.075, -.03, .024], [.86, .98, 1.]), 1.); kk = k*(1+.018*np.sin(D2(a*9))*(1-u)*ss(60, 120, np.abs(a))); G[j] = np.stack([np.sin(D2(a))*R0[0]*kk*m, lo, C0[2]+np.cos(D2(a))*R0[2]*kk*m], -1)
    S = f.sheet(G, True, f.wt, slot='sub', lip='b', out=C0, ink=None, solid=False, pat=24, pslot='trim', pk=.5); S.band('b', .012, slot='trim', tone=.98); c = A((0, -.060, C0[2]-R0[2]*k*.90)); f.bow(c, (0, 0, -1), L=.040, w=.032, slot='sub', knot=1.2, weight=f.wt); [f.blade(c+A((0, 0, -.004)), (sd*.35, -1, -.15), (0, 0, -1), .095, .034, 'slab', slot='sub', bend=.2, nu=3, nv=6, ink=None) for sd in (1, -1)]
@gear(hide=('hair', 'face'))
def hood(f):
    """目深にかぶった頭巾。中は影で、目の光だけが見える"""
    zf, zb = .118, -.158; t = np.linspace(0, 1, 15); z = zf+(zb-zf)*np.sin(t*np.pi/2)**1.0; u = np.linspace(-1, 1, 37); uu, tt = np.meshgrid(u, t); zz = np.repeat(z[:, None], 37, 1); bk = np.sqrt(np.clip(1-(np.minimum(zz+.020, 0)/(zb+.020))**2, 0, 1)); w = np.interp(zz, [-.02, .05, zf], [.116, .106, .080])*bk; H = np.interp(zz, [-.16, -.13, -.07, -.01, .06, zf], [.045, .092, .126, .134, .124, .098]); au = np.abs(uu); th = np.minimum(au/.5, 1)*np.pi/2*np.sign(uu); lo = np.clip((au-.5)/.5, 0, 1); pin = np.interp(zz, [-.02, .05, zf], [0, .12, .46]); wav = .004*np.sin(tt*9+au*5)*ss(.1, .4, tt)
    x = np.sin(th)*w*(1-pin*lo**1.3)+np.sign(uu)*bk*np.interp(zz, [-.02, zf], [.040, .0])*lo**2; y = .022+np.cos(th)*H-.205*lo; y = np.where(lo > 0, .022-.205*lo, .022+np.cos(th)*H); G = np.stack([x+np.sign(uu)*wav, y, zz-.030*lo*(zz > .05)*np.interp(zz, [.05, zf], [0, 1])], -1); S = f.sheet(G, False, f.wt, slot='main', inner='main', in_tone=.30, lip='blr', th=.005, out=(0, .0, -.02), solid=False, ink=lambda K: [K.line([(.12*i+.04, q*.98), (.12*i+.10, q*.5), (.12*i+.02, 0)], .0040, .0016 if i % 2 else -.0018) for i in range(7) for q in (1, -1)], co=(uu, tt), wrap=0, px=.0022); S.band('b', .010, slot='trim')
    a, y = np.meshgrid(np.linspace(-80, 80, 15), np.linspace(-.125, .085, 10)); f.sheet(np.stack([np.sin(D2(a))*.086, y, .010+np.cos(D2(a))*.052*np.sqrt(np.clip(1-(y/.17)**2, .1, 1))], -1), False, f.wt, slot='raw', tone=A((.030, .026, .045)), layer='none', lip='', out=(0, 0, -.1), ink=None, solid=False)
    for sd in (1, -1): f.blade((sd*.021, -.010, .0625), (sd, .13, -.25), (sd*.2, 0, 1), .030, .0085, 'leaf', slot='glow', layer='none', em=1., nu=2, nv=5, ink=None)
@gear()
def mask(f):
    """鼻から下をおおう布"""
    a = np.linspace(-104, 104, 35); t = np.linspace(0, 1, 9); aa, tt = np.meshgrid(a, t); lo = -.1165+.030*(np.abs(aa)/104)**1.6; hi = -.0300+.0120*np.exp(-(aa/13)**2)-.004*np.exp(-((np.abs(aa)-34)/16)**2)+.012*(np.abs(aa)/104)**2; yy = lo*(1-tt)+hi*tt; G = f.face(aa, yy, 4.2+1.2*np.sin(np.pi*tt)); g2 = G.copy(); r = np.hypot(G[..., 0], G[..., 2]-HR.AXZ); from scipy.ndimage import gaussian_filter as g_; r = np.maximum(g_(r, (1.4, 1.8), mode='nearest'), r); G = HR.cy(aa, yy, r); S = f.sheet(G, False, f.wt, slot='sub', tone=.92, inner='sub', in_tone=.5, lip='btlr', th=.002, out=(0, -.07, -.02), ink=None, solid=False); S.band('t', .007, slot='sub', tone=1.15); [f.strip if False else f.strap(lambda q, u=u: (lambda y: (lambda p: (p, unit(p*A((1, .1, 1)))))(HR.cy(a[0]+(a[-1]-a[0])*q, y, np.interp(q*34, np.arange(35), r[j])+.0004)))(np.interp(q*34, np.arange(35), yy[j])), .0030, .0010, 0., slot='sub', layer='cloth', tone=.72, n=30, weight=f.wt) for u, j in ((.3, 3), (.6, 5))]
@gear()
def glasses(f):
    """丸めがね"""
    c = (.0375, -.0115); o = f.face(A([np.degrees(np.arctan2(c[0], .10))]), A([c[1]]), 9.5)[0]; o = A((c[0], c[1], o[2])); kw = dict(slot='trim', layer='metal', gloss=.95)
    for sd in (1, -1): q = o*A((sd, 1, 1)); ax = unit(A((sd*.22, .04, 1))); f.ringbar(q, ax,   .0222, .00118, w=f.wt, m=28, k=5, **{**kw}); f.tube([q+A((sd*.0215, .004, -.004)), A((sd*.078, .000, .040)), A((sd*.0825, .002, -.004)), A((sd*.083, -.010, -.020))], .0010, 'trim', 'metal', k=4, n=12, gloss=.95)
    f.tube([o*A((1, 1, 1))+A((-.0215, .003, .004)), A((0, c[1]+.006, o[2]+.008)), o*A((-1, 1, 1))+A((.0215, .003, .004))], .0011, 'trim', 'metal', k=4, n=8, gloss=.95)
@gear()
def flower_(f):
    """リラの花房の髪飾り(四弁)"""
    rg = np.random.default_rng(2); q = HR.sk(A([68.]), A([64.]), A([25.]))[0]; n0 = unit(q-HR.O)
    for i in range(15):
        o = rg.normal(size=3)*A((.006, .021, .020)); c = q+o-n0*(o @ n0)+n0*(.006-.10*np.linalg.norm(o)); n = unit(n0+rg.normal(size=3)*.30); u = unit(np.cross(n, (0, 1, 0))); v = np.cross(n, u); b = rg.uniform(0, 1.5)
        for k in range(4): a = k*np.pi/2+b; d = u*np.cos(a)+v*np.sin(a); f.blade(c, unit(d+n*.25), n, .0135, .0135, 'petal', slot='sub', nu=2, nv=3, ink=None, tone=rg.uniform(1.0, 1.22), bend=-.5, th=.0012)
        f.stud(c, n, .0026, .0030, slot='trim')
    for d, L in (((.25, -.75, .75), .062), ((.25, -.85, -.55), .056), ((.35, .85, -.55), .050)): f.blade(q-n0*.004, d, n0, L, .026, 'leaf', slot='raw', tone=A((.42, .56, .40)), nu=2, nv=6, ink=None, fold=.2, bend=.4)
    f.bow(q-n0*.002+A((0, -.018, 0)), n0, L=.030, w=.022, slot='main', tails=.075, tw=.013, droop=.35, weight=f.wt)
@gear()
def horns(f):
    """巻いた角"""
    for sd in (1, -1): q = A((sd, 1, 1)); f.tube([A(p)*q for p in ((.052, .098, .020), (.082, .138, .006), (.122, .142, -.034), (.146, .100, -.064), (.138, .048, -.062), (.120, .030, -.034))], [.0235, .0225, .0190, .0145, .0085, .0015], 'trim', 'bone', k=9, n=26, tone=.9, bump=.07)
@gear()
def bandit(f):
    """ひたいの鉢巻きと、目もとの黒い布"""
    y = lambda a: .046+.026*np.cos(D2(a)); k = lambda a: 1.165-.105*ss(-.35, .45, np.cos(D2(a))); f.strap(lambda t: f.Y(-180+360*t, y(-180+360*t), k(-180+360*t)), .026, .0045, .0005, slot='main', n=45, closed=True, weight=f.wt, layer='cloth', pat=2, pslot='trim'); c = f.Y(A([180.]), A([.020]), 1.18)[0][0];          # はげ頭のザンバだけが巻くので、ひたいは地肌に、うしろは残った髪に沿わせる
    f.bow(c, (0, .1, -1), L=.028, w=.028, slot='main', knot=1.3, weight=f.wt); [f.blade(c+A((sd*.004, -.002, -.006)), (sd*.35, -1, -.2), (0, .1, -1), L, .036, 'slab', slot='main', bend=.35, nu=3, nv=7, twist=sd*.5, ink=None) for sd, L in ((1, .15), (-1, .12))]

def bake(name):
    fn, cut, hide, veil = GEAR[name]; f = Hat(); fn(f); hv, hf = HR.headmesh(); meta = dict(local=1); cut and meta.update(cut=[float(x) for x in cut]); hide and meta.update(hide=list(hide)); veil and meta.update(veil=1); f.meta = meta; f.occ = [(hv, hf)]; m = f.P.pack(meta=meta, ao=f.occ, dist=.06, rays=40); m['fold'] = None; return m
if __name__ == '__main__':
    for n in sys.argv[1:] or GEAR: t = time.time(); m = bake(n); print(n, '点', len(m['v']), '面', len(m['f']), write_bin(os.path.join(ROOT, f'gear_{n}.bin'), {f'gear_{n}': m}, {})//1024, 'KB', round(time.time()-t, 1), 's', flush=True)
