"""髪。房(ふさ)を一本ずつ、頭の丸みに沿わせて並べる。
   頭の上の位置は (a, f, l): a=正面からの角度(度, +が左耳側) f=つむじからの角度(度, 正面は 90 が額の上, 110 が目) l=頭皮からの浮き(mm)
   頭から離れた所は ('c', a, y, r): 首すじを軸にした円筒の座標(m)"""
import sys, os, json
import numpy as np
from geo import *
import body as BD
from face import Head, grad
from sdf import top4, write_bin
from scipy.interpolate import RectBivariateSpline as RB
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../assets/models/people')
IX, NB = BD.IX, len(BD.BONES)
O = A((0, 0, -.006)); TAU = np.radians(22); POLE = A((0, np.cos(TAU), -np.sin(TAU))); FRONT = A((0, np.sin(TAU), np.cos(TAU))); AXZ = -.022
BODIES = {}
def body(k): return BODIES.setdefault(k, BD.Body(k))
_tab = {}; HD = ['girl']
def headof(k):
    import faces
    if k != 'beard': return faces.headof(k)
    T = faces.TYPES['man']; w = dict(T['head']['wk']); w.update({.6: .690, .65: .670, .7: .640, .75: .600, .8: .545, .85: .480, .9: .400, .95: .310, 1.: .210}); c = T['eye']['c']; return Head(**{**T['head'], 'ey': c[1], 'wk': sorted(w.items())})          # ひげの土台: あごの横へふくらませた man の頭
def rad(a, f):
    k = HD[-1]
    if k not in _tab:
        _h0 = headof(k)
        ag, fg = np.radians(np.linspace(-190, 190, 77)), np.radians(np.linspace(0, 150, 61)); aa, ff = np.meshgrid(ag, fg, indexing='ij'); d = dirs(np.degrees(aa).ravel(), np.degrees(ff).ravel()); lo, hi = np.zeros(len(d)), np.full(len(d), .2)
        for _ in range(26): m = (lo+hi)/2; q = _h0.base(O+d*m[:, None]) > 0; hi = np.where(q, m, hi); lo = np.where(q, lo, m)
        T0 = RB(ag, fg, ((lo+hi)/2).reshape(aa.shape), kx=2, ky=2, s=1e-6); g = np.radians(np.linspace(-190, 190, 77)); e = np.stack([np.sin(g), 0*g, np.cos(g)], 1); c = A((0, -.035, AXZ)); lo, hi = np.zeros(77), np.full(77, .2)
        for _ in range(26): m = (lo+hi)/2; q = _h0.base(c+e*m[:, None]) > 0; hi = np.where(q, m, hi); lo = np.where(q, lo, m)
        _tab[k] = (T0, np.degrees(g), lo)
    a = (np.radians(a)+np.pi) % (2*np.pi)-np.pi; return _tab[k][0](a, np.radians(np.clip(f, 0, 150)), grid=False)
def dirs(a, f): a, f = np.radians(np.asarray(a, float)), np.radians(np.asarray(f, float)); return (np.cos(f)[..., None]*POLE+np.sin(f)[..., None]*(np.cos(a)[..., None]*FRONT+np.sin(a)[..., None]*A((1, 0, 0))))
def sk(a, f, l): a, f, l = np.broadcast_arrays(np.asarray(a, float), np.asarray(f, float), np.asarray(l, float)); return O+dirs(a, f)*(rad(a, f)+l/1000)[..., None]
def dr(a, y, l): rad(0, 0); a = np.asarray(a, float); r = np.interp((a+180) % 360-180, _tab[HD[-1]][1], _tab[HD[-1]][2]); return cy(a, y, r+np.asarray(l, float)/1000)
_sf = {}
def sf(a, y, l):
    k = HD[-1]
    if k not in _sf:
        H = headof(k); ag = np.linspace(-120, 120, 81); yg = np.linspace(.03, -.125, 63); aa, yy = np.meshgrid(ag, yg, indexing='ij'); e = np.stack([np.sin(np.radians(aa)), 0*aa, np.cos(np.radians(aa))], -1).reshape(-1, 3); c = np.stack([0*yy, yy, 0*yy+AXZ], -1).reshape(-1, 3); T = np.linspace(.004, .16, 60); R = np.full(len(e), np.nan)
        for t0, t1 in zip(T[:-1], T[1:]): q = (H.full(c+e*t0) <= 0) & (H.full(c+e*t1) > 0); R[q] = (t0+t1)/2
        R = R.reshape(aa.shape)
        for i in range(len(ag)):
            j = np.where(np.isfinite(R[i]))[0]; R[i] = np.interp(np.arange(len(yg)), j, R[i][j]) if len(j) else .06
        from scipy.ndimage import gaussian_filter
        _sf[k] = RB(ag, yg[::-1], gaussian_filter(R, (1.2, 1.))[:, ::-1], kx=1, ky=1)
    a, y = np.broadcast_arrays(np.asarray(a, float), np.asarray(y, float)); return cy(a, y, _sf[k](a, np.clip(y, -.125, .03), grid=False)+np.asarray(l, float)/1000)
def cy(a, y, r): a = np.radians(np.asarray(a, float)); return np.stack([r*np.sin(a), np.broadcast_to(y, np.shape(a))*1., AXZ+r*np.cos(a)], -1)
def outward(p): d = p-O; k = ss(-.02, -.09, p[:, 1])[:, None]; h = p*A((1, 0, 1))-A((0, 0, AXZ)); return unit(unit(d)*(1-k)+unit(h)*k)

def hairw(B, v):                       # 揺れる骨への重み(v は頭の中心から)
    W = np.zeros((len(v), NB)); y = -v[:, 1]; side = np.clip((np.abs(v[:, 0])-.045)/.03, 0, 1)*np.clip((v[:, 2]+.075)/.05, 0, 1); d = np.clip((y-.05)/.13, 0, 1); L = v[:, 0] > 0; b2 = np.clip((y-.14)/.14, 0, 1); b3 = np.clip((y-.30)/.16, 0, 1); back = (1-side)*d; W[:, IX['hrB1']] = back*(1-b2); W[:, IX['hrB2']] = back*b2*(1-b3); W[:, IX['hrB3']] = back*b2*b3
    for m, t in ((L, 'L'), (~L, 'R')): W[:, IX['hr'+t+'1']] += m*side*d*(1-b2); W[:, IX['hr'+t+'2']] += m*side*d*b2
    tail = (v[:, 2] < -.150) & (y < .05); W[tail] = 0; W[tail, IX['hrB1']] = 1; W[:, IX['head']] = np.maximum(0, 1-W.sum(1)); return top4(W)

SEC = np.linspace(-1, 1, 6); 
def front(ctrl):                       # 顔のまわりの房か(角度のいちばん外が 80 度まで)。ここだけ細かく作り、うしろは面を節約する
    if isinstance(ctrl, np.ndarray): return False
    return max(abs((float(c[1] if isinstance(c[0], str) else c[0])+180) % 360-180) for c in ctrl if c[0] != 'p') < 80 if any(c[0] != 'p' for c in ctrl) else False
fine = lambda n, ctrl, k=1.3: int(round(n*(k if front(ctrl) else .92)))
def taper(x, tip):                      # 房の先の細り方。ふくらんでから細く流れて消える(板を斜めに切った形にしない)
    x = np.clip(x, 0, 1); return (1-x**(1.25+.25*tip))**(1.62-.22*tip)
class Hair:
    def __init__(s, seed=1, vol=1., soft=True): s.soft = soft; s.fk = 1.3; s.g = np.random.default_rng(seed); s.S = []; s.P = Part(); s.vol = vol; s.k = 0
    def r(s, a=1., b=None): return s.g.uniform(-a, a) if b is None else s.g.uniform(a, b)
    def curve(s, ctrl, n):
        """曲がりの点を立体の道すじに。頭の座標のあいだは頭の丸みに沿って補間する"""
        out = []; run = []
        def flush():
            if not run: return
            q = A(run); 
            if len(q) == 1: out.append(sk(*q.T)); return
            t = np.linspace(0, 1, len(q)); T = np.linspace(0, 1, 10*len(q)); f = CubicSpline(t, q, bc_type='natural') if len(q) > 2 else (lambda x: q[0]+(q[1]-q[0])*x[:, None]); m = f(T); m[:, 2] = PchipInterpolator(t, q[:, 2])(T); out.append(sk(*m.T)); run.clear()
        for c in ctrl:
            if c[0] == 'c': flush(); out.append(cy(*[np.array([x]) for x in c[1:]]))
            elif c[0] == 'd': flush(); out.append(dr(*[np.array([float(x)]) for x in c[1:]]))
            elif c[0] == 's': flush(); out.append(sf(*[np.array([float(x)]) for x in c[1:]]))
            elif c[0] == 'p': flush(); out.append(A([c[1:]]))
            else: run.append(c)
        flush(); p = np.concatenate(out); keep = np.r_[True, np.linalg.norm(np.diff(p, axis=0), axis=1) > 1e-5]; p = path(p[keep], 48)
        for _ in range(14 if s.soft else 0): p[1:-1] = p[1:-1]*.5+(p[:-2]+p[2:])*.25          # 頭の座標と首すじの座標のつなぎ目の角を丸める
        return path(p, n)
    def lock(s, ctrl, w=.026, h=.008, n=11, root=.5, mid=.42, tip=1.9, flat=.5, twist=0., tone=1., id=None, wave=0., wn=2., up=None, gl=.5, bend=1., nv=.5, q=2, r0=.45, thin=None):
        """一房。w: いちばん広い所の幅 h: 厚み root: 根元の幅の割合 mid: 幅が最大になる所 tip: 先のとがり方"""
        fr_ = front(ctrl) if thin is None else thin; p = s.curve(ctrl, fine(n, ctrl, s.fk) if s.soft else n) if not isinstance(ctrl, np.ndarray) else ctrl; n = len(p); t = np.linspace(0, 1, n); s.k += 1; id = s.r(-1, 1) if id is None else id; o = outward(p) if up is None else unit(np.broadcast_to(A(up), p.shape)); tg = unit(np.gradient(p, axis=0)); b = unit(np.cross(tg, o)); o = np.cross(b, tg)
        if wave: w_ = np.sin(t*wn*2*np.pi+id*3)*wave*ss(.15, .6, t); p = p+b*w_[:, None]; tg = unit(np.gradient(p, axis=0)); b = unit(np.cross(tg, o)); o = np.cross(b, tg)
        if twist: a = np.radians(twist)*t; b, o = b*np.cos(a)[:, None]+o*np.sin(a)[:, None], o*np.cos(a)[:, None]-b*np.sin(a)[:, None]
        W = w/2*np.where(t < mid, root+(1-root)*ss(0, mid, t), taper((t-mid)/(1-mid), tip) if s.soft and fr_ else (taper((t-mid)/(1-mid), tip)*.35+.65*np.clip(1-((t-mid)/(1-mid)), 0, 1)**(1/tip)) if s.soft else np.clip(1-((t-mid)/(1-mid)), 0, 1)**(1/tip)); H = h*np.where(t < mid, r0+(1-r0)*ss(0, mid, t), np.clip(1-((t-mid)/(1-mid)), 0, 1)**(.75)); sh = s.r(.22)
        x = SEC if q > 1 else np.array([-1, -.36, .36, 1.]); xb = np.array([.45, -.45]) if q > 1 else np.array([0.]); nt = len(x); ridge = 1-np.abs(np.clip((x-sh)/(1-sh*np.sign(x-sh)), -1, 1))**2.1; top = p[:, None]+b[:, None]*(W[:, None]*x)[:, :, None]+o[:, None]*(H[:, None]*ridge-bend*(W[:, None]*x)**2/.19)[:, :, None]; rb = (1-xb**2)*flat; bot = p[:, None]+b[:, None]*(W[:, None]*xb)[:, :, None]-o[:, None]*(H[:, None]*rb+bend*(W[:, None]*xb)**2/.19)[:, :, None]
        V = np.concatenate([top, bot], 1); m = V.shape[1]; v = V.reshape(-1, 3); f = quads(m, n-1, True, True); uv = np.stack([np.broadcast_to(np.r_[x, xb], (n, m))*(W[:, None]/.018), np.broadcast_to(t[:, None], (n, m))], -1).reshape(-1, 2); tan = np.repeat(np.c_[tg, np.full(n, id)], m, 0); wid = np.repeat(np.interp(t, [0, .15, .7, 1], [.25, .9, .85, .30]) if r0 > .3 else np.interp(t, [0, .12, .45, .7, 1], [.0, .10, .9, .85, .30]), m); tn = np.repeat(tone*np.interp(t, [0, .25, 1], [.90, 1, 1.03]), m)
        i = np.arange(m); f = np.concatenate([f, np.stack([np.zeros(m-2, int), i[1:-1], i[2:]], 1)]); v, f, uv, tan, wid, tn = clean(v, f, uv, tan, wid, tn); 
        if fnorm(v, f)[0:1].sum() == 0: return
        ng = norms(v, f); c = p[np.clip((uv[:, 1]*(n-1)).round().astype(int), 0, n-1)]; 
        if ((v-c)*ng).sum() < 0: f = f[:, ::-1]; ng = -ng
        vo = outward(v); ns = unit(ng*(1-nv)+vo*nv*np.where((ng*vo).sum(1) > -.2, 1, 0)[:, None]); s.P.add(v, f, ns, uv=uv, tan=tan, tone=np.repeat(tn[:, None]*.5, 3, 1), layer='hair', slot='hair', gloss=gl, wid=wid); return p
    def clump(s, ctrl, w, h, sub=2, sp=.55, wisp=1, **k):       # 大きな房に、先の割れた細い房をそえる
        k = {**k, 'thin': front(ctrl)}; c = s.curve(ctrl, fine(k.get('n', 11), ctrl, s.fk) if s.soft else k.get('n', 11)); s.lock(c, w, h, **k); n = len(c); t = np.linspace(0, 1, n); o = outward(c); tg = unit(np.gradient(c, axis=0)); b = unit(np.cross(tg, o))
        for i in range(sub): sg = (-1)**i; e = s.r(.5, 1.)*sp; l = s.r(.80, .97); q = c+b*(sg*w*.5*(.35*ss(0, .5, t)+e*ss(.35, 1., t)))[:, None]-o*(h*(.25+.15*i))*np.minimum(t*3, 1)[:, None]; q = path(q[:max(int(n*l), 5)], max(n-(3 if front(ctrl) else 4), 6)); s.lock(q, w*s.r(.45, .65), h*.8, **{**k, 'id': None, 'q': 1, 'tone': k.get('tone', 1.)*.97})
        for i in range(min(wisp, 2 if s.fk > 1 else 1) if s.soft and front(ctrl) else 0):          # 大きな房のふちを流れる、細い毛の束
            sg = 1 if s.r() > 0 else -1; q = c+b*(sg*w*(.10+.30*ss(0, .4, t)+s.r(.30, .62)*sp*ss(.35, 1., t)))[:, None]+o*(h*s.r(.15, .5)*ss(0, .3, t))[:, None]; q = path(q[int(n*.12):max(int(n*s.r(.86, 1.)), 6)], max(n-5, 7)); s.lock(q, w*s.r(.13, .20), h*.42, **{**k, 'id': None, 'q': 1, 'tip': 1.2, 'mid': .4, 'root': .3})
    def cap(s, line, lift=4.5, tone=.70, na=56, nf=12, top=0.):
        """地肌をおおう下地。line: [(角度, 生えぎわの f)…] top: つむじで持ち上げる高さ(mm)。房の根もとが集まる所の穴をふさぐ"""
        line = [q for q in line if q[0] < 179.9]; q = crv([(a-360, f) for a, f in line]+list(line)+[(a+360, f) for a, f in line]); a = np.linspace(-180, 180, na+1); t = np.linspace(0, 1, nf+1); fm = q(a); F_ = t[:, None]*fm[None]; l = lift*(1-ss(.86, 1., t))[:, None]-1.2*ss(.92, 1., t)[:, None]+top*(1-ss(.0, .16, t))[:, None]; P_ = sk(np.broadcast_to(a, F_.shape), F_, l); v, f, uv = grid(P_, uv=np.stack([np.broadcast_to(a/14, F_.shape), np.broadcast_to(t[:, None]*.9+.05, F_.shape)], -1)); T = unit(np.gradient(P_, axis=0)+1e-9).reshape(-1, 3); fn = fnorm(v, f); f = f if (fn*(v[f[:, 0]]-O)).sum() > 0 else f[:, ::-1]; n = outward(v); s.P.add(v, f, n, uv=uv, tan=np.c_[T, np.full(len(v), .3)], tone=np.full((len(v), 3), .5*tone), layer='hair', slot='hair', gloss=.2, wid=0.)
        k = (ss(118, 88, np.abs(np.broadcast_to(a, F_.shape)))*ss(.30, .65, np.broadcast_to(t[:, None], F_.shape))).ravel(); L = s.P.L[-1]; L['col'] = L['col']*(1+.27*k+(.40*(1-ss(.0, .16, np.broadcast_to(t[:, None], F_.shape))).ravel() if top else 0))[:, None]; L['flo'] = .80*k          # 前の分け目からのぞく所は、明るくしておく(暗いと、白い髪で灰色の板に見える)
    def knot(s, c, r, n=9, ax=(0, 1, 0), slot='trim', wdt=.012):   # 結び目のひも
        ax = unit(A(ax)); v, f, uv = lathe([(r*.86, -wdt), (r, -wdt*.8), (r*1.05, 0), (r, wdt*.8), (r*.86, wdt)], 14, c, ax); s.P.add(v, f, uv=uv, layer='cloth', slot=slot, tone=1.*.5)
    def ribbon(s, c, right, up, size=.05, slot='trim', tails=.09, tone=1.):  # 蝶結び
        c, x, y = A(c), unit(A(right)), unit(A(up)); z = np.cross(x, y); out = lambda v, f: f if (v[f[:, 0]]*np.cross(v[f[:, 1]], v[f[:, 2]])).sum() > 0 else f[:, ::-1]          # 面の表を外へ(裏返しだと、輪郭線の殻が表をおおって焦げ茶に見える)
        for sg in (1, -1):
            t = np.linspace(0, 1, 9); mid = c+x[None]*(sg*size*(1.15*t))[:, None]+y[None]*(size*(.10+.28*np.sin(t*np.pi*.8)))[:, None]+z[None]*(size*.22*np.sin(t*np.pi))[:, None]; hw = size*(.12+.50*ss(0, .75, t))*(1-.12*t); sec = [(-1, 0), (-.5, .10), (0, .02), (.5, .10), (1, 0), (.5, -.10), (0, -.16), (-.5, -.10)]; S_ = np.stack([np.array([(a*w_, b*size*(.6+.8*np.sin(u*np.pi))) for a, b in sec]) for w_, u in zip(hw, t)]); v, f, uv = sweep(mid, z, S_); s.P.add(v, out(v, f), uv=uv, layer='cloth', slot=slot, tone=.5*tone, ang=50)
            if tails: t = np.linspace(0, 1, 9); q = c+x[None]*(sg*size*(.10+.55*t))[:, None]-y[None]*(tails*t)[:, None]+z[None]*(size*.10*np.sin(t*5))[:, None]; hw = size*(.10+.20*t); S_ = np.stack([np.array([(-w_, 0), (0, .0022+.004*u), (w_, 0), (0, -.0018+.004*u)]) for w_, u in zip(hw, t)]); q[-1] += x*sg*size*.02; v, f, uv = sweep(q, z, S_); s.P.add(v, out(v, f), uv=uv, layer='cloth', slot=slot, tone=.48*tone, ang=50)
        v, f = rbox(c+z*size*.05, (size*.15, size*.17, size*.13), size*.06, np.stack([x, y, z], 1)); s.P.add(v, f, layer='cloth', slot=slot, tone=.5*tone)
    # ---- 仕上げ ----
    def bake(s, kind, meta=None):
        B = body(kind); import copy; P = copy.copy(s.P); P.L = [dict(p) for p in s.P.L]
        for p in P.L: p['W'] = hairw(B, p['v'])
        hv, hf = headmesh(); m = P.pack(ao=[(hv, hf)], dist=.055, rays=40, meta=dict(hair=1, **(meta or {}))); m['tex'] = shade(m['v'], m['f']); m['v'] = m['v']+B.H.astype(np.float32); return m
_hm = None
def headmesh():
    global _hm
    if _hm is None: a, f = np.meshgrid(np.linspace(-180, 180, 49), np.linspace(0, 140, 30)); P_ = sk(a, f, 0); v, q = grid(P_); fn = fnorm(v, q); _hm = (v, q if (fn*(v[q[:, 0]]-O)).sum() > 0 else q[:, ::-1])
    return _hm
def shade(v, f, n=128):                 # 正面から見て、顔の前に髪がかかる所(前髪の影のもと)
    from arch_ray import Rays
    X = (np.arange(n)+.5)/n*.20-.10; Y = (np.arange(n)+.5)/n*.20-.125; x, y = np.meshgrid(X, Y); o = np.c_[x.ravel(), y.ravel(), np.full(n*n, .30)]; t, h = Rays(v, f).cast(o, np.tile([0, 0, -1.], (n*n, 1)), .30-.030); m = ((h >= 0)).reshape(n, n).astype(float); from scipy.ndimage import gaussian_filter as gf; return (np.clip(gf(m, .9), 0, 1)*255).astype(np.uint8)
def save(name, m, skel=None): return write_bin(os.path.join(OUT, name+'.bin'), {name: m}, {})

LINE = [(-180, 118), (-140, 112), (-112, 98), (-92, 86), (-80, 92), (-70, 94), (-60, 80), (-45, 71), (-20, 68), (0, 70), (20, 68), (45, 71), (60, 80), (70, 94), (80, 92), (92, 86), (112, 98), (140, 112)]
STY = {}
def style(fn): STY[fn.__name__.strip('_')] = fn; return fn
# ---- よく使う並べ方 ----
def fringe(h, B, part=0, w=.034, th=.010, l=(10, 19, 17, 13, 9.5), f0=20, sub=2, sp=.5, **k):       # 前髪: B=[(中ほどの角度, 先の角度, 先の f)…]
    for a0, a1, f1 in B: a = part+(a0-part)*.55; h.clump([(a, f0, l[0]), (part+(a0-part)*.9, 48, l[1]), (a0, 76, l[2]), (a1, f1-13, l[3]), (a1+h.r(4), f1, l[4])], w*h.r(.88, 1.12), th, n=11, mid=.50, sub=sub, sp=sp, **{'wisp': 2, **k})
def crown(h, n=10, f1=92, l=(8, 19, 21, 17), w=.040, a0=-150, a1=150, tip=1.5, f0=4, **k):       # 頭の上をおおう房
    for sg in (1, -1):          # 前髪とうしろ髪の境目の下に敷く房。地肌の板を見せない
        for a in (55, 70, 86, 102): h.lock([(sg*a*.8, f0+6, l[0]-1), (sg*a, 34, l[1]-6), (sg*a, 62, l[2]-7), (sg*(a+1), 88, l[3]-7)], .034, .008, n=9, tip=1.2, q=1, r0=.3)
    for i in range(n): a = a0+(a1-a0)*i/(n-1)+h.r(4); h.lock([(a*.8, f0, l[0]), (a, 34, l[1]), (a, (34+f1)/2+4, l[2]), (a+h.r(5), f1+h.r(4), l[3])], w, .010, n=11, tip=tip, **{'r0': .12, **k})
def framing(h, a=62, y=-.115, l=(17, 14, 14, 9), w=.027, f0=24, sub=1, dx=-8, n=13, **k):        # 顔の横の房
    for sg in (1, -1): h.clump([(sg*(a-10), f0, 11), (sg*(a+2), 60, l[0]), (sg*(a+6), 90, l[1]), ('d', sg*(a+3), -.045, l[2]), ('d', sg*(a-1), (y-.045)/2, l[2]-1), ('d', sg*(a+dx), y+h.r(.004), l[3])], w, .010, n=n, mid=.4, sub=sub, **k)
def back(h, n, y, a0=76, a1=284, l=(9, 17, 19, 17, 15), w=.040, tl=2, f0=12, amp=.010, dy=0, **k):      # うしろ: 高さ y まで落とす
    for i in range(n): a = a0+(a1-a0)*i/(n-1); y1 = y+dy*abs(a-180)/100+h.r(amp); h.clump([(a+h.r(3), f0, l[0]), (a, 46, l[1]), (a, 82, l[2]), ('d', a, -.040, l[3]), ('d', a+h.r(3), (y1-.040)/2, l[4]), ('d', a+h.r(6), y1, tl)], w, .011, n=12, mid=.55, sub=2, **k)
def ahoge(h, a=20, s_=1., side=-1): h.lock([(a, 8, 10), (a-10, 2, 22*s_), (side*30, 10, 36*s_), (side*60, 24, 38*s_)], .008, .004, n=9, q=1)

@style
def bob(h):
    h.cap(LINE, top=6.5); back(h, 15, -.088, dy=.010); crown(h); fringe(h, [(-52, -58, 112), (-37, -42, 107), (-22, -25, 109), (-7, -8, 107), (8, 10, 110), (23, 27, 106), (38, 43, 108), (53, 58, 113)]); framing(h); ahoge(h)
@style
def short(h):
    h.cap(LINE, top=8)
    for a in (-30, -46, -60, -74): h.lock([(a*.35, 8, 10), (a*.8, 34, 17), (a, 60, 18), (a-3, 84, 15), (a-4, 95, 11)], .040, .010, n=10, tip=1.5)
    for i in range(9): a = 112+i*17; h.lock([(a, 62, 6), (a, 88, 9), (a+h.r(4), 108, 8), ('d', a+h.r(8), -.082+h.r(.006), 9)], .032, .009, n=9, tip=1.5)
    for i in range(12): a = 84+i*17.5; h.clump([(a, 14, 9), (a, 44, 18), (a, 76, 19), (a+h.r(6), 97, 15), (a+h.r(10), 106+h.r(4), 21)], .036, .011, n=10, mid=.5, sub=2)
    for i in range(16): a = -172+i*22.9; h.lock([(a*.9, 2, 10), (a, 24, 20), (a+h.r(6), 50, 23), (a+h.r(9), 70+h.r(5), 27)], .042, .011, n=11, tip=1.4, r0=.12)
    for sg in (1, -1):
        for a, f1 in ((56, 88), (70, 95)): h.clump([(sg*a*.8, 16, 10), (sg*a, 46, 20), (sg*(a+4), 72, 19), (sg*(a+9), f1, 13)], .034, .010, n=10, sub=1)
        h.clump([(sg*78, 24, 10), (sg*84, 58, 17), (sg*86, 84, 14), (sg*84, 100, 15)], .034, .010, n=9, sub=2); h.lock([(sg*66, 56, 9), (sg*70, 82, 10), ('d', sg*70, -.030, 6), ('d', sg*67, -.062, 4)], .020, .008, n=9)
    for a0, am, a1, f1, w in ((30, 6, -14, 106, .036), (30, -8, -34, 109, .038), (32, -22, -52, 108, .036), (26, 14, 4, 101, .028), (34, 40, 36, 106, .034), (38, 54, 56, 110, .034), (30, -34, -66, 104, .032)): h.clump([(a0*.9, 26, 11), ((a0*2+am)/3, 48, 23), (am, 78, 21), (a1, f1, 10)], w, .011, n=11, mid=.48, sub=2, sp=.5)
@style
def swept(h):
    h.cap(LINE, top=6.5)
    for a in (-30, -46, -60, -74): h.lock([(a*.35, 8, 10), (a*.8, 34, 17), (a, 60, 18), (a-3, 84, 15), (a-4, 95, 11)], .040, .010, n=10, tip=1.5)
    back(h, 13, -.108, a0=88, a1=272, l=(9, 18, 20, 15, 12), tl=9, amp=.014, w=.036); crown(h, 10, 84, l=(8, 21, 24, 20), tip=1.4)
    for sg in (1, -1): h.clump([(sg*70, 26, 11), (sg*78, 60, 18), (sg*80, 90, 15), ('d', sg*77, -.050, 13), ('d', sg*72, -.086, 8)], .030, .010, n=11, sub=1)
    for am, a1, y, w in ((-6, -30, -.004, .036), (-22, -50, -.030, .038), (-38, -62, -.056, .036), (6, -12, .012, .030)): h.clump([(34, 28, 12), (18, 46, 25), (am, 74, 23), ('d', a1+12, .012, 17) if y < 0 else (a1+8, 96, 15), ('d', a1, y, 8)], w, .011, n=12, mid=.5, sub=2, sp=.45)
    for am, a1, f1, w in ((44, 44, 106, .030), (56, 60, 112, .032)): h.clump([(36, 28, 12), (40, 48, 21), (am, 78, 19), (a1, f1, 10)], w, .010, n=10, sub=1)
@style
def spiky(h):
    h.cap(LINE)
    for f0, n, L, w in ((62, 13, 30, .034), (36, 11, 44, .038), (12, 8, 54, .040)):
        for i in range(n): a = (70+i*(220/(n-1))) if f0 > 30 else i*360/n; a += h.r(5); h.clump([(a, f0, 8), (a, f0+16, 16), (a+h.r(7), f0+28, 26+L*.25), (a+h.r(10), f0+34+h.r(5), 22+L)], w, .013, n=9, mid=.36, root=.7, sub=2, sp=.6, tip=1.3)
    for i in range(8): a = 118+i*18; h.lock([(a, 84, 7), (a, 100, 9), ('d', a+h.r(6), -.070, 12), ('d', a+h.r(8), -.094+h.r(.008), 20)], .028, .009, n=8, tip=1.4)
    for sg in (1, -1): h.clump([(sg*72, 40, 10), (sg*78, 68, 17), (sg*84, 88, 22), (sg*92, 100, 32)], .032, .011, n=9, sub=1, tip=1.4); h.lock([(sg*66, 60, 9), (sg*70, 84, 10), ('d', sg*70, -.028, 6), ('d', sg*66, -.056, 5)], .020, .008, n=9)
    for a0, a1, f1, l1 in ((-52, -62, 108, 14), (-34, -46, 104, 15), (-15, -22, 107, 14), (3, 8, 102, 15), (20, 26, 107, 14), (38, 48, 103, 15), (54, 63, 109, 14)): h.clump([(a0*.7, 24, 11), (a0*.9, 44, 27), (a0, 70, 27), (a1, f1-9, 18), (a1, f1, l1-3)], .034, .012, n=11, mid=.46, sub=1, tip=1.5)
@style
def wolf(h):
    h.cap(LINE, top=6.5); crown(h, 12, 78, l=(8, 22, 25, 30), a0=-168, a1=168, tip=1.3, w=.036)
    for i in range(13): a = 80+i*16.7; h.clump([(a, 16, 9), (a, 48, 18), (a, 80, 20), ('d', a, -.040, 16), ('d', a+h.r(6), -.072+h.r(.008), 25)], .034, .011, n=11, mid=.5, sub=2, tip=1.5)
    for i in range(9): a = 104+i*19; h.clump([(a, 74, 7), (a, 98, 10), ('d', a, -.075, 8), ('d', a+h.r(5), -.125, 10), ('d', a+h.r(9), -.170+h.r(.012), 26)], .026, .009, n=11, mid=.4, sub=1, tip=1.6)
    framing(h, 66, -.092, l=(18, 15, 13, 14), w=.026, dx=2); fringe(h, [(-50, -60, 114), (-33, -40, 108), (-16, -14, 112), (2, 6, 105), (20, 25, 111), (37, 42, 107), (52, 61, 114)], l=(10, 23, 21, 14, 9), tip=1.6)
@style
def long(h):
    h.fk = 1.1; h.cap(LINE, top=6.5); crown(h, 10, 92)
    for i in range(14): a = 82+i*(196/13); k = (a-180)/98; a2 = 180+k*62; h.clump([(a+h.r(3), 12, 9), (a, 46, 17), (a, 82, 19), ('d', a, -.045, 17), ('d', 180+k*84, -.110, 21), ('d', a2, -.200, 44+8*(1-abs(k))), ('d', a2, -.330, 50+10*(1-abs(k))), ('d', a2+h.r(4), -.455+.05*abs(k)+h.r(.016), 44)], .044, .011, n=17, mid=.62, sub=2, sp=.3, wave=.002, wn=1.4)
    for sg in (1, -1): h.clump([(sg*52, 26, 11), (sg*64, 62, 18), (sg*68, 90, 15), ('d', sg*64, -.050, 14), ('d', sg*56, -.110, 22), ('d', sg*44, -.180, 52), ('d', sg*40, -.255, 58)], .028, .010, n=15, mid=.45, sub=1, sp=.4)
    fringe(h, [(-54, -60, 116), (-38, -44, 108), (-22, -26, 106), (-7, -8, 109), (8, 10, 106), (23, 28, 109), (39, 45, 107), (54, 60, 116)])
def af(d): d = unit(A(d)); f = np.degrees(np.arccos(np.clip(d @ POLE, -1, 1))); return float(np.degrees(np.arctan2(d[0], d @ FRONT))), float(f)
def arc(d0, d1, l, n=9):              # 頭の丸みに沿って、向き d0 から d1 へまっすぐ
    d0, d1 = unit(A(d0)), unit(A(d1)); w = np.arccos(np.clip(d0 @ d1, -1, 1)); t = np.linspace(0, 1, n); d = (np.sin((1-t)*w)[:, None]*d0+np.sin(t*w)[:, None]*d1)/np.sin(w); q = A([af(x) for x in d]); return sk(q[:, 0], q[:, 1], np.interp(t, np.linspace(0, 1, len(l)), l))
def tie(h, n, c, l=16):           # 結び目へ集める流れ
    c = A(c)
    for i in range(n):
        a = 62+i*(236/(n-1)); q = h.curve([(a*.96+7, 60, l*.8), (a, 80, l), (a, 90 if abs(a-180) > 60 else 104, l*.6), (a, 98 if abs(a-180) > 60 else 116, -3)], 9)[::-1]; d = c-q[-1]; h.lock(path(np.concatenate([q, [q[-1]+d*.5+outward(q[-1:])[0]*.010], [c]]), 11), .040, .009, tip=1.2, root=.30, mid=.42)
    for i in range(11): a = -90+i*18; q = arc(dirs(a, 70), unit(c-O), (5, 16, 20, 20, 17), 9)[:-1]; h.lock(path(np.concatenate([q, [c]]), 12), .048, .0062, tip=1.2, root=.5, mid=.45, bend=1.25)
def tail(h, c, pts, n, w=.030, r=.030, tip=1.8, wave=.004, ln=1.):        # 結んだ先
    c = A(c); P_ = path(np.concatenate([[c], A(pts)]), 16); tg = unit(np.gradient(P_, axis=0)); b = unit(np.cross(tg, [0, 0, 1.])); u = np.cross(b, tg); t = np.linspace(0, 1, 16)
    for i in range(n): a = i/n*2*np.pi+h.r(.2); rr = r*(.35+.65*(i % 2)); q = P_+(b*np.cos(a)+u*np.sin(a))*(rr*np.sin(np.clip(t*1.25, 0, 1)*np.pi*.62)**.8)[:, None]; L = h.r(.82, 1.)*ln; q = path(q[:max(int(16*L), 8)], 14); h.lock(q, w*h.r(.85, 1.15), .011, tip=tip, mid=.55, root=.35, wave=wave, wn=1.2, up=b*np.cos(a)+u*np.sin(a) if False else unit((b*np.cos(a)+u*np.sin(a)).mean(0)), bend=.3)
@style
def pony(h):
    c = (0, .066, -.128); h.cap(LINE); tie(h, 13, c); h.knot(A(c)+A((0, .004, -.004)), .020, ax=(0, .45, -1)); tail(h, A(c)+A((0, .004, -.008)), [(0, .080, -.170), (0, .040, -.215), (0, -.070, -.225), (0, -.190, -.205), (0, -.300, -.195)], 13)
    framing(h, 62, -.105, w=.024); fringe(h, [(-50, -58, 113), (-33, -40, 107), (-16, -20, 110), (0, 2, 106), (17, 22, 110), (34, 41, 107), (51, 58, 113)]); ahoge(h, 10, .8)
@style
def twin(h):
    h.cap(LINE)
    for sg in (1, -1):
        c = A((sg*.094, .034, -.052))
        for i in range(8): a = sg*(74+i*15); q = h.curve([(a, 54, 11), (a, 78, 15), (a, 90 if i < 3 else 104, 10), (a, 97 if i < 3 else 116, -3)], 8)[::-1]; h.lock(path(np.concatenate([q, [q[-1]*.45+c*.55+outward(q[-1:])[0]*.008], [c]]), 10), .038, .009, tip=1.2, root=.30, mid=.42)
        for i, (ra, rf) in enumerate(((sg*12, 60), (sg*8, 44), (sg*6, 28), (sg*20, 10), (sg*172, 8), (sg*176, 26), (sg*177, 44), (sg*178, 62), (sg*178, 80), (sg*178, 98))): q = arc(dirs(ra, rf), unit(c-O), (3, 13, 18, 18, 14), 9)[:-1]; h.lock(path(np.concatenate([q, [c]]), 11), .042, .0066, tip=1.2, root=.6, mid=.45, bend=1.25)
        h.knot(c+A((sg*.004, 0, -.002)), .018, ax=(sg, .15, -.35)); h.ribbon(c+A((sg*.012, .012, .006)), (0, .25, 1), (0, 1, -.25), .036, tails=.055)
        tail(h, c+A((sg*.006, .002, -.004)), [(sg*.128, .040, -.070), (sg*.158, -.020, -.078), (sg*.166, -.130, -.066), (sg*.160, -.250, -.052), (sg*.172, -.340, -.040)], 10, w=.028, r=.026)
    framing(h, 60, -.100, w=.023); fringe(h, [(-50, -58, 113), (-33, -39, 107), (-16, -19, 110), (0, 1, 107), (17, 21, 110), (34, 40, 107), (51, 58, 113)]); ahoge(h, 0, .8)
@style
def bun(h):
    c = A((0, .082, -.112)); h.cap(LINE); tie(h, 13, c, l=13); r = .038; ax = unit(A((0, .62, -.78))); x = A((1., 0, 0)); y = np.cross(ax, x); th = np.linspace(0, 2*np.pi, 15)
    for k, (R, z, w) in enumerate(((.034, .006, .040), (.026, .024, .036), (.013, .036, .030))):
        for j in range(3): a = th*.42+j*2*np.pi/3+k*.6; q = c+ax*z+(x*np.cos(a)[:, None]+y*np.sin(a)[:, None])*R; o = unit(q-(c+ax*(z-.016))); h.lock(q[::1], w, .013, up=o, tip=1.1, root=.35, mid=.5, bend=.8, nv=0.)
    v, f = rbox(c+ax*.010, (.026, .026, .026), .024); h.P.add(v, f, layer='hair', slot='hair', tone=.36, tan=(0, 1, 0, 0), wid=0.); h.knot(c-ax*.004, .036, ax=ax, wdt=.007)
    framing(h, 64, -.092, w=.018, sub=0, l=(17, 14, 13, 15)); fringe(h, [(-52, -62, 114), (-36, -48, 108), (-19, -30, 105), (18, 30, 105), (35, 47, 108), (52, 62, 114)], part=0, l=(10, 17, 15, 12, 9))
@style
def braid(h):
    h.cap(LINE, top=6.5); back(h, 11, -.070, l=(9, 16, 18, 14, 9), tl=2, w=.036); crown(h, 9, 90); c = A((-.050, -.070, -.050)); P_ = path([c, (-.078, -.115, -.030), (-.092, -.170, .030), (-.090, -.235, .075), (-.086, -.330, .092)], 40); tg = unit(np.gradient(P_, axis=0)); b = unit(np.cross(tg, [0, 0, 1.])); u = np.cross(b, tg)
    for i in range(20): k = i/20; j = int(k*36); sg = (-1)**i; q = np.stack([P_[min(j+m, 39)]+b[min(j+m, 39)]*sg*(.016-.034*m/5)*(1-.35*k)+u[min(j+m, 39)]*.009*np.sin(m/5*np.pi) for m in range(6)]); h.lock(q, .024*(1-.3*k), .009, up=u[j], root=.6, mid=.5, tip=1.4, bend=.2, q=1, nv=0.)
    e = P_[-1]; h.knot(e, .011, ax=tg[-1], wdt=.006); [h.lock(path([e, e+tg[-1]*.03+b[-1]*.010*(i-1), e+tg[-1]*.07+b[-1]*.014*(i-1)], 7), .016, .007, up=u[-1], q=1) for i in range(3)]
    framing(h, 62, -.090, w=.020, sub=0); fringe(h, [(-52, -60, 114), (-36, -44, 107), (-20, -26, 109), (-4, -8, 106), (12, 14, 109), (28, 34, 106), (45, 52, 112)], part=14)
@style
def mane(h):                       # シオン: 腰までの荒れた銀髪
    h.fk = 1.0; h.cap(LINE, top=6.5)          # 山賊頭(重い衣装)も使うので、面を節約する; crown(h, 12, 82, l=(8, 24, 28, 32), a0=-165, a1=165, tip=1.3, w=.036)
    for i in range(12): a = 84+i*17.5; k = (a-180)/96; a2 = 180+k*66; e = h.r(.05); h.clump([(a, 14, 9), (a, 46, 20), (a, 82, 22), ('d', a, -.045, 20), ('d', 180+k*86, -.110, 26), ('d', a2, -.210, 48), ('d', a2+h.r(6), -.340+e*.5, 58), ('d', a2+h.r(9), -.450+e, 74)], .040, .012, n=16, mid=.45, sub=2, sp=.55, tip=1.5, wave=.005, wn=1.6)
    for i in range(9): a = 96+i*21; h.clump([(a, 40, 9), (a, 74, 20), ('d', a, -.040, 20), ('d', a+h.r(6), -.100, 30), ('d', a+h.r(10), -.150+h.r(.02), 52)], .032, .011, n=11, mid=.42, sub=1, tip=1.5)
    for sg in (1, -1): h.clump([(sg*50, 26, 11), (sg*62, 60, 20), (sg*68, 90, 18), ('d', sg*64, -.046, 13), ('d', sg*58, -.092, 10), ('d', sg*52, -.136, 8)], .028, .010, n=14, mid=.42, sub=2, sp=.35, tip=1.6)          # 立ちえりの内側に収める
    fringe(h, [(-52, -62, 118), (-36, -46, 111), (-20, -25, 116), (-5, -4, 122), (11, 17, 113), (28, 36, 117), (45, 58, 112)], l=(10, 24, 23, 16, 10), part=6, tip=1.6)
@style
def lila(h):                       # リラ: ふわりと波うつ藤色。編みこみを後ろで結ぶ
    h.cap(LINE, top=6.5); crown(h, 11, 92, l=(8, 20, 23, 20))
    for i in range(15): a = 80+i*(200/14); k = (a-180)/100; a2 = 180+k*70; h.clump([(a+h.r(3), 12, 9), (a, 46, 19), (a, 82, 22), ('d', a, -.045, 21), ('d', 180+k*88, -.110, 27), ('d', a2, -.205, 50+8*(1-abs(k))), ('d', a2, -.330, 62), ('d', a2+h.r(4), -.450, 60), ('d', a2+h.r(8), -.545+.05*abs(k)+h.r(.02), 78)], .046, .012, n=20, mid=.60, sub=2, sp=.5, wave=.013, wn=2.4)
    for sg in (1, -1):
        h.clump([(sg*50, 26, 11), (sg*62, 60, 20), (sg*67, 90, 17), ('d', sg*64, -.050, 17), ('d', sg*58, -.115, 24), ('d', sg*46, -.185, 52), ('d', sg*42, -.275, 62), ('d', sg*48, -.330, 74)], .030, .011, n=18, mid=.45, sub=2, sp=.5, wave=.006, wn=2.2)
        P_ = h.curve([(sg*56, 50, 23), (sg*88, 62, 25), (sg*125, 72, 26), (sg*172, 74, 27)], 28); tg = unit(np.gradient(P_, axis=0)); o = outward(P_); b = np.cross(tg, o)
        for i in range(15): j = int(i/15*23); s2 = (-1)**i; q = np.stack([P_[min(j+m, 27)]+b[min(j+m, 27)]*s2*(.011-.023*m/5)+o[min(j+m, 27)]*.006*np.sin(m/5*np.pi) for m in range(6)]); h.lock(q, .018, .007, up=o[j], root=.6, mid=.5, tip=1.4, bend=.2, q=1, nv=.2)
    c = sk(180, 74, 34); h.ribbon(c, (1, 0, 0), (0, 1, -.2), .056, tails=.13)
    fringe(h, [(-54, -62, 116), (-39, -46, 109), (-25, -31, 106), (-11, -14, 109), (3, 3, 105), (17, 21, 109), (32, 38, 106), (47, 55, 112)], l=(10, 21, 19, 14, 9.5), part=-8); ahoge(h, 14, 1.)
@style
def nerine(h):                     # ネリネ: 高い位置で結んだ珊瑚色の長い尾
    c = (0, .092, -.112); h.cap(LINE); tie(h, 13, c, l=14); h.knot(A(c)+A((0, .006, -.004)), .021, ax=(0, .8, -.7), wdt=.016); tail(h, A(c)+A((0, .008, -.008)), [(0, .125, -.150), (0, .105, -.215), (.004, -.020, -.250), (.006, -.180, -.232), (.004, -.330, -.215), (0, -.440, -.225)], 15, w=.031, r=.034)
    for sg in (1, -1): h.clump([(sg*50, 28, 11), (sg*62, 60, 18), (sg*66, 88, 15), ('d', sg*62, -.050, 14), ('d', sg*56, -.110, 18), ('d', sg*46, -.180, 44), ('d', sg*42, -.225, 50)], .024, .010, n=15, mid=.4, sub=1, sp=.4)
    fringe(h, [(-54, -64, 116), (-38, -50, 110), (-22, -34, 107), (-8, -16, 104), (10, 20, 106), (25, 38, 108), (40, 52, 111), (55, 64, 116)], part=2, l=(10, 20, 18, 13, 9.5))
@style
def laurel(h):                     # ラウレル王: まん中で分けて流した長い髪
    h.cap(LINE)
    for i in range(12): a = 112+i*(136/11); k = (a-180)/68; a2 = 180+k*46; h.clump([(a, 9, 8), (a, 46, 13), (a, 82, 15), ('d', a, -.045, 13), ('d', 180+k*64, -.110, 19), ('d', a2, -.205, 46), ('d', a2, -.340, 54), ('d', a2+h.r(3), -.520+h.r(.012), 50)], .040, .010, n=17, mid=.66, sub=1, sp=.25)
    for sg in (1, -1):          # 分け目から左右へ。前ほど額ぎわを通る
        for i, (f0, a1, f1, a2, a3, y, l) in enumerate(((8, 70, 52, 112, 118, -.480, 46), (18, 58, 52, 100, 110, -.440, 46), (28, 48, 54, 88, 100, -.400, 48), (39, 40, 58, 78, 86, -.350, 52), (50, 34, 62, 69, 70, -.300, 56), (60, 29, 66, 62, 56, -.240, 54))):
            h.clump([(sg*4, f0, 7), (sg*a1*.45, f0+(f1-f0)*.30+1, 14), (sg*a1, f1+3, 15), (sg*a2, 84, 14), ('d', sg*a2, -.040, 12), ('d', sg*(a2*.55+a3*.45), -.110, 17), ('d', sg*(a3-6), -.185, 44), ('d', sg*(a3-10), y, l)], .036, .010, n=17, mid=.5, sub=1, sp=.3, root=.7)
        h.lock([(sg*3, 65, 5), (sg*17, 68, 12), (sg*36, 78, 13), (sg*46, 93, 11), ('d', sg*48, -.020, 9), ('d', sg*49, -.080, 9)], .017, .007, n=12, q=1, root=.7)
@style
def bald(h):                       # 耳の上とうしろだけ残した髪
    for i in range(23): a = 80+i*(200/22); d = abs(a-180); h.lock([(a, 70+h.r(4), -3), (a+h.r(3), 82, 3), (a, 100 if d < 70 else 91, 6), ('d', a+h.r(4), -.064+h.r(.006) if d < 70 else -.012, 7)], .032, .008, n=9, tip=1.5, root=.30, mid=.5)
    for i in range(15): a = 88+i*13; h.lock([(a, 78+h.r(3), -2), (a+h.r(4), 90, 6), (a+h.r(6), 104, 9), ('d', a+h.r(8), -.040+h.r(.006), 10)] if abs(a-180) < 68 else [(a, 74, -2), (a, 84, 5), (a, 93, 9)], .028, .008, n=8, tip=1.5, root=.30, mid=.5)
    for sg in (1, -1): h.lock([(sg*70, 74, -1), (sg*71, 86, 4), ('s', sg*74, -.020, 4), ('s', sg*73, -.055, 2)], .020, .006, n=8, root=.4)

# ---- ひげ(顔は man に合わせ、ほかの顔には上下だけずらす) ----
BRD = {}
def beard(fn): BRD[fn.__name__] = fn; return fn
BL = lambda a: np.interp(np.abs(a), [0, 8, 12, 16, 24, 36, 50, 64, 76, 84], [-.0835, -.082, -.076, -.0675, -.063, -.0585, -.050, -.035, -.012, .006])          # ひげの上のふち
def mous(h, w=.0125, y1=-.082, a1=15, l=8, h_=.0065):
    my = headof(HD[-1]).P['mouth']['y']
    for sg in (1, -1): h.lock([('s', sg*.4, my+.0110, 2.5), ('s', sg*4, my+.0095, 5.5), ('s', sg*9, my+.0040, 5.5), ('s', sg*12.5, my-.005, 4.5), ('s', sg*a1, y1, 4)], w, h_, n=11, root=.45, mid=.38, tip=1.3, nv=.6, bend=.2); h.lock([('s', sg*1.5, my+.0085, 2), ('s', sg*6, my+.0060, 4), ('s', sg*10.5, my-.001, 3.5), ('s', sg*(a1-1), y1+.006, 3)], w*.8, h_*.8, n=9, root=.45, mid=.38, tip=1.3, nv=.6, bend=.2, q=1)
def sheet(h, y1, l1, tone=.66, na=41, nr=9, am=82):      # ひげの地。上のふちから下へ、うすくおおう
    a = np.linspace(-am, am, na); t = np.linspace(0, 1, nr); L = BL(a); y = L[:, None]*(1-t)+y1(a)[:, None]*t; l = np.interp(t, [0, .25, .8, 1], [-1., 3.5, 1., 0])*l1/3.5; l[0] = -1; p = sf(np.repeat(a[:, None], nr, 1), y, np.broadcast_to(l, y.shape)); f = quads(nr-1, na-1)
    v = p.reshape(-1, 3); n = norms(v, f); o = v*A((1, .4, 1))-A((0, -.03, AXZ)); 
    if (n*o).sum() < 0: f = f[:, ::-1]; n = -n
    s_ = np.gradient(p, axis=1).reshape(-1, 3); h.P.add(v, f, n, uv=np.stack([np.repeat(a[:, None]/12, nr, 1), np.broadcast_to(t, y.shape)], -1).reshape(-1, 2), tan=np.c_[unit(s_), np.zeros(len(v))], tone=np.full((len(v), 3), tone*.5), layer='hair', slot='hair', gloss=.1, wid=np.tile(np.interp(t, [0, .2, 1], [0, .4, .8]), na))
@beard
def full(h):
    sheet(h, lambda a: -.128+.052*(np.abs(a)/84)**1.6, 7); mous(h)
    for sg in (1, -1):
        for a, y, l in ((5, -.156, 6), (15, -.152, 6), (26, -.144, 6), (38, -.134, 5), (50, -.120, 5), (62, -.104, 4)): h.clump([('s', sg*a, BL(a)-.018, 3), ('s', sg*a, BL(a)-.034, 8), ('s', sg*a*.92, (y+BL(a)-.034)/2, l+3), ('s', sg*a*.72, y+h.r(.004), l-4)], .024, .008, n=9, mid=.42, sub=1, sp=.45, tip=1.5)
        for a, y, l in ((3, -.128, 6), (11, -.130, 7), (20, -.122, 8), (30, -.114, 8), (41, -.106, 8), (52, -.096, 7), (63, -.080, 6), (73, -.058, 5), (80, -.034, 4)): h.lock([('s', sg*a, BL(a)-.001, -1.5), ('s', sg*a, BL(a)-.010, 5), ('s', sg*a*.97, (y+BL(a))/2-.004, l+3), ('s', sg*(a*.90-2), y+h.r(.004), l+4)], .021, .007, n=9, mid=.45, root=.35, tip=1.5, q=1)
@beard
def long_(h):
    sheet(h, lambda a: -.140+.070*(np.abs(a)/84)**1.6, 7, tone=.86); mous(h, .0125, -.112, 13, h_=.007)          # 白いひげなので、地も房のすき間も暗くしすぎない(tone と flo)。面の向きもひげ全体の丸みに寄せる(nv)。どれを怠っても、縞になって木の皮に見える
    for sg in (1, -1):
        for a, y, l in ((5, -.330, 28), (15, -.318, 26), (26, -.285, 22), (38, -.240, 16), (50, -.190, 10), (62, -.140, 6)): h.clump([('s', sg*a, BL(a)-.018, 3), ('s', sg*a, BL(a)-.036, 9), ('s', sg*a*.90, max(-.135, y*.6), 12), ('s', sg*a*.72, (y-.12)/2, l*.8), ('s', sg*a*.42, y+h.r(.008), l-3)], .027, .009, n=13, mid=.42, sub=1, sp=.4, tip=1.7, wave=.0025, nv=.86)
        for a, y, l in ((3, -.225, 24), (11, -.215, 24), (20, -.190, 20), (30, -.165, 16), (41, -.140, 12), (52, -.115, 9), (63, -.088, 7), (73, -.060, 5), (80, -.034, 4)): h.lock([('s', sg*a, BL(a)-.001, -1.5), ('s', sg*a, BL(a)-.012, 6), ('s', sg*a*.93, (y+BL(a))/2, l*.75), ('s', sg*a*.74, y+h.r(.006), l)], .022, .007, n=11, mid=.45, root=.35, tip=1.6, q=1, wave=.0015, nv=.86)
    for p in h.P.L: p['flo'] = .64
@beard
def goat(h):
    mous(h, .0095, -.080, 13.5, h_=.005)
    for a, y in ((-13, -.112), (-8.5, -.126), (-4, -.138), (0, -.146), (4, -.138), (8.5, -.126), (13, -.112)): h.lock([('s', a, -.085-abs(a)*.0002, -1), ('s', a, -.094, 5), ('s', a*.95, -.108, 6), ('s', a*.6, y, 3)], .013, .006, n=9, mid=.45, root=.4, tip=1.5, q=1)

def bake(name, kind='B'):
    b = name.startswith('beard_'); key = name.split('_', 1)[1]; h = Hair(seed=sum(map(ord, key))+7, soft=not b)
    if b: HD.append('man' if key == 'goat' else 'beard'); (BRD.get(key) or BRD[key+'_'])(h); HD.pop(); m0 = 1
    else: STY[key](h)
    m = h.bake(kind); m['v'] = m['v']-body(kind).H.astype(np.float32); m['meta']['local'] = 1; return m
if __name__ == '__main__':
    import time
    for n in (sys.argv[1:] or ['hair_'+k for k in STY]+['beard_'+k.strip('_') for k in BRD]): t = time.time(); m = bake(n); print(n, '面', len(m['f']), f'{save(n, m)//1024}KB', f'{time.time()-t:.1f}s', flush=True)
