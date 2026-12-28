"""顔。頭の形は陰関数(正面の幅・横顔・あごの底)に、鼻や唇や眼窩の起伏を足して作る。長さは m、原点は頭の中心 H、+z が正面、+x が左耳"""
import numpy as np
from scipy.interpolate import PchipInterpolator as Pchip, CubicSpline
A = lambda v: np.asarray(v, float)
def crv(pts, mode='p'):                    # 点列 [(x, y)…] をなめらかな関数に。範囲の外は端の値
    p = A(pts); p = p[np.argsort(p[:, 0], kind='stable')]; f = (Pchip if mode == 'p' else CubicSpline)(p[:, 0], p[:, 1]); a, b = p[0, 0], p[-1, 0]; return lambda t: f(np.clip(t, a, b))
smin = lambda a, b, k: np.minimum(a, b) - np.maximum(k-np.abs(a-b), 0)**2/(4*k)
smax = lambda a, b, k: np.maximum(a, b) + np.maximum(k-np.abs(a-b), 0)**2/(4*k)
ss = lambda a, b, x: (lambda t: t*t*(3-2*t))(np.clip((x-a)/(b-a), 0, 1))
g1 = lambda x, c, s, p=2.: np.exp(-(np.abs((x-c)/s))**p)

BASE = dict(
    cran=((0, .024, -.012), (.0790, .0965, .0985)),
    w=[(.090, .050), (.070, .0640), (.045, .0725), (.02, .0755), (0, .0757), (-.02, .0746), (-.04, .0708), (-.06, .0622), (-.075, .0512), (-.09, .0356), (-.10, .0236), (-.110, .0108)],      # 正面から見た半幅
    zf=[(.090, .055), (.070, .0700), (.045, .0808), (.02, .0855), (0, .0862), (-.02, .0862), (-.04, .0858), (-.06, .0838), (-.075, .0812), (-.09, .0775), (-.10, .0735), (-.110, .0650)],  # 横顔(鼻などを除いた)
    p=[(.07, 2.1), (.02, 2.35), (-.01, 2.45), (-.04, 2.35), (-.07, 2.15), (-.10, 2.0)],
    chin=(-.1075, .070, .66, .10), jr=.016, neck=.0430, nk=.020,
    nose=[(.014, 0), (0, .0008), (-.012, .0018), (-.024, .0040), (-.034, .0072), (-.0405, .0092), (-.0445, .0080), (-.0482, .0030), (-.0515, .0004), (-.056, 0)], nw=[(.01, .0050), (-.02, .0046), (-.034, .0056), (-.0415, .0070), (-.047, .0075)], ala=(.0068, -.0435, .0036, .0010),
    mouth=dict(y=-.0605, w=.0160, bow=.0010, up=.0015, lo=.0021, muz=.0024, under=.0017, chin=.0022),
    sock=(.0385, -.0095, .0225, .0170, .0045), ridge=(.0195, .0010), cheek=(.043, -.043, .019, .0032), temple=.0014)

class Head:
    def __init__(s, **k):
        P = s.P = {**BASE, **k}; s.w, s.zf, s.pw = crv(P['w']), crv(P['zf']), crv(P['p']); s.hn, s.wn = crv(P['nose']), crv(P['nw'])
    # 起伏(前へ出る量)
    def relief(s, x, y):
        P = s.P; ax = np.abs(x); d = s.hn(y)*np.exp(-(ax/s.wn(y))**2.1); a = P['ala']; d = d + a[3]*np.exp(-((ax-a[0])/a[2])**2-((y-a[1])/a[2])**2); M = P['mouth']; my = s.mline(x)
        mx = g1(ax, 0, M['w']*.92, 3); d = d + M['muz']*g1(ax, 0, .024)*g1(y, M['y'], .015); d = d + M['up']*g1(y, my+.0034+.0006*np.cos(ax/M['w']*4.5), .0026)*mx + M['lo']*g1(y, my-.0050, .0034)*g1(ax, 0, M['w']*.72, 2.6) - .0014*g1(y, my, .0013)*g1(ax, 0, M['w'], 6) - M['under']*g1(y, M['y']-.0130, .0046)*g1(ax, 0, .014) + M['chin']*g1(y, P['chin'][0]+.0155, .009)*g1(ax, 0, .013)
        q = P['sock']; d = d - q[4]*np.exp(-np.abs((ax-q[0])/q[2])**2.4-np.abs((y-q[1])/q[3])**2.2); r = P['ridge']; d = d + r[1]*g1(y, r[0], .008)*g1(ax, .034, .026); c = P['cheek']; d = d + c[3]*g1(ax, c[0], c[2])*g1(y, c[1], c[2]*.95) - P['temple']*g1(ax, .066, .014)*g1(y, .028, .022); return d
    def mline(s, x): M = s.P['mouth']; u = np.clip(np.abs(x)/M['w'], 0, 1.3); return M['y'] + M['bow']*(u*u*1.6 - .55*np.exp(-(u/.22)**2))
    def base(s, p):
        P = s.P; x, y, z = p[:, 0], p[:, 1], p[:, 2]; c, r = A(P['cran'][0]), A(P['cran'][1]); q = (p-c)/r; k0 = np.sqrt((q*q).sum(1)); cr = k0*(k0-1)/np.maximum(np.sqrt(((q/r)**2).sum(1)), 1e-6)
        yy = np.clip(y, -.110, .090); w, zf, pw = s.w(yy), s.zf(yy), s.pw(yy); zb = np.interp(y, [-.06, -.03, .03, .08], [.030, .055, .080, .060]); zz = np.where(z > 0, z/zf, -z/zb); k = ((np.abs(x)/w)**pw + np.abs(zz)**2.0)**(1/2.15); m = (k-1)*np.minimum(w, zf)*.92; m = smax(m, y-.052, .03)
        cy, cz, sl, sx = P['chin']; J = cy + sl*(cz-z) + sx*np.abs(x); m = smax(m, (J-y)*.80, P['jr']); d = smin(cr, m, .030); return d
    def full(s, p):
        q = p.copy(); q[:, 2] -= s.relief(p[:, 0], p[:, 1])*ss(.015, .045, p[:, 2]); return s.base(q)
    def neck(s, p):
        a, b = A((0, -.060, -.020)), A((0, -.215, -.036)); ba = b-a; h = np.clip(((p-a) @ ba)/(ba @ ba), 0, 1); v = p-a-h[:, None]*ba; r = s.P['neck']; return np.sqrt((v[:, 0]/1.0)**2+(v[:, 2]/.96)**2+v[:, 1]**2) - r*(1+.10*ss(.5, 1, h))
    def all(s, p): return smin(s.full(p), s.neck(p), s.P['nk'])
def grad(f, p, h=.0004):
    g = np.empty_like(p)
    for i in range(3): e = np.zeros(3); e[i] = h; g[:, i] = f(p+e)-f(p-e)
    return g/np.maximum(np.linalg.norm(g, axis=1, keepdims=True), 1e-12)

# ================= 面を張る =================
# 頭ぜんたいを、中心 O から見た向きの円盤(正面が中央)に開き、目の穴・口の線・首の輪を縁として三角形で埋める。左右は鏡写し
import triangle as TR
from numba import njit
O = A((0, -.014, -.006)); K = .09; RMAX = 2.92
def dom(p): d = A(p)-O; d = d/np.linalg.norm(d, axis=-1, keepdims=True); r = np.arccos(np.clip(d[..., 2], -1, 1)); a = np.arctan2(d[..., 1], d[..., 0]); return np.stack([r*np.cos(a), r*np.sin(a)], -1)*K
def undom(q): q = A(q)/K; r = np.linalg.norm(q, axis=-1); a = np.arctan2(q[..., 1], q[..., 0]); return np.stack([np.sin(r)*np.cos(a), np.sin(r)*np.sin(a), np.cos(r)], -1)
def hit(f, o, d, t0=.012, t1=.24, n=80):        # o から d へ進み、内から外へ出る所
    o = np.broadcast_to(A(o), d.shape); a = np.full(len(d), t0); b = np.full(len(d), t1); T = np.linspace(t0, t1, n); done = np.zeros(len(d), bool)
    for i in range(1, n):
        q = f(o+d*T[i]) > 0; k = q & ~done; a[k] = T[i-1]; b[k] = T[i]; done |= k
        if done.all(): break
    for _ in range(22): m = (a+b)/2; q = f(o+d*m[:, None]) > 0; b = np.where(q, m, b); a = np.where(q, a, m)
    return o+d*((a+b)/2)[:, None]
@njit(cache=True)
def _darts(C, R, fix, out):
    n = 0
    for i in range(len(C)):
        ok = True; r2 = R[i]*R[i]
        for j in range(len(fix)):
            if (fix[j, 0]-C[i, 0])**2+(fix[j, 1]-C[i, 1])**2 < r2*.72: ok = False; break
        if not ok: continue
        for j in range(n):
            if (out[j, 0]-C[i, 0])**2+(out[j, 1]-C[i, 1])**2 < r2: ok = False; break
        if ok: out[n] = C[i]; n += 1
    return n
def inside(P, q):                 # 多角形 P の内か
    x, y = q[:, 0], q[:, 1]; c = np.zeros(len(q), bool); j = len(P)-1
    for i in range(len(P)):
        a, b = P[i], P[j]; k = ((a[1] > y) != (b[1] > y)); c ^= k & (x < (b[0]-a[0])*(y-a[1])/(b[1]-a[1]+1e-15)+a[0]); j = i
    return c

class Eye:                        # 目の開きの形。u は目がしら -1 → 目じり 1。単位は mm で書き、中心からの上下
    def __init__(s, c=(.0385, -.0095), w=.0232, up=(), lo=(), shut=-.0085, **k):
        s.c, s.w = A(c), w; s.up = crv([(a, b/1000) for a, b in up]); s.lo = crv([(a, b/1000) for a, b in lo]); s.k = k; s.sh = shut
    def upper(s, u): return s.up(np.clip(u, -1, 1))
    def lower(s, u): return s.lo(np.clip(u, -1, 1))
    def closed(s, u): v = np.clip(u, -1, 1); e = np.interp(v, [-1, 1], [s.up(-1.), s.up(1.)]); return e + (s.sh-e*.35)*(1-np.abs(v)**2.3)                 # とじた目: 下まぶたの近くで、ゆるく下へ弓なり
    def happy(s, u): v = np.clip(u, -1, 1); e = np.interp(v, [-1, 1], [s.up(-1.), s.up(1.)]); return e - .0010 + s.k.get('hap', .0062)*(1-np.abs(v)**2.0)   # 笑ってとじた目: 上へ弓なり

GIRL_EYE = dict(c=(.0378, -.0115), w=.0222, up=[(-1, -5.0), (-.94, -.4), (-.82, 5.4), (-.58, 11.6), (-.22, 15.6), (.15, 16.4), (.5, 14.8), (.78, 10.4), (.93, 5.2), (1, 1.0)], lo=[(-1, -5.0), (-.88, -8.6), (-.6, -12.2), (-.2, -14.4), (.2, -15.0), (.55, -13.8), (.82, -9.4), (.94, -4.8), (1, 1.0)], ir=(.0136, .0166))
BOY_EYE = dict(c=(.0385, -.0095), w=.0225, up=[(-1, -3.0), (-.93, -.6), (-.78, 3.4), (-.5, 7.4), (-.15, 9.8), (.2, 10.6), (.55, 9.6), (.8, 6.8), (.93, 4.0), (1, 1.4)], lo=[(-1, -3.0), (-.86, -5.2), (-.55, -7.6), (-.1, -9.2), (.3, -9.4), (.6, -8.2), (.84, -5.0), (.95, -1.6), (1, 1.4)], shut=-.0058, hap=.0052)
STYLE = dict(lash=(.9, 2.5, 3.5), wing=(1.20, 3.6), spikes=((.50, 3.0, .35), (.74, 4.2, .75), (.93, 4.0, 1.25)), lo=(.45, .95), lospk=((.62, 1.8), (.84, 2.2)), brow=dict(pts=[(.0125, .0165), (.024, .0195), (.038, .0212), (.050, .0192), (.0605, .0140)], th=[2.6, 3.4, 3.2, 2.2, .5]))
def loopn(P):                      # 閉じた折れ線の外向き
    t = np.roll(P, -1, 0)-np.roll(P, 1, 0); n = np.stack([t[:, 1], -t[:, 0]], 1); n /= np.linalg.norm(n, axis=1, keepdims=True)+1e-12; a = (P*np.roll(P[:, ::-1], -1, 0)*A((1, -1))).sum(); return n if a > 0 else -n
fit = lambda pts, n: (lambda p: np.stack([crv(np.c_[np.linspace(0, 1, len(p)), p[:, i]])(np.linspace(0, 1, n)) for i in range(p.shape[1])], 1))(A(pts))
def quads(nu, nv, o=0, flip=False):          # (nv+1)×(nu+1) の格子
    a = (np.arange(nv)[:, None]*(nu+1)+np.arange(nu)[None]).ravel()+o; b, c, d = a+1, a+nu+1, a+nu+2; f = np.concatenate([np.stack([a, b, c], 1), np.stack([b, d, c], 1)]); return f[:, ::-1] if flip else f

class Rig:
    """動く顔。pos(状態) で全頂点の位置を返す。状態の差を、表情の素として書き出す"""
    REST = dict(o=1., hap=0., lr=0., tl=0., bh=0., ba=0., bc=0., oU=0., oL=0., jaw=0., ws=1., cl=0., pk=0., ck=0., bi=0.)
    def __init__(s, H, E, st=STYLE, seed=3):
        s.H, s.E, s.st = H, E, st; s.zgrid(); s.skin(seed); s.strips()
    # 正面から見た表面の高さ
    def zgrid(s):
        from scipy.interpolate import RectBivariateSpline; from scipy.ndimage import distance_transform_edt as edt
        X = np.arange(0, .0805, .0008); Y = np.arange(-.1185, .0705, .0008); g = np.stack(np.meshgrid(X, Y, indexing='ij'), -1).reshape(-1, 2); o = np.c_[g, np.full(len(g), .13)]; d = np.zeros_like(o); d[:, 2] = -1; f = s.H.all; z = np.full(len(g), np.nan); a = np.zeros(len(g)); b = np.zeros(len(g)); done = np.zeros(len(g), bool); T = np.linspace(0, .13, 60)
        for i in range(1, 60): q = (f(o+d*T[i]) < 0) & ~done; a[q] = T[i-1]; b[q] = T[i]; done |= q
        for _ in range(20): m = (a+b)/2; q = f(o+d*m[:, None]) < 0; b = np.where(q, m, b); a = np.where(q, a, m)
        z = np.where(done, .13-(a+b)/2, np.nan).reshape(len(X), len(Y)); bad = np.isnan(z); ix = edt(bad, return_distances=False, return_indices=True); s.Zs = RectBivariateSpline(X, Y, z[tuple(ix)], kx=3, ky=3, s=0)
    def zs(s, x, y): return s.Zs(np.abs(x), y, grid=False)
    def bul(s, x, y, k=1.): c, w = s.E.c, s.E.w; e = np.sqrt(((np.abs(x)-c[0])/(w*1.32))**2+((y-c[1]-.001)/.0215)**2); return .0017*k*(1-ss(.50, 1.22, e))
    def zl(s, x, y, k=1.): return s.zs(x, y) + s.bul(x, y, k)
    def ze(s, x, y): c, w = s.E.c, s.E.w; e2 = ((np.abs(x)-c[0])/(w*1.2))**2+((y-c[1])/.018)**2; return s.zl(x, y) - .0030 - .0012*np.clip(1-e2, 0, 1)
    # ---- 肌 ----
    def skin(s, seed):
        H, E = s.H, s.E; cx, cy = E.c; W = E.w; mw = H.P['mouth']['w']; f = H.all; lift = lambda q: np.c_[q, s.zs(q[:, 0], q[:, 1])]; D2 = lambda q: dom(lift(A(q)))
        t = np.linspace(0, 1, 25); u = -np.cos(np.pi*t); up = np.c_[cx+W*u, cy+E.upper(u)]; t = np.linspace(0, 1, 19)[1:-1]; u2 = np.cos(np.pi*t); lo = np.c_[cx+W*u2, cy+E.lower(u2)]; loop = np.concatenate([up, lo]); nl = loopn(loop); s.nup = len(up); s.loopu = np.concatenate([u, u2]); s.loopside = np.r_[np.ones(len(up)), np.zeros(len(lo))]
        rings = [loop]; 
        for d in (.0013, .0031, .0056, .0088): r = loop+nl*d; r = r*.5+(np.roll(r, 1, 0)+np.roll(r, -1, 0))*.25 if d > .002 else r; rings.append(r)
        k = np.sin(np.linspace(0, np.pi/2, 11)); mo = np.c_[mw*k, H.mline(mw*k)]; s.mk = k; ext = lambda dy, w: np.c_[w*np.linspace(0, 1, 10), H.mline(np.minimum(w*np.linspace(0, 1, 10), mw)) + dy*np.cos(np.linspace(0, 1, 10)*1.25)]
        extra = [ext(d, mw+abs(d)*.9) for d in (.0013, .0030, .0055, -.0013, -.0031, -.0058, -.0092)]
        # 中心線と縁
        ch = A((0, H.P['chin'][0]+.0275, -.024)); R = 15; a = np.linspace(0, np.pi, R); tilt = lambda q: np.c_[q[:, 0], q[:, 1]-.10*q[:, 2], q[:, 2]]; s.ringd = tilt(np.c_[np.sin(a), np.zeros(R), np.cos(a)]); s.ringd /= np.linalg.norm(s.ringd, axis=1, keepdims=True); ring = hit(f, ch, s.ringd, .006, .09); ring[[0, -1], 0] = 0; s.ring3 = ring; dr = dom(ring)
        eD = D2([[cx, cy]])[0]; mD = D2([[0, H.P['mouth']['y']]])[0]; nD = D2([[0, -.041]])[0]
        def h(q):
            r = np.linalg.norm(q, axis=1); b = np.interp(r, [0, .07, .12, .17, .27], [.0062, .0078, .011, .015, .020]); de = np.maximum(np.sqrt(((q[:, 0]-eD[0])/1.0)**2+((q[:, 1]-eD[1])*1.25)**2)-.030, 0); b = np.minimum(b, .0036+.20*de); dm = np.maximum(np.sqrt((np.maximum(np.abs(q[:, 0])-.014, 0))**2+(q[:, 1]-mD[1])**2)-.008, 0); b = np.minimum(b, .0032+.24*dm); dn = np.sqrt((q[:, 0]*1.3)**2+(q[:, 1]-nD[1])**2); return np.minimum(b, .0024+.26*dn)
        def axis(y0, y1, must=()):
            y = [y0]; sg = np.sign(y1-y0)
            while (y1-y[-1])*sg > 0: y.append(y[-1]+sg*h(A([[0, y[-1]]]))[0])
            y = A(y); y = y0+(y-y0)*(y1-y0)/(y[-1]-y0)
            for m in must: i = 1+int(np.argmin(np.abs(y[1:-1]-m))); y[i] = m
            return np.c_[np.zeros(len(y)), y]
        cent = D2(mo[:1])[0, 1]; ax1 = axis(RMAX*K, dr[0, 1], [cent]); ax2 = axis(dr[-1, 1], -RMAX*K); aa = np.linspace(np.pi/2, -np.pi/2, 13); arc = np.c_[np.cos(aa), np.sin(aa)]*RMAX*K; arc[[0, -1], 0] = 0
        poly = np.concatenate([ax1, dr[1:-1], ax2, arc[::-1][1:-1]]); npoly = len(poly); rD = [D2(r) for r in rings]; mD_ = D2(mo)[1:]; eD_ = [D2(e) for e in extra]
        pts = [poly, *rD, mD_, *eD_]; off = np.cumsum([0]+[len(p) for p in pts]); fixed = np.concatenate(pts); seg = [(i, (i+1) % npoly) for i in range(npoly)]
        for j in (0, 1): n = len(rD[j]); seg += [(off[1+j]+i, off[1+j]+(i+1) % n) for i in range(n)]
        im = off[1+len(rD)]; c0 = int(np.argmin(np.abs(ax1[:, 1]-cent))); seg += [(c0, im)] + [(im+i, im+i+1) for i in range(len(mD_)-1)]; s.imouth = np.r_[c0, im+np.arange(len(mD_))]
        # 軸に近すぎる足し点を軸へ
        fixed = fixed.copy(); onax = (fixed[:, 0] < 6e-4); keep = np.ones(len(fixed), bool); keep[npoly:] &= ~onax[npoly:]; keep[im:im+len(mD_)] = True; rm = np.cumsum(~keep); fixed = fixed[keep]; seg = [(a-rm[a], b-rm[b]) for a, b in seg if keep[a] and keep[b]]; s.imouth = s.imouth-rm[s.imouth]; il = off[1]-rm[off[1]]; s.iloop = np.arange(il, il+len(loop)); nf = len(fixed)
        g = np.random.default_rng(seed); n = 90000; r = np.sqrt(g.uniform(0, 1, n))*RMAX*K; a = g.uniform(-np.pi/2, np.pi/2, n); C = np.c_[r*np.cos(a), r*np.sin(a)]; hc = h(C); C = C[(C[:, 0] > hc*.55) & inside(poly, C) & ~inside(rD[4] if len(rD) > 4 else rD[-1], C)]; hc = h(C); buf = np.empty((8000, 2)); k = _darts(C, hc*.92, fixed, buf); free = buf[:k].copy(); hole = [eD.tolist()]
        for it in range(4):
            q = np.concatenate([fixed, free]); T = TR.triangulate(dict(vertices=q, segments=np.array(seg), holes=hole), 'p'); F = T['triangles']; q = T['vertices']
            if len(q) != nf+len(free): raise ValueError('余分な点')
            if it == 3: break
            e = np.concatenate([F[:, [0, 1]], F[:, [1, 2]], F[:, [2, 0]]]); S = np.zeros_like(q); cn = np.zeros(len(q)); np.add.at(S, e[:, 0], q[e[:, 1]]); np.add.at(cn, e[:, 0], 1); np.add.at(S, e[:, 1], q[e[:, 0]]); np.add.at(cn, e[:, 1], 1); q2 = S/cn[:, None]; free = q[nf:]*.4+q2[nf:]*.6
        e1, e2 = q[F[:, 1]]-q[F[:, 0]], q[F[:, 2]]-q[F[:, 0]]; ar = e1[:, 0]*e2[:, 1]-e1[:, 1]*e2[:, 0]; F = np.where(ar[:, None] < 0, F[:, ::-1], F)
        P = hit(f, O, undom(q)); P[q[:, 0] < 1e-7, 0] = 0; P[s.iloop, :2] = loop; P[s.iloop, 2] = s.zs(loop[:, 0], loop[:, 1]); P[s.imouth, :2] = mo
        fr = P[:, 2] > .02; P[fr, 2] += s.bul(P[fr, 0], P[fr, 1])
        # 口の線を上下に分ける(口角は共有)
        m = s.imouth[:-1]; cp = {int(a): len(P)+i for i, a in enumerate(m)}; P = np.concatenate([P, P[m]]); q = np.concatenate([q, q[m]]); cen = P[F].mean(1); low = cen[:, 1] < H.mline(cen[:, 0]); near = np.isin(F, m).any(1) & low; Fm = F.copy(); Fm[near] = np.vectorize(lambda v: cp.get(int(v), int(v)))(F[near]); F = Fm; s.lowlip = np.r_[[cp[int(a)] for a in m], s.imouth[-1]]; s.uplip = s.imouth
        # 鏡写し
        n = len(P); axv = P[:, 0] <= 1e-9; mp = np.full(n, -1); mp[axv] = np.where(axv)[0]; nw = np.where(~axv)[0]; mp[nw] = n+np.arange(len(nw)); P = np.concatenate([P, P[nw]*A((-1, 1, 1))]); F = np.concatenate([F, mp[F][:, ::-1]])
        # 後ろの穴をふさぐ
        ba = [int(np.argmin(np.abs(q[:n]-a).sum(1))) for a in arc]; L = ba+[int(mp[i]) for i in ba[::-1][1:-1]]; c = len(P); P = np.concatenate([P, P[L].mean(0, keepdims=True)*A((0, 1, 1))+A([[0, 0, -.0012]])]); fan = np.array([(L[i], L[(i+1) % len(L)], c) for i in range(len(L))]); nn = np.cross(P[fan[0, 1]]-P[fan[0, 0]], P[fan[0, 2]]-P[fan[0, 0]]); fan = fan if nn[2] < 0 else fan[:, ::-1]; F = np.concatenate([F, fan])
        s.P0, s.F, s.map = P, F, mp; s.iring = [int(np.argmin(np.abs(q[:n]-a).sum(1))) for a in dr]; s.L = lambda ix: np.asarray(ix)
    # ---- 動き ----
    def lid(s, st, u):            # いまのまぶたの線(上, 下, とじた線)
        E = s.E; o = min(st['o'], 1.); q = 1-np.clip(np.abs(u), 0, 1)**2; c = E.closed(u)*(1-st['hap']) + E.happy(u)*st['hap']; cy = E.c[1] + st['tl']*.0030*np.clip(u, -1.1, 1.1)
        return cy + c*(1-o) + E.upper(u)*o + max(st['o']-1, 0)*.0090*q, cy + (c-.0002)*(1-o) + (E.lower(u) + st['lr']*.0050*q)*o, cy + c
    def eyemove(s, x, y, st):
        E = s.E; u = (x-E.c[0])/E.w; U, L = E.c[1]+E.upper(u), E.c[1]+E.lower(u); a, b, _ = s.lid(st, u); up = y >= (U+L)/2; return y + np.where(up, (a-U)*(1-ss(0, 1, (y-U)/.0155)), (b-L)*(1-ss(0, 1, (L-y)/.0150)))
    def prof(s, u, p=2.3): return np.maximum(1-np.abs(np.clip(u, -1, 1))**p, 0)**.72
    def mouthmove(s, x, y, z, st, up):   # x は絶対値。up: 口の線より上か
        M = s.H.P['mouth']; W = M['w']; my = s.H.mline(x); u = x/W; dx = np.maximum(x-W, 0); d = np.sqrt(dx**2+(y-my)**2); near = np.exp(-(d/.0145)**2); fr = ss(-.01, .04, z)
        x2 = x*(1+(st['ws']-1)*near*np.where(x < W*1.02, 1, np.exp(-((x-W*1.02)/.010)**2))); sU = np.maximum(y-my, 0); sL = np.maximum(my-y, 0); fl = 1-ss(0, .018, sL); side = 1-ss(.018, .052, x); p = s.prof(u)
        dyU = st['oU']*p*(1-ss(0, .015, sU)); dyL = -(st['oL']*p*fl + st['jaw']*np.maximum(1-fl, 0)*side*(sL > 0))*fr; y2 = y + np.where(up, dyU, dyL) + st['cl']*np.minimum(np.abs(u), 1.25)**1.7*near; pk = st['pk']*np.exp(-(d/.010)**2)
        c = st['ck']; g = g1(x, .037, .014)*g1(y, -.043, .013); y2 = y2 + c*.0020*g; return x2, y2, pk + c*.0014*g - .12*np.where(up, 0, dyL)*0
    def skinpos(s, st):
        P = s.P0; sg = np.sign(P[:, 0]); x, y, z = np.abs(P[:, 0]), P[:, 1], P[:, 2]; Q = P.copy(); H, E = s.H, s.E; k = z > .02
        e = k & (np.abs(x-E.c[0]) < E.w*1.02) & (y < E.c[1]+.034) & (y > E.c[1]-.032); y1 = y.copy(); y1[e] = s.eyemove(x[e], y[e], st); m = e & (np.abs(y1-y) > 1e-7); o = min(st['o'], 1.); Q[m, 1] = y1[m]; Q[m, 2] = z[m] + s.zl(x[m], y1[m], 1+.75*(1-o)) - s.zl(x[m], y[m])
        up = np.ones(len(P), bool); up[y < H.mline(x)-1e-9] = False; low = np.r_[s.lowlip[:-1], s.map[s.lowlip[:-1]]]; up[low[low >= 0]] = False; up[np.r_[s.uplip, s.map[s.uplip]]] = True; r = (y < E.c[1]-.012) & (z > -.02); x2, y2, dz = s.mouthmove(x[r], y[r], z[r], st, up[r]); dy = y2-y[r]; sm = np.abs(dy) < .02; ch = np.zeros(r.sum()); lim = x2 < .070
        ch = np.where(lim & (y2 > -.100), s.zs(np.minimum(x2, .075), y2) - s.zs(x[r], y[r]), 0); w = np.exp(-(np.abs(st['oL'])+np.abs(st['jaw']))/.004) if False else 1.; f = np.where(up[r], 1, np.clip(1-np.abs(dy)/.006, 0, 1))*ss(.02, .05, z[r])
        Q[r, 0] = x2*sg[r]; Q[r, 1] += dy; Q[r, 2] += np.clip(ch, -.004, .004)*f*w + dz; return Q
    def strips(s):
        E, st = s.E, s.st; cx, cy = E.c; W = E.w; parts = []; add = lambda name, fn, F, layer, a, pair=True, uv=None: parts.append(dict(name=name, fn=fn, F=F, layer=layer, a=a, pair=pair, uv=uv))
        # まぶたの縁
        u, side = s.loopu, s.loopside; n = len(u)
        def rim(z):
            a, b, _ = s.lid(z, u); y = np.where(side > 0, a, b); x = cx+W*u; k = 1+.75*(1-min(z['o'], 1)); z0 = s.zl(x, y, k); od = np.where(side > 0, 1, -1); ox = np.where(np.abs(u) > .97, np.sign(u), 0); return np.concatenate([np.c_[x, y, z0], np.c_[x+ox*.0003, y+od*.0002, z0-.0016], np.c_[x+ox*.0012, y+od*.0014, z0-.0052]])
        F = np.array([t for r in range(2) for i in range(n) for t in ((r*n+i, r*n+(i+1) % n, (r+1)*n+i), (r*n+(i+1) % n, (r+1)*n+(i+1) % n, (r+1)*n+i))]); add('rim', rim, F, 'rim', np.concatenate([np.where(side > 0, .9, .25)]*3))
        # 眼
        nx, ny = 14, 10; gx = np.linspace(-1, 1, nx+1)*(W+.0040)+cx; gy = np.linspace(cy+E.lo(np.linspace(-1, 1, 50)).min()-.0045, cy+E.up(np.linspace(-1, 1, 50)).max()+.0045, ny+1); g = np.stack(np.meshgrid(gx, gy), -1).reshape(-1, 2); ev = np.c_[g, s.ze(g[:, 0], g[:, 1])]; uu = (g[:, 0]-cx)/W
        add('eye', lambda z: ev, quads(nx, ny), 'eye', np.zeros(len(ev)))
        # 上まつ毛
        L = st['lash']; wx, wy = st['wing'][0], st['wing'][1]/1000; th = crv([(-1, .35), (-.72, L[0]), (0, L[1]), (.55, L[2]), (.92, L[2]*1.05)]); q = -np.cos(np.linspace(.03, 1, 21)**.96*np.pi*.88); q = np.interp(np.linspace(0, 1, 21), np.linspace(0, 1, 21), q); q = np.linspace(-.985, .90, 21); bz = lambda a, b, c, t: a*(1-t)**2+b*2*t*(1-t)+c*t*t; tw = A([.34, .68, 1.])[:, None]
        def curves(z):
            o = min(z['o'], 1.); a, b, c = s.lid({**z, 'o': max(z['o'], 1.)}, q); T = th(q)/1000; x = cx+W*q; lo1, up1 = np.c_[x, a-.0005], np.c_[x, a+T]; tip = A((cx+W*wx, cy+E.upper(1.)+wy)); e = np.c_[[cx+W*1.03], [s.lid({**z, 'o': max(z['o'], 1.)}, A([.975]))[0][0]-.0003]]; lo1 = np.concatenate([lo1, bz(lo1[-1:], e, tip, tw)]); up1 = np.concatenate([up1, bz(up1[-1:], up1[-1:]+A([[W*.10, -.0004]]), tip, tw)])
            hp = z['hap']; c0 = s.lid({**z, 'o': 0.}, q)[2]; lo0, up0 = np.c_[x, c0-T*(.86-.10*hp)], np.c_[x, c0+.0005+T*.10]; tip0 = A((cx+W*(wx+.03), cy+E.upper(1.)-.0026-.0016*hp)); e0 = np.c_[[cx+W*1.02], [cy+E.upper(1.)-.0012]]; lo0 = np.concatenate([lo0, bz(lo0[-1:], e0-A([[0, .0014]]), tip0, tw)]); up0 = np.concatenate([up0, bz(up0[-1:], e0, tip0, tw)]); return lo1*o+lo0*(1-o), up1*o+up0*(1-o), o
        nq = len(q)+3; aa = np.r_[(q+1)/2, 1, 1.05, 1.1]
        def lash(z):
            lo, up, o = curves(z); k = 1+.75*(1-o); f = np.r_[np.interp(q, [-1, -.7, .3, .9], [.3, .8, 1, 1]), .9, .6, .25]; zl = lambda p: s.zl(p[:, 0], p[:, 1], k); un = lo+np.c_[np.zeros(nq), np.full(nq, .0006*(2*o-1))]; return np.concatenate([np.c_[un, zl(un)-.0030], np.c_[lo, zl(lo)+.0019*f], np.c_[up, zl(up)+.0009*f]])
        add('lash', lash, quads(nq-1, 2), 'ink', np.concatenate([aa]*3))
        sp = st['spikes']
        def spikes(z):
            lo, up, o = curves(z); k = 1+.75*(1-o); out = []; xs = up[:, 0]
            for u0, ln, lean in sp:
                x0 = cx+W*u0; d = W*.050; pick = lambda c, x: np.array([x, np.interp(x, c[:len(q), 0], c[:len(q), 1])]); a1, b1 = pick(up, x0-d)-A((0, .0008)), pick(up, x0+d)-A((0, .0008)); a0, b0 = pick(lo, x0-d)+A((0, .0006)), pick(lo, x0+d)+A((0, .0006)); v = A((lean, 1))/np.hypot(lean, 1)*ln/1000; v0 = v*A((1, -.62)); t1 = (a1+b1)/2+v; t0 = (a0+b0)/2+v0; a, b, t = a1*o+a0*(1-o), b1*o+b0*(1-o), t1*o+t0*(1-o); m = (a+b)/2*.45+t*.55+A((lean*.0002, 0)); w = (b-a)*.26; pts = np.array([a, b, m-w, m+w, t]); out.append(np.c_[pts, s.zl(pts[:, 0], pts[:, 1], k)+A([.0014, .0014, .0019, .0019, .0021])])
            return np.concatenate(out)
        if sp: add('spike', spikes, np.concatenate([A([(0, 1, 2), (1, 3, 2), (2, 3, 4)])+5*i for i in range(len(sp))]).astype(int), 'ink', np.concatenate([[(u0+1)/2]*4+[1.] for u0, _, _ in sp]))
        # 下まつ毛
        ql = np.linspace(-.12, .985, 13); tl = np.interp(ql, [-.12, .25, .75, 1], [.10, st['lo'][0], st['lo'][1], st['lo'][1]*.8])/1000
        def lolash(z): _, b, _ = s.lid(z, ql); x = cx+W*ql; p, r = np.c_[x, b-tl], np.c_[x, b+.0003]; k = 1+.75*(1-min(z['o'], 1)); return np.concatenate([np.c_[p, s.zl(x, p[:, 1], k)+.0007], np.c_[r, s.zl(x, r[:, 1], k)+.0008]])
        add('lolash', lolash, quads(12, 1), 'ink', np.concatenate([(ql+1)/2*.6+.55]*2))
        # 眉
        bp = fit(st['brow']['pts'], 13); bt = crv(np.c_[np.linspace(0, 1, 5), st['brow']['th']])(np.linspace(0, 1, 13))/1000; bt[0] *= .72
        def brow(z):
            x, y = bp[:, 0], bp[:, 1]; t = np.linspace(0, 1, 13); y = y + z['bh'] + z['ba']*(x-.036) + z['bi']*(1-ss(.010, .036, x)) + z['bc']*np.sin(t*np.pi); d = np.gradient(np.c_[x, y], axis=0); d /= np.linalg.norm(d, axis=1, keepdims=True); m = np.c_[-d[:, 1], d[:, 0]]; r = []
            for v, h in ((-.5, .0009), (0, .0021), (.5, .0009)): c = np.c_[x, y]+m*(bt*v)[:, None]; r.append(np.c_[c, s.zs(c[:, 0], c[:, 1])+h])
            return np.concatenate(r)
        add('brow', brow, quads(12, 2), 'brow', np.concatenate([np.linspace(0, 1, 13)]*3))
        # 口の中
        M = s.H.P['mouth']; MW = M['w']; mu = np.linspace(-1, 1, 13); sx = np.sign(mu); lipz = lambda x: s.zs(np.abs(x), s.H.mline(x))
        def lips(z, up): x = np.abs(mu)*MW; y = s.H.mline(x); x2, y2, dz = s.mouthmove(x, y, lipz(x), z, np.full(13, up)); return x2*sx, y2, dz
        def cav(z):
            xu, yu, du = lips(z, True); xl, yl, dl = lips(z, False); r = []
            for v in np.linspace(0, 1, 6): x = (xu*(1-v)+xl*v)*1.05; y = (yu+.0030)*(1-v)+(yl-.0030)*v; r.append(np.c_[x, y, lipz(mu*MW)-.0040-.0085*(1-mu**2)*np.sin(np.pi*(.15+.7*v))])
            return np.concatenate(r)
        add('cave', cav, quads(12, 5, flip=True), 'mouth', np.repeat(np.linspace(0, 1, 6), 13), pair=False)
        def teeth(z): xu, yu, _ = lips(z, True); y = yu*.55+(s.H.mline(np.abs(mu)*MW))*.45; x = xu*.86; zz = lipz(mu*MW)-.0026-.0022*mu**2; h = .0030*np.clip(1-mu**4, 0, 1)*np.clip((z['oU']+z['oL'])/.004, 0, 1)*(1 if z['ws'] > .8 else .35); return np.concatenate([np.c_[x, y+.0026, zz], np.c_[x, y+.0006-h, zz+.0002]])
        add('teeth', teeth, quads(12, 1, flip=True), 'teeth', np.zeros(26), pair=False)
        tu = np.linspace(-1, 1, 7)
        def tongue(z): xl, yl, _ = lips(z, False); r = []; o = np.clip((z['oU']+z['oL']-.002)/.008, 0, 1); [r.append(np.c_[np.interp(tu*.62, mu, xl), np.interp(tu*.62, mu, yl)-.0015+o*.0050*v*np.sqrt(np.clip(1-tu**2*.9, 0, 1)), lipz(tu*MW*.6)-.0036-.0040*v]) for v in (0, .5, .85, 1)]; return np.concatenate(r)
        add('tongue', tongue, quads(6, 3, flip=True), 'tongue', np.repeat([0, .5, .85, 1], 7), pair=False)
        def liprim(z):
            out = []
            for up in (True, False): x, y, dz = lips(z, up); e = lipz(mu*MW)+dz; g = (1 if up else -1)*np.sqrt(np.clip(1-mu**2, 0, 1)); out += [np.c_[x, y, e], np.c_[x, y-g*.0002, e-.0012], np.c_[x, y+g*.0014, e-.0034]]
            return np.concatenate(out)
        add('liprim', liprim, np.concatenate([quads(12, 2, 0, True), quads(12, 2, 39)]), 'lip', np.concatenate([[0]*13, [.5]*13, [1]*13]*2), pair=False); s.parts = parts
    def pos(s, st=None):
        z = {**s.REST, **(st or {})}; o = [s.skinpos(z)]
        for p in s.parts: v = p['fn'](z); o.append(v); (o.append(v*A((-1, 1, 1))) if p['pair'] else None)
        return np.concatenate(o)
    def faces(s):
        F = [s.F]; k = len(s.P0); s.span = [('skin', 0, k)]; s.lay = ['skin']*k; s.a = [0.]*k
        for p in s.parts:
            n = len(p['a'])
            for m in ((0, 1) if p['pair'] else (0,)): F.append((p['F'][:, ::-1] if m else p['F'])+k); s.span.append((p['name'], k, k+n)); s.lay += [p['layer']]*n; s.a += list(p['a']); k += n
        return np.concatenate(F)
