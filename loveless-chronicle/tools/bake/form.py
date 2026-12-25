"""体の形。胴・首・腕・脚・足・手を、向きと高さで引ける面として用意し、骨への重みも位置から決める。
   胴 T(a, v): a=正面からの角度(度) v=高さ/身長率(1.28 から上は肩へ回りこむ角度) / 腕 M(φ, s): φ=0 が外側, 90 が前, s=0 肩 .526 ひじ 1 手首 / 脚 G(φ, y): φ=0 が前, 90 が外"""
import numpy as np
from geo import *
import body as BD
from face import smin, smax, g1
from scipy.ndimage import gaussian_filter1d as gf
IX, NB = BD.IX, len(BD.BONES); VS = 1.28; VE = 1.48; EL = 80.
D2 = np.radians
def ell(p, c, r): q = (p-A(c))/A(r); k0 = np.sqrt((q*q).sum(1)); return k0*(k0-1)/np.maximum(np.sqrt(((q/A(r))**2).sum(1)), 1e-6)
def cap(p, a, b, r1, r2=None): a, b = A(a), A(b); r2 = r1 if r2 is None else r2; ba = b-a; t = np.clip(((p-a) @ ba)/(ba @ ba), 0, 1); return np.linalg.norm(p-a-t[:, None]*ba, axis=1)-(r1+(r2-r1)*t)
mirx = lambda p: np.c_[np.abs(p[:, 0]), p[:, 1:]]
def ray(f, o, d, t1=.34, n=44, t0=.004):         # 内から外へ出る、いちばん外の所
    T = np.linspace(t0, t1, n); hit = np.full(len(d), t0); prev = f(o+d*T[0]) <= 0
    for i in range(1, n): q = f(o+d*T[i]) <= 0; k = prev & ~q; hit[k] = T[i-1]; prev = q
    a, b = hit.copy(), hit+(T[1]-T[0])
    for _ in range(16): m = (a+b)/2; q = f(o+d*m[:, None]) > 0; b = np.where(q, m, b); a = np.where(q, a, m)
    return (a+b)/2
PROF = dict(
 A=dict(y=[.80, .86, .90, .94, .98, 1.02, 1.06, 1.10, 1.14, 1.18, 1.22, 1.26, 1.30, 1.34, 1.38, 1.41, 1.45], w=[.088, .120, .137, .140, .134, .122, .1115, .1075, .1110, .1200, .1320, .1425, .1490, .149, .130, .096, .050],
        f=[.050, .062, .073, .077, .076, .072, .070, .071, .076, .083, .091, .098, .100, .092, .071, .052, .036], b=[.070, .088, .102, .103, .093, .079, .071, .069, .074, .083, .094, .104, .110, .111, .102, .083, .058]),
 B=dict(y=[.80, .86, .90, .94, .98, 1.02, 1.06, 1.10, 1.14, 1.18, 1.22, 1.26, 1.30, 1.34, 1.38, 1.41, 1.45], w=[.090, .126, .145, .147, .137, .118, .1015, .0955, .0985, .1055, .1130, .1185, .1205, .118, .102, .078, .042],
        f=[.048, .060, .070, .076, .077, .073, .069, .068, .071, .076, .082, .086, .086, .078, .060, .044, .030], b=[.072, .092, .108, .110, .098, .080, .068, .064, .066, .073, .082, .091, .097, .097, .088, .070, .050]),
 C=dict(y=[.80, .86, .90, .94, .98, 1.02, 1.06, 1.10, 1.14, 1.18, 1.22, 1.26, 1.30, 1.34, 1.38, 1.41, 1.45], w=[.115, .156, .178, .182, .178, .170, .164, .164, .170, .181, .194, .206, .212, .208, .182, .136, .070],
        f=[.070, .090, .108, .118, .124, .126, .126, .126, .130, .136, .143, .147, .144, .130, .101, .073, .048], b=[.085, .108, .126, .130, .125, .115, .108, .108, .114, .124, .137, .148, .154, .153, .141, .113, .078]))
NECK = dict(A=.0400, B=.0338, C=.0545)
ARM = [(-.16, .006, .012), (-.08, .0270, .0370), (-.03, .0440, .0480), (0, .0505, .0525), (.05, .0515, .0530), (.10, .0500, .0510), (.22, .0440, .0465), (.36, .0385, .0410), (.47, .0355, .0375), (.526, .0350, .0365), (.60, .0368, .0378), (.68, .0372, .0380), (.80, .0320, .0335), (.90, .0255, .0288), (1.0, .0208, .0262), (1.10, .0205, .0262)]          # s, 内外の半径, 前後の半径
LEG = [(1.06, .078, .086), (.93, .0815, .0915), (.86, .0800, .0900), (.76, .0735, .0820), (.66, .0650, .0720), (.57, .0565, .0610), (.51, .0525, .0560), (.46, .0475, .0525), (.38, .0475, .0550), (.31, .0440, .0510), (.22, .0355, .0400), (.15, .0310, .0355), (.10, .0305, .0360), (.05, .0310, .0370), (0, .031, .037)]
LEGC = [(1.06, .0), (.93, .002), (.80, .006), (.66, .006), (.51, .010), (.44, .002), (.36, -.010), (.26, -.013), (.15, -.013), (.10, -.012), (0, -.010)]          # 前後の中心
FIT = dict(A=.42, B=.30, C=.80)          # 布が胸から腰へまっすぐ張る度合い(小さいほど、くびれが出る)
KA = dict(A=1.0, B=.80, C=1.30); KL = dict(A=1.0, B=.955, C=1.24)

class Form:
    def __init__(s, kind='A'):
        s.kind = kind; B = s.B = BD.Body(kind); s.J = J = B.J; h = s.h = B.h; s.f = kind == 'B'; s.b = dict(A=1., B=.84, C=1.32)[kind]; P = PROF[kind]; y = A(P['y']); s.pw, s.pf, s.pb = (crv(list(zip(y, P[k]))) for k in 'wfb'); s.nr = NECK[kind]; s.ka, s.kl = KA[kind], KL[kind]
        s.S0, s.E, s.W = J['armL'], J['foreL'], J['handL']; s.ad = A(B.ad); s.an = A((-s.ad[1], s.ad[0], 0)); s.L = np.linalg.norm(s.E-s.S0)+np.linalg.norm(s.W-s.E); s.H = A(B.H); s._tor(); s._arm(); s._leg(); s._neck()
    Y = lambda s, v: v*s.h
    # ---- 胴 ----
    def torso(s, p, neck=True):
        h, b, q = s.h, s.b, mirx(p); yy = q[:, 1]/h; w, f, bk = s.pw(yy), s.pf(yy), s.pb(yy); z = q[:, 2]; d = np.where(z > 0, f, bk); e = 2.35; k = ((q[:, 0]/w)**e+(np.abs(z)/d)**e)**(1/e); m = (k-1)*np.minimum(w, d)*.95; m = smax(m, (yy-1.445)*h, .03); m = smax(m, (.835-yy)*h, .03)
        S0 = s.S0; kb = b**.7; m = smin(m, cap(q, (.036*b, 1.397*h, -.020), S0+[-.024*b, .004, 0], .042*kb, .0485*kb), .050)
        if s.f: m = smin(m, ell(q, (.047, 1.250*h, .060), (.050, .051, .041)), .036)
        else: m = smin(m, ell(q, (.060*b, 1.292*h, .056*b), (.074*b, .074, .034*b)), .050)
        m = smin(m, ell(q, (.074*b, 1.300*h, -.082*b), (.052*b, .075, .026*b)), .035); m = smin(m, ell(q, (.062*b, .905*h, -.052*b), (.074*b, .078, .058*b)), .035)
        if neck: m = smin(m, s.neck(p), .024); m = smin(m, cap(q, (.012, 1.400*h, .034*b), (.120*b, 1.424*h, .000), .0050, .0060), .014)
        return m
    def neck(s, p): r = s.nr; h = s.h; return cap(p*A((1, 1, .97)), A((0, 1.35*h, -.026))*A((1, 1, .97)), A((0, s.H[1]-.050, -.012))*A((1, 1, .97)), r*1.08, r)
    def _tdir(s, a, v): a = D2(a); e = D2(np.clip((v-VS)/(VE-VS), 0, 1.1)*EL); o = np.stack([0*v, np.minimum(v, VS)*s.h, 0*v-.008], -1); return o, np.stack([np.sin(a)*np.cos(e), np.sin(e), np.cos(a)*np.cos(e)], -1)
    def _tor(s):
        na, nv = 97, 81; s.av = np.linspace(-180, 180, na); s.vv = np.linspace(.84, VE, nv); a, v = np.meshgrid(s.av, s.vv); o, d = s._tdir(a.ravel(), v.ravel()); R = ray(lambda p: s.torso(p), o, d).reshape(a.shape); s.R = R; H = R.copy()
        for j in range(nv):           # 布は、くぼみをまたいで張る(横まわりの凸包)
            from scipy.spatial import ConvexHull
            x, z = R[j]*np.sin(D2(s.av)), R[j]*np.cos(D2(s.av)); c = ConvexHull(np.c_[x, z][:-1]); eq = c.equations; q = np.stack([np.sin(D2(s.av)), np.cos(D2(s.av))], 1); den = q @ eq[:, :2].T; H[j] = np.where(den > 1e-9, -eq[:, 2]/np.maximum(den, 1e-9), 9).min(1)
        V = H.copy(); m = s.vv <= VS+.02          # たて方向も、少しだけまたぐ
        for i in range(na):
            y = s.vv*s.h; r = H[:, i]; k = r.copy()
            for g in range(1, 15): lo, hi = np.r_[np.full(g, np.nan), r[:-g]], np.r_[r[g:], np.full(g, np.nan)]; k = np.fmax(k, np.where(m, (lo+hi)/2, r))
            V[:, i] = r+(k-r)*FIT[s.kind]
        s.Rc = gf(gf(V, 1.0, axis=0), .8, axis=1, mode='wrap'); s.Rc = np.maximum(s.Rc, R); s.fr, s.fc = (RectBivariateSpline(s.vv, s.av, np.minimum(q, .5), kx=2, ky=2, s=0) for q in (R, s.Rc))
    def T(s, a, v, l=0., k=1.):              # k: 0=体そのもの 1=布のはり
        a, v = np.broadcast_arrays(A(a), A(v)); a = (a+180) % 360-180; v = np.clip(v, .84, VE)
        def at(a, v): o, d = s._tdir(a, v); r = s.fr(v, (a+180) % 360-180, grid=False)*(1-k)+s.fc(v, (a+180) % 360-180, grid=False)*k; return o+d*r[..., None]
        p = at(a, v); e = 1.5; n = unit(np.cross(at(a+e, v)-at(a-e, v), at(a, np.minimum(v+.006, VE))-at(a, v-.006))); n = np.where(((p-A((0, 1.2*s.h, -.01)))*A((1, .3, 1))*n).sum(-1, keepdims=True) < 0, -n, n); return p+n*(np.asarray(l, float)[..., None] if np.ndim(l) else l), n
    # ---- 首と胸もと(首すじを中心に、外へ下へ広がる扇) ---- q: 0=胸 .5=首のつけ根 1=頭の中
    def _neck(s):
        a = np.linspace(-180, 180, 73); q = np.linspace(0, 1, 41); aa, qq = np.meshgrid(a, q); h = s.h; c = np.stack([0*qq, np.interp(qq, [0, .5, 1], [1.375*h, 1.395*h, s.H[1]-.052]), np.interp(qq, [0, .5, 1], [-.020, -.022, -.013])], -1); be = D2(np.interp(qq, [0, .25, .5, .62], [-58, -34, -8, 0])); d = np.stack([np.sin(D2(aa))*np.cos(be), np.sin(be), np.cos(D2(aa))*np.cos(be)], -1); r = ray(lambda p: s.torso(p), c.reshape(-1, 3), d.reshape(-1, 3), t0=.008).reshape(aa.shape); s.nk = Surf(c+d*r[..., None], closed=True, out=(0, 1.395*h, -.02))
    def N(s, a, q, l=0.): return s.nk((A(a)+180)/360, q, l)
    # ---- 腕 ----
    def _arm(s):
        g = A(ARM); s.arn = CubicSpline(g[:, 0], g[:, 1]*s.ka); s.arz = CubicSpline(g[:, 0], g[:, 2]*s.ka); s.ac = CubicSpline([-.2, 0, .526, 1, 1.2], [s.S0-s.ad*.2*s.L, s.S0, s.E, s.W, s.W+s.ad*.2*s.L]); ph = np.linspace(0, 360, 49); t = np.linspace(-.16, 1.10, 73); pp, tt = np.meshgrid(ph, t); s.ar = Surf(s._armp(pp, tt), closed=True, out=s.ac(.47))
    def _armp(s, ph, t): c = s.ac(t); f = D2(ph); k = s.ka; n = s.arn(t)+k*(.0035*g1(t, .25, .12)*-np.cos(f)+.003*g1(t, .64, .10)*np.cos(f)); z = s.arz(t)+k*(.0045*g1(t, .26, .13)*np.sin(f)); return c+s.an*(np.cos(f)*n)[..., None]+A((0, 0, 1))*(np.sin(f)*z)[..., None]
    def M(s, ph, t, l=0.): return s.ar(A(ph)/360, (A(t)+.16)/1.26, l)
    # ---- 脚から靴先まで ----
    def legc(s, y): J = s.J; return np.interp(y, [0, .088, .51, .935, 1.06], [J['footL'][0]+.004, J['footL'][0], J['shinL'][0], J['legL'][0], J['legL'][0]-.004])
    def legsdf(s, p): q = mirx(p); y = np.clip(q[:, 1]/s.h, 0, 1.06); k = s.kl; x = q[:, 0]-s.legc(y); z = q[:, 2]-s.lz(y)*k; rx, rz = s.lx(y)*k, s.lr(y)*k; m = (np.sqrt((x/rx)**2+(z/rz)**2)-1)*np.minimum(rx, rz); return smax(m, (y-1.0)*s.h, .02)
    def _leg(s):
        g = A(LEG)[::-1]; s.lx, s.lr = (PchipInterpolator(g[:, 0], g[:, i]) for i in (1, 2)); c = A(LEGC)[::-1]; s.lz = PchipInterpolator(c[:, 0], c[:, 1]); h, k = s.h, s.kl; ph = np.linspace(0, 360, 73); yy = np.concatenate([np.linspace(0, .16, 25)[:-1], np.linspace(.16, 1.06, 91)]); s.yy = yy; P = np.zeros((len(yy), 73, 3)); f = D2(ph); sn, cs = np.sin(f), np.cos(f)
        U_ = lambda p: smin(s.torso(p, False), s.legsdf(p), .035)
        for j, y in enumerate(yy):
            xc = s.legc(y); zc = s.lz(y)*k; rx, rz = s.lx(y)*k, s.lr(y)*k; q = np.stack([xc+rx*sn, 0*sn+y*h, zc+rz*cs], -1)
            if y > .78:
                xi = xc*np.interp(y, [.86, .96], [1, .55]); zi = zc*np.interp(y, [.86, .96], [1, 0]); d = np.stack([rx*sn, 0*sn, rz*cs], -1); d = unit(d); o = np.tile([xi, y*h, zi], (73, 1)); r = ray(U_, o, d, t1=.30); lim = np.where(d[:, 0] < -1e-3, (xi-.0004)/np.maximum(-d[:, 0], 1e-3), 9); w = ss(.78, .86, y); q2 = o+d*np.minimum(r, lim)[:, None]; q = q*(1-w)+q2*w; q[:, 0] = np.maximum(q[:, 0], .0004)
            if y < .16: q = q*(ss(.075, .16, y))+s.shoe(ph, y)*(1-ss(.075, .16, y))
            P[j] = q
        s.lg = Surf(P, closed=True, out=(s.J['legL'][0], .5*h, 0)); s.lgv = np.linspace(0, 1, len(yy))
    def shoe(s, ph, y):                  # 足の形: 高さごとの輪郭
        f = D2(ph); k = s.h*(.97 if s.f else 1.04 if s.kind == 'C' else 1.); zf = np.interp(y, [0, .012, .030, .042, .055, .072, .092, .118, .16], [.158, .166, .163, .146, .118, .086, .058, .040, .030])*k; zb = np.interp(y, [0, .02, .05, .08, .11, .16], [-.070, -.073, -.074, -.066, -.056, -.052])*k; w = np.interp(y, [0, .015, .04, .06, .085, .12, .16], [.040, .0435, .0435, .040, .035, .0315, .031])*k*(.90 if s.f else 1.14 if s.kind == 'C' else 1.)
        c, sn = np.cos(f), np.sin(f); zm, L = (zf+zb)/2, (zf-zb)/2; z = zm+L*np.sign(c)*np.abs(c)**.92; u = (z/k); wid = w*(1-.16*np.exp(-((u-.030)/.040)**2)*ss(.09, .02, y))*(1-.10*np.exp(-((u+.055)/.03)**2)); x = wid*np.sign(sn)*np.abs(sn)**.86; to = np.interp(z, [0, .16], [0, .010])*ss(.10, .0, y); x = x+to-.006*ss(.07, .17, u)*ss(.10, .0, y); return np.stack([s.J['footL'][0]+.003+x+.030*(z-0)*ss(.12, 0, y), 0*x+y*s.h, z], -1)
    def G(s, ph, y, l=0.): return s.lg(A(ph)/360, np.interp(A(y), s.yy, s.lgv), l)
    # ---- 重み ----
    def under(s, p):                     # 服の点から、その真下の体の面へおりる
        p = A(p).copy(); e = .0015
        for _ in range(2): d = s.torso(p); g = np.stack([s.torso(p+v)-s.torso(p-v) for v in np.eye(3)*e], 1); p = p-g/np.maximum(np.linalg.norm(g, axis=1, keepdims=True), 1e-9)*np.clip(d, -.01, .05)[:, None]
        return p
    def wt(s, p):                        # 胴まわり。重ね着がずれて内側が突きでないよう、何枚目の服でも、真下の体の点で重みを決める(肩のさかいは、上着の厚み 1cm を見こんだ値)
        p = s.under(p)
        h = s.h; W = np.zeros((len(p), NB)); y = p[:, 1]/h; x = np.abs(p[:, 0]); L = p[:, 0] > 0; c1, c2 = ss(.995, 1.115, y), ss(1.125, 1.255, y); rn = np.hypot(p[:, 0], p[:, 2]+.02); c3 = ss(1.385, 1.455, y)*ss(s.nr*2.7, s.nr*1.45, rn); hd = s.J['head'][1]; c4 = ss(hd-.012, hd+.030, p[:, 1])*c3; r = np.ones(len(p))
        q = mirx(p)-s.S0; t = q @ s.ad; d = np.linalg.norm(q-t[:, None]*s.ad, axis=1); k = s.b**.7; am = ss(-.050, .052, t)*ss(.112*k-.010, .066*k-.010, d)*ss(1.15, 1.27, y); cl = (1-am)*ss(.040*s.b, .125*s.b, x)*ss(1.24, 1.37, y)*.75*(1-c3)
        lg = ss(.955, .845, y); 
        for m, sd in ((L, 'L'), (~L, 'R')): W[m, IX['arm'+sd]] = am[m]; W[m, IX['clav'+sd]] = cl[m]
        lr = ss(-.022, .022, p[:, 0]); W[:, IX['legL']] = lg*lr; W[:, IX['legR']] = lg*(1-lr); r = 1-am-cl-lg*(y < .97); W[:, IX['head']] = r*c4; W[:, IX['neck']] = r*(c3-c4); r = r*(1-c3); W[:, IX['chest']] = r*c2; W[:, IX['spine']] = r*c1*(1-c2); W[:, IX['hips']] = r*(1-c1); return top4_(W)
    def wa(s, t, side=1, hand=True):            # 腕: 道のり t だけで決める
        t = A(t).ravel(); W = np.zeros((len(t), NB)); k = 'L' if side > 0 else 'R'; a = ss(-.105, .110, t); f = ss(.526-.075, .526+.075, t); n = ss(.965, 1.035, t) if hand else 0*t; W[:, IX['chest']] = (1-a)*.25; W[:, IX['clav'+k]] = (1-a)*.75; W[:, IX['arm'+k]] = a*(1-f); W[:, IX['fore'+k]] = f*(1-n); W[:, IX['hand'+k]] = f*n; return top4_(W)
    def armt(s, p): q = mirx(p)-s.S0; return (q @ s.ad)/s.L
    def wl(s, p, skirt=0.):                 # 脚
        h = s.h; W = np.zeros((len(p), NB)); y = p[:, 1]/h; L = ss(-.012, .012, p[:, 0]); hp = ss(.845, .965, y-.10*np.clip((np.abs(p[:, 0])-.09), -.05, .05)); kn = ss(.51+.052, .51-.052, y); fy = s.J['footL'][1]/h; ft = ss(fy+.030, fy-.022, y); tz = s.J['toeL'][2]; toe = ft*ss(tz-.018, tz+.022, p[:, 2])*ss(.10, .07, y); c1 = ss(.995, 1.115, y); W[:, IX['hips']] = hp*(1-c1); W[:, IX['spine']] = hp*c1; r = 1-hp
        for k, sd in ((L, 'L'), (1-L, 'R')): W[:, IX['leg'+sd]] = r*(1-kn)*k; W[:, IX['shin'+sd]] = r*kn*(1-ft)*k; W[:, IX['foot'+sd]] = r*kn*(ft-toe)*k; W[:, IX['toe'+sd]] = r*kn*toe*k
        return top4_(W)
    long = False                          # 長いすその服: 揺れる骨の二つ目を、ももの途中でなく、ひざに置く(座ると、ひざで折れて下へ垂れる)
    def wk(s, p, k=1.):                   # すそ(揺れる骨)
        W = np.zeros((len(p), NB)); h = s.h; a = np.arctan2(p[:, 0], p[:, 2]); t = np.clip((.985*h-p[:, 1])/(.55*h), 0, 1)*k; cs, sn = np.cos(a), np.sin(a); w = dict(F=np.maximum(cs, 0)**2, B=np.maximum(-cs, 0)**2, L=np.maximum(sn, 0)**2, R=np.maximum(-sn, 0)**2); up, lo = ss(0, .42, t), ss(.600, .425, p[:, 1]/h) if s.long else np.clip((t-.42)/.45, 0, 1)
        for q in w: W[:, IX['sk'+q+'1']] = w[q]*up*(1-lo); W[:, IX['sk'+q+'2']] = w[q]*up*lo
        y = p[:, 1]/h; c1, c2 = ss(.995, 1.115, y), ss(1.125, 1.255, y); r = 1-W.sum(1); W[:, IX['chest']] = r*c2; W[:, IX['spine']] = r*c1*(1-c2); W[:, IX['hips']] = r*(1-c1); return top4_(W)
    def wc(s, p, u=None, t=None):             # 外套: u=-1(右)〜1(左) t=0(肩)〜1(すそ)
        W = np.zeros((len(p), NB)); Y0, Y1 = 1.40*s.h, .42*s.h; t = np.clip((Y0-p[:, 1])/(Y0-Y1), 0, 1) if t is None else np.clip(A(t).ravel(), 0, 1); u = np.clip(p[:, 0]/(.24*s.b), -1, 1) if u is None else A(u).ravel(); cu = np.stack([np.maximum(0, -u), 1-np.abs(u), np.maximum(0, u)], 1); q = t*3; lv = np.stack([np.maximum(0, 1-np.abs(q-m)) for m in range(4)], 1); W[:, IX['chest']] = lv[:, 0]
        for c, n in enumerate(('cpR', 'cpM', 'cpL')):
            for m in range(3): W[:, IX[n+str(m+1)]] += cu[:, c]*lv[:, m+1]
        return top4_(W)
    def rigid(s, bone): return lambda p: (np.tile(np.uint8([IX[bone], 0, 0, 0]), (len(p), 1)), np.tile(np.uint8([255, 0, 0, 0]), (len(p), 1)))
    # ---- 手 ---- 指を一本ずつ。al=手首からの長さ z=親指側 n=手のひら側
    def handsdf(s, off=0., grip=0.):
        q = .92*s.h*s.ka**.45*(1.06 if s.kind == 'C' else 1.); D, Z, N, o = s.ad, A((0, 0, 1.)), A(s.B.gN), s.W; s.hq = q; P = lambda al, z, n: o+(D*al+Z*z+N*n)*q; fs = []
        for z, L, c, r in ((.0275, .93, .0, .0084), (.0093, 1.02, 4, .0086), (-.0090, .96, 9, .0083), (-.0262, .78, 16, .0074)):
            a = P(.080+.004*(z > -.02), z, .000); ang = 12+c+grip; F = []
            for l, da, r1 in ((.041, 0, r*.93), (.0265, 30+c*.6+grip, r*.84), (.0215, 24+grip*.6, r*.66)): ang += da; d = D*np.cos(D2(ang))+N*np.sin(D2(ang))+Z*(z*1.2); b = a+d*l*L*q; F.append((a, b, r*q, r1*q)); a = b; r = r1
            fs.append(F)
        th = [(P(.018, .022, .004), P(.048, .042, .016), .0135*q, .0112*q), (P(.048, .042, .016), P(.076, .049, .029), .0108*q, .0092*q), (P(.076, .049, .029), P(.098, .046, .040), .0092*q, .0068*q)]
        R = np.stack([D, Z, N], 1); c0 = P(.046, .0005, .001); hh = A((.043, .0385, .0125))*q; rr = .0118*q
        def f(p):
            x = (p-c0) @ R; w = 1-.17*np.clip(-x[:, 0]/(.043*q), 0, 1); x = x/np.c_[np.ones(len(x)), w, np.ones(len(x))]; x[:, 2] = x[:, 2]+.10*q*(x[:, 1]/q)**2*30*.03; e = np.abs(x)-(hh-rr); palm = np.linalg.norm(np.maximum(e, 0), axis=1)+np.minimum(e.max(1), 0)-rr; palm = smin(palm, cap(p, o-D*.03*q, P(.02, 0, 0), .0215*q, .0225*q)*1.0, .016*q); out = palm
            fg = None
            for F in fs:
                d = np.minimum.reduce([cap(p, *k) for k in F]); fg = d if fg is None else np.minimum(fg, d); out = np.minimum(out, smin(palm, d, .011*q))
            t = np.minimum.reduce([cap(p, *k) for k in th]); out = np.minimum(out, smin(palm, t, .016*q)); return out-off
        return f, P
    def hand(s, off=0., tris=760, grip=0.):
        from skimage.measure import marching_cubes; import fast_simplification as FS
        f, P = s.handsdf(off, grip); st = .0030*s.hq/.92; c = P(.07, .008, .012); g = [np.arange(c[i]-.115*s.hq, c[i]+.115*s.hq, st) for i in range(3)]; X = np.stack(np.meshgrid(*g, indexing='ij'), -1); V = f(X.reshape(-1, 3)).reshape(X.shape[:3]); cut = (X-s.W) @ s.ad+.006; V = np.maximum(V, -cut); v, t, _, _ = marching_cubes(np.pad(V, 1, constant_values=1.), 0.); v = (v-1)*st+A([q[0] for q in g]); t = t[:, ::-1]; v, t = FS.simplify(v.astype(np.float32), t.astype(np.int32), target_count=tris, agg=3); v = v.astype(float)
        for _ in range(2): n = unit(gradf(f, v)); v = v-n*np.clip(f(v), -st, st)[:, None]*((v-s.W) @ s.ad > -.004)[:, None]
        n = unit(gradf(f, v)); k = (v[t].mean(1)-s.W) @ s.ad > -.0045; t = t[k]; fn = fnorm(v, t); t = t if (fn*n[t[:, 0]]).sum() > 0 else t[:, ::-1]; u, inv = np.unique(t, return_inverse=True); v, n, t = v[u], n[u], inv.reshape(-1, 3); al = ((v-s.W) @ s.ad)/s.hq; zz = v[:, 2]-s.W[2]; nn = ((v-s.W) @ A(s.B.gN))/s.hq; th = (zz/s.hq > .031+.0*al) & (al < .11) & (nn > .004); fi = ss(.072, .098, al)*np.where(th, .0, 1.); W = np.zeros((len(v), NB)); a = ss(-.05, .03, al*s.hq/.17); W[:, IX['fingL']] = fi; W[:, IX['handL']] = (1-fi)*(.35+.65*ss(-.02, .02, al)); W[:, IX['foreL']] = 1-W.sum(1); return v, t, n, top4_(W)
def gradf(f, p, e=.0006): return np.stack([f(p+d)-f(p-d) for d in np.eye(3)*e], 1)
def top4_(W):
    from sdf import top4
    return top4(W)
