"""顔の型(9種 × 耳)と、陰影・線の絵、表情の素の書き出し → assets/models/people/face_*.bin
   陰影の絵: R 線(0.5より下=墨 上=光る点) / G 赤み(ほほ・くちびる) / B 同じ側から光が当たるときの境目 / A 反対側から当たるときの境目"""
import sys, os, json, gzip
import numpy as np
import sdf as SD, face as FC
from face import Head, Eye, Rig, A, ss, g1, crv, grad, GIRL_EYE, BOY_EYE, STYLE, BASE
from arch_ray import Rays
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../assets/models/people')
X0, X1, Y0, Y1, TW, TH = -.002, .086, -.118, .074, 256, 512
eye = lambda b, **k: {**b, **k}; SM = FC.SHIFT_M
def wk(d): w = dict(BASE['wk']); w.update(d); return sorted(w.items())
def sty(**k): return {**STYLE, **k}
brow = lambda pts, th: dict(pts=pts, th=th)
SKINS = {}
TYPES = dict(
    girl=dict(head=dict(nin=.0302, neck=.0355), eye=GIRL_EYE, st=STYLE, lip=.55),
    lady=dict(head=dict(nin=.0302, neck=.0365, U=.0895, tip=.0940, nk=1.04, mouth=dict(BASE['mouth'], w=.0146, up=.0025, lo=.0029), wk=wk({0: .738, .1: .735, .2: .728, .3: .716, .4: .696, .5: .660, .6: .600, .65: .562, .7: .517, .75: .472})),
              eye=eye(GIRL_EYE, c=(.0391, -.0105), w=.0194, up=[(-1, -4.4), (-.95, -1.8), (-.85, 2.2), (-.66, 7.2), (-.38, 10.8), (-.05, 12.3), (.28, 12.0), (.58, 10.2), (.8, 7.6), (.93, 5.4), (1, 3.6)], lo=[(-1, -4.4), (-.9, -6.4), (-.65, -9.0), (-.3, -11.0), (.05, -12.0), (.4, -11.6), (.68, -9.0), (.86, -4.8), (.96, .4), (1, 3.6)], ir=(.0122, .0142), shut=-.0066),
              st=sty(lash=(1.2, 3.4, 4.7), wing=(1.27, 4.4), spikes=((.66, 5.6, 1.9, .55), (.84, 7.0, 2.4, .62), (.98, 6.8, 3.6, .60)), brow=brow([(.0150, .0166), (.026, .0200), (.040, .0224), (.053, .0200), (.0650, .0130)], [1.0, 2.9, 3.5, 2.0, .15])), lip=1.),
    boy=dict(head=dict(neck=.0425, U=.0885, tip=.0945, sag='M', shift=SM, mouth=dict(BASE['mouth'], w=.0148, up=.0013, lo=.0018), wk=wk({0: .745, .1: .741, .2: .734, .3: .722, .4: .704, .5: .672, .6: .620, .65: .586, .7: .546, .75: .500, .8: .446, .85: .384, .9: .312, .95: .230, 1.: .140}), ridge=(.0170, .0012)),
             eye=BOY_EYE, st=sty(lash=(1.0, 2.9, 3.6), wing=(1.16, 3.8), spikes=((.84, 3.2, 1.7, .8),), lo=(.35, .8), brow=brow([(.0130, .0092), (.026, .0140), (.041, .0170), (.054, .0150), (.0645, .0092)], [1.8, 4.6, 4.9, 2.9, .2])), lip=0.),
    prince=dict(head=dict(neck=.0415, U=.0910, tip=.0950, sag='M', shift=SM, nk=1.05, mouth=dict(BASE['mouth'], w=.0150, up=.0014, lo=.0019), wk=wk({0: .728, .1: .723, .2: .715, .3: .702, .4: .682, .5: .648, .6: .594, .65: .560, .7: .518, .75: .472, .8: .420, .85: .360, .9: .292, .95: .214, 1.: .128}), ridge=(.0165, .0014)),
                eye=eye(BOY_EYE, c=(.0385, -.0100), w=.0192, up=[(-1, -3.8), (-.94, -1.4), (-.82, 1.6), (-.6, 4.8), (-.25, 7.2), (.1, 8.0), (.45, 7.6), (.72, 6.4), (.9, 5.0), (1, 3.8)], lo=[(-1, -3.8), (-.88, -5.6), (-.6, -7.6), (-.2, -9.0), (.2, -9.3), (.55, -7.8), (.8, -4.0), (.94, .6), (1, 3.8)], ir=(.0108, .0116), shut=-.0048, hap=.0044),
                st=sty(lash=(.9, 2.7, 3.6), wing=(1.20, 4.4), spikes=((.88, 3.2, 2.0, .8),), lo=(.35, .85), brow=brow([(.0130, .0096), (.027, .0142), (.042, .0172), (.055, .0152), (.0660, .0088)], [1.4, 3.8, 4.2, 2.4, .2])), lip=.12),
    big=dict(head=dict(nin=.0505, neck=.0560, U=.0965, tip=.0960, sag='M', shift=SM, nk=1.18, nkw=1.25, ala=(.0092, -.0455, .0044, .0024), mouth=dict(BASE['mouth'], w=.0180, up=.0012, lo=.0017, chin=.0020), wk=wk({0: .745, .1: .742, .2: .738, .3: .734, .4: .730, .5: .700, .6: .655, .65: .625, .7: .588, .75: .540, .8: .480, .85: .405, .9: .318, .95: .220, 1.: .120}), jr=.018, ridge=(.0140, .0030), cheek=(.044, -.030, .017, .0022)),
             eye=eye(BOY_EYE, c=(.0374, -.0080), w=.0168, up=[(-1, -2.4), (-.94, -.7), (-.8, 1.7), (-.55, 4.2), (-.2, 5.7), (.15, 6.0), (.5, 5.2), (.78, 3.6), (.93, 2.0), (1, .6)], lo=[(-1, -2.4), (-.86, -4.0), (-.55, -5.5), (-.1, -6.5), (.3, -6.3), (.6, -5.1), (.84, -2.8), (.95, -.8), (1, .6)], ir=(.0088, .0094), shut=-.0032, hap=.0034),
             st=sty(lash=(.7, 1.8, 2.3), wing=(1.10, 1.0), spikes=(), lo=(.30, .55), brow=brow([(.0120, .0046), (.024, .0096), (.039, .0130), (.052, .0112), (.0630, .0050)], [3.0, 7.0, 7.0, 4.4, .5])), lip=0., wr=.35, stubble=.0),
    kid=dict(head=dict(nin=.0262, neck=.0330, U=.0785, tip=.0905, nk=.80, mouth=dict(BASE['mouth'], w=.0125, k=.60), wk=wk({0: .895, .1: .900, .2: .900, .3: .890, .4: .872, .5: .806, .6: .712, .65: .655, .7: .590, .8: .435, .9: .250, .95: .155}), cheek=(.040, -.044, .020, .0022)),
             eye=eye(GIRL_EYE, c=(.0398, -.0145), w=.0194, up=[(-1, -4.0), (-.95, -.6), (-.85, 4.8), (-.68, 10.4), (-.42, 14.4), (-.1, 16.2), (.2, 16.0), (.5, 14.0), (.75, 10.0), (.9, 5.8), (1, 1.6)], lo=[(-1, -4.0), (-.9, -7.2), (-.65, -11.0), (-.3, -13.6), (.05, -14.8), (.4, -14.6), (.68, -12.2), (.86, -7.6), (.96, -2.4), (1, 1.6)], ir=(.0136, .0166)),
             st=sty(lash=(1.0, 2.9, 3.8), wing=(1.12, 2.8), spikes=((.66, 3.2, .8, .8), (.88, 4.0, 1.4, .9)), brow=brow([(.0165, .0190), (.028, .0214), (.040, .0222), (.050, .0202), (.0585, .0160)], [1.2, 3.0, 3.4, 2.0, .2])), lip=.2),
    oldm=dict(head=dict(neck=.0420, U=.0950, tip=.0955, sag='M', shift=SM, nk=1.20, nkw=1.22, ala=(.0092, -.0455, .0044, .0026), mouth=dict(BASE['mouth'], w=.0170, up=.0006, lo=.0010), wk=wk({0: .728, .1: .722, .2: .714, .3: .704, .4: .698, .5: .660, .6: .606, .65: .570, .7: .528, .75: .480, .8: .425, .85: .360, .9: .285, .95: .200, 1.: .110}), ridge=(.0140, .0026), cheek=(.044, -.028, .015, .0026)),
              eye=eye(BOY_EYE, c=(.0374, -.0085), w=.0170, up=[(-1, -2.8), (-.94, -1.2), (-.78, 1.0), (-.5, 3.4), (-.15, 4.8), (.2, 5.0), (.55, 3.8), (.8, 1.8), (.93, .0), (1, -1.4)], lo=[(-1, -2.8), (-.86, -4.2), (-.55, -5.6), (-.1, -6.4), (.3, -6.4), (.6, -5.6), (.84, -4.0), (.95, -2.4), (1, -1.4)], ir=(.0086, .0090), shut=-.0030, hap=.0032),
              st=sty(lash=(.5, 1.4, 1.8), wing=(1.10, -1.6), spikes=(), lo=(.25, .45), brow=brow([(.0125, .0066), (.0245, .0114), (.0395, .0140), (.0525, .0106), (.0640, .0026)], [3.4, 7.0, 7.4, 5.4, 1.0])), lip=0., wr=1.),
    oldf=dict(head=dict(nin=.0302, neck=.0350, U=.0890, tip=.0940, nk=1.08, mouth=dict(BASE['mouth'], w=.0145, up=.0010, lo=.0014), wk=wk({.4: .752, .5: .704, .6: .640, .7: .552})),
              eye=eye(GIRL_EYE, c=(.0387, -.0105), w=.0178, up=[(-1, -3.4), (-.94, -1.0), (-.80, 2.0), (-.52, 5.2), (-.15, 7.0), (.2, 7.2), (.55, 5.8), (.8, 3.4), (.93, 1.2), (1, -.6)], lo=[(-1, -3.4), (-.88, -5.0), (-.6, -6.8), (-.2, -7.8), (.2, -8.0), (.55, -7.2), (.82, -5.0), (.94, -2.6), (1, -.6)], ir=(.0098, .0108), shut=-.0040, hap=.0040),
              st=sty(lash=(.7, 1.8, 2.5), wing=(1.13, .4), spikes=(), lo=(.3, .5), brow=brow([(.0145, .0140), (.0255, .0172), (.0385, .0184), (.0505, .0156), (.0605, .0096)], [1.0, 2.7, 3.0, 1.7, .2])), lip=.35, wr=.8),
)
# big は大柄(体型C)用で、首が太い。man は同じ顔を、中肉(体型A)の首に合わせて、えらを少しけずった物
TYPES['man'] = dict(TYPES['big'], head=dict(TYPES['big']['head'], nin=.0364, neck=.0440, nk2=.016, wk=wk({0: .745, .1: .740, .2: .733, .3: .722, .4: .716, .5: .680, .6: .628, .65: .594, .7: .552, .75: .502, .8: .442, .85: .372, .9: .292, .95: .202, 1.: .110})))
def headof(k):                    # 顔の型の頭。目の高さは目の側に合わせる
    T = TYPES[k]; c = T['eye']['c']; return Head(**{**T['head'], 'ey': c[1], 'sock': (c[0], c[1])+BASE['sock'][2:]})
MORPHS = [('blink', dict(o=0.)), ('happy', dict(o=0., hap=1.)), ('wide', dict(o=1.35)), ('lr', dict(lr=1.)), ('tilt', dict(tl=1.)), ('bh', dict(bh=.004)), ('ba', dict(ba=.30)), ('bc', dict(bc=.003)), ('bi', dict(bi=-.004)), ('oU', dict(oU=.002)), ('oL', dict(oL=.010)), ('jaw', dict(jaw=.008)), ('wsN', dict(ws=.62)), ('wsW', dict(ws=1.30)), ('cl', dict(cl=.0024)), ('pk', dict(pk=.0030)), ('ck', dict(ck=1.))]

# ---- 耳 ----
def ear(kind, H):
    S = SD; w = float(FC.hit(H.base, A((0, -.012, -.014)), A([[1., 0, 0]]))[0, 0]); c = A((w-.0080, -.012, -.014)); R = S.rotm([0, 1, 0], 24) @ S.rotm([1, 0, 0], -10)
    if kind == 'h':
        E = S.ell(c+A((.0050, .002, -.003)), (.0068, .0285, .0165), R); scoop = S.ell(c+A((.0125, .004, -.001)), (.0070, .0205, .0100), R); con = S.ell(c+A((.0095, -.005, .003)), (.0085, .0100, .0068), R); rim = E; b = S.D(.0022, rim, scoop, con); lobe = S.ball(c+A((.0045, -.0235, .003)), .0062); b = S.U(.004, b, lobe); lo, hi = c+A((-.012, -.036, -.026)), c+A((.022, .036, .022)); n = 560
    else:                          # とがった耳: 後ろ斜め上へ
        d = A((.64, .36, -.68)); d = d/np.linalg.norm(d); L = kind == 'e' and .086 or .060; p0 = c+A((-.004, -.002, .004)); pts = [p0+d*L*t+A((0, .010*t*t, 0)) for t in np.linspace(0, 1, 7)]; n_ = np.cross(d, [0, 1, 0]); n_ /= np.linalg.norm(n_); up = np.cross(n_, d); wd = [.0165, .0185, .0170, .0140, .0100, .0056, .0014]
        parts = [S.ell(p, (max(r*.92, .002)+.004, r, .0040+.0010*(1-i/6)), np.stack([d, up, n_], 1)) for i, (p, r) in enumerate(zip(pts, wd))]; b = S.U(.010, *parts); sc = [S.ell(p-n_*(.0042) if n_[0] < 0 else p+n_*.0042, (max(r*.80, .002)+.004, r*.60, .0034), np.stack([d, up, n_], 1)) for i, (p, r) in enumerate(zip(pts[:-1], wd))]; b = S.D(.0018, b, S.U(.006, *sc)); q = np.array(pts); lo, hi = q.min(0)-.024, q.max(0)+.024; n = 620
    v, f, nn = S.mesh(b, lo, hi, .0014, n); return v.astype(float), f, nn.astype(float)

def tex(R, T):
    H, E = R.H, R.E; X = X0+(np.arange(TW)+.5)/TW*(X1-X0); Y = Y0+(np.arange(TH)+.5)/TH*(Y1-Y0); xx, yy = np.meshgrid(X, Y); x, y = np.abs(xx).ravel(), yy.ravel(); z = R.zs(x, y); M = H.P['mouth']; mw = M['w']
    P = np.c_[x, y, z]; q = P.copy(); q[:, 2] = z-H.relief(x, y)*ss(.015, .045, z); N = grad(H.base, q, .0035); N = N*A((1, .45, 1)); N /= np.linalg.norm(N, axis=1, keepdims=True)
    # 鼻の影
    gx, gy = np.linspace(-.017, .017, 41), np.linspace(-.056, .012, 80); g = np.stack(np.meshgrid(gx, gy), -1).reshape(-1, 2); nv = np.c_[g, R.zs(g[:, 0], g[:, 1])]; ray = Rays(nv, FC.quads(40, 79)); el = np.radians(24); thr = []; area = (x < .062) & (y > -.092) & (y < .006); ph = np.radians(np.arange(0, 181, 5.)); Nn = grad(H.all, P, .0012)
    for sg in (1, -1):
        lit = np.zeros((len(ph), len(x)), np.float32)
        for i, a in enumerate(ph):
            L = A((np.sin(a)*np.cos(el)*sg, np.sin(el), np.cos(a)*np.cos(el))); v = ss(-.10, .10, N @ L)
            if 0 < i < 20: t, h = ray.cast(P[area]+Nn[area]*.0014+L*.0006, np.broadcast_to(L, (area.sum(), 3)), .09); v[area] *= h < 0
            lit[i] = v
        lit = np.minimum.accumulate(lit, 0); thr.append(lit.mean(0).reshape(TH, TW))
    from scipy.ndimage import gaussian_filter as gf
    B, Af = [gf(t, (2.2, 2.2)) for t in thr]
    # 線
    ax = np.abs(xx); yy_ = yy; ink = np.zeros_like(xx); hl = np.zeros_like(xx); line = lambda d, w, soft=.00028: 1-ss(w-soft, w+soft, d)
    my = H.mline(ax.ravel()).reshape(ax.shape); u = ax/mw; dm = np.abs(yy_-my); wd = .00052+.00042*ss(.70, 1., u)+.00016*(1-ss(0, .25, u)); ink = np.maximum(ink, line(dm, wd)*(1-ss(1.0, 1.05, u))*(.70+.25*ss(.6, 1., u))); ink = np.maximum(ink, np.exp(-((ax-mw*1.03)/.0011)**2-((yy_-H.mline(A([mw]))[0])/.0010)**2)*.55)
    lo_y = M['y']-M['lo']*2.2-.0052; ink = np.maximum(ink, .42*np.exp(-((yy_-lo_y+.0006*(ax/.006)**2)/.00085)**2)*(1-ss(.0030, .0085, ax)))
    ny = H.P['ey']-.401*H.P['U']; k = T.get('nosek', 1.); ink = np.maximum(ink, .62*k*np.exp(-((yy_-ny-.0005*(ax/.003)**2)/.00075)**2)*(1-ss(.0010, .0046, ax))); a_ = H.P['ala']
    if a_[3] > .002: ink = np.maximum(ink, .60*np.exp(-((np.hypot((ax-a_[0]+.0004)/1., (yy_-a_[1])/1.1)-a_[2]*1.05)/.0006)**2)*(ax > a_[0])*ss(-.0405, -.0445, yy_))
    hl = np.maximum(hl, .75*np.exp(-(np.hypot(ax/.0017, (yy_-ny-.0077)/.0021))**4)); lip = T.get('lip', 0)
    if lip: hl = np.maximum(hl, .55*lip*np.exp(-((ax-.0035)/.0032)**2-((yy_-M['y']+.0042)/.00075)**2))
    # 二重まぶた
    c, w = E.c, E.w; uu = (ax-c[0])/w; top = c[1]+E.upper(uu); cy = top+T.get('fold', .0062)+.0006*uu+.0010*np.maximum(0, uu-.5); cr = line(np.abs(yy_-cy), .00030+.00030*ss(-.5, .5, uu))*ss(-.80, -.35, uu)*(1-ss(.86, 1.12, uu)); ink = np.maximum(ink, cr*.78)
    # しわ
    wr = T.get('wr', 0)
    if wr:
        s1 = np.exp(-(((ax-.0165)-(-.040-yy_)*.62)/.0007)**2)*ss(-.076, -.060, yy_)*ss(-.040, -.050, yy_); lowy = c[1]+E.lower(np.clip(uu, -1, 1))-.0048-.0012*(1-uu**2); s2 = np.exp(-((yy_-lowy)/.0006)**2)*ss(-1.02, -.5, uu)*(1-ss(.35, .95, uu)); s3 = sum(np.exp(-((yy_-h0-.0025*np.cos(ax*55))/.0006)**2)*(1-ss(.016+.01*i, .034+.006*i, ax)) for i, h0 in enumerate((.040, .048, .056))); s4 = np.exp(-((ax-.0052-.0010*np.cos((yy_-.012)*400))/.0006)**2)*ss(.006, .010, yy_)*(1-ss(.016, .021, yy_)); crow = sum(np.exp(-((yy_-(c[1]+.001+j*.0036)-(ax-c[0]-w*1.22)*(.10+.32*j))/.0005)**2)*ss(1.24, 1.34, uu)*(1-ss(1.48, 1.62, uu)) for j in (-1, 0, 1)); ink = np.maximum(ink, wr*np.clip(s1*.62+s2*.42+s3*.36*(wr > .5)+s4*.40+crow*.40*(wr > .5), 0, .8))
    red = np.exp(-((ax-.0450)/.0135)**2-((yy_+.0400)/.0085)**2)*.5
    if lip: inl = np.clip(1-ss(0, .0009, np.maximum(yy_-(my+.0044*(1-u**2.0)*np.where(u < 1, 1, 0)+.0004*np.cos(u*6)), (my-.0062*np.sqrt(np.clip(1-u*u, 0, 1)))-yy_)), 0, 1)*(1-ss(.93, 1.0, u)); red = np.where(yy_ < -.050, np.maximum(red*(1-inl), .0)+inl*.5*lip+(.5*(inl > .02)), red)
    r = np.clip(.5-ink*.5+hl*.5*(1-ink), 0, 1); return np.clip(np.stack([r, red, B, Af], -1)*255+.5, 0, 255).astype(np.uint8)

def onormals(P, F, n, group):                # 輪郭線をふくらませる向き(同じ場所の頂点でそろえる)
    fn = np.cross(P[F[:, 1]]-P[F[:, 0]], P[F[:, 2]]-P[F[:, 0]]); key = np.unique(np.round(P*20000).astype(np.int64), axis=0, return_inverse=True)[1].ravel(); acc = np.zeros((key.max()+1, 3)); [np.add.at(acc, key[F[:, i]], fn) for i in range(3)]; o = acc[key]; l = np.linalg.norm(o, axis=1, keepdims=True); return np.where(l > 1e-12, o/np.maximum(l, 1e-12), n)

LAY = dict(skin=0, eye=1, ink=2, brow=3, rim=4, mouth=5, teeth=6, tongue=7, lip=8, ear=9)
def build(name, earkind='h'):
    T = TYPES[name]; H = headof(name); E = Eye(**T['eye']); R = Rig(H, E, T['st']); F0 = R.faces(); P0 = R.pos(); lay = np.array([LAY[l] for l in R.lay]); a = np.array(R.a); n = len(P0); sk = len(R.P0)
    Nn = np.zeros((n, 3)); base = R.P0.copy(); fr = base[:, 2] > .02; base[fr, 2] -= H.relief(np.abs(base[fr, 0]), base[fr, 1])*ss(.015, .045, base[fr, 2]); Nn[:sk] = grad(H.all, R.P0, .003); Nn[sk:] = grad(H.all, P0[sk:], .003); uv = np.c_[np.abs(P0[:, 0]), P0[:, 1]]; side = (P0[:, 0] > 0).astype(float); col = np.ones((n, 3))*.5; wid = np.zeros(n)
    # 目: uv は目の中心から。r,g に上下のまぶたの高さ
    e = lay == LAY['eye']; u = (np.abs(P0[:, 0])-E.c[0])/E.w; uv[e, 0] -= E.c[0]; uv[e, 1] -= E.c[1]; col[e, 0] = (E.upper(u[e])+.02)/.04; col[e, 1] = (E.lower(u[e])+.02)/.04; col[e, 2] = side[e]
    o = np.isin(lay, [LAY['ink'], LAY['brow'], LAY['rim'], LAY['mouth'], LAY['tongue'], LAY['lip']]); uv[o, 0] = a[o]*.1; uv[o, 1] = 0
    # 輪郭線の太さ: 目と口のまわりは出さない
    P = R.P0; ax, y, z = np.abs(P[:, 0]), P[:, 1], P[:, 2]; ed = np.sqrt(((ax-E.c[0])/(E.w*1.35))**2+((y-E.c[1])/.026)**2); md = np.sqrt((ax/.026)**2+((y-H.P['mouth']['y'])/.013)**2); wid[:sk] = np.minimum(ss(.95, 1.35, ed), ss(.9, 1.4, md))*np.where(z > .02, 1, .8); wid[np.r_[R.iring, R.map[R.iring]]] = 0
    ao = np.ones(n); ao[:sk] = 1-.55*ss(-.075, -.105, P[:, 1])*ss(.062, .02, P[:, 2])*ss(-.09, -.02, P[:, 2])-.25*ss(-.085, -.105, P[:, 1])*ss(.08, .06, P[:, 2])*0
    ev, ef, en = ear(earkind, H); ne = len(ev); Fs = [F0]; Ps = [P0]; Ns = [Nn]; k = n; ein = np.exp(-(np.linalg.norm((ev-ev.mean(0))/A((.009, .02, .014)), axis=1))**2)
    for sg in (1, -1): Ps.append(ev*A((sg, 1, 1))); Ns.append(en*A((sg, 1, 1))); Fs.append((ef if sg > 0 else ef[:, ::-1])+k); k += ne
    Pn = np.concatenate(Ps); Fn = np.concatenate(Fs); Nn = np.concatenate(Ns); lay = np.r_[lay, np.full(2*ne, LAY['ear'])]; col = np.concatenate([col, np.tile(np.c_[ein, ein, ein], (2, 1))]); uv = np.concatenate([uv, np.zeros((2*ne, 2))]); wid = np.r_[wid, np.full(2*ne, .75)]; ear_ao = Rays(Pn, Fn).ao(Pn[n:], Nn[n:], dist=.03, rays=64, eps=.0008); ao = np.r_[ao, ear_ao]
    # 表情の素
    mor = []
    for nm, st in MORPHS:
        d = R.pos(st)-P0; q = np.where(np.abs(d).max(1) > 2e-6)[0]
        for tag, sel in ((('L', P0[q, 0] > 0), ('R', P0[q, 0] <= 0)) if nm in ('blink', 'happy') else (('', np.ones(len(q), bool)),)): mor.append((nm+tag, q[sel].astype(np.uint16), d[q[sel]]))
    On = onormals(Pn, Fn, Nn, None); On[lay == LAY['skin']] = np.concatenate([Nn[:sk]]); return dict(v=Pn, f=Fn, n=Nn, o=On, wid=wid, lay=lay, col=np.c_[col, ao], uv=uv, mor=mor, tex=tex(R, T), R=R, eye=dict(c=[float(x) for x in E.c], w=E.w, ir=E.k.get('ir', (.0118, .014)), sh=E.sh, m=[float(H.P['mouth']['y']), float(H.P['mouth']['w'])]))
def write(path, m):
    body = bytearray()
    def put(x): off = len(body); body.extend(np.ascontiguousarray(x).tobytes()); body.extend(b'\0'*(-len(body) % 4)); return off
    q8 = lambda x: np.round(np.clip(x, -1, 1)*127).astype(np.int8); n = len(m['v']); head = dict(v=n, i=int(m['f'].size), at=dict(pos=put(m['v'].astype(np.float32)), nrm=put(np.c_[q8(m['n']), np.zeros(n, np.int8)]), out=put(np.c_[q8(m['o']), q8(m['wid'])]), uv=put(np.round(m['uv']/.12*32767).astype(np.int16)), col=put(np.round(np.clip(m['col'], 0, 1)*255).astype(np.uint8)), lay=put(m['lay'].astype(np.uint8)), idx=put(m['f'].astype(np.uint16))), tex=[TW, TH, put(m['tex'])], box=[X0, X1, Y0, Y1], eye=m['eye'], mor=[])
    for nm, ix, d in m['mor']: s = float(np.abs(d).max()) if len(d) else 1.; head['mor'].append([nm, len(ix), put(ix), put(np.round(d/s*32767).astype(np.int16)), s])
    h = json.dumps(head, separators=(',', ':')).encode(); h += b' '*(-len(h) % 4); os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'wb') as fp: fp.write(gzip.compress(len(h).to_bytes(4, 'little')+h+bytes(body), 9, mtime=0))
    return os.path.getsize(path)
if __name__ == '__main__':
    import time
    for nm in (sys.argv[1:] or [f'{t}_{e}' for t in TYPES for e in ('h', 'e') if e == 'h' or t in ('girl', 'lady', 'prince', 'boy', 'oldm', 'oldf')]):
        t0 = time.time(); t, e = nm.split('_'); m = build(t, e); s = write(os.path.join(OUT, f'face_{nm}.bin'), m); print(nm, '点', len(m['v']), '面', len(m['f']), f'{s//1024}KB', f'{time.time()-t0:.1f}s', flush=True)
