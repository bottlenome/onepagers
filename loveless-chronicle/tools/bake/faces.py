"""顔の型(9種 × 耳)と、陰影・線の絵、表情の素の書き出し → assets/models/people/face_*.bin
   陰影の絵: R 線(0.5より下=墨 上=光る点) / G 赤み(ほほ・くちびる) / B 同じ側から光が当たるときの境目 / A 反対側から当たるときの境目"""
import sys, os, json, gzip
import numpy as np
import sdf as SD, face as FC
from face import Head, Eye, Rig, A, ss, g1, crv, grad, GIRL_EYE, BOY_EYE, STYLE, BASE
from arch_ray import Rays
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../assets/models/people')
X0, X1, Y0, Y1, TW, TH = -.002, .086, -.118, .074, 256, 512
scaleN = lambda k, base=BASE['nose']: [(y, d*k) for y, d in base]
def jaw(**d): w = dict(BASE['w']); w.update({float(k): v for k, v in d.pop('w', {}).items()}); return sorted(w.items(), reverse=True)
eye = lambda b, **k: {**b, **k}
def sty(**k): return {**STYLE, **k}
brow = lambda pts, th: dict(pts=pts, th=th)
SKINS = {}
TYPES = dict(
    girl=dict(head=dict(neck=.0355, w=jaw(w={'-.06': .0632, '-.075': .0530, '-.09': .0376, '-.10': .0250, '-.110': .0112})), eye=GIRL_EYE, st=STYLE, lip=.55),
    lady=dict(head=dict(neck=.0365, w=jaw(w={'.0': .0748, '-.02': .0734, '-.04': .0694, '-.06': .0610, '-.075': .0508, '-.09': .0364, '-.10': .0246, '-.110': .0130}), chin=(-.1110, .070, .66, .10), nose=scaleN(1.15), mouth=dict(BASE['mouth'], y=-.0625, w=.0172, up=.0019, lo=.0026)),
              eye=eye(GIRL_EYE, c=(.0375, -.0105), w=.0224, up=[(-1, -5.4), (-.94, -1.4), (-.80, 3.8), (-.52, 9.0), (-.15, 12.2), (.22, 13.0), (.55, 12.0), (.8, 9.2), (.93, 6.2), (1, 3.6)], lo=[(-1, -5.4), (-.88, -8.0), (-.6, -10.6), (-.2, -12.2), (.2, -12.4), (.55, -11.0), (.82, -6.6), (.94, -1.8), (1, 3.6)], ir=(.0128, .0148), shut=-.0072),
              st=sty(lash=(.9, 2.4, 3.7), wing=(1.24, 3.4), spikes=((.62, 2.8, .7), (.86, 3.8, 1.2)), brow=brow([(.0130, .0180), (.024, .0212), (.038, .0236), (.051, .0214), (.0625, .0150)], [2.4, 3.1, 2.9, 1.9, .4])), lip=1.),
    boy=dict(head=dict(neck=.0425, w=jaw(w={'.0': .0752, '-.02': .0738, '-.04': .0704, '-.06': .0640, '-.075': .0556, '-.09': .0424, '-.10': .0300, '-.110': .0165}), chin=(-.1125, .071, .62, .10), nose=scaleN(1.25), mouth=dict(BASE['mouth'], y=-.0630, w=.0170, up=.0011, lo=.0015), sock=(.0385, -.0085, .0225, .0170, .0052), ridge=(.0170, .0016)),
             eye=eye(BOY_EYE, c=(.0375, -.0105), w=.0220, up=[(-1, -4.2), (-.94, -.8), (-.80, 3.8), (-.52, 8.4), (-.15, 11.0), (.2, 11.6), (.55, 10.4), (.8, 7.6), (.93, 4.8), (1, 2.2)], lo=[(-1, -4.2), (-.86, -6.8), (-.55, -9.6), (-.1, -11.2), (.3, -11.2), (.6, -9.6), (.84, -5.6), (.95, -1.6), (1, 2.2)], ir=(.0126, .0142)),
             st=sty(lash=(.7, 2.3, 3.0), wing=(1.13, 2.6), spikes=((.80, 2.6, 1.3),), lo=(.35, .8), brow=brow([(.0115, .0118), (.024, .0162), (.039, .0192), (.052, .0176), (.0625, .0128)], [4.0, 4.6, 4.0, 2.6, .5])), lip=0.),
    prince=dict(head=dict(neck=.0415, w=jaw(w={'.0': .0738, '-.02': .0722, '-.04': .0682, '-.06': .0608, '-.075': .0518, '-.09': .0390, '-.10': .0284, '-.110': .0175}), chin=(-.1165, .071, .62, .10), nose=scaleN(1.4), mouth=dict(BASE['mouth'], y=-.0655, w=.0172, up=.0012, lo=.0017), sock=(.0385, -.0085, .0225, .0170, .0056), ridge=(.0165, .0018)),
                eye=eye(BOY_EYE, c=(.0372, -.0100), w=.0222, up=[(-1, -4.6), (-.94, -1.6), (-.80, 2.2), (-.52, 6.0), (-.15, 8.4), (.2, 9.2), (.55, 8.8), (.8, 7.2), (.93, 5.6), (1, 4.2)], lo=[(-1, -4.6), (-.86, -6.4), (-.55, -8.4), (-.1, -9.8), (.3, -9.6), (.6, -7.6), (.84, -3.2), (.95, 1.0), (1, 4.2)], ir=(.0121, .0130), shut=-.0052, hap=.0046),
                st=sty(lash=(.7, 2.2, 3.1), wing=(1.19, 2.0), spikes=((.86, 2.6, 1.6),), lo=(.35, .85), brow=brow([(.0120, .0122), (.025, .0164), (.040, .0196), (.053, .0180), (.0640, .0122)], [3.0, 3.6, 3.2, 2.0, .4])), lip=.12),
    big=dict(head=dict(neck=.0560, w=jaw(w={'.0': .0768, '-.02': .0760, '-.04': .0740, '-.06': .0700, '-.075': .0640, '-.09': .0532, '-.10': .0425, '-.110': .0290}), chin=(-.1205, .072, .56, .06), jr=.018, nose=scaleN(1.75), nw=[(.01, .0062), (-.02, .0060), (-.034, .0074), (-.0415, .0094), (-.047, .0098)], ala=(.0098, -.0435, .0046, .0024), mouth=dict(BASE['mouth'], y=-.0680, w=.0205, up=.0011, lo=.0016, chin=.0034), sock=(.0385, -.0055, .0230, .0165, .0074), ridge=(.0140, .0036), cheek=(.046, -.030, .017, .0030)),
             eye=eye(BOY_EYE, c=(.0370, -.0075), w=.0186, up=[(-1, -2.6), (-.94, -.8), (-.78, 1.8), (-.5, 4.6), (-.15, 6.2), (.2, 6.6), (.55, 5.8), (.8, 4.0), (.93, 2.2), (1, .6)], lo=[(-1, -2.6), (-.86, -4.2), (-.55, -5.8), (-.1, -6.8), (.3, -6.6), (.6, -5.4), (.84, -3.0), (.95, -.8), (1, .6)], ir=(.0092, .0098), shut=-.0032, hap=.0034),
             st=sty(lash=(.6, 1.7, 2.1), wing=(1.10, 1.0), spikes=(), lo=(.30, .55), brow=brow([(.0100, .0062), (.022, .0112), (.037, .0150), (.050, .0136), (.0610, .0080)], [5.4, 6.8, 6.2, 4.2, .9])), lip=0., wr=.35, stubble=.0),
    kid=dict(head=dict(neck=.0330, w=jaw(w={'.0': .0765, '-.02': .0762, '-.04': .0734, '-.06': .0656, '-.075': .0540, '-.09': .0352, '-.10': .0200, '-.110': .0080}), chin=(-.1010, .069, .70, .10), nose=scaleN(.75), mouth=dict(BASE['mouth'], y=-.0590, w=.0150), cheek=(.043, -.047, .020, .0040)),
             eye=eye(GIRL_EYE, c=(.0385, -.0145), w=.0218, up=[(-1, -4.6), (-.94, .4), (-.82, 6.6), (-.58, 13.0), (-.22, 16.8), (.15, 17.4), (.5, 15.6), (.78, 10.8), (.93, 5.2), (1, .4)], lo=[(-1, -4.6), (-.88, -8.6), (-.6, -12.4), (-.2, -14.8), (.2, -15.2), (.55, -14.0), (.82, -9.8), (.94, -5.2), (1, .4)], ir=(.0142, .0170)),
             st=sty(lash=(.8, 2.2, 3.0), wing=(1.12, 2.8), spikes=((.86, 2.8, 1.1),), brow=brow([(.0150, .0180), (.026, .0202), (.038, .0210), (.048, .0192), (.0570, .0155)], [2.6, 3.2, 2.9, 2.0, .5])), lip=.2),
    oldm=dict(head=dict(neck=.0420, w=jaw(w={'.02': .0745, '.0': .0738, '-.02': .0722, '-.04': .0688, '-.06': .0634, '-.075': .0560, '-.09': .0445, '-.10': .0340, '-.110': .0225}), chin=(-.1175, .071, .60, .08), nose=scaleN(1.9), nw=[(.01, .0060), (-.02, .0060), (-.034, .0076), (-.0415, .0096), (-.047, .0098)], ala=(.0098, -.0435, .0046, .0026), mouth=dict(BASE['mouth'], y=-.0680, w=.0190, up=.0006, lo=.0010), sock=(.0385, -.0060, .0235, .0170, .0080), ridge=(.0140, .0032), cheek=(.046, -.028, .015, .0032)),
              eye=eye(BOY_EYE, c=(.0370, -.0080), w=.0186, up=[(-1, -2.8), (-.94, -1.2), (-.78, 1.0), (-.5, 3.4), (-.15, 4.8), (.2, 5.0), (.55, 3.8), (.8, 1.8), (.93, .0), (1, -1.4)], lo=[(-1, -2.8), (-.86, -4.2), (-.55, -5.6), (-.1, -6.4), (.3, -6.4), (.6, -5.6), (.84, -4.0), (.95, -2.4), (1, -1.4)], ir=(.0090, .0092), shut=-.0030, hap=.0032),
              st=sty(lash=(.5, 1.3, 1.6), wing=(1.10, -1.6), spikes=(), lo=(.25, .45), brow=brow([(.0110, .0078), (.023, .0126), (.038, .0152), (.051, .0120), (.0630, .0040)], [5.0, 6.6, 6.6, 5.4, 1.6])), lip=0., wr=1.),
    oldf=dict(head=dict(neck=.0350, w=jaw(w={'.0': .0742, '-.02': .0730, '-.04': .0700, '-.06': .0632, '-.075': .0540, '-.09': .0404, '-.10': .0290, '-.110': .0165}), chin=(-.1110, .070, .64, .10), nose=scaleN(1.35), mouth=dict(BASE['mouth'], y=-.0640, w=.0165, up=.0010, lo=.0014)),
              eye=eye(GIRL_EYE, c=(.0370, -.0100), w=.0196, up=[(-1, -3.4), (-.94, -1.0), (-.80, 2.0), (-.52, 5.2), (-.15, 7.0), (.2, 7.2), (.55, 5.8), (.8, 3.4), (.93, 1.2), (1, -.6)], lo=[(-1, -3.4), (-.88, -5.0), (-.6, -6.8), (-.2, -7.8), (.2, -8.0), (.55, -7.2), (.82, -5.0), (.94, -2.6), (1, -.6)], ir=(.0102, .0110), shut=-.0040, hap=.0040),
              st=sty(lash=(.6, 1.6, 2.2), wing=(1.13, .4), spikes=(), lo=(.3, .5), brow=brow([(.0135, .0150), (.024, .0182), (.037, .0196), (.049, .0170), (.0590, .0112)], [2.2, 2.8, 2.5, 1.6, .4])), lip=.35, wr=.8),
)
# big は大柄(体型C)用で、首が太い。man は同じ顔を、中肉(体型A)の首に合わせて、えらを少しけずった物
TYPES['man'] = dict(TYPES['big'], head=dict(TYPES['big']['head'], neck=.0440, nk=.016, w=jaw(w={'.0': .0762, '-.02': .0752, '-.04': .0728, '-.06': .0682, '-.075': .0614, '-.09': .0496, '-.10': .0384, '-.110': .0250})))
MORPHS = [('blink', dict(o=0.)), ('happy', dict(o=0., hap=1.)), ('wide', dict(o=1.35)), ('lr', dict(lr=1.)), ('tilt', dict(tl=1.)), ('bh', dict(bh=.004)), ('ba', dict(ba=.30)), ('bc', dict(bc=.003)), ('bi', dict(bi=-.004)), ('oU', dict(oU=.002)), ('oL', dict(oL=.010)), ('jaw', dict(jaw=.008)), ('wsN', dict(ws=.62)), ('wsW', dict(ws=1.30)), ('cl', dict(cl=.0024)), ('pk', dict(pk=.0030)), ('ck', dict(ck=1.))]

# ---- 耳 ----
def ear(kind, H):
    S = SD; w = float(H.w(-.010)); c = A((w-.0035, -.012, -.014)); R = S.rotm([0, 1, 0], 24) @ S.rotm([1, 0, 0], -10)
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
    ny = -.0462; k = T.get('nosek', 1.); ink = np.maximum(ink, .62*k*np.exp(-((yy_-ny-.0005*(ax/.003)**2)/.00075)**2)*(1-ss(.0010, .0046, ax))); a_ = H.P['ala']
    if a_[3] > .002: ink = np.maximum(ink, .60*np.exp(-((np.hypot((ax-a_[0]+.0004)/1., (yy_-a_[1])/1.1)-a_[2]*1.05)/.0006)**2)*(ax > a_[0])*ss(-.0405, -.0445, yy_))
    hl = np.maximum(hl, .75*np.exp(-(np.hypot(ax/.0017, (yy_+.0385)/.0021))**4)); lip = T.get('lip', 0)
    if lip: hl = np.maximum(hl, .55*lip*np.exp(-((ax-.0035)/.0032)**2-((yy_-M['y']+.0042)/.00075)**2))
    # 二重まぶた
    c, w = E.c, E.w; uu = (ax-c[0])/w; top = c[1]+E.upper(uu); cy = top+.0034+.0008*uu+.0010*np.maximum(0, uu-.5); cr = line(np.abs(yy_-cy), .00034+.00022*ss(-.4, .7, uu))*ss(-.72, -.30, uu)*(1-ss(.92, 1.10, uu)); ink = np.maximum(ink, cr*.58)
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
    T = TYPES[name]; H = Head(**T['head']); E = Eye(**T['eye']); R = Rig(H, E, T['st']); F0 = R.faces(); P0 = R.pos(); lay = np.array([LAY[l] for l in R.lay]); a = np.array(R.a); n = len(P0); sk = len(R.P0)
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
    On = onormals(Pn, Fn, Nn, None); On[lay == LAY['skin']] = np.concatenate([Nn[:sk]]); return dict(v=Pn, f=Fn, n=Nn, o=On, wid=wid, lay=lay, col=np.c_[col, ao], uv=uv, mor=mor, tex=tex(R, T), R=R, eye=dict(c=[float(x) for x in E.c], w=E.w, ir=E.k.get('ir', (.0118, .014)), sh=E.sh))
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
