"""仕立ての道具: 布を体に巻く・折る・縁どる、しわを高さの絵に描く、革帯・小物・鎧の板・手袋・靴。F = Fit('A') に部品をためて F.pack() で一式にする
   しわは面ではなく絵(アトラス)に描き、画面で面の向きをかたむけて見せる。面の数を抑えたまま、近くでも遠くでも布らしく見える"""
import io, os
from scipy.ndimage import map_coordinates, maximum_filter
from scipy.spatial import cKDTree
from form import *
from form import top4_
TAU = 2*np.pi; PX = .0026
def pl(x, k=.75): return np.abs(np.sin(np.pi*x))**k                # 谷のとがった折り目
def waves(a, n, seed=0, k=.75):                      # まわりぐるりの不ぞろいなひだ(a: 度)。0〜1
    r = np.random.default_rng(seed); x = np.radians(a); w = x*n/TAU+sum(r.uniform(.05, .16)*np.sin(x*m+r.uniform(0, TAU)) for m in (1, 2, 3)); return pl(w, k)
def orient(v, f, n): s = (fnorm(v, f)*n[f[:, 0]]).sum(1); return f if s.sum() >= 0 else f[:, ::-1]
def gnorm(G, closed):                         # 格子の法線
    if closed: P = np.concatenate([G[:, -2:-1], G, G[:, 1:2]], 1); du = (P[:, 2:]-P[:, :-2])
    else: du = np.gradient(G, axis=1)
    dv = np.gradient(G, axis=0); n = unit(np.cross(du, dv))
    for j, k in ((0, 1), (-1, -2)):          # てっぺんで一点に集まる段は、となりの段の平均の向き(向きが決まらず、黒い丸に見えるため)
        if len(G) > 2 and np.ptp(G[j], 0).max() < 1e-5: n[j] = unit(n[k, :-1].mean(0) if closed else n[k].mean(0))
    return n
def rowlen(G, ax): d = np.linalg.norm(np.diff(G, axis=ax), axis=-1); z = np.zeros_like(np.take(G[..., 0], [0], ax)); return np.concatenate([z, np.cumsum(d, ax)], ax)
def fcall(q): return q if callable(q) else (lambda x: np.interp(x, *zip(*q))) if isinstance(q, (list, tuple)) else (lambda x: np.full_like(A(x), q))
SWAP = np.arange(NB)
for i_, b_ in enumerate(BD.BONES):
    if b_[-1] in 'LR' and b_[:-1]+('R' if b_[-1] == 'L' else 'L') in IX: SWAP[i_] = IX[b_[:-1]+('R' if b_[-1] == 'L' else 'L')]
    elif len(b_) == 4 and b_[2] in 'LR': SWAP[i_] = IX[b_[:2]+('R' if b_[2] == 'L' else 'L')+b_[3]]

class Ink:                                      # しわの絵筆。(a, v) の座標に山と谷を描く。kx, ky は 1 単位の長さ(m)
    def __init__(s, a, v, kx, ky, wrap=360., seed=0): s.a, s.v, s.kx, s.ky, s.wrap = a, v, kx, ky, wrap; s.h = np.zeros(np.broadcast_shapes(a.shape, np.shape(v))); s.r = np.random.default_rng(seed); s.k = 1.
    def j(s, x): return s.r.uniform(-x, x)
    def xy(s, a0, v0): d = s.a-a0; d = (d+s.wrap/2) % s.wrap-s.wrap/2 if s.wrap else d; return d*s.kx, (s.v-v0)*s.ky
    def st(s, a0, v0, a1, v1, w=.011, amp=.004, bend=0., asym=.4, tip=.3, root=.10, valley=.55):       # 一筆: 根もとで深く、先へ消えるひだ。片側は急に落ちる
        x, y = s.xy(a0, v0); km = float(np.mean(s.kx)); da = a1-a0; ex, ey = da*km, (v1-v0)*s.ky; L = max(np.hypot(ex, ey), 1e-4); ux, uy = ex/L, ey/L; x = x*km/np.maximum(s.kx, 1e-9)*0+x; t = (x*ux+y*uy)/L; tc = np.clip(t, 0, 1); d = -x*uy+y*ux-bend*L*4*tc*(1-tc); tp = ss(-root*.5, root, t)*(1-ss(tip, 1., t)); W = w*(.45+.55*tp); q = np.where(d > 0, d/(W*(1+asym)), d/(W*(1-asym))); s.h = s.h+s.k*amp*tp*np.exp(-q*q)
        if valley: s.h = s.h-s.k*amp*valley*tp*np.exp(-((d+W*(1-asym)*1.45)/(W*.60))**2)
        return s
    def line(s, pts, w=.0016, amp=-.0012, n=60):                       # 縫い目などの細い線
        p = path(pts, n); x, y = s.xy(p[0, 0], p[0, 1]); X = (p[:, 0]-p[0, 0])*float(np.mean(s.kx)); Y = (p[:, 1]-p[0, 1])*s.ky; from_ = np.stack([X, Y], 1)
        from scipy.spatial import cKDTree
        x, y = np.broadcast_arrays(x, y); d = cKDTree(np.repeat(from_, 1, 0)).query(np.stack([x.ravel(), y.ravel()], 1), distance_upper_bound=w*5)[0].reshape(x.shape); s.h = s.h+amp*np.exp(-(np.minimum(d, 1)/w)**2); return s
    def mir(s, *a, **k):                         # 左右に
        s.st(*a, **k); b = list(a); b[0], b[2] = -b[0], -b[2]
        if len(b) > 6: b[6] = -b[6]
        if 'bend' in k: k = {**k, 'bend': -k['bend']}
        return s.st(*b, **{**k, 'asym': -k.get('asym', .4)})
    # --- 体の場所ごとの決まったしわ ---
    def torso(s, amt=1., lo=1.0, belt=16, chest=1., back=1.):
        j = s.j; s.k = amt
        for a0, v0, a1, v1, w, am, be in ((66, 1.268, 20, 1.224, .017, .0064, -.05), (70, 1.236, 25, 1.142, .019, .0076, -.05), (76, 1.200, 46, 1.088, .016, .0056, -.04), (46, 1.392, 34, 1.310, .013, .0034, .06)): s.mir(a0+j(4), v0+j(.006), a1+j(7), v1+j(.010), w, am*chest, be)
        for a0, v0, a1, v1, w, am, be in ((112, 1.268, 158, 1.222, .017, .0064, .05), (108, 1.232, 154, 1.140, .019, .0074, .05), (103, 1.200, 136, 1.090, .016, .0056, .04), (134, 1.402, 150, 1.300, .013, .0036, -.06)): s.mir(a0+j(4), v0+j(.006), a1+j(7), v1+j(.010), w, am*back, be)
        for a0, v0, a1, v1 in ((56, 1.122, 118, 1.106), (62, 1.090, 126, 1.084)): s.mir(a0+j(6), v0+j(.006), a1+j(8), v1+j(.006), .0120, .0048, j(.06), tip=.5, root=.3)
        for i in range(belt): a = (i+.5)*360/belt+j(7); s.st(a, lo, a+j(10), lo+s.r.uniform(.04, .12), .0115, .0046, j(.06), asym=j(.5), tip=.12, root=.02)
        s.k = 1.; return s
    def arm(s, amt=1., t0=0., cuff=.97, puff=0.):
        j = s.j; s.k = amt
        for dp, dt, am in ((112, -.104, .0050), (132, -.052, .0066), (140, .002, .0070), (130, .056, .0064), (108, .108, .0050)):
            for sd in (1, -1): s.st(90+j(12), .522+dt*.30, 90+sd*(dp+j(12)), .522+dt+j(.008), .0130, am, sd*j(.04), asym=.4*np.sign(dt)*sd, tip=.35)
        for dp, dt in ((95, .115), (120, .060), (84, .190)):
            for sd in (1, -1): s.st(180+j(8), .045+dt*.25, 180+sd*(dp+j(10)), .045+dt+j(.01), .0140, .0058, sd*.05, asym=.4*sd, tip=.3)
        for p0, a, b, d in ((40, .665, .735, 120), (215, .700, .640, -110), (300, .775, .715, 100), (140, .800, .850, 110)): s.st(p0+j(16), a, p0+d, b, .0125, .0040, j(.05), tip=.4)
        for i in range(5): p = i*77+j(20); s.st(p, cuff-.018-.016*(i % 3), p+j(20)+120, cuff-.026-.016*(i % 3)+j(.006), .0075, .0036, j(.03), tip=.5, root=.3)
        if puff:
            for i in range(14): p = i*25.7+j(7); s.st(p, cuff, p+j(9), cuff-s.r.uniform(.10, .22), .0085, .0044*puff, j(.05), asym=j(.5), tip=.1, root=.02)
        s.k = 1.; return s
    def leg(s, amt=1., y0=.3, stack=1.):
        j = s.j; s.k = amt
        for a0, v0, a1, v1, am in ((-52, .872, 26, .930, .0040), (-56, .838, 40, .876, .0052), (-66, .806, 14, .776, .0050), (-108, .842, -176, .886, .0052), (-112, .816, -196, .796, .0050), (62, .945, 14, .918, .0036), (100, .900, 160, .862, .0040)): s.st(a0+j(5), v0+j(.005), a1+j(9), v1+j(.008), .0165, am, j(.06), asym=j(.5), tip=.30, root=.22)
        for dp, dt, am in ((104, .070, .0052), (128, .024, .0066), (130, -.016, .0066), (104, -.062, .0050)):
            for sd in (1, -1): s.st(180+j(10), .508+dt*.3, 180+sd*(dp+j(10)), .508+dt+j(.006), .0145, am, sd*j(.05), asym=-.4*np.sign(dt)*sd, tip=.35)
        for a0, v0, a1, v1 in ((20, .70, -40, .665), (150, .73, 90, .690), (200, .66, 250, .62), (30, .60, 100, .625)): s.st(a0+j(20), v0+j(.02), a1+j(10), v1+j(.01), .017, .0034, j(.06), tip=.4)
        if stack:
            for i in range(9): p = i*83+j(26); y = y0+.012+.017*(i % 5)+j(.004); s.st(p, y, p+130+j(20), y+j(.012), .0100, .0052*stack, j(.04), asym=.5, tip=.5, root=.3)
        s.k = 1.; return s
    def drape(s, m=20, amt=1., lo=0., hi=1., seed=None, w=.019):        # すそへ流れる長いひだ(v: 0=上 1=すそ)
        j = s.j; s.k = amt; a0, a1 = float(s.a.min()), float(s.a.max()); sp = a1-a0
        for i in range(m): a = a0+(i+.5+j(.32))*sp/m; e = s.r.uniform(.45, 1.02); s.st(a, lo, a+j(.35)*sp/m, lo+(hi-lo)*e, w*s.r.uniform(.75, 1.15), w*.42*s.r.uniform(.7, 1.15), j(.025), asym=j(.55), tip=.45, root=.10)
        for i in range(int(m*.8)): a = a0+(i+.5+j(.4))*sp/m/.8; e = s.r.uniform(.25, .62); s.st(a, hi+.02, a+j(.4)*sp/m, hi-(hi-lo)*e, w*1.1, w*.44*s.r.uniform(.7, 1.1), j(.03), asym=j(.55), tip=.25, root=.02)
        s.k = 1.; return s
    def gather(s, v, L, n=26, amp=.0036, w=.0075, up=1):        # 縁から立つ細かいギャザー
        a0, a1 = float(s.a.min()), float(s.a.max())
        for i in range(n): a = a0+(i+.5+s.j(.3))*(a1-a0)/n; s.st(a, v, a+s.j(.4)*(a1-a0)/n, v+up*L*s.r.uniform(.45, 1.), w, amp*s.r.uniform(.7, 1.2), s.j(.04), asym=s.j(.5), tip=.12, root=.02)
        return s
    def soft(s, amp=.0012, L=.13):                   # ゆるやかなむら(輪でつながるように、まわりは整数の波で)
        y = s.v*s.ky; per = float(np.mean(s.kx))*(s.wrap or 360.)
        for i in range(6): t = s.r.uniform(0, TAU); k = TAU/(L*s.r.uniform(.7, 1.6)); m = np.round(np.cos(t)*k*per/TAU); s.h = s.h+amp*.45*np.sin(s.a*m*TAU/(s.wrap or 360.)+y*np.sin(t)*k+s.r.uniform(0, TAU))
        return s

LV = (.985, .920, .855, .790, .720, .680, .640, .600, .560, .520, .480, .400, .320, .240)          # どのすそでも同じ高さに置く段(膝にかぶさるあたりは細かく)。段の高さがちがうと、脚を上げて折れた所で、あらい内側の布が近道をして外へ突きでる
def rows(y0, lo, nv):                    # すその格子の段。lo: すその高さ(列ごと)。下 1 〜 上 0 の (段, 列) を返す
    m = float(np.mean(lo)); L = [q for q in LV if q < y0-.02 and q > float(np.max(lo))+.035]; top = L[-1] if L else y0; k = max(int(np.ceil((top-m)/max((y0-m)/(nv-1), .06)-.35)), 1); t = [np.zeros_like(lo)]+[(y0-q)/(y0-lo) for q in L]; e = t[-1]; return np.stack((t+[e+(1-e)*(i+1)/k for i in range(k)])[::-1])
class Sheet:                                    # 張った布。あとから縁かざりや板をのせる
    def __init__(s, F, G, N, closed, w, tag=None, tile=None): s.F, s.G, s.N, s.closed, s.w, s.tag, s.tile = F, G, N, closed, w, tag, tile; s.lu, s.lv = rowlen(G, 1), rowlen(G, 0); s.srf = None
    def surf(s):
        if s.srf is None: s.srf = Surf(s.G, closed=s.closed); p, n = s.srf(A([.3]), A([.5])); i = int(.3*(s.G.shape[1]-1)); j = int(.5*(s.G.shape[0]-1)); s.srf.sg *= 1. if (n[0] @ s.N[j, i]) > 0 else -1.
        return s.srf
    def at(s, u, v, l=0.): return s.surf()(A(u), A(v), l)
    def edge(s, e, d):                      # 縁 e (b t l r) から d[m] 入った所の点の列。d は (段) か (段, 列)
        G, N = s.G, s.N; ax = 0 if e in 'bt' else 1; L = s.lv if ax == 0 else s.lu; d = A(d)
        if e in 'tr': tot = np.take(L, [-1], ax); L = tot-L
        n = G.shape[1-ax]; m = G.shape[ax]; d = np.broadcast_to(d[:, None] if d.ndim == 1 else d, (len(d), n)); P = np.zeros((len(d), n, 3)); Q = np.zeros_like(P); K = np.zeros((len(d), n, 2)); ix = np.arange(m)/(m-1)
        for i in range(n):
            g, q, l = (G[:, i], N[:, i], L[:, i]) if ax == 0 else (G[i], N[i], L[i]); o = np.argsort(l)
            for c in range(3): P[:, i, c] = np.interp(d[:, i], l[o], g[o, c]); Q[:, i, c] = np.interp(d[:, i], l[o], q[o, c])
            K[:, i, ax] = i/(n-1); K[:, i, 1-ax] = np.interp(d[:, i], l[o], ix[o])
        return P, unit(Q), K
    def band(s, e='b', w=.02, th=.0026, slot='trim', pat=0, pslot='main', d0=0., tone=1., layer='cloth', gloss=0., pk=1., over=.0012, i0=0, i1=None, lift=0., em=0, w_=None, fold=True):        # 縁にそう帯。少し厚みがあり、かどを丸める
        s.nb = getattr(s, 'nb', {}); q_ = (e, round(float(d0), 3)); lift = lift+.0010*s.nb.get(q_, 0); s.nb[q_] = s.nb.get(q_, 0)+1          # 同じ縁に重ねる二本目は、少し上に(ちらつきよけ)
        w = float(w); m_ = int(w/.013) if e in 'lr' or w > .03 else 0; md = list(np.linspace(.0016, w-.0016, m_+2)[1:-1]) if m_ else []; d = A([0, 0, .0016, *md, w-.0016, w]); l = A([-.0035, th*.6, th, *[th]*len(md), th, -.0012])+lift; P, N, K = s.edge(e, d+d0)
        if d0 == 0: out = unit(P[1]-P[3]); P[:2] += out[None]*over; P[2] += out*over*.5
        G = P+N*l[:, None, None]; cl = s.closed and e in 'bt'
        if i1 is not None or i0: G, N, K = G[:, i0:i1], N[:, i0:i1], K[:, i0:i1]; cl = False
        NN = N.copy(); o2 = unit(P[1]-P[3])[:, :] if d0 == 0 else unit(P[0]-P[3]); o2 = o2[i0:i1] if (i1 is not None or i0) else o2; NN[0] = unit(o2+N[0]*.2); NN[1] = unit(o2+N[1]*.8); NN[-1] = unit(-o2*.8+N[-1]); L = np.broadcast_to(rowlen(G, 1)[2], G.shape[:2]); uv = np.stack([L, np.broadcast_to(d[:, None], G.shape[:2])], -1).copy(); uv[[0, -1], :, 1] = -.02; v = G.reshape(-1, 3); f = quads(G.shape[1]-1, len(d)-1); f = orient(v, f, N.reshape(-1, 3))
        p = s.F.add(v, f, NN.reshape(-1, 3), uv=uv.reshape(-1, 2), tone=.5*tone, slot=slot, layer=layer, pat=pat, pslot=pslot, pk=pk, gloss=gloss, em=em, wid=np.repeat(A([.5, .8, *[.7]*(len(d)-3), .4])[:, None], G.shape[1], 1).ravel(), w=w_ or s.w, uv2=K.reshape(-1, 2) if fold and s.tile is not None else None); p['tile'] = s.tile if fold else None; p['tan'][:, 2] = 1. if s.tag == 'poncho' else .5; return s          # tan の z: 揺れる布の上で、わずかに手前へ描く印(.5)。肩掛けの上の物は 1
    def strip(s, pts, w=.02, th=.003, lift=.001, slot='trim', n=20, **k):        # 布の上の道 [(u, v)…] にそう帯
        q = path(A(pts), n); L = np.linspace(0, 1, n); s.F.strap(lambda t: s.at(np.interp(t, L, q[:, 0]), np.interp(t, L, q[:, 1])), w, th, lift, slot=slot, n=n, weight=s.w, uv2=(q if s.tile is not None else None), tile=s.tile, **k); return s
    def ruffle(s, e='b', w=.03, n=30, amp=.010, slot='sub', d0=.004, out=.006, seed=1, tone=1., rows=3, layer='cloth', band=None, lift=.001, mul=4):         # ひらひら
        P, N, K = s.edge(e, A([d0, d0+.01])); a, na = P[0], N[0]; dn = unit(P[0]-P[1]); L = rowlen(a[None], 1)[0]; m = max(int(n*mul), 12); t = np.linspace(0, L[-1], m+1); q = np.stack([np.interp(t, L, a[:, c]) for c in range(3)], 1); qn = unit(np.stack([np.interp(t, L, na[:, c]) for c in range(3)], 1)); qd = unit(np.stack([np.interp(t, L, dn[:, c]) for c in range(3)], 1)); r = np.linspace(0, 1, rows+1)[::-1]; ph = t/L[-1]*n*TAU; r0 = np.random.default_rng(seed); ph = ph+.5*np.sin(ph*.23+r0.uniform(0, 6)); tg = unit(np.gradient(q, axis=0)); G = np.stack([q+qd*(w*k)+qn*(lift+out*k+amp*k**.8*np.sin(ph))[:, None]+tg*(amp*.55*k*np.sin(2*ph))[:, None] for k in r]); s.F.sheet(G, False, s.w, slot=slot, inner=slot, in_tone=.78*tone, tone=tone, lip='b', th=.0022, out=a.mean(0), layer=layer, nflip=(G[0]-G[-1], qn), solid=False); band and band(s); return s

class Fit(Form):
    def __init__(s, kind='A', seed=3):
        super().__init__(kind); s.P = Part(); s.rng = np.random.default_rng(seed); s.meta = {}; s.occ = []; s.tiles = []; s.hm = np.zeros((152, 120)); s._hs = None; s.px = PX; a = np.arange(120)*3.-180; v = np.arange(152)*.01; aa, vv = np.meshgrid(a, v); p, _ = s.T(aa, np.maximum(vv, .84), 0., 1.); s.hb = np.where(vv < .84, 0, s._rad(p)[2])
    def r(s, a, b=None): return s.rng.uniform(-a, a) if b is None else s.rng.uniform(a, b)
    def add(s, *a, **k):
        p = s.P.add(*a, **k); p.setdefault('tile', None); an = getattr(k.get('w'), 'anchor', None)
        if an is not None: tp = k['w'].top; p['tan'] = np.c_[np.clip((an-p['v'])/.254, -1, 1), -.3-.5*(np.ones(len(p['v'])) if tp is None else np.clip((tp-p['v'][:, 1])/(tp-an[1]), 0, 1.3))]; p['anc'] = 1          # 腰に下がる固い物: 下の端までの向き(m/.254)と、つけ根からの割合。描く時、脚に押されてもひとかたまりで動く
        return p
    # ---- いちばん外の面(帯や小物は、いつも着ている物の上にのる) ----
    def _rad(s, P): P = A(P); x, y, z = P[..., 0], P[..., 1], P[..., 2]+.008; rh = np.hypot(x, z); lo = y <= VS*s.h; e = np.arctan2(y-VS*s.h, rh); return np.degrees(np.arctan2(x, z)), np.where(lo, y/s.h, VS+np.degrees(e)/EL*(VE-VS)), np.where(lo, rh, np.hypot(rh, y-VS*s.h))
    def reg(s, G, both=False):                   # 面を「外側」に登録する
        G = A(G)
        if G.ndim == 3:
            nv, nu = G.shape[:2]; k = int(np.clip(np.ceil(np.linalg.norm(np.diff(G, axis=0), axis=-1).max()/.0062), 3, 24)) if nv > 1 else 1; kx = int(np.clip(np.ceil(np.linalg.norm(np.diff(G, axis=1), axis=-1).max()/.0090), 2, 12)) if nu > 1 else 1; vv, uu = np.meshgrid(np.linspace(0, nv-1, (nv-1)*k+1), np.linspace(0, nu-1, (nu-1)*kx+1), indexing='ij'); G = np.stack([map_coordinates(G[..., c], [vv, uu], order=1) for c in range(3)], -1)
        for q in (G, G*A((-1, 1, 1))) if both else (G,): a, v, r = s._rad(q.reshape(-1, 3)); i = np.round((a+180)/3).astype(int) % 120; j = np.round(v/.01).astype(int); ok = (j >= 0) & (j < 152); np.maximum.at(s.hm, (j[ok], i[ok]), r[ok])
        s._hs = None
    def HR(s, a, v):                          # 外側までの半径
        if s._hs is None:
            m = np.maximum(s.hm, s.hb); m = np.maximum(m, gf(gf(m, 1.0, axis=1, mode='wrap'), .7, axis=0)); m = gf(np.maximum(m, np.maximum(np.roll(m, 1, 1), np.roll(m, -1, 1))*.997), .8, axis=1, mode='wrap'); s._hs = m; k = np.max([np.roll(m, i, 1)*(1-.0009*i*i) for i in range(-6, 7)], 0); s._hw = gf(k, 1.5, axis=1, mode='wrap')
        a, v = np.broadcast_arrays(A(a), A(v)); return map_coordinates(np.concatenate([s._hs[:, -3:], s._hs, s._hs[:, :4]], 1), [np.clip(v/.01, 0, 151), ((a+180) % 360)/3+3], order=1)
    def HW(s, a, v, tall=False):               # ひだの山をまたいだ半径。tall: 上下5cmもまたぐ(まばらな列でかぶせる外套のため)
        s.HR(A([0.]), A([1.])); a, v = np.broadcast_arrays(A(a), A(v)); q = s._hw
        if tall: q = gf(np.max([np.roll(s._hw, i, 0) for i in range(-5, 6)], 0), 1.2, axis=0)
        return map_coordinates(np.concatenate([q[:, -3:], q, q[:, :4]], 1), [np.clip(v/.01, 0, 151), ((a+180) % 360)/3+3], order=1)
    def U(s, a, v, l=0.):                       # いま着ている物の、いちばん外の面
        a, v = np.broadcast_arrays(A(a), A(v))
        def at(a, v): o, d = s._tdir(a, v); return o+d*s.HR(a, v)[..., None]
        p = at(a, v); n = unit(np.cross(at(a+4, v)-at(a-4, v), at(a, np.minimum(v+.012, VE))-at(a, v-.012))); o, d = s._tdir(a, v); n = np.where((n*d).sum(-1, keepdims=True) < 0, -n, n); return p+n*(np.asarray(l, float)[..., None] if np.ndim(l) else l), n
    def mirror(s, i0=0, only=None):                 # i0 番目から後の部品を、右側へ写す
        for p in list(s.P.L[i0:]):
            q = dict(p); m = A((-1, 1, 1)); q['v'] = p['v']*m; q['n'] = p['n']*m; q['o'] = p['o']*m; q['f'] = p['f'][:, ::-1]
            if p.get('anc'): q['tan'] = p['tan']*A((-1, 1, 1, 1))
            if p['W'] is not None: q['W'] = (SWAP[p['W'][0].astype(int)].astype(np.uint8), p['W'][1])
            s.P.L.append(q)
    def both(s, fn, *a, **k): i = len(s.P.L); fn(*a, **k); s.mirror(i); s.hm = np.maximum(s.hm, np.roll(s.hm[:, ::-1], 1, 1)); s._hs = None
    def onside(s, side, fn, *a, **k):            # 左で作って、side=-1 なら右へ移す
        i0 = len(s.P.L); r = fn(*a, **k)
        if side < 0: n = len(s.P.L); s.mirror(i0); del s.P.L[i0:n]
        return r
    # ---- 布 ----
    def sheet(s, G, closed=False, w=None, slot='main', layer='cloth', tone=1., hue=(0, 0, 0), th=.004, lip='bt', turn=.014, inner=None, in_slot=None, in_tone=.62, pat=0, pslot='trim', pk=.5, gloss=0., ao=None, uv=None, N=None, wid=None, em=0., out=None, tag=None, ink=None, co=None, wrap=None, solid=True, nflip=None, px=None, seed=0, grad=None, in_layer=None, dye=None, hv=None):
        """G[nv][nu][3]: v=0 が下(b)〜上(t), u=0(l)〜1(r)。lip: 折り返しをつける縁。inner: 裏地の枠(すそなど、裏の見えるもの)
           ink: しわを描く関数(Ink を受けとる)。co=(a, v): 格子の各点の座標。grad: 下と上の明るさ"""
        cm = np.ones(3); hv = np.linspace(0, 1, len(G)) if hv is None else A(hv)          # hv: 段ごとの高さ(下 0 〜 上 1)
        if np.ndim(tone) == 1 and np.size(tone) == 3: cm = A(tone)*2; tone = 1.          # じかの色(slot='raw')
        G = A(G); nv, nu = G.shape[:2]; n = gnorm(G, closed) if N is None else A(N)
        if nflip is not None: q = nflip[1]; n = n if (n[-1]*q).sum() >= 0 else -n
        elif N is None: c = G.mean((0, 1)) if out is None else A(out); n = n if ((G-c)*n).sum() >= 0 else -n
        w = w or s.wt; uv = np.stack([np.broadcast_to(rowlen(G, 1)[nv//2], (nv, nu)), np.broadcast_to(rowlen(G, 0)[:, nu//2:nu//2+1], (nv, nu))], -1) if uv is None else uv; v = G.reshape(-1, 3); N1 = n.reshape(-1, 3); f = orient(v, quads(nu-1, nv-1), N1); tn = np.broadcast_to(A(tone), (nv, nu)).astype(float); tn = tn*(grad[0]+(grad[1]-grad[0])*hv)[:, None] if grad else tn; T = tn.ravel(); W = np.ones((nv, nu)) if wid is None else np.broadcast_to(wid, (nv, nu)).copy(); kw = dict(slot=slot, layer=layer, pat=pat, pslot=pslot, pk=pk, gloss=gloss, em=em, w=w, tag=tag); tile = None; K = np.stack(np.meshgrid(np.linspace(0, 1, nu), np.linspace(0, 1, nv)), -1)
        if ink is not None: tile = s._tile(G, co or (K[..., 0], K[..., 1]), ink, 360. if (wrap is None and closed) else wrap, closed, px or s.px, seed)
        p = s.add(v, f, N1, uv=uv.reshape(-1, 2), tone=np.clip(T[:, None]*.5*cm*(1 if dye is None else 1+(A(dye[0])-1)*np.repeat(ss(dye[2], dye[1], hv), nu)[:, None])+A(hue), 0, 1), wid=W.ravel(), ao=None if ao is None else np.broadcast_to(ao, (nv, nu)).ravel(), uv2=K.reshape(-1, 2) if tile is not None else None, **kw); p['tile'] = tile; Sh = Sheet(s, G, n, closed, w, tag, tile); kl = {**kw, 'pat': 0}
        if tag == 'poncho': k1 = len(s.P.L)-1; Sh.mark = lambda: [q['tan'].__setitem__((slice(None), 2), 1.) for q in s.P.L[k1:]]
        if solid: s.reg(G)
        if inner:
            I = G-n*th; k0 = len(s.P.L); s.add(I.reshape(-1, 3), f[:, ::-1], -N1, uv=uv.reshape(-1, 2), tone=.5*in_tone*cm*(np.ones(3) if dye is None else 1+(A(dye[0])-1)*np.repeat(ss(dye[2], dye[1], hv), nu)[:, None]*.8), wid=.0, ao=.86, **{**kl, 'slot': in_slot or inner, 'layer': in_layer or ('cloth' if layer == 'metal' else layer), 'gloss': 0.}); s.P.L[k0]['lin'] = 1
            for e in lip:            # 表と裏のあいだの厚み
                if closed and e in 'lr': continue
                a, na, b, te = (G[0], n[0], G[1], tn[0]) if e == 'b' else (G[-1], n[-1], G[-2], tn[-1]) if e == 't' else (G[:, 0], n[:, 0], G[:, 1], tn[:, 0]) if e == 'l' else (G[:, -1], n[:, -1], G[:, -2], tn[:, -1]); q = np.stack([a, a-na*th]); ot = unit(a-b); vv = q.reshape(-1, 3); nn = np.concatenate([ot, ot]); s.add(vv, orient(vv, quads(len(a)-1, 1), nn), nn, uv=(0, -.02), tone=.5*np.r_[te, te][:, None]*cm*(A(dye[0]) if dye is not None and e == 'b' and dye[1] >= 0 else np.ones(3)), wid=.5, **kl)
            if tag == 'poncho': Sh.mark()
            return Sh
        for e in lip:
            if closed and e in 'lr': continue
            P, Q, _ = Sh.edge(e, A([0, 0, turn])); ot = unit(P[0]-P[2]); l = A([0, -th, -th*1.6]); g = P+Q*l[:, None, None]; vv = g.reshape(-1, 3); nn = np.concatenate([unit(ot+Q[0]*.6), unit(ot-Q[0]*.4), -Q[2]]); te = float(np.mean(tn[0] if e == 'b' else tn[-1] if e == 't' else tn)); s.add(vv, orient(vv, quads(g.shape[1]-1, 2), nn), nn, uv=(0, -.02), tone=.5*te*np.repeat([1., .92, .70], g.shape[1])[:, None]*cm+A(hue), wid=np.repeat([.7, .4, .0], g.shape[1]), ao=np.repeat([1., .8, .45], g.shape[1]), **kl)
        return Sh
    def _tile(s, G, co, ink, wrap, closed, px, seed):      # しわの絵の一枚
        nv, nu = G.shape[:2]; lu, lv = rowlen(G, 1)[:, -1], rowlen(G, 0)[-1]; W, H = lu.mean(), lv.mean(); tw, th = int(np.clip(W/px, 10, 470)), int(np.clip(H/px, 10, 470)); V, U = np.meshgrid(np.linspace(0, nv-1, th), np.linspace(0, nu-1, tw), indexing='ij'); a, v = (map_coordinates(np.broadcast_to(c, (nv, nu)).astype(float), [V, U], order=1) for c in co); sa = np.abs(co[0][:, -1]-co[0][:, 0]); kx = np.interp(np.linspace(0, nv-1, th), np.arange(nv), lu/np.maximum(sa, 1e-6))[:, None]; dv = abs(float(np.mean(co[1][-1]-co[1][0]))); K = Ink(a, v, kx, H/max(dv, 1e-6), wrap, seed); ink(K); h = np.broadcast_to(K.h, (th, tw)).copy(); s.tiles.append((h, closed)); return len(s.tiles)-1
    # 胴に巻く布。lo/hi: すそと上端の v(角度の関数でもよい)。a0,a1: 前あきの範囲(v→角度 の折れ線でもよい)
    def top(s, lo=.95, hi=1.40, l=.010, nv=15, nu=44, a0=None, a1=None, k=1., amt=1., lift=None, slot='main', w=None, ink=True, extra=None, belt=16, over=False, chest=1., back=1., under=0., **kw):
        t = np.linspace(0, 1, nv); op = a0 is not None; u = np.linspace(0, 1, nu+1); lo_, hi_ = fcall(lo), fcall(hi); aa = np.zeros((nv, nu+1)); vv = np.zeros_like(aa)
        for j in range(nv):
            if op: vm = float(lo_(A([180.]))[0]*(1-t[j])+hi_(A([180.]))[0]*t[j]); b0, b1 = float(fcall(a0)(A([vm]))[0]), float(fcall(a1)(A([vm]))[0]); aa[j] = b0+(b1-b0)*u
            else: aa[j] = -180+360*u
            q = (aa[j]+180) % 360-180; vv[j] = lo_(q)*(1-t[j])+hi_(q)*t[j]
        L = np.full(aa.shape, float(l)) if np.ndim(l) == 0 and not callable(l) and not isinstance(l, (list, tuple)) else fcall(l)(vv) if isinstance(l, (list, tuple)) else l(aa, vv)
        if lift is not None: L = L+lift((aa+180) % 360-180, vv)
        if under: L = L-.016*ss(under, under+22, np.abs((aa+180) % 360-180))*ss(1.405, 1.375, vv)
        G, N = (s.U(aa, vv, L) if over else s.T(aa, vv, L, k)); lm = float(vv.min()); fn = (lambda K: (K.torso(amt, lm, belt, chest, back).soft(.0010*amt), extra and extra(K))) if ink is True else ink; return s.sheet(G, not op, w or s.wt, slot=slot, out=(0, 1.2*s.h, -.01), ink=fn or None, co=(aa, vv), wrap=360., **{'tag': 'top', **kw})
    # そで。ease: 腕からのゆとり(m)の折れ線。hang: 手首側が下へたれる量
    def sleeve(s, t0=-.06, t1=.97, ease=((0, .006), (1, .006)), hang=0., nv=16, nu=16, amt=1., slot='main', cut=None, ink=True, extra=None, puff=0., tilt=0., **kw):
        t = np.linspace(t1, t0, nv); ph = np.linspace(0, 360, nu+1); pp, tt = np.meshgrid(ph, t)
        if cut is not None: tt = tt+cut(pp)*ss(t1-.30, t1, tt)
        L = crv(ease)(tt); G, N = s.M(pp, tt, L)
        if hang: k = np.clip((tt-.30)/(t1-.30), 0, 1)**1.7; dn = np.clip(-np.cos(D2(pp)), -.15, 1); G = G+A((0, -1, 0))*(hang*k*(.35+.65*dn))[..., None]-s.an*(hang*.35*k*dn)[..., None]; N = None
        w = lambda p, T=tt: s.wa(T.ravel()) if len(p) == T.size else s.wa(s.armt(p)); fn = (lambda K: (K.arm(amt, 0, t1, puff).soft(.0010*amt), extra and extra(K))) if ink is True else ink
        return s.sheet(G, True, w, slot=slot, N=N, out=s.ac(.5), ink=fn or None, co=(pp, tt), **{'solid': False, 'tag': 'arm', **kw})
    # ずぼん(片脚)。y0: すそ y1: 腰
    def trouser(s, y0=.30, y1=1.045, ease=((.1, .008), (1.05, .004)), amt=1., stack=1., nv=24, nu=18, slot='sub', ink=True, extra=None, **kw):
        y = np.linspace(y0, y1, nv) if y1 < .80 else np.concatenate([np.linspace(y0, .76, int(nv*.60)), np.linspace(.76, y1, nv-int(nv*.60)+1)[1:]]); ph = np.linspace(0, 360, nu+1); pp, yy = np.meshgrid(ph, y); L = crv(ease)(yy)
        if stack: e = np.clip((y0+.10-yy)/.10, 0, 1); L = L+stack*.0050*np.sin(e*np.pi)
        G, N = s.G(pp, yy, L); G[..., 0] = np.maximum(G[..., 0], .0002); fn = (lambda K: (K.leg(amt, y0, stack).soft(.0010*amt), extra and extra(K))) if ink is True else ink; i = len(s.P.L); Sh = s.sheet(G, True, s.wl, slot=slot, N=N, out=(s.J['legL'][0], .6*s.h, 0), ink=fn or None, co=(pp, yy), lip=kw.pop('lip', ''), wid=np.where(G[..., 0] < .004, .15, 1.), **{'solid': False, 'tag': 'leg', **kw}); p = s.P.L[i]; v, f = p['v'], p['f']; p['f'] = f[~((v[f][:, :, 0] < .0012).all(1) & (v[f][:, :, 1].min(1) > .80*s.h))]; (y > .70).sum() > 1 and s.reg(G[y > .70], True); return Sh
    # すそ・腰布・長衣。lo: すその高さ(身長率, 角度の関数でもよい) r: すその半径(前, 横, 後)m
    def skirt(s, y0=1.05, lo=.55, r=(.22, .24, .24), l0=.004, n=11, amp=.020, a0=None, a1=None, seed=4, pw=.85, nv=11, nu=56, slot='main', inner='sub', w=None, pleat=0, wv=None, gap=.008, zc=0., amt=1., m=None, ink=True, extra=None, top_=True, **kw):
        op = a0 is not None; u = np.linspace(0, 1, nu+1); h = s.h; ang = lambda x: (lambda b: b[0]+(b[1]-b[0])*u)([float(fcall(q)(A([x]))[0]) for q in (a0, a1)] if op else (-180., 180.)); tt = rows(y0, fcall(lo)((ang(1.)+180) % 360-180), nv); nv = len(tt); aa = np.stack([ang(float(x)) for x in tt.mean(1)])
        q = (aa+180) % 360-180; ylo = fcall(lo)(q); y = y0+(ylo-y0)*tt; c = np.cos(D2(aa)); sn = np.sin(D2(aa)); R0 = s.HR(aa, np.full_like(aa, y0))+l0; rf, rs, rb = A(r)*(1. if np.ndim(r) else 1.); rz = np.where(c > 0, rf, rb); R1 = 1/np.sqrt((sn/rs)**2+(c/rz)**2); e = tt**pw; R = R0*(1-e)+R1*e; R = np.maximum(R, s.HR(aa, y)+np.minimum(gap, l0+gap*tt*14))
        W = waves(aa, n, seed) if wv is None else wv(aa); am = amp*np.clip(tt*1.15, 0, 1)**.85
        if pleat: x = (aa/360*pleat) % 1; W = np.where(x < .80, x/.80, (1-x)/.20)
        R = R+am*(W-.35); G = np.stack([R*sn, y*h, R*c-.008+zc*e], -1); cnt = m or max(int((aa[0, -1]-aa[0, 0])/360*24), 6); fn = (lambda K: (K.drape(cnt, amt), extra and extra(K))) if ink is True else ink; kw = {**dict(lip='blr' if op else 'b', th=.004, hv=1-tt.mean(1)), **kw}
        return s.sheet(G, not op, w or s.wk, slot=slot, inner=inner, out=(0, .8*h, 0), ink=fn or None, co=(aa, tt), wrap=360., px=kw.pop('px', .0030), **{'tag': 'skirt', **kw})
    # 前掛け・たれ布: 外側の面に、a を中心に幅 w0→w1 で垂らす。y0 → y1
    def panel(s, y0, y1, w0, w1, a=0., lift=.004, nv=10, nu=6, point=0., slot='sub', wave=.004, bow=0., ink=True, m=5, amt=.7, over=True, x0=0., hang=None, **kw):
        u = np.linspace(-1, 1, nu+1); tt = rows(y0, np.full(nu+1, float(y1)), nv); nv = len(tt); uu = np.broadcast_to(u, tt.shape); y = (y0+(y1-y0)*tt)-point/s.h*(1-np.abs(uu))*ss(.55, 1, tt); hw = (w0+(w1-w0)*tt)/2; X = uu*hw+x0; r0 = float(s.HR(A([a]), A([y0]))[0]); aa = np.full_like(X, a)+uu*6
        for _ in range(6): R = np.maximum(s.HW(aa, y), .06); aa = aa*.4+.6*(a+np.degrees(np.arcsin(np.clip(X/R, -.95, .95))))
        R = s.HW(aa, y)
        if hang is not None: k = hang; R = np.maximum(R, r0+k*tt)
        R = np.maximum.accumulate(R[::-1], 0)[::-1] if over else R; R = R+lift+wave*tt*(np.cos(uu*2.2*np.pi)*.5+.5)+bow*tt; aa = a+np.degrees(np.arcsin(np.clip(X/R, -.97, .97))); G = np.stack([R*np.sin(D2(aa)), y*s.h, R*np.cos(D2(aa))-.008], -1); fn = (lambda K: K.drape(m, amt, w=.010)) if ink is True else ink; return s.sheet(G, False, kw.pop('w', None) or s.wk, slot=slot, ink=fn or None, co=(uu*30, tt), wrap=0, out=(0, .9*s.h, 0), **{**dict(inner=slot, lip='blr', th=.0035, tag='skirt', hv=1-tt.mean(1)), **kw})
    # ---- 帯・ひも ---- f(t) → (位置, 外向き)
    def strap(s, f, w=.024, th=.0035, lift=.001, slot='leather', layer=None, n=32, closed=False, weight=None, tone=1., gloss=None, pat=0, pslot='trim', wfn=None, pk=1., em=0, tag=None, uv2=None, tile=None, solid=False):
        t = np.linspace(0, 1, n); p, nn = f(t); tg = unit(np.gradient(p, axis=0)) if not closed else unit(np.roll(p[:-1], -1, 0)-np.roll(p[:-1], 1, 0))[np.r_[0:n-1, 0]]; b = unit(np.cross(nn, tg)); hw = (np.full(n, w) if wfn is None else w*wfn(t))/2; r = min(th*.8, .0022); X = [(-1, 0, -1), (-1, 0, .55), (-1, r, 1.), (1, -r, 1.), (1, 0, .55), (1, 0, -1)]; nq = [(-1, 0), (-1, .6), (-.35, 1), (.35, 1), (1, .6), (1, 0)]
        G = np.stack([p+b*((sg*hw+in_)[:, None])+nn*(lift+(-.0030 if lv < 0 else th*lv)) for sg, in_, lv in X], 1); N = np.stack([unit(b*q[0]+nn*q[1]) for q in nq], 1); v = G.reshape(-1, 3); m = len(X); q = quads(m-1, n-1); q = orient(v, q, N.reshape(-1, 3)); L = arclen(p); D_ = np.stack([0*hw-.02, 0*hw, 0*hw+.0015, 2*hw-.0015, 2*hw, 0*hw-.02], 1); uv = np.stack([np.repeat(L[:, None], m, 1), D_], -1).reshape(-1, 2); layer = layer or ('leather' if slot == 'leather' else 'metal' if slot == 'metal' else 'cloth'); g = (.25 if layer == 'leather' else .85 if layer == 'metal' else 0.) if gloss is None else gloss
        a = s.add(v, q, N.reshape(-1, 3), uv=uv, tone=.5*tone, slot=slot, layer=layer, gloss=g, pat=pat, pslot=pslot, pk=pk, em=em, wid=np.tile([.4, .8, .7, .7, .8, .4], n), w=weight or s.wt, tag=tag, uv2=None if uv2 is None else np.repeat(uv2, m, 0)); a['tile'] = tile
        if not closed:
            for e in (0, n-1): c = G[e]; ff = np.array([(0, i, i+1) for i in range(1, m-1)]); no = np.tile(tg[e]*(1 if e else -1), (m, 1)); s.add(c, orient(c, ff, no), no, tone=.42*tone, slot=slot, layer=layer, wid=.5, w=weight or s.wt)
        if solid: s.reg(G)
        return s
    def belt(s, v=1.04, w=.036, l=.002, th=.0045, tilt=0., ph=0., slot='leather', buckle=True, tone=1., pat=1, pslot='trim', bslot='metal', weight=None, n=44, tail=True, size=1., a=0., layer=None):
        y = lambda q: v+tilt*np.sin(D2(q+ph)); s.strap(lambda t: s.U(t*360-180, y(t*360-180), l), w, th, 0., slot=slot, n=n, closed=True, tone=tone, pat=pat, pslot=pslot, weight=weight, layer=layer, tag='belt'); G = np.stack([s.U(np.linspace(-180, 180, 61), y(np.linspace(-180, 180, 61))+d, l+th)[0] for d in (-w*.5/s.h, 0, w*.5/s.h)]); s.reg(G)
        if buckle:
            p, nn = s.U(A([a]), A([y(a)]), .0018); nn = unit(nn*A((1, .2, 1))); s.buckle(p[0], nn[0], w*1.30*size, w*1.25*size, slot=bslot, weight=weight)
            if tail: k = np.degrees(1/float(s.HR(A([a]), A([v]))[0])); g = lambda t: s.U(a+(.012+t*.085)*k, y(a)-.004*t, .0008); s.strap(g, w*.78, .0026, 0., slot=slot, n=9, tone=tone*1.10, weight=weight, pat=1, pslot=pslot, layer=layer, wfn=lambda t: np.interp(t, [0, .88, 1], [1, 1, .55])); g2 = lambda t: s.U(a+(.034+t*.011)*k, 0*t+y(a), .0036); s.strap(g2, w*1.12, .0026, 0., slot=slot, n=3, tone=tone*.86, weight=weight, layer=layer)
        return s
    def sash(s, v=1.06, w=.070, l=.004, tilt=0., ph=0., slot='sub', n=52, nv=6, bulge=.006, tone=1., amt=1., **kw):          # 布の帯(しわのよった広い帯)
        a = np.linspace(-180, 180, n+1); t = np.linspace(0, 1, nv); aa, tt = np.meshgrid(a, t); vv = v+(tt-.5)*w/s.h+tilt*np.sin(D2(aa+ph)); G, N = s.U(aa, vv, l+bulge*np.sin(np.pi*tt)**.6)
        def ink(K):
            for i in range(30): q = K.r.uniform(-180, 180); y = K.r.uniform(-.08, 1.08); K.st(q, y, q+K.r.uniform(50, 120), y+K.j(.22), .0065, .0040*amt, K.j(.05), asym=K.j(.5), tip=.6, root=.35)
        return s.sheet(G, True, s.wt, slot=slot, N=None, out=(0, v*s.h, 0), ink=ink, co=(aa, tt), th=.004, tone=tone, **{'tag': 'belt', **kw})
    def frame(s, p, n, up=(0, 1, 0)): n = unit(A(n)); y = unit(A(up)-n*(A(up) @ n)); x = np.cross(y, n); return A(p), x, y, n
    def flat(s, p, n, up=(0, 1, 0), bend=0., bendy=0.):         # 点 p のまわりの(少し曲がった)平らな面
        o, x, y, z = s.frame(p, n, up)
        def f(X, Y, H): X, Y, H = A(X), A(Y), A(H); nn = unit(z+x*(X*bend*2)[:, None]+y*(Y*bendy*2)[:, None]); return o+x*X[:, None]+y*Y[:, None]-z*(bend*X*X+bendy*Y*Y)[:, None]+nn*H[:, None], nn
        return f
    def one(s, p, W=None):                           # 点 p の重みを、部品ぜんたいに使う
        q = (W or s.wt)(A([p])); f = lambda v: (np.tile(q[0], (len(v), 1)), np.tile(q[1], (len(v), 1))); f.anchor = A(p).astype(float) if (q[1][0][(q[0][0] >= IX['skF1']) & (q[0][0] <= IX['cpR3'])] > 0).any() else None; f.top = None; return f
    def hang(s, p, top):                    # 腰から下がる固い物の重み。p: 下の端 top: つけ根の高さ(m)。つけ根は腰と、下の端はすそと動く
        p = A(p).astype(float); top = top if top > p[1]+.03 else p[1]+.03; b, w = s.wk(A([p])); W = np.zeros(NB); W[b[0]] = w[0]; W = W/W.sum(); H = np.zeros(NB); H[IX['hips']] = 1
        def f(v): t = np.clip((top-v[:, 1])/(top-p[1]), 0, 1)[:, None]; return top4_(H*(1-t)+W*t)
        f.anchor = p; f.top = top; return f
    def mixw(s, **b):                       # かたい物: どの頂点も同じ重み
        W = np.zeros((1, NB)); [W.__setitem__((0, IX[k]), v) for k, v in b.items()]; b_, w_ = top4_(W/W.sum()); return lambda p: (np.tile(b_, (len(p), 1)), np.tile(w_, (len(p), 1)))
    def buckle(s, p, n, w=.05, h=.045, slot='metal', weight=None, up=(0, 1, 0), th=.004, bar=.0056, rnd=.35, m=20):
        f = s.flat(p, n, up); a = np.linspace(0, TAU, m+1)[:-1]+np.pi/m; e = 2/(2+4*(1-rnd)); out = np.stack([np.sign(np.cos(a))*np.abs(np.cos(a))**e*w/2, np.sign(np.sin(a))*np.abs(np.sin(a))**e*h/2], 1); wf = s.one(p, weight); V = []
        for q, z in ((0, -.001), (0, th*.6), (bar*.25, th), (bar*.75, th), (bar, th*.6), (bar, -.001)): V.append(f(out[:, 0]*(1-2*q/w), out[:, 1]*(1-2*q/h), np.full(m, z))[0])
        G = np.stack(V); v = G.reshape(-1, 3); ff = quads(m, 5, True); nn = norms(v, ff); mid = np.tile(G[2:4].mean(0), (6, 1)); ff = ff if ((v-mid+A(n)*.002)*nn).sum() > 0 else ff[:, ::-1]; s.add(v, ff, ang=50, tone=.5, slot=slot, layer='metal', gloss=.9, w=wf); b = A([(-.02, -1), (1, -1), (1, 1), (-.02, 1)])*(w*.46, .0024); s.quadbar(f, b, th+.0018, slot=slot, w=wf); return s
    def quadbar(s, f, p, th, slot='metal', w=None, layer='metal', gloss=.9, tone=1., z0=-.001): n = len(p); lo, hi = f(p[:, 0], p[:, 1], np.full(n, z0))[0], f(p[:, 0], p[:, 1], np.full(n, th))[0]; v = np.concatenate([lo, hi]); c = v.mean(0); i = np.arange(n); j = (i+1) % n; ff = np.concatenate([np.stack([i, j, j+n], 1), np.stack([i, j+n, i+n], 1), np.stack([np.full(n-2, n), n+i[1:-1], n+i[2:]], 1)]); fc = v[ff].mean(1)-c; q = (fnorm(v, ff)*fc).sum(1) < 0; ff[q] = ff[q][:, ::-1]; s.add(v, ff, ang=30, tone=.5*tone, slot=slot, layer=layer, gloss=gloss, w=w)
    # ---- 板(鎧・飾り) ----
    def plate(s, S, poly, th=.004, bev=.0022, h=.018, slot='metal', layer=None, gloss=None, w=None, tone=1., ang=42, dome=0., ridge=None, steps=None, sharp=35, pat=0, pslot='trim', em=0, wid=1., tag=None, pk=1.):
        v, f, uv, d = plate(S, poly, th, bev, h, dome, ridge, sharp=sharp, steps=steps); layer = layer or dict(metal='metal', leather='leather', glow='none').get(slot, 'cloth'); s.add(v, f, uv=uv, ang=ang, tone=.5*tone, slot=slot, layer=layer, gloss=(.85 if layer == 'metal' else .3 if layer == 'leather' else 0.) if gloss is None else gloss, w=w or s.wt, pat=pat, pslot=pslot, em=em, wid=wid, tag=tag, pk=pk); return s
    def rimplate(s, S, poly, rim=.006, th=.005, slot='metal', rslot='trim', w=None, h=.020, dome=0., ridge=None, tone=1., gloss=.85, rth=.0022, bev=.002, layer='metal', rlayer='metal', rtone=1., **k):   # 縁取りつきの板
        p = resample(poly, h*.75, 35); p = p if area2(p) > 0 else p[::-1]; s.plate(S, p, th, bev, h, slot=slot, layer=layer, w=w, dome=dome, ridge=ridge, tone=tone, gloss=gloss, **k); W = w or s.wt; ds = [(0, -.2), (0, .75), (bev*.6, 1.), (rim-.0010, 1.), (rim, .0)]; q = [inset(p, max(d-.001, -.001)) for d, _ in ds]; q[0] = q[1] = inset(p, -.0012); m = len(p); G = []; N = []
        for l, (d, e) in zip(q, ds): a, n = S(l[:, 0], l[:, 1], np.full(m, (th+rth)*max(e, 0) if e != .0 else th*.8)); G.append(a); N.append(n)
        G = np.stack(G); v = G.reshape(-1, 3); f = quads(m, len(ds)-1, True); f = orient(v, f, np.stack(N).reshape(-1, 3)); L = np.r_[0, np.cumsum(np.linalg.norm(np.diff(p, axis=0), axis=1))]; s.add(v, f, ang=46, uv=np.stack(np.broadcast_arrays(L[None], A([d for d, _ in ds])[:, None]), -1).reshape(-1, 2), tone=.5*rtone, slot=rslot, layer=rlayer, gloss=gloss, w=W); return s
    def stud(s, p, n, r=.006, h=.004, slot='metal', w=None, layer='metal', gloss=.9, m=8, tone=1., em=0.): v, f, uv = lathe([(0, h), (r*.62, h*.80), (r, .0002), (r, -.002)], m, p, n); f = orient(v, f, unit(v-A(p)+A(n)*.001)); s.add(v, f, norms(v, f, same(v)), tone=.5*tone, slot=slot, layer=layer, gloss=gloss, em=em, w=s.one(p, w), wid=.7); return s
    def gem(s, p, n, r=.010, ry=None, h=.007, slot='glow', w=None, em=.35, up=(0, 1, 0), rim='trim', cut=8, tone=1.):       # 宝石: 切り子の面と受け皿
        wf = s.one(p, w); o, x, y, z = s.frame(p, n, up); ry = ry or r; a = np.arange(cut)/cut*TAU+np.pi/cut; R = [(1., 0.), (.98, h*.35), (.62, h)]; V = np.concatenate([o+x*(np.cos(a)*r*k)[:, None]+y*(np.sin(a)*ry*k)[:, None]+z*e for k, e in R]+[o[None]+z*h]); f = np.concatenate([quads(cut, 2, True), np.array([(2*cut+i, 2*cut+(i+1) % cut, 3*cut) for i in range(cut)])]); f = orient(V, f, unit(V-o+z*.002)); s.add(V, f, ang=12, tone=.5*tone*np.ones(3), slot=slot, layer='none', gloss=1., em=em, w=wf, wid=.5)
        if rim: b = np.arange(16)/16*TAU; q = [(1.42, -.002), (1.42, h*.35), (1.24, h*.62), (1.02, h*.40)]; G = np.stack([o+x*(np.cos(b)*(r+(k-1)*min(r, ry)))[:, None]+y*(np.sin(b)*(ry+(k-1)*min(r, ry)))[:, None]+z*e for k, e in q]); v = G.reshape(-1, 3); g = quads(16, 3, True); g = orient(v, g, np.tile(z, (len(v), 1))); s.add(v, g, ang=40, tone=.5, slot=rim, layer='metal', gloss=.9, w=wf, wid=.6)
        return s
    def dome(s, c, d, R, up=(0, 0, 1)):   # 丸い面。(x, y) は頂上からの道のり、R は丸みの半径(x方向, y方向, 高さ)
        c = A(c); z = unit(A(d)); y = unit(A(up)-z*(A(up) @ z)); x = np.cross(y, z); R = np.broadcast_to(A(R), (3,)).astype(float)
        def f(X, Y, H): X, Y, H = A(X), A(Y), A(H); r = np.hypot(X, Y); m = np.maximum(r, 1e-9); k = np.where(r < 1e-9, 0, r/np.sqrt((X/m*R[0])**2+(Y/m*R[1])**2+1e-12)); sn, cs = np.sin(np.minimum(k, 2.6)), np.cos(np.minimum(k, 2.6)); ux, uy = X/m*sn, Y/m*sn; n = unit(x*(ux/R[0])[:, None]+y*(uy/R[1])[:, None]+z*(cs/R[2])[:, None]); return c+x*(ux*R[0])[:, None]+y*(uy*R[1])[:, None]+z*((cs-1)*R[2])[:, None]+n*H[:, None], n
        return f
    def armS(s, ph0, t0, l=0.): r0 = float(s.arn(t0)+l); return lambda X, Y, H: s.M(ph0+np.degrees(A(X)/r0), t0-A(Y)/s.L, l+A(H))       # 腕の上の平らな座標: x=まわり(前が+) y=肩側が+
    def legS(s, ph0, y0, l=0.): r0 = float(s.lr(y0)*s.kl+l); return lambda X, Y, H: s.G(ph0+np.degrees(A(X)/r0), y0+A(Y)/s.h, l+A(H))
    def uS(s, a0, v0, l=0.): r0 = float(s.HR(A([a0]), A([v0]))[0]); return lambda X, Y, H: s.U(a0+np.degrees(A(X)/r0), v0+A(Y)/s.h, l+A(H))        # いま着ている物の上の平らな座標
    # ---- 小物 ----
    def pouch(s, a, v, sc=1., slot='leather', tone=1., weight=None, l=.001):
        p, n = s.U(A([a]), A([v]), l); p, n = p[0], unit(n[0]*A((1, 0, 1))); o, x, y, z = s.frame(p, n); R = np.stack([x, y, z], 1); w, h, d = .032*sc, .036*sc, .016*sc; wf = s.one(p, weight); c = o-y*h*.95+z*d; v1, f = rbox(c, (w, h, d), .010*sc, R, 1); q = (v1-c) @ R; v1 = v1+(q[:, 0]*(-.12*(q[:, 1]/h)))[:, None]*x; s.add(v1, f, norms(v1, f, same(v1)), tone=.5*tone, slot=slot, layer='leather', gloss=.15, w=wf)
        S = s.flat(c+z*(d+.0005)+y*h*.42, z, y, 0.); fl = [(-w*1.04, h*.62), (w*1.04, h*.62), (w*1.04, -h*.10), (w*.62, -h*.52), (0, -h*.66), (-w*.62, -h*.52), (-w*1.04, -h*.10)]; s.plate(S, fl, .004*sc, .0018, .03, slot=slot, layer='leather', tone=tone*1.16, w=wf, pat=1); s.stud(c+z*(d+.005*sc)-y*h*.06, z, .0060*sc, .004*sc, slot='trim', w=wf); return s
    def button(s, a, v, l=.001, r=.0072, slot='trim', S=None, h=.0045): p, n = (s.U(A([a]), A([v]), l) if S is None else S.at(A([a]), A([v]), l)); return s.stud(p[0], n[0], r, h, slot=slot, w=None if S is None else S.w, m=10)
    # ---- 肌 ----
    def skin(s, neck=(0, 1), arm=None, leg=None, hands=True, tris=620, torso=None, bare=None):          # bare: 腕のこの割合から先は、広い袖の口からのぞけるので、かくれ面としてはぶかない(肌と、袖の裏地)
        s.bare = bare
        if neck: a = np.linspace(-180, 180, 29); q = np.linspace(neck[0], neck[1], 14); aa, qq = np.meshgrid(a, q); G, N = s.N(aa, qq); v = G.reshape(-1, 3); f = orient(v, quads(28, 13), N.reshape(-1, 3)); s.add(v, f, N.reshape(-1, 3), slot='skin', layer='skin', w=s.wt, ao=np.where(qq.ravel() > .55, .70+.30*ss(.02, .11, s.H[1]-.055-v[:, 1]), 1.), wid=np.where(qq.ravel() > .8, 0, .8), tag='skin')
        if torso: a = np.linspace(-180, 180, 45); v_ = np.linspace(torso[0], torso[1], 18); aa, vv = np.meshgrid(a, v_); G, N = s.T(aa, vv, 0., 0.); v = G.reshape(-1, 3); s.add(v, orient(v, quads(44, 17), N.reshape(-1, 3)), N.reshape(-1, 3), slot='skin', layer='skin', w=s.wt, tag='skin')
        if arm: s.both(s._armskin, *arm)
        if leg: s.both(s._legskin, *leg)
        if hands: s.both(s._hand, tris)
        return s
    def _armskin(s, t0, t1): t = np.linspace(t1, t0, max(int(18*(t1-t0)), 5)); pp, tt = np.meshgrid(np.linspace(0, 360, 15), t); G, N = s.M(pp, tt, -.0003); v = G.reshape(-1, 3); s.add(v, orient(v, quads(14, len(t)-1), N.reshape(-1, 3)), N.reshape(-1, 3), slot='skin', layer='skin', w=lambda p, T=tt.ravel(): s.wa(T), tag='skin')
    def _legskin(s, y0, y1): y = np.linspace(y0, y1, max(int(34*(y1-y0)), 5)); pp, yy = np.meshgrid(np.linspace(0, 360, 19), y); G, N = s.G(pp, yy); v = G.reshape(-1, 3); s.add(v, orient(v, quads(18, len(y)-1), N.reshape(-1, 3)), N.reshape(-1, 3), slot='skin', layer='skin', w=s.wl, tag='skin')
    def _hand(s, tris=620, slot='skin', layer='skin', off=0., tone=1., **k): v, f, n, w = s.hand(off, tris); s.add(v, f, n, slot=slot, layer=layer, tone=.5*tone, w=w, wid=.8, tag='skin' if slot == 'skin' else 'arm', **k)
    def handS(s, al0=.046, z0=0., lift=.003, rx=.036, ry=.032):      # 手の甲の上の平らな座標: x=親指側 y=手首側。でこぼこは均す
        f, _ = s.handsdf(.0016); q = s.hq; D, Z, N = s.ad, A((0, 0, 1.)), -A(s.B.gN); o = s.W+(D*al0+Z*z0)*q
        def hgt(X, Y):
            b = o+Z*X[:, None]-D*Y[:, None]; t = np.full(len(X), .06)
            for _ in range(40): t = np.maximum(t-np.clip(f(b+N*t[:, None]), -.004, .02)*.9, 0)
            return t
        gx, gy = (g.ravel() for g in np.meshgrid(np.linspace(-rx, rx, 9)*q, np.linspace(-ry, ry, 9)*q)); B = lambda X, Y: np.stack([0*X+1, X, Y, X*X, Y*Y, X*Y], 1); hh = hgt(gx, gy); ok = hh > .006*q; gx, gy, hh = gx[ok], gy[ok], hh[ok]; c, *_ = np.linalg.lstsq(B(gx, gy), hh, rcond=None); c[0] += np.percentile(hh-B(gx, gy) @ c, 92)
        def g(X, Y, H): X, Y, H = A(X), A(Y), A(H); t = B(X, Y) @ c; n = unit(N-Z*(c[1]+2*c[3]*X+c[5]*Y)[:, None]+D*(c[2]+2*c[4]*Y+c[5]*X)[:, None]); return o+Z*X[:, None]-D*Y[:, None]+N*t[:, None]+n*(lift+H)[:, None], n
        return g
    # ---- 手袋・靴 ----
    def glove(s, t0=.74, ease=.004, cuff=.030, slot='leather', tone=1., tris=620, flare=.012, trim=None, layer=None, off=.0014, amt=.8, cuff_tone=None, gloss=.1, cslot=None, pat=0):       # 片手ぶん
        ly = layer or ('leather' if slot == 'leather' else 'cloth'); s._hand(tris, slot, ly, off, tone, gloss=gloss); G = s.sleeve(t0, 1.05, ((t0, ease+.002), (.92, ease*.75), (1.0, .0030), (1.05, .0006)), nv=8, nu=16, amt=amt, slot=slot, layer=ly, tone=tone, lip='', gloss=gloss)
        if cuff: C = s.sleeve(t0-.012, t0+cuff/s.L, ((t0-.012, ease+flare), (t0+cuff/s.L, ease+.0030)), nv=4, nu=18, ink=None, slot=cslot or slot, layer=ly if not cslot else 'cloth', tone=cuff_tone or tone*1.16, lip='bt', gloss=gloss); trim and C.band('t', .008, slot=trim, th=.002, pat=pat, pslot='main'); return C
        return G
    def boot(s, y1=.47, ease=((0, .0030), (.10, .0040), (.30, .0050), (.55, .0060)), slot='leather', tone=1., cuff=.05, flare=.010, sole=.016, trim=None, strap=(), toe=None, layer=None, gloss=.18, wrinkle=1., cuff_tone=None, top=None, stone=.30, nu=22, cslot=None, band=None, extra=None, sslot=None):      # 片足ぶん
        ly = layer or ('leather' if slot == 'leather' else 'cloth'); y = np.r_[np.linspace(sole/s.h*.55, .045, 5), np.linspace(.060, .125, 5), np.linspace(.16, y1, max(int((y1-.15)*30), 4))]; ph = np.linspace(0, 360, nu+1); pp, yy = np.meshgrid(ph, y); tp = (lambda p: 0*p) if top is None else top; yy = yy+tp(pp)*ss(y1-.12, y1, yy); L = crv(ease)(yy); G, N = s.G(pp, yy, L); G[0, :, 1] = sole*.6
        def ink(K):
            for c, p0, am, tl in ((.128, 0, .0046, 100), (.146, 180, .0050, 120), (.166, 10, .0044, 110), (.106, 10, .0036, 90), (.192, 170, .0040, 110), (.222, 0, .0030, 100), (.255, 180, .0026, 90)):
                for sd in (1, -1): K.st(p0+K.j(10), c, p0+sd*tl, c+K.j(.012)+(.010 if p0 == 0 else -.008), .0080, am*wrinkle, K.j(.05), asym=.4*sd, tip=.4)
            K.line([(0, .05), (0, .2), (0, y1)], .0014, -.0010) if ly == 'leather' else 0; K.soft(.0008); extra and extra(K)
        Sh = s.sheet(G, True, s.wl, slot=slot, layer=ly, tone=tone, lip='t', gloss=gloss, N=N, uv=np.stack([pp/360*.3, yy*s.h], -1), ink=ink if ly != 'metal' or extra else None, co=(pp, yy), solid=False, tag='boot')
        ring = lambda y_, l: s.G(ph[:-1], np.full(nu, y_), l)[0]; o = ring(.006, .0055); o[:, 1] = 0; H = []; xz = o[:, [0, 2]]          # 靴底
        for h_, d in ((0., -.0012), (.0012, 0.), (sole, -.0005), (sole, -.010)): c = xz.mean(0); e = xz-c; e = c+e*(1+d/np.linalg.norm(e, axis=1, keepdims=True)); H.append(np.stack([e[:, 0], np.full(nu, h_), e[:, 1]], 1))
        V = np.stack(H).reshape(-1, 3); f = quads(nu, 3, True); cn = A((xz[:, 0].mean(), sole/2, xz[:, 1].mean())); f = orient(V, f, unit(V-cn)); b = np.array([(0, i, i+1) for i in range(1, nu-1)]); f = np.concatenate([f, b if np.cross(V[b[0][1]]-V[b[0][0]], V[b[0][2]]-V[b[0][0]])[1] < 0 else b[:, ::-1]]); s.add(V, f, ang=40, tone=.5*stone*(1 if (sslot or slot) == 'leather' else 1.5), slot=sslot or 'leather', layer='leather', w=s.wl, occ=False, tag='boot')
        if cuff: q, y2 = np.meshgrid(ph, np.linspace(y1-cuff, y1+.006, 4)); e1 = float(crv(ease)(y1)); C = s.sheet(s.G(q, y2+tp(q), crv(((y1-cuff, e1+.0030), (y1-cuff*.35, e1+flare*.75), (y1+.006, e1+flare)))(y2))[0], True, s.wl, slot=cslot or slot, layer=ly if not cslot else 'cloth', tone=cuff_tone or tone*1.18, lip='bt', gloss=gloss, th=.005, turn=.03, solid=False, out=(s.J['shinL'][0], y1*s.h, 0)); trim and C.band('b', .009, slot=trim, th=.002)
        elif trim: Sh.band('t', .010, slot=trim, th=.002, pat=band or 0)
        for ys, w in strap: s.strap(lambda t: s.G(t*360+100, 0*t+ys+.004*np.sin(D2(t*360)), crv(ease)(ys)+.0018), w, .003, 0., slot='leather', layer='leather', n=20, closed=True, tone=.78, weight=s.wl, pat=1, pslot='sub'); p, n = s.G(A([72.]), A([ys]), crv(ease)(ys)+.005); s.buckle(p[0], n[0], w*1.25, w*1.35, slot='trim', weight=s.wl, th=.0025, bar=.0034, m=12)
        if toe: q, y2 = np.meshgrid(np.linspace(-62, 62, 11), np.linspace(.010, .060, 5)); s.sheet(s.G(q, y2, .0055)[0], False, s.wl, slot=toe, layer='metal' if toe in ('metal', 'trim') else ly, gloss=.8, lip='tlr', th=.004, solid=False, out=(s.J['footL'][0], .03, .02))
        return Sh
    # ---- えり ---- 首のまわりに立つ襟。h: 高さ l0→l1: 首からの離れ open: 前のあき(度)
    def collar(s, h=.04, q0=.67, l0=.004, l1=.012, open=0., slot='main', nu=32, nv=5, curve=None, th=.0035, tilt=0., w=None, back=1., pw=1.4, ink=None, dy=0., shape=None, bk=0., tuck=False, **kw):
        op = open > 0; a = np.linspace(open, 360-open, nu+1) if op else np.linspace(-180, 180, nu+1); t = np.linspace(0, 1, nv); aa, tt = np.meshgrid(a, t); P0, N0 = s.N(aa, np.full_like(aa, q0), 0.); n = unit(N0*A((1, 0, 1))); hh = h*(1+(back-1)*(.5-.5*np.cos(D2(aa)))); hh = hh*(shape(aa) if shape else 1.); e = (l0+(l1-l0)*tt**pw if curve is None else curve(aa, tt))+bk*tt*(.5-.5*np.cos(D2(aa))); G = P0+n*e[..., None]+A((0, 1, 0))*(tt*hh+dy)[..., None]+A((0, 0, 1))*(tilt*tt*np.cos(D2(aa)))[..., None]
        if tuck:          # 長い髪と襟: 首の軸の奥ゆき、うしろからの角度、上から順に(高さ, 半径)。1 襟の内側へ入れる 2 前の房も -1 襟の外へ流す
            zx = float(P0[0, :, 2].min()+P0[0, :, 2].max())*.5; k = np.abs(a-180) < (62 if tuck > 0 else 48); r = np.hypot(G[..., 0], G[..., 2]-zx)[:, k]; r = r.min(1)-np.linspace(.030, .014, nv) if tuck > 0 else r.max(1)+.007; s.meta['tuck'] = [round(zx, 4), {1: 112., 2: 230., -1: -100.}[int(tuck)], *[round(float(q), 4) for j in range(nv-1, -1, -1) for q in (G[j][k][:, 1].max() if tuck < 0 else G[j][k][:, 1].mean(), max(r[j], .034))]]
        return s.sheet(G, not op, w or s.wt, slot=slot, inner=kw.pop('inner', slot), th=th, lip='tlr' if op else 't', out=(0, 1.42*s.h, -.02), ink=ink, co=(aa, tt), wrap=360., **{'solid': False, 'tag': 'collar', **kw})
    def nape(s, q0=.36, q1=.645, l=.0024, slot='sub', tone=.8, **k):          # 首すじをおおう内襟(鎧の下の布)
        aa, qq = np.meshgrid(np.linspace(-180, 180, 31), np.linspace(q0, q1, 9)); G, N = s.N(aa, qq, l); return s.sheet(G, True, s.wt, slot=slot, tone=tone, N=N, out=(0, 1.42*s.h, -.02), lip='t', **{'ink': None, 'solid': False, 'tag': 'nape', **k})
    # 肩から背へ落ちる外套。a: 肩での左右の角度 v: 肩での位置 y1: すそ w1: すその半幅
    def cape(s, y1=.30, a=104, v=1.405, l=.004, w1=.36, slot='main', in_slot='sub', nu=24, nv=16, amp=.020, n=7, seed=6, back=.16, pw=1.0, cut=None, th=.004, curl=1.35, dep=.150, gap=.012, amt=1., ink=True, m=16, wrapf=0., **kw):
        u = np.linspace(-1, 1, nu+1); t = np.linspace(0, 1, nv); uu, tt = np.meshgrid(u, t); h, b = s.h, s.b; al, ar = (a, a) if np.ndim(a) == 0 else a; an = 180-np.where(uu > 0, uu*(180-al), uu*(180-ar)); P, N = s.U(an, np.full_like(an, v), l); yb = y1*h if cut is None else y1*h+cut(uu); wl, wr = (w1, w1) if np.ndim(w1) == 0 else w1; wb = np.where(uu > 0, wl, wr)*b; sx = np.sin(uu*1.25)/np.sin(1.25); hw = np.abs(P[..., 0]).max()*(1-tt)+wb*tt; k1, k2 = ss(0, .28, tt), ss(0, .24, tt); x = P[..., 0]*(1-k1)+sx*hw*k1; dp = (1-np.cos(uu*curl))*(dep*b)*(1-.25*tt); z = P[..., 2]*(1-k2)+(-(.118*b+l)-back*b*tt**pw+dp)*k2; y = P[..., 1]*(1-tt)+yb*tt-.010*np.sin(np.pi*np.clip(tt*3, 0, 1))
        W = waves(uu*120, n, seed, .85); G = np.stack([x, y, z], -1); nn = gnorm(G, False); nn = nn if (nn*A((0, 0, -1))).sum() > 0 else -nn; G = G+nn*(amp*(W-.4)*np.clip(tt*1.3, .05, 1))[..., None]
        c0 = A((0, VS*h, -.008))
        for it in range(4):
            a_, v_, r_ = s._rad(G); nd = s.HW(a_, np.clip(v_, 0, 1.47), True)+gap*np.clip(tt*8, .3, 1); lo = G[..., 1] <= VS*h; sd = np.abs(G[..., 0]); ok = sd < nd*.985; zt = np.where(lo, -np.sqrt(np.maximum(nd**2-G[..., 0]**2, 0))-.008, G[..., 2]-np.maximum(nd-r_, 0)*1.15); back_ = np.abs(a_) > 58; z = np.where(ok & back_ & (tt > .01), np.minimum(G[..., 2], zt), G[..., 2]); G[..., 2] = z
        G[..., 2] = np.where(np.abs(uu) < .97, np.minimum.accumulate(np.where(tt < .02, 0, G[..., 2]), 0)*np.where(tt < .02, 0, 1)+np.where(tt < .02, G[..., 2], 0), G[..., 2]); G[..., 2] = np.where(tt > .05, gf(gf(G[..., 2], .8, axis=0, mode='nearest'), .7, axis=1, mode='nearest')-.004, G[..., 2]); G = G[::-1]; tt2, uu2 = tt[::-1], uu[::-1]
        near = []
        def wcape(p, T=tt2, Uu=uu2):          # へりや縁どりの点は、いちばん近い布の点の重みを使う(別の式で近似すると、揺れた時に布から離れて、すき間から向こうが見える)
            if len(p) == T.size: t_, u_ = T.ravel(), Uu.ravel()
            else: near or near.append(cKDTree(G.reshape(-1, 3))); d_, i_ = near[0].query(p, k=4); q_ = 1/(d_**4+1e-12); q_ /= q_.sum(1, keepdims=True); t_, u_ = (T.ravel()[i_]*q_).sum(1), (Uu.ravel()[i_]*q_).sum(1)
            b0, w0 = s.wc(p, u_, t_*(1.40-y1)/(1.40-.42)); m = ss(.0, .12, t_); b1, w1_ = s.wt(p); Z = np.zeros((len(p), NB)); [np.add.at(Z, (np.arange(len(p)), b_[:, i].astype(int)), w_[:, i]/255*q) for b_, w_, q in ((b0, w0, m), (b1, w1_, 1-m)) for i in range(4)]; return top4_(Z)
        fn = (lambda K: K.drape(m, amt, w=.016)) if ink is True else ink; return s.sheet(G, False, wcape, slot=slot, inner=in_slot, in_tone=kw.pop('in_tone', .9), lip='btlr', th=th, out=(0, 1.0*h, .3), ink=fn or None, co=(uu2*100, tt2), wrap=0, px=.0036, **{'tag': 'cape', **kw})
    # 肩をおおう短い外套。hem(a) → (前後のすその高さ v, 腕にそった長さ t)。体と腕の外側に押し出して、かぶせる
    def poncho(s, hem, q0=.58, l0=.004, gap=.012, ge=.020, gs=.0125, nu=48, nv=9, amp=.007, n=13, seed=5, flare=.012, a0=None, a1=None, slot='main', in_slot='sub', amt=.8, m=22, ink=True, lift=.0, **kw):
        op = a0 is not None; a = np.linspace(-180, 180, nu+1) if not op else np.linspace(a0, a1, nu+1); aq = (a+180) % 360-180; x = np.abs(aq); sd = np.where(aq >= 0, 1., -1.); hv, ht = hem(aq); wb = ss(38, 66, x)*(1-ss(114, 142, x)); R = s.HR(aq, hv)+gap+flare; Ef = np.stack([R*np.sin(D2(aq)), hv*s.h, R*np.cos(D2(aq))-.008], -1); ph = np.clip((90-x)/38, -1.25, 1.25)*78; Ea, _ = s.M(ph, ht, ge); Ea = Ea*np.stack([sd, sd*0+1, sd*0+1], -1); E = Ef*(1-wb[:, None])+Ea*wb[:, None]; P0, N0 = s.N(aq, np.full_like(aq, q0), l0); t = np.linspace(0, 1, nv); G = P0[None]*(1-t[:, None, None])+E[None]*t[:, None, None]
        ka = s.ka; sdf = lambda p: smin(s.torso(p, False)-gap, cap(mirx(p), s.S0, s.E, .0505*ka+min(ge, gs), .0370*ka+ge), .045)          # 肩の付け根は余裕を小さくして、肩先を丸く落とす
        for it in range(5):
            v = G.reshape(-1, 3); d = sdf(v); g = unit(gradf(sdf, v)); G = (v+g*np.maximum(-d, 0)[:, None]).reshape(G.shape); G[0] = P0
            if it < 4: Q = gf(G, 1.0, axis=0, mode='nearest'); Q = gf(np.concatenate([Q[:, -4:-1], Q, Q[:, 1:4]], 1), 1.0, axis=1)[:, 3:-3] if not op else gf(Q, .8, axis=1, mode='nearest'); Q[0] = P0; Q[-1] = G[-1]*.5+Q[-1]*.5; G = Q
        if not op: G[:, -1] = G[:, 0]
        # 段を弧の長さで置き直す: えりぐりから肩先までの間にも段を置く(無いと、腕を下ろした時に平らな板と角になる)
        from scipy.interpolate import PchipInterpolator as PI
        nv += 1; q = np.linspace(0, 1, nv)**1.12; sl = np.concatenate([np.zeros((1, nu+1)), np.cumsum(np.linalg.norm(np.diff(G, axis=0), axis=2), 0)]); sl = sl/sl[-1]; G = np.stack([PI(sl[:, j], G[:, j])(q) for j in range(nu+1)], 1); t = q
        nn = gnorm(G, not op); c = A((0, 1.30*s.h, -.01)); nn = nn if ((G-c)*nn).sum() > 0 else -nn; G = G+nn*(amp*(waves(a, n, seed)-.35)*t[:, None]**.8+lift)[..., None]; G = G[::-1]; tt = np.repeat(t[::-1, None], nu+1, 1); aa = np.repeat(a[None], nv, 0); fn = (lambda K: K.drape(m, amt, w=.014)) if ink is True else ink
        def soft(v):          # 重みは、腕の向きに広くならす。腕を下ろした時に、肩先の一か所で折れずに丸く落ちる
            D = np.zeros((len(v), NB)); k = np.arange(len(v)); dr = unit(s.E-s.S0); ax = np.stack([np.sign(v[:, 0])*dr[0], np.full(len(v), dr[1]), np.full(len(v), dr[2])], 1)*ss(.05, .11, np.abs(v[:, 0]))[:, None]
            for o, c in ((-.060, .12), (-.036, .18), (-.012, .20), (.012, .20), (.036, .18), (.060, .12)): b, w = s.wt(v+ax*o); np.add.at(D, (np.repeat(k, b.shape[1]), b.ravel()), (w/np.maximum(w.sum(1, keepdims=True), 1e-9)*c).ravel())
            return top4_(D)
        return s.sheet(G, not op, soft, slot=slot, inner=in_slot, lip='blr' if op else 'b', out=(0, 1.30*s.h, -.01), ink=fn or None, co=(aa, tt), wrap=360., **{'solid': False, 'tag': 'poncho', 'th': .0035, **kw})          # 札 poncho の布は、描く時に上腕の外へ押しだす(sheet で印をつける)
    # 葉・花びら・羽根: 根もと p から d の向きへのびる薄い板(両面)
    def blade(s, p, d, n, L=.10, w=.04, kind='leaf', bend=0., curl=0., slot='main', in_slot=None, weight=None, nu=4, nv=7, tone=1., rib=.0022, fold=.0, twist=0., cup=.0, layer='cloth', in_tone=.8, gloss=0., em=0., th=.0018, ink=True, grad=None, tag='blade', dent=0, rigid=False):
        o = A(p); d = unit(A(d)); n = unit(A(n)-d*(A(n) @ d)); x = np.cross(d, n); t = np.linspace(1, 0, nv); u = np.linspace(-1, 1, nu+1); uu, tt = np.meshgrid(u, t); pr = dict(leaf=lambda q: np.sin(np.pi*np.clip(q, 0, 1)**.72)**.85*(1-q*.12)+.02, petal=lambda q: np.sin(np.pi*np.clip(q*.86+.06, 0, 1)**1.25)**.62, feather=lambda q: np.clip(np.interp(q, [0, .12, .3, .7, .88, 1], [.10, .42, .85, 1., .74, .04]), 0, 1), slab=lambda q: np.interp(q, [0, .85, 1], [.8, 1., .02]), strip=lambda q: 0*q+1.)[kind]
        W = w/2*pr(tt)*(1-dent*.16*(np.sin(tt*np.pi*dent*2)*.5+.5) if dent else 1.); be = bend*tt; f = L*(np.sin(be)/np.maximum(np.abs(bend), 1e-6)*np.sign(bend) if abs(bend) > 1e-6 else tt); g = L*((1-np.cos(be))/bend if abs(bend) > 1e-6 else 0*tt); tw = twist*tt; X = x*np.cos(tw)[..., None]+n*np.sin(tw)[..., None]; G = o+d*f[..., None]+n*(g+curl*tt*tt*L-fold*np.abs(uu)*W+cup*(uu*uu)*W)[..., None]+X*(uu*W)[..., None]
        fn = ink if callable(ink) else None
        if ink is True: fn = {'feather': lambda K: [K.st(0, q*.09+.02, sg*.95, q*.09+.17, .0030, .0010, 0, tip=.5) for q in range(10) for sg in (1, -1)] and K.line([(0, 0), (0, .5), (0, .97)], .0022, rib)}.get(kind, lambda K: K.line([(0, 0), (0, .5), (0, .94)], .0020, -rib*.8) or [K.st(0, q*.15+.06, sg*.9, q*.15+.24, .0035, .0010, 0, tip=.5) for q in range(5) for sg in (1, -1)])
        W_ = s.one(p, weight) if rigid else weight or s.one(p); return s.sheet(G, False, W_, slot=slot, inner=in_slot or slot, in_tone=in_tone*(tone if np.ndim(tone) == 0 else 1), tone=tone, lip='blr', th=th, layer=layer, out=o+d*L*.5-n, ink=fn, co=(uu, tt), wrap=0, px=.0022, solid=False, gloss=gloss, em=em, grad=grad, tag=tag)
    def ringbar(s, c, ax, R, r=.004, slot='trim', w=None, m=32, k=6, layer='metal', gloss=.9, em=0., tone=1., arc=(0, 360), tag=None):       # 輪
        o, ax = A(c), unit(A(ax)); x = unit(np.cross(ax, [0, 0, 1.] if abs(ax[2]) < .9 else [1., 0, 0])); y = np.cross(ax, x); cl = arc[1]-arc[0] >= 359.9; a = np.radians(np.linspace(arc[0], arc[1], m+1)); b = np.arange(k+1)/k*TAU; d = x*np.cos(a)[:, None]+y*np.sin(a)[:, None]; G = o+d[None]*R+d[None]*(np.cos(b)*r)[:, None, None]+ax*(np.sin(b)*r)[:, None, None]; v = G.reshape(-1, 3); n = unit(G-(o+d[None]*R)).reshape(-1, 3); f = orient(v, quads(m, k), n); s.add(v, f, n, tone=.5*tone, slot=slot, layer=layer, gloss=gloss, em=em, w=w or s.one(c), wid=.7, tag=tag); return s
    # 首に巻いた布
    def scarf(s, R=.074, r=.026, v=1.415, slot='sub', tone=1., turns=2, seed=2, tilt=.16, z=-.012, sx=1.06, flat=.80, amt=1., step=.024, **k):
        for i in range(turns):
            a = np.linspace(0, 360, 33); ph = np.linspace(0, 360, 11); aa, pp = np.meshgrid(a, ph); rr = r*(1-.10*i); c = A((0, v*s.h+step*i, z+.002*i)); R_ = R*s.b**.6*(1-.06*i); ax = unit(A((.05*(-1)**i, 1, tilt*(1+.35*i)))); x = unit(np.cross(ax, [0, 0, 1.])); y = np.cross(ax, x); ca, sa = np.cos(D2(aa))[..., None], np.sin(D2(aa))[..., None]; o = x*ca+y*sa; q = c+x*ca*R_*sx+y*sa*R_; f = (1+.12*np.cos(D2(pp)*3+D2(aa)*2+i)+.08*np.sin(D2(aa)*5+D2(pp)*2+seed))[..., None]; G = q+(o*np.cos(D2(pp))[..., None]*rr*flat+ax*np.sin(D2(pp))[..., None]*rr*1.08)*f
            def ink(K):
                for _ in range(26): p0 = K.r.uniform(0, 360); q0 = K.r.uniform(0, 360); K.st(q0, p0, q0+K.r.uniform(40, 110), p0+K.j(70), .0070, .0040*amt, K.j(.08), asym=K.j(.5), tip=.6, root=.35)
            n = gnorm(G, True); n = n if ((G-q)*n).sum() > 0 else -n; s.sheet(G, True, s.wt, slot=slot, tone=tone, N=n, lip='', ink=ink, co=(aa, pp), **{'solid': False, 'tag': 'scarf', **k})
        return s
    # 長くたなびく布の帯(外套の骨でゆれる)。a: 出る所の角度 v: 高さ L: 長さ
    def tail(s, a=170, v=1.40, w0=.05, w1=.09, L=.8, slot='sub', back=.10, out=.06, tone=1., nv=14, end='cut', phase=0., bone=None, amt=1., fold=.008, l=.006, gap=.010, tw=0., **kw):
        side = 1 if ((a+180) % 360-180) >= 0 else -1; t = np.linspace(1, 0, nv); u = np.linspace(-1, 1, 6); uu, tt = np.meshgrid(u, t); p, _ = s.U(A([a]), A([v]), l); p = p[0]; w = (w0+(w1-w0)*tt)/2; y = p[1]-L*tt-(.05*(uu*.5+.5)*ss(.8, 1, tt) if end == 'cut' else .04*(1-np.abs(uu))*ss(.8, 1, tt) if end == 'point' else 0); x = p[0]+side*out*tt+uu*w+tw*np.sin(tt*5+phase)*tt; z0 = p[2]-back*tt**.9+np.sin(tt*6.5+phase)*.016*tt; aq = np.degrees(np.arctan2(x, np.minimum(z0, -.02)+.008)); yq = np.clip(y/s.h, .42, VS); rq = s.HR(aq, yq)+gap+l; zb = -np.sqrt(np.maximum(rq**2-x**2, 1e-4))-.008; up = y/s.h > VS
        for j in range(nv):
            if up[j].any(): q, _ = s.U(np.degrees(np.arctan2(x[j], z0[j]+.008)), np.clip(VS+(y[j]/s.h-VS)*.9, VS, 1.46), l+gap*tt[j]); zb[j] = np.where(up[j], np.minimum(q[:, 2], -.03), zb[j])
        z = np.where(tt < .02, p[2], np.minimum(z0, zb)); z = np.minimum.accumulate(z[::-1], 0)[::-1]*.65+z*.35; z = z+fold*np.cos(uu*2.2+tt*2)*np.clip(tt*3, .1, 1); G = np.stack([x, y, z], -1)
        def wf(q, T=tt.ravel()):
            T = T if len(q) == len(T) else np.clip((p[1]-q[:, 1])/L, 0, 1); W = np.zeros((len(q), NB)); n = 'cp'+(bone or ('L' if side > 0 else 'R')); e = T*3*min(L/.8, 1.); W[:, IX['chest']] = np.maximum(0, 1-e)
            for m in range(3): W[:, IX[n+str(m+1)]] = np.maximum(0, 1-np.abs(e-m-1)) if m < 2 else np.clip(e-2, 0, 1)
            return top4_(W)
        return s.sheet(G, False, wf, slot=slot, inner=slot, in_tone=.8*tone, tone=tone, lip='blr', th=.0035, out=p+A((0, -L/2, .3)), ink=lambda K: K.drape(4, amt, w=.013), co=(uu*30, tt), wrap=0, **{'solid': False, 'tag': 'cape', **kw})
    # 肩当て: 肩を包む鉢と、腕にそって下に重なる板。どれも腕の軸のまわりの曲面にのせる
    def cup(s, t0, r, hh, bulge=.006, tuck=.0, rot=0.):          # 腕の軸のまわりの面。x=まわり(前が+) y=肩側が+
        def f(X, Y, H):
            X, Y, H = A(X), A(Y), A(H)
            def P(X, Y): q = np.clip(Y/hh, -1.6, 1.6); R = r+bulge*(1-q*q)-tuck*np.maximum(q, 0)**2; t = t0-Y/s.L; ph = X/r+rot; c = s.ac(t); return c+s.an*(np.cos(ph)*R)[:, None]+A((0, 0, 1))*(np.sin(ph)*R)[:, None]
            e = .002; p = P(X, Y); n = unit(np.cross(P(X+e, Y)-P(X-e, Y), P(X, Y+e)-P(X, Y-e))); c = s.ac(t0-Y/s.L); n = np.where(((p-c)*n).sum(1, keepdims=True) < 0, -n, n); return p+n*H[:, None], n
        return f
    def wsh(s, p):                          # 肩当ての重み。首側のふちだけ鎖骨に残し、あとは腕と同じに回す(半分ずつ混ぜると、腕を振ったときに縮んで袖へ沈む)
        a = ss(-.17, .02, s.armt(p)); W = np.zeros((len(p), NB)); W[:, IX['clavL']] = 1-a; W[:, IX['armL']] = a; return top4_(W)
    def pauldron(s, R=.088, n=2, slot='metal', rslot='trim', r=.070, poly=None, ridge=0., rim=.007, tone=1., layer='metal', rlayer='metal', gloss=.85, th=.0035, w=None, t0=.012, hh=.060, bulge=.010, tuck=.022, step=.062, rot=0., lw=1., grow=0.):
        k = s.ka**.75; R, r, hh = R*k, r*k, hh*k; w = w or s.wsh
        for i in range(n)[::-1]:
            t = t0+(hh+.012*k)/s.L+step*k/.55*(i+.42); W = s.mixw(armL=1.); S = s.cup(t, r-.0015*(i+1)+grow*(i+1), .034*k, .003, 0., rot); hw = R*lw*(.98-.08*i); q = [(-hw, .034), (hw, .034), (hw*.98, -.008), (hw*.72, -.028), (hw*.30, -.036), (0, -.040), (-hw*.30, -.036), (-hw*.72, -.028), (-hw*.98, -.008)]; s.rimplate(S, [(x, y*k) for x, y in q], rim=.005, th=th, slot=slot, rslot=rslot, w=W, tone=tone*.94, gloss=gloss, layer=layer, rlayer=rlayer)
        S = s.cup(t0, r, hh, bulge*k, tuck*k, rot); a = np.linspace(0, TAU, 27)[:-1]; q = poly or list(zip(np.sign(np.cos(a))*np.abs(np.cos(a))**.8*R*1.04, np.sign(np.sin(a))*np.abs(np.sin(a))**.85*hh*1.12)); s.rimplate(S, q, rim=rim, th=th*1.15, slot=slot, rslot=rslot, w=w, tone=tone, gloss=gloss, layer=layer, rlayer=rlayer, ridge=None if not ridge else (lambda X, Y: ridge*np.exp(-(X/(R*.10))**2)), h=.018); s.shw = w; return S
    # 蝶結び
    def bow(s, p, n, L=.075, w=.050, slot='sub', up=(0, 1, 0), tone=1., weight=None, tails=.0, tw=.035, droop=.25, th=.0025, spread=.5, z=.0, knot=1., amt=1.):
        o, x, y, zz = s.frame(p, n, up); wf = s.one(p, weight) if not callable(weight) else weight
        for sd in (1, -1):
            t = np.linspace(0, 1, 13); u = np.linspace(-1, 1, 6); uu, tt = np.meshgrid(u, t); X = L*np.sin(np.pi*tt)**.75; W = w*(.22+.78*ss(0, .75, X/L))*(1-.10*ss(.8, 1, X/L)); Z = .30*L*np.cos(np.pi*tt)*np.sin(np.pi*tt)**.5+.012; Yc = -droop*X*(X/L); G = o+x*(sd*X)[..., None]+y*(Yc+uu*W/2*(1+.08*np.sin(tt*9)))[..., None]+zz*(Z+.004*np.cos(uu*4))[..., None]; N = gnorm(G, False); c = o+x*sd*L*.55+zz*.012; N = N if ((G-c)*N).sum() > 0 else -N; s.sheet(G, False, wf, slot=slot, inner=slot, in_tone=.62*tone, tone=tone, N=N, lip='lr', th=th, ink=lambda K: K.gather(0., .35, 6, .0040*amt, .006).gather(1., .35, 6, .0040*amt, .006, -1), co=(uu*20, tt), wrap=0, solid=False, tag='bow')
        if tails:
            for sd in (1, -1): t = np.linspace(1, 0, 8); u = np.linspace(-1, 1, 4); uu, tt = np.meshgrid(u, t); W = tw*(.45+.55*ss(0, .5, tt))/2; G = o+x*(sd*(spread*tails*.5*tt+.004)+uu*W)[..., None]+y*(-tails*tt-(.022*(uu*sd*.5+.5))*ss(.8, 1, tt))[..., None]+zz*(.006+z*tt+.006*np.sin(tt*6+sd))[..., None]; s.sheet(G, False, s.wk if weight is None else wf, slot=slot, inner=slot, in_tone=.7*tone, tone=tone*.96, lip='blr', th=th, out=o-zz, ink=lambda K: K.drape(4, .7*amt, w=.007), co=(uu*20, tt), wrap=0, solid=False, tag='bow')
        if knot: v, f = rbox(o+zz*.014, (w*.17*knot, w*.24*knot, .010), .007, np.stack([x, y, zz], 1), 1); s.add(v, f, norms(v, f, same(v)), tone=.5*tone*.94, slot=slot, w=wf)
        return s
    # 毛皮の縁: 道 f(t)→(位置, 外向き) にそって、毛の房をならべる
    def fur(s, f, r=.028, n=60, L=.040, slot='sub', tone=1., weight=None, seed=3, dn=(0, -1, 0), rows=3, spread=1.2, layer='cloth', spots=0, spot=(.17, .15, .17)):
        rg = np.random.default_rng(seed); W = weight or s.wt; t = np.linspace(0, 1, n*2); p, nn = f(t); tg = unit(np.gradient(p, axis=0)); b = unit(np.cross(tg, nn)); m = 8; a = np.linspace(0, TAU, m+1); G = p[:, None]+(nn[:, None]*np.cos(a)[None, :, None]+b[:, None]*np.sin(a)[None, :, None])*r*.46; G = np.transpose(G, (1, 0, 2)); s.sheet(G, False, W, slot=slot, layer=layer, tone=tone*.70, ao=1.6, lip='', out=None, N=unit(G-p[None]), solid=False, tag='fur'); V, F, N, T = [], [], [], []; k = 0
        for j in range(rows):
            for i in range(n):
                q = (i+.5*(j % 2)+rg.uniform(-.3, .3))/n; q = min(max(q, 0), 1); c, e = f(A([q])); c, e = c[0], e[0]; ii = min(int(q*(2*n-1)), 2*n-1); bb, tt = b[ii], tg[ii]; th = (j/(max(rows-1, 1))-.5)*2*spread+(.28 if 0 < j < rows-1 else 0)+rg.uniform(-.30, .30); d = unit(e*np.cos(th)+bb*np.sin(th)); sd = tt; root = c+d*r*.40; l = L*rg.uniform(.75, 1.2); kk = max(0., -(d @ A(dn))); sw = .16*np.sin(q*41+j*2.1)+rg.uniform(-.12, .12); g = A(dn)*1.
                # 房: 根もとは外へ立ち、先は重さで垂れる。上向きの房は外側へ寝かせる
                P1 = root+d*l*(.42-.12*kk)+e*l*.22*kk; P2 = root+d*l*(.50-.34*kk)+e*l*(.10+.52*kk)+g*l*(.66-.40*kk)+sd*sw*l; wd = r*.42*rg.uniform(.75, 1.2); tn = tone*rg.uniform(.95, 1.05)
                for m, u in enumerate((0., .36, .70)):
                    c0 = root*(1-u)**2+P1*2*u*(1-u)+P2*u*u; ax = unit((P1-root)*(1-u)+(P2-P1)*u); x_ = unit(sd-ax*(sd @ ax)); no = unit(np.cross(x_, ax)); no = no if no @ unit(d+e) > 0 else -no; w_ = wd*(.92, 1.08, .66)[m]; V += [c0-x_*w_-no*w_*.42, c0+no*w_*.22, c0+x_*w_-no*w_*.42]; N += [unit(no*.7+e*.4-x_*.62), unit(no*.7+e*.4), unit(no*.7+e*.4+x_*.62)]; T += [tn*(.66, .90, 1.05)[m]]*3
                V.append(P2); N.append(unit(no*.7+e*.4)); dk = spots and j == rows-1 and i % spots == spots//2; T.append(A(spot)*(1. if np.ndim(tone) else 2.) if dk else tn*1.14)
                F += [(k+a_, k+b_, k+c_) for a_, b_, c_ in ((0, 1, 4), (0, 4, 3), (1, 2, 5), (1, 5, 4), (3, 4, 7), (3, 7, 6), (4, 5, 8), (4, 8, 7), (6, 7, 9), (7, 8, 9))]; k += 10
        V, F, N, T, n = A(V), np.array(F), A(N), A(T), len(V); F = np.where(((fnorm(V, F)*N[F[:, 0]]).sum(1) < 0)[:, None], F[:, ::-1], F); T2 = T.copy(); T2 *= .80          # 毛先は薄い一枚なので、裏も同じ毛の色で張る(張らないと、墨の線の裏が黒い板に見える)
        s.add(np.r_[V, V], np.r_[F, F[:, ::-1]+n], np.r_[N, N], tone=(.5 if np.ndim(tone) == 0 else 1)*np.r_[T, T2], slot=slot, layer=layer, w=W, wid=np.tile(A([.1]*3+[.3]*3+[.45]*3+[.5]), 2*n//10), ao=1.7, occ=False, tag='fur'); return s
    def cull(s, near=.030, rays=64):           # 重ね着の下に、ぴったりかくれて見えない面をはぶく。揺れるもの(すそ・外套・髪)はおおいに数えない
        # 何枚目の服か(肌は0枚目、袖は胴と同じ枚数)を数え、上に着た服の裏を見上げる位置の面も、かくれているとみなす(腕を回した時に、肩から肌や肌着が突きでないように)
        from arch_ray import Rays
        L = s.P.L; sp = [i for b, i in IX.items() if b[:2] in ('sk', 'cp', 'hr')]; ov, of, k = [], [], 0; n0 = sum(len(p['f']) for p in L); g = 0; old = None; tight = []
        for p in L:
            b, w = p['W']; loose = (np.isin(b, sp)*w).sum(1) > 20; f = p['f'][~loose[p['f']].any(1)]
            if p['occ'] and len(f): ov.append(p['v']); of.append(f+k); k += len(p['v'])
            t = p.get('tag'); g += t == 'top' and old != 'top'; old = t; p['lap'] = 0 if t == 'skin' else g
            if t in ('top', 'arm') and not p.get('lin') and len(f): tight.append((g, p['v'], np.where(((fnorm(p['v'], f)*p['n'][f].mean(1)).sum(1) < 0)[:, None], f[:, ::-1], f)))
        R = Rays(np.concatenate(ov), np.concatenate(of)); low = 1.0*s.h; over = {}
        for i in {p['lap'] for p in L}:
            T = [q for q in tight if q[0] > i]
            if T: at = np.cumsum([0]+[len(q[1]) for q in T]); over[i] = Rays(np.concatenate([q[1] for q in T]), np.concatenate([q[2]+k for q, k in zip(T, at)]))
        for p in L:
            v, f, n = p['v'], p['f'], p['n']; Q = over.get(p['lap']); see = (lambda P, N: R.peek(Q, P, N, near, .15, rays)) if Q else (lambda P, N: R.open(P, N, near, rays)); a = see(v, n); fn = fnorm(v, f); fn = np.where((fn*n[f].mean(1)).sum(1, keepdims=True) < 0, -fn, fn); m = see(v[f].mean(1), unit(fn+1e-9)); b, w = p['W']; loose = (np.isin(b, sp)*w).sum(1) > 20
            leg = v[:, 1] < low; arm = np.abs(v[:, 0]) > .155*s.b; tol = .035 if Q else .001; keep = (a[f].max(1) > tol) | (m > tol) | loose[f].any(1) | (leg & ~arm)[f].any(1)
            if getattr(s, 'bare', None) is not None and (p.get('tag') == 'skin' or p.get('lin')): keep |= (arm & (s.armt(np.c_[np.abs(v[:, 0]), v[:, 1:]]) > s.bare))[f].all(1)
            if keep.all(): continue
            f = f[keep]; u = np.unique(f); q = np.full(len(v), -1); q[u] = np.arange(len(u)); p['f'] = q[f]
            for key in ('v', 'n', 'uv', 'uv2', 'tan', 'col', 'mat', 'o', 'wid', 'ao'):
                if p.get(key) is not None: p[key] = p[key][u]
            p['W'] = (b[u], w[u])
        L[:] = [p for p in L if len(p['f'])]; s.culled = (n0, sum(len(p['f']) for p in L)); print('  かくれ面', s.culled) if os.environ.get('SHOWCULL') else None; return s
    def sink(s):          # 重ね着の揺れる布に、奥行きの段の印をつける(tan の z: 1枚 -.25、2枚から -.5。裏地は -.7 から 1枚ごとに -.1)。描く時にその分だけ奥へ下げ、脚を上げても、下の布が上の布から透けて出ないようにする。数えるのは外側に重なる布の枚数(葉や花びらは布のしわに沿わないので、布の上なら 1.3枚、葉どうしなら 0.7枚と数える)。裏地は中から見るので、枚数の分だけ逆に手前へ
        lo, hi = IX['skF1'], IX['cpR3']; C = []; T = []; b = np.random.default_rng(1).dirichlet((.8, .8, .8), 40); fat = lambda m, f: f(f(m, size=(5, 1), mode='nearest'), size=(1, 7), mode='wrap')
        for k, p in enumerate(s.P.L):
            if p.get('lin') and not p.get('anc') and not (p['tan'][:, 2] > .75).any(): p['tan'][:, 2] = -.7
            if p['W'] is None or p.get('anc') or not len(p['f']) or (p['tan'][:, 2] > .75).any(): continue
            bi, w = p['W']; on = (w*((bi >= lo) & (bi <= hi))).sum(1) > .01
            if on.mean() < .3: continue
            T.append((k, p, on))
            if p.get('lin') or p['tag'] not in ('skirt', 'blade'): continue
            a, v, r = s._rad(np.einsum('kc,fcx->fkx', b, p['v'][p['f']]).reshape(-1, 3)); c = (np.clip(np.round(v/.01).astype(int), 0, 151), np.round((a+180)/3).astype(int) % 120); hi_ = np.zeros((152, 120)); np.maximum.at(hi_, c, r); C.append((k, fat(hi_, maximum_filter), p['tag'] == 'blade'))
        for k, p, on in T:
            a, v, r = s._rad(p['v']); c = (np.clip(np.round(v/.01).astype(int), 0, 151), np.round((a+180)/3).astype(int) % 120); n = sum((h[c] > r-.001)*(1. if not lf else .667 if p['tag'] == 'blade' else 1.333) for j, h, lf in C if j > k)+0*r; q = on & (n > 0); m = np.minimum(n[q], 2); p['tan'][q, 2] = -.7-.1*m if p.get('lin') else -.25*m
    def pack(s, pal=None, **k):
        s.sink(); os.environ.get('NOCULL') or s.cull(); L = s.P.L; g = 2; fold = None
        if s.tiles:
            used = sorted({p['tile'] for p in L if p.get('tile') is not None}); order = sorted(used, key=lambda i: -s.tiles[i][0].shape[0]); area = sum((s.tiles[i][0].shape[0]+2*g)*(s.tiles[i][0].shape[1]+2*g) for i in used); AW = 512 if area < 512*380 else 1024; pos = {}; x = y = 0; y = 0; sh = []       # 棚につめる
            x0, y0, hh = 6, 0, 0
            for i in order:
                h, w = s.tiles[i][0].shape; h, w = h+2*g, w+2*g; k_ = next((q for q in sh if q[2]+w <= AW and q[1] >= h), None)
                if k_ is None: k_ = [y, h, 6 if not sh else 0]; sh.append(k_); y += h
                pos[i] = (k_[2]+g, k_[0]+g); k_[2] += w
            AH = int(np.ceil(y/64)*64); at = np.zeros((AH, AW)); mx = max(np.abs(s.tiles[i][0]).max() for i in used); mx = min(max(mx, 1e-4), .012)
            for i in used: h, cl = s.tiles[i]; q = np.pad(h, ((g, g), (0, 0)), mode='edge'); q = np.pad(q, ((0, 0), (g, g)), mode='wrap' if cl else 'edge') if not cl else np.concatenate([q[:, -g-1:-1], q, q[:, 1:g+1]], 1); X, Y = pos[i]; at[Y-g:Y-g+q.shape[0], X-g:X-g+q.shape[1]] = q
            from PIL import Image
            im = Image.fromarray(np.round(np.clip(at/(2*mx)+.5, 0, 1)*255).astype(np.uint8)); bf = io.BytesIO(); im.convert('RGB').save(bf, 'WEBP', quality=88, method=6); fold = (bf.getvalue(), AW, AH, 2*mx); s.atlas = im
            for p in L:
                if p.get('tile') is not None: h, w = s.tiles[p['tile']][0].shape; X, Y = pos[p['tile']]; p['uv2'] = np.stack([(X+.5+p['uv2'][:, 0]*(w-1))/AW, (Y+.5+p['uv2'][:, 1]*(h-1))/AH], 1)
                else: p['uv2'] = np.zeros((len(p['v']), 2))
        m = s.P.pack(meta=dict(pal=pal or {}, **s.meta), ao=s.occ, **k); m['fold'] = fold; return m
