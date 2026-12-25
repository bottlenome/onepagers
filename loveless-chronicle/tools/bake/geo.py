"""面を直接つくる道具箱: 格子・管・板・縁かざり・折り目、重みと遮蔽つきの部品のまとめ"""
import numpy as np
from scipy.interpolate import PchipInterpolator, CubicSpline, RectBivariateSpline
import triangle as TR
A = lambda v: np.asarray(v, float)
ss = lambda a, b, x: (lambda t: t*t*(3-2*t))(np.clip((np.asarray(x, float)-a)/(b-a), 0, 1))
mix = lambda a, b, t: a*(1-t)+b*t
unit = lambda v: v/np.maximum(np.linalg.norm(v, axis=-1, keepdims=True), 1e-12)
def crv(pts):                             # 折れ線を、行きすぎのない曲線に
    p = A(pts); p = p[np.argsort(p[:, 0], kind='stable')]; f = PchipInterpolator(p[:, 0], p[:, 1:] if p.shape[1] > 2 else p[:, 1]); a, b = p[0, 0], p[-1, 0]; return lambda t: f(np.clip(t, a, b))
def path(pts, n, closed=False, dense=400):          # 点列をなめらかにつなぎ、等間隔の n 点に
    p = A(pts); d = np.linalg.norm(np.diff(p, axis=0), axis=1); k = np.r_[0, np.cumsum(np.maximum(d, 1e-9)**.5)]; f = CubicSpline(k, p, bc_type='periodic' if closed else 'natural') if len(p) > 2 else (lambda t: p[0]+(p[1]-p[0])*(np.asarray(t)/k[-1])[:, None]); q = f(np.linspace(0, k[-1], dense)); l = np.r_[0, np.cumsum(np.linalg.norm(np.diff(q, axis=0), axis=1))]; t = np.linspace(0, l[-1], n); return np.stack([np.interp(t, l, q[:, i]) for i in range(q.shape[1])], 1)
def arclen(p): return np.r_[0, np.cumsum(np.linalg.norm(np.diff(p, axis=0), axis=1))]
def quads(nu, nv, closed=False, flip=False):          # 頂点は [行 v][列 u]。閉じた輪では列は nu 個
    m = nu if closed else nu+1; i = np.arange(nu); j = np.arange(nv)[:, None]; a = (j*m+i).ravel(); b = (j*m+(i+1) % m).ravel(); c, d = a+m, b+m; f = np.concatenate([np.stack([a, b, c], 1), np.stack([b, d, c], 1)]); return f[:, ::-1] if flip else f
def fnorm(v, f): return np.cross(v[f[:, 1]]-v[f[:, 0]], v[f[:, 2]]-v[f[:, 0]])
def norms(v, f, key=None):
    fn = fnorm(v, f); k = np.arange(len(v)) if key is None else key; o = np.zeros((k.max()+1, 3)); [np.add.at(o, k[f[:, i]], fn) for i in range(3)]; return unit(o[k])
def same(v, eps=5e-5): return np.unique(np.round(v/eps).astype(np.int64), axis=0, return_inverse=True)[1].ravel()
def crease(v, f, ang=38, *attrs):                 # 角度のきつい辺で頂点を分け、面ごとになめらかな法線をつける
    key = same(v); fn = unit(fnorm(v, f)); ar = np.linalg.norm(fnorm(v, f), axis=1); ca = np.cos(np.radians(ang)); inc = {}
    for t in range(len(f)):
        for c in range(3): inc.setdefault(key[f[t, c]], []).append(t)
    cn = np.zeros((len(f), 3, 3))
    for t in range(len(f)):
        for c in range(3): L = inc[key[f[t, c]]]; L = np.array(L); w = fn[L] @ fn[t] > ca; cn[t, c] = (fn[L[w]]*ar[L[w], None]).sum(0)
    cn = unit(cn); flat = np.c_[f.ravel(), np.round(cn.reshape(-1, 3)*200).astype(int)]; u, ix, inv = np.unique(flat, axis=0, return_index=True, return_inverse=True); src = f.ravel()[ix]; return (v[src], inv.ravel().reshape(-1, 3), cn.reshape(-1, 3)[ix]) + tuple(a[src] if a is not None else None for a in attrs)
def weld(parts):                       # [(v, f, …)] をつなげる
    k = np.cumsum([0]+[len(p[0]) for p in parts]); return (np.concatenate([p[0] for p in parts]), np.concatenate([p[1]+k[i] for i, p in enumerate(parts)])) + tuple(np.concatenate([p[j] for p in parts]) for j in range(2, len(parts[0])))
def clean(v, f, *attrs):                 # つぶれた面と使わない頂点を捨てる
    k = same(v, 1e-6); g = (k[f[:, 0]] != k[f[:, 1]]) & (k[f[:, 1]] != k[f[:, 2]]) & (k[f[:, 2]] != k[f[:, 0]]); f = f[g]; u, inv = np.unique(f, return_inverse=True); return (v[u], inv.reshape(-1, 3)) + tuple(a[u] if a is not None else None for a in attrs)

# ---- 平らな形を面で埋める ----
def cdt(loops, holes=(), h=.012, inner=None):
    """loops: 閉じた輪(2D)の並び。いちばん外が loops[0]、あとは中の輪(板の段)。h: 面の細かさ"""
    pts = np.concatenate([A(l) for l in loops]); seg = []; k = 0
    for l in loops: n = len(l); seg += [(k+i, k+(i+1) % n) for i in range(n)]; k += n
    if inner is not None and len(inner): pts = np.concatenate([pts, A(inner)])
    d = dict(vertices=pts, segments=np.array(seg)); 
    if len(holes): d['holes'] = [list(map(float, q)) for q in holes]
    T = TR.triangulate(d, f'pYYq20a{.6*h*h:.9f}'); v, f = T['vertices'], T['triangles']; e1, e2 = v[f[:, 1]]-v[f[:, 0]], v[f[:, 2]]-v[f[:, 0]]; ar = e1[:, 0]*e2[:, 1]-e1[:, 1]*e2[:, 0]; return v, np.where(ar[:, None] < 0, f[:, ::-1], f)
def resample(poly, h, sharp=35):          # 輪郭を間隔 h で打ち直す。とがった角は残す
    p = A(poly); n = len(p); d1 = unit(p-np.roll(p, 1, 0)); d2 = unit(np.roll(p, -1, 0)-p); c = [i for i in range(n) if (d1[i]*d2[i]).sum() < np.cos(np.radians(sharp))]
    if not c: L = np.r_[0, np.cumsum(np.linalg.norm(np.roll(p, -1, 0)-p, axis=1))]; m = max(int(round(L[-1]/h)), 6); t = np.linspace(0, L[-1], m, endpoint=False); q = np.concatenate([p, p[:1]]); return np.stack([np.interp(t, L, q[:, i]) for i in range(2)], 1)
    o = []
    for a, b in zip(c, c[1:]+[c[0]+n]): q = p[np.arange(a, b+1) % n]; L = np.r_[0, np.cumsum(np.linalg.norm(np.diff(q, axis=0), axis=1))]; m = max(int(round(L[-1]/h)), 1); t = np.linspace(0, L[-1], m, endpoint=False); o.append(np.stack([np.interp(t, L, q[:, i]) for i in range(2)], 1))
    return np.concatenate(o)
def area2(p): p = A(p); q = np.roll(p, -1, 0); return .5*(p[:, 0]*q[:, 1]-q[:, 0]*p[:, 1]).sum()
def inset(p, d):                       # 輪を内側へ d 縮める(角は鋭さに応じて伸ばす)
    p = A(p); s = 1 if area2(p) > 0 else -1; e = unit(np.roll(p, -1, 0)-p); n = np.c_[-e[:, 1], e[:, 0]]*s; m = unit(n+np.roll(n, 1, 0)); k = np.clip(1/np.maximum((m*n).sum(1), .35), 1, 2.4); return p+m*(d*k)[:, None]
def smooth2(p, k=2, w=.5):               # かどをまるめる
    p = A(p)
    for _ in range(k): q = np.roll(p, -1, 0); p = np.stack([p*(1-w/2)+q*w/2, p*w/2+q*(1-w/2)], 1).reshape(-1, 2)
    return p

class Surf:
    """(u, v) → 立体。格子の点からなめらかな面をつくり、位置と外向きを返す"""
    def __init__(s, P, closed=False, out=None):         # P[nv][nu][3]。u, v は 0〜1
        P = A(P); nv, nu = P.shape[:2]; s.closed = closed; u = np.linspace(0, 1, nu); v = np.linspace(0, 1, nv)
        if closed: k = 4; P = np.concatenate([P[:, -k-1:-1], P, P[:, 1:k+1]], 1); du = 1/(nu-1); u = np.linspace(-k*du, 1+k*du, nu+2*k)
        s.f = [RectBivariateSpline(v, u, P[:, :, i], kx=min(3, nv-1), ky=min(3, nu-1)) for i in range(3)]; s.sg = 1.; 
        if out is not None: p, n = s(np.array([.5]), np.array([.5])); s.sg = 1. if ((p-A(out)) @ n[0])[0] > 0 else -1.
    def __call__(s, u, v, lift=0.):
        u, v = A(u), A(v); u = u % 1. if s.closed else u; p = np.stack([f(v, u, grid=False) for f in s.f], -1); du = np.stack([f(v, u, dy=1, grid=False) for f in s.f], -1); dv = np.stack([f(v, u, dx=1, grid=False) for f in s.f], -1); n = unit(np.cross(du, dv))*s.sg; return p+n*np.asarray(lift, float)[..., None] if np.ndim(lift) else p+n*lift, n

# ---- 部品 ----
LY = dict(none=0, cloth=1, leather=2, metal=3, wood=4, skin=5, scale=10, fur=11, bone=12, paper=14, hair=15)
SL = dict(raw=0, main=1, sub=2, trim=3, hair=4, skin=5, leather=6, metal=7, glow=8)
def tone(k, hue=(0, 0, 0)): return np.clip(.5*k+A(hue), 0, 1)
class Part:
    def __init__(s): s.L = []
    def add(s, v, f, n=None, uv=None, tan=None, tone=.5, layer='cloth', slot='main', em=0, gloss=0, wid=1., w=None, ao=None, ang=None, pat=0, pslot='trim', pk=1., col=None, tag=None, occ=True, uv2=None):
        v, f = A(v), np.asarray(f, int); k = len(v); uv = np.zeros((k, 2)) if uv is None else np.broadcast_to(A(uv), (k, 2)).copy(); wid = np.broadcast_to(np.asarray(wid, float), (k,)).copy(); tone = np.broadcast_to(np.atleast_1d(A(tone))[..., None] if np.ndim(tone) == 1 and len(np.atleast_1d(tone)) == k and k != 3 else A(tone), (k, 3)).copy(); gl = np.broadcast_to(np.asarray(gloss, float), (k,)).copy(); ex = np.broadcast_to(np.asarray(em, float), (k,)).copy(); W = None if w is None else (w if isinstance(w, tuple) else w(v))
        if tan is not None: tan = np.broadcast_to(A(tan), (k, 4)).copy()
        uv2 = np.zeros((k, 2)) if uv2 is None else np.broadcast_to(A(uv2), (k, 2)).copy(); aoo = None if ao is None else np.broadcast_to(np.asarray(ao, float), (k,)).copy(); extra = [uv, uv2, wid, tone, gl, ex, tan, aoo, None if W is None else W[0], None if W is None else W[1], n]
        if ang is not None: r = crease(v, f, ang, *extra); v, f, n = r[:3]; uv, uv2, wid, tone, gl, ex, tan, aoo, w0, w1, _ = r[3:]; W = None if w0 is None else (w0, w1); k = len(v)
        if n is None: n = norms(v, f)
        o = norms(v, f, same(v)); sl = SL[slot] if isinstance(slot, str) else slot; ly = LY[layer] if isinstance(layer, str) else layer
        if tan is None: tan = np.tile([SL[pslot]/127, pk, 0, pat/127], (k, 1))
        s.L.append(dict(v=v, f=f, n=n, uv=uv, uv2=uv2, tan=tan, col=tone, mat=np.c_[np.full(k, ly), ex*255, gl*255, np.full(k, sl)], o=o, wid=wid, W=W, ao=aoo, tag=tag, occ=occ)); return s.L[-1]
    def join(s, other): s.L += other.L; return s
    def pack(s, ao=None, meta=None, rays=48, dist=.10, floor=None, eps=.0012, amin=0.):
        """ao: まわりを暗くする物の面 [(v, f)…](自分の面は自動で入る)"""
        from arch_ray import Rays
        L = s.L; k = np.cumsum([0]+[len(p['v']) for p in L]); v = np.concatenate([p['v'] for p in L]); f = np.concatenate([p['f']+k[i] for i, p in enumerate(L)]); n = np.concatenate([p['n'] for p in L]); oc = [(p['v'], p['f']) for p in L if p['occ']]+list(ao or []); ov, of = weld(oc) if oc else (v, f); a = Rays(ov, of).ao(v, n, dist=dist, rays=rays, eps=eps); a = np.clip((a-amin)/(1-amin), 0, 1)
        for i, p in enumerate(L):
            if p['ao'] is not None: a[k[i]:k[i+1]] *= p['ao']
            if p.get('flo') is not None: a[k[i]:k[i+1]] = p['flo']+(1-p['flo'])*a[k[i]:k[i+1]]          # 暗くなりすぎない下限
        W = [p['W'] for p in L]; g = lambda q: np.concatenate([p[q] for p in L]); return dict(v=v.astype(np.float32), f=f.astype(np.int32), n=n.astype(np.float32), uv=g('uv'), uv2=g('uv2'), tan=g('tan'), out=np.c_[g('o'), g('wid')], c=np.clip(np.c_[g('col'), a], 0, 1), m=np.clip(g('mat'), 0, 255), b=np.concatenate([w[0] for w in W]) if W[0] is not None else None, w=np.concatenate([w[1] for w in W]) if W[0] is not None else None, meta=meta or {})

# ---- 形 ----
def grid(P, closed=False, flip=False, uv=None):
    P = A(P); nv, nu = P.shape[:2]; f = quads(nu-1, nv-1, False, flip); v = P.reshape(-1, 3); return (v, f) if uv is None else (v, f, A(uv).reshape(-1, 2))
def frames(p, up):                       # 道すじの向き・横・上
    t = np.gradient(p, axis=0); t = unit(t); u = np.broadcast_to(A(up), p.shape); b = unit(np.cross(t, u)); return t, b, np.cross(b, t)
def sweep(p, up, sec, close=True, caps=True, scale=None):
    """道すじ p に沿って断面 sec[(横, 上)] を通す。sec は輪(反時計まわり)か、点ごとの配列 [n][m][2]"""
    p = A(p); n = len(p); t, b, u = frames(p, up); S = A(sec); S = np.broadcast_to(S, (n,)+S.shape[-2:]).copy(); m = S.shape[1]
    if scale is not None: S *= A(scale).reshape(n, -1, 1) if np.ndim(scale) == 1 else A(scale)[:, None, :]
    v = p[:, None]+b[:, None]*S[:, :, :1]+u[:, None]*S[:, :, 1:]; V = v.reshape(-1, 3); f = quads(m if close else m-1, n-1, close, True); F = [f]; l = arclen(p); per = np.r_[0, np.cumsum(np.linalg.norm(np.diff(np.concatenate([S[0], S[0][:1]]), axis=0), axis=1))]; uv = np.stack([np.repeat(l, m), np.tile(per[:m], n)], 1)
    if caps and close:
        for e, r in ((0, 1), (n-1, 0)): c = len(V); V = np.concatenate([V, v[e].mean(0, keepdims=True)]); uv = np.concatenate([uv, uv[e*m:e*m+1]]); i = np.arange(m); q = np.stack([e*m+i, e*m+(i+1) % m, np.full(m, c)], 1); F.append(q if r else q[:, ::-1])
    return V, np.concatenate(F), uv
ring = lambda n, a=1., b=1., ph=0.: np.stack([np.cos(np.arange(n)/n*2*np.pi+ph)*a, np.sin(np.arange(n)/n*2*np.pi+ph)*b], 1)
def lathe(prof, n=28, c=(0, 0, 0), ax=(0, 1, 0), x=None, sx=1., a0=0., a1=360.):
    """prof [(半径, 高さ)…] を軸 ax のまわりに回す"""
    p = A(prof); ax = unit(A(ax)); x = unit(np.cross(ax, [0, 0, 1.] if abs(ax[2]) < .9 else [1., 0, 0])) if x is None else unit(A(x)-ax*(A(x) @ ax)); y = np.cross(ax, x); full = a1-a0 >= 359.9; th = np.radians(np.linspace(a0, a1, n+1)); V = A(c)+p[:, 1][:, None, None]*ax+p[:, 0][:, None, None]*(np.cos(th)[None, :, None]*x*sx+np.sin(th)[None, :, None]*y); s_ = arclen(p); uv = np.stack(np.broadcast_arrays((th*p[:, 0].max())[None], s_[:, None]), -1); return grid(V, False, True, uv)
def rbox(c, h, r, R=None, n=2):            # かどの丸い箱
    c, h = A(c), A(h); q = []
    m = n+1; g = np.linspace(-1, 1, 2*m); 
    for ax in range(3):
        for sg in (1, -1):
            a, b = (ax+1) % 3, (ax+2) % 3; ca = np.r_[-h[a], -h[a]+r*np.linspace(.4, 1, n), h[a]-r*np.linspace(1, .4, n), h[a]]; cb = np.r_[-h[b], -h[b]+r*np.linspace(.4, 1, n), h[b]-r*np.linspace(1, .4, n), h[b]]; X, Y = np.meshgrid(ca, cb); P = np.zeros(X.shape+(3,)); P[..., a] = X; P[..., b] = Y; P[..., ax] = sg*h[ax]; core = np.clip(P, -(h-r), h-r); d = P-core; P = core+unit(d)*r; q.append(grid(P, False, sg < 0))
    v, f = weld(q); v = v if R is None else v @ A(R).T; return v+c, f
def plate(S, poly, th=.004, bev=.0025, h=.014, dome=0., ridge=None, back=False, sharp=35, steps=None, uvscale=1.):
    """面 S の上に、輪郭 poly(面の座標 uv)の板を置く。S: f(x, y, 高さ) → (位置, 外向き)。poly の単位は S しだい(ふつうは m)
       縁は bev の幅で落とす。dome: 中央のふくらみ / ridge(x, y): 高さの足し分"""
    p = resample(poly, h, sharp); p = p if area2(p) > 0 else p[::-1]; st = steps or [(0, 0.), (.0, .55), (bev*.45, .90), (bev, 1.)]; loops, hs, ds = [], [], []
    for d, k in st:
        if d == 0: loops.append(p); hs.append(k); ds.append(0); continue
        loops.append(inset(p, d)); hs.append(k); ds.append(d)
    top = [l for l, d in zip(loops, ds) if d > 0]; v2, f = cdt(top, (), h); n = sum(len(l) for l in top); H = np.concatenate([np.full(len(l), hs[i]) for i, l in enumerate(loops) if ds[i] > 0]+[np.ones(len(v2)-n)*hs[-1]])*th
    from scipy.spatial import cKDTree
    dist = cKDTree(resample(poly, h*.25, sharp)).query(v2)[0]; R = max(dist.max(), 1e-6)
    if dome: H = H+dome*(1-(1-np.clip(dist/R, 0, 1))**2)
    if ridge is not None: H = H+ridge(v2[:, 0], v2[:, 1])*ss(bev*.8, bev*2.2, dist)
    parts = [(v2, f, H, dist)]; k = len(v2); m = len(p); side = [l for l, d in zip(loops, ds) if d == 0]; sh = [hs[i]*th for i in range(len(loops)) if ds[i] == 0]; V = [v2]; HH = [H]; DD = [dist]; F = [f]; prev = np.arange(m)
    for l, hh in list(zip(side, sh))[::-1]: idx = np.arange(m)+k; V.append(l); HH.append(np.full(m, hh)); DD.append(np.zeros(m)); i = np.arange(m); j = (i+1) % m; F.append(np.concatenate([np.stack([prev[i], idx[i], idx[j]], 1), np.stack([prev[i], idx[j], prev[j]], 1)])); prev = idx; k += m
    V = np.concatenate(V); HH = np.concatenate(HH); DD = np.concatenate(DD); F = np.concatenate(F); P, N = S(V[:, 0], V[:, 1], HH); t = P[F]; q = np.cross(t[:, 1]-t[:, 0], t[:, 2]-t[:, 0]); s = (q*N[F[:, 0]]).sum(); F = F if s > 0 else F[:, ::-1]; per = np.zeros(len(V)); return P, F, np.c_[V*uvscale, DD][:, [0, 1]], DD
