"""建物づくりの道具箱。
面取りした木組み、瓦を一枚ずつ葺いた屋根、石畳、樽や荷車…を式で組み、最後に手描きのゆがみ・遮蔽・夜の灯りを焼き込む。
正面は +z、上は +y、単位は m。質感番号と配色枠は docs/design.md・docs/places.md のとおり。"""
import numpy as np, json, gzip, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from arch_ray import Rays
from arch_mend import mend
NON, CLO, LEA, MET, WOOD, STN, TIL, PLA, ROC, BAR, SCA, FUR, BON, GRS, PAP, HAI = range(16)
# 質感テクスチャを 1m あたり何枚分貼るか
US = {NON: .3, CLO: 2., LEA: 1., MET: 1., WOOD: .9, STN: .46, TIL: .28, PLA: .30, ROC: .30, BAR: .35, SCA: 1., FUR: .8, BON: 1., GRS: .42, PAP: .35, HAI: 1.}
NIGHT, FIRE, FLAP, GLOW, WATER, SHAFT = 9, 10, 11, 12, 13, 14        # 配色枠(13 は水面、14 は光の筋)
TAU = 2*np.pi
A = lambda v: np.asarray(v, float)
def hexc(h): h = h.lstrip('#'); return np.array([int(h[i:i+2], 16)/255 for i in (0, 2, 4)])
def lerp(a, b, t): return a + (b-a)*t
def sstep(a, b, x): t = np.clip((np.asarray(x, float)-a)/(b-a), 0, 1); return t*t*(3-2*t)
def unit(v): v = A(v); return v/np.maximum(np.linalg.norm(v, axis=-1, keepdims=True), 1e-9)

class Paint:
    """塗り: 質感・色・配色枠・光沢・発光。slot 1〜4 の時の色は 0.5 を中心にした濃淡"""
    __slots__ = ('surf', 'col', 'slot', 'gloss', 'em', 'var', 'hue', 'us', 'dirt')
    def __init__(s, surf, col='#808080', slot=0, gloss=.12, em=0., var=.07, hue=.02, us=None, dirt=0.): s.surf = surf; s.col = hexc(col) if isinstance(col, str) else A(col); s.slot = slot; s.gloss = gloss; s.em = em; s.var = var; s.hue = hue; s.us = US[surf] if us is None else us; s.dirt = dirt
    def but(s, **k):
        p = Paint(s.surf, s.col, s.slot, s.gloss, s.em, s.var, s.hue, s.us, s.dirt)
        if 'surf' in k and 'us' not in k: p.us = US[k['surf']]
        for a, v in k.items(): setattr(p, a, hexc(v) if a == 'col' and isinstance(v, str) else v)
        return p
    def dim(s, f): return s.but(col=np.clip(s.col*f, 0, 1))

# よく使う塗り
WALL = Paint(PLA, slot=1, gloss=.04, var=.03, hue=.01, dirt=1.); ROOF = Paint(ROC, slot=2, gloss=.10, var=.13, hue=.03, us=.9); TIMB = Paint(WOOD, slot=3, gloss=.10, var=.10); CLOTH = Paint(CLO, slot=4, gloss=.05, var=.04)
DARKWOOD = Paint(WOOD, '#7a5a44', var=.12); OAK = Paint(WOOD, '#ab835c', var=.12); PALEWOOD = Paint(WOOD, '#c8aa80', var=.12); GREYWOOD = Paint(WOOD, '#a0968a', var=.12); PLANK = Paint(WOOD, '#b9935f', var=.14, us=2.)
STONE = Paint(ROC, '#b3aa9c', var=.12, hue=.03, us=.8, dirt=.6); BRICKS = Paint(STN, '#b5ab9d', var=.05, dirt=1.); MORTAR = Paint(PLA, '#8b8277', var=.03)
IRON = Paint(MET, '#4a4a52', gloss=.45, var=.08); BRASS = Paint(MET, '#c79a4e', gloss=.8, var=.06); GOLD = Paint(MET, '#e2b65c', gloss=.9, var=.05); GLASS = Paint(NON, '#ffcb7c', slot=NIGHT, em=1., gloss=.9, var=.10); DARKGLASS = GLASS.but(em=0.)
FLAME = Paint(NON, '#ffb04a', slot=FIRE, em=1., var=.05); ROPE = Paint(FUR, '#b79c6d', var=.08, us=3.); THATCH = Paint(FUR, '#d6ba88', var=.05, hue=.02, us=.75); SOIL = Paint(GRS, '#6b5138', var=.05); HAY = Paint(FUR, '#d9b862', var=.10, us=1.2)
CLAY = Paint(PLA, '#b9694a', var=.08, us=1.); CREAM = Paint(CLO, '#efe4cc', var=.03); INK = Paint(NON, '#1d1a26', var=.02)

class K:
    """部品をためる作業台。at() で座標を入れ子にできる"""
    def __init__(s, seed=1, lo=0):
        """lo: 0=近景 1=中景 2=遠景(ごく粗い)"""
        s.r = np.random.default_rng(seed); s.seed = seed; s.thin = False; s.low = 0.; s.mended = []; s.lo = bool(lo); s.far = lo == 2; s.M = np.eye(4); s.buf = []; s.leaf = []; s.walls = []; s.posts = []; s.floors = []; s.lights = []; s.pal = {}; s.warps = []; s.ground = 0.; s.aod = 2.4; s.smoke = []; s.marks = {}; s.meta = {}; s.tiny = .5; s.fade = None
    # ---- 座標 ----
    def at(s, x=0, y=0, z=0, yaw=0., pitch=0., roll=0., sc=1.): return _At(s, x, y, z, yaw, pitch, roll, sc)
    def mat(s, M): return _At(s, M=M)
    def on(s, at, f, *a, **k):
        """at の座標で一つだけ置く。f は関数か、K のメソッド名"""
        with s.at(*at): return getattr(s, f)(*a, **k) if isinstance(f, str) else f(s, *a, **k)
    def face(s, p, yaw): return s.at(p[0], p[1], p[2], yaw)
    def u(s, a=0., b=1.): return float(s.r.uniform(a, b))
    def pick(s, L): return L[int(s.r.integers(len(L)))]
    def pt(s, p): return (s.M[:3, :3] @ A(p)) + s.M[:3, 3]
    def yaw(s): return float(np.arctan2(s.M[0, 2], s.M[2, 2]))
    def sc(s): return float(np.linalg.norm(s.M[:3, 1]))
    # ---- 当たり・灯り ----
    def wall(s, cx, cz, hx, hz, a=0., y0=0., y1=3.): p = s.pt((cx, y0, cz)); k = s.sc(); s.walls.append([p[0], p[2], hx*k, hz*k, s.yaw()+a, p[1], p[1]+(y1-y0)*k])
    def post(s, x, z, r, y0=0., y1=3.): p = s.pt((x, y0, z)); k = s.sc(); s.posts.append([p[0], p[2], r*k, p[1], p[1]+(y1-y0)*k])
    def floor(s, cx, cz, hx, hz, y, y2=None, a=0.):
        p = s.pt((cx, y, cz)); k = s.sc(); s.floors.append([p[0], p[2], hx*k, hz*k, s.yaw()+a, p[1]] + ([p[1]+(y2-y)*k] if y2 is not None else []))
    def light(s, x, y, z, col='#ffb765', k=1.6, rng=9., flick=0, night=1): p = s.pt((x, y, z)); s.lights.append([p[0], p[1], p[2], col, k, rng, flick, night])
    def mark(s, name, x, y, z, yaw=0.): p = s.pt((x, y, z)); s.marks[name] = [p[0], p[1], p[2], s.yaw()+yaw]
    # ---- 面をためる ----
    def emit(s, P, N, U, F, paint, shade=None, raw=False, var=None, flap=None, tint=None, lift=.012):
        P = A(P); N = A(N); U = A(U); F = np.asarray(F, int).reshape(-1, 3)
        if not len(F): return
        fn = np.cross(P[F[:, 1]]-P[F[:, 0]], P[F[:, 2]]-P[F[:, 0]]); L = np.linalg.norm(fn, axis=1); ok = L > 1e-9; F = F[ok]; fn = fn[ok]; flip = (fn*(N[F[:, 0]]+N[F[:, 1]]+N[F[:, 2]])).sum(1) < 0; F[flip] = F[flip][:, ::-1]
        R = s.M[:3, :3]; P = P @ R.T + s.M[:3, 3]
        if s.lo and s.tiny and np.ptp(P, axis=0).max() < (s.tiny if not s.far else .75 if paint.slot == NIGHT else max(2.2, s.tiny)): return              # 遠景では小さな物を省く
        k = np.linalg.det(R); N = unit(N @ np.linalg.inv(R)*(1 if k > 0 else -1)) if abs(k-1) > 1e-6 else N @ R.T
        if k < 0: F = F[:, ::-1]
        if not raw: U = U*paint.us
        U = U - np.floor(U.min(0))
        v = paint.var if var is None else var; c = paint.col*(1 + s.r.uniform(-v, v))*(1 + s.r.uniform(-paint.hue, paint.hue, 3)); C = np.tile(c, (len(P), 1))
        if tint is not None: C = C*np.asarray(tint, float)
        if shade is not None: C = C*(shade if np.ndim(shade) == 0 else np.asarray(shade, float).reshape(len(P), -1))
        if paint.dirt and not s.lo: C = C*_dirt(P, s.ground, paint.dirt)
        m = np.tile([paint.surf, paint.em*255, paint.gloss*255, paint.slot], (len(P), 1)).astype(float)
        if flap is not None: m[:, 1] = np.asarray(flap)*255
        s.buf.append((P, N, C, m, U, F, np.full(len(P), -1. if s.thin else lift)))        # lift: 遮蔽を測る時に浮かせる高さ(瓦どうしの影を拾わないように)
    # ---- 葉や花の貼り絵 ---- cell: 0葉むら 1つた 2花 3穂 4枯れづる 5垂れ枝 6小枝 7紙片
    def card(s, c, n, w, h, cell, col='#5f8a3e', roll=0., up=(0, 1, 0), bb=False, anchor=.5, ao=1., sway=.3, em=0.):
        """面 1 枚。bb=True でいつもカメラを向く"""
        c = A(c); n = unit(n); u = A(up); x = np.cross(u, n); x = unit(x) if np.linalg.norm(x) > 1e-4 else np.array([1., 0, 0]); y = np.cross(n, x)
        if roll: x, y = x*np.cos(roll)+y*np.sin(roll), y*np.cos(roll)-x*np.sin(roll)
        q = np.array([[-1, -anchor*2], [1, -anchor*2], [1, 2-anchor*2], [-1, 2-anchor*2]])*[w/2, h/2]; P = c + q[:, :1]*x + q[:, 1:]*y; R = s.M[:3, :3]; k = s.sc()
        P = P @ R.T + s.M[:3, 3]; N = unit(n @ np.linalg.inv(R)); C = hexc(col) if isinstance(col, str) else A(col)
        s.leaf.append((P, np.tile(N, (4, 1)), np.clip(C*(1+s.r.uniform(-.10, .10)), 0, 1), ao, cell, bb, s.pt(c), q*k, sway, em))

    # ================= 基本の形 =================
    def box(s, c, size, paint, r=.02, skip='', top=(1, 1), jit=0., grain=None, rot=None, shade=None, var=None):
        """面取りした箱。c=中心 size=全幅。skip: 省く面('x- y+'など) top: 上面の縮み"""
        c = A(c); h = A(size)/2; r = min(r, h.min()*.8) if not s.lo and r > .0125 else 0.; sk = set(skip.split()); rot = None if rot is None else A(rot); P = []; N = []; U = []; F = []; idx = {}
        jt = s.r.uniform(-jit, jit, (2, 2, 2, 3)) if jit else None; g = grain or ('y' if paint.surf in (STN, TIL) else 'xyz'[int(np.argmax(h))]); uo = .125 + .25*s.r.integers(4); vo = s.r.uniform()
        for ax in range(3):
            for sg in (-1, 1):
                nm = 'xyz'[ax]+('+' if sg > 0 else '-')
                if nm in sk: continue
                a, b = [(1, 2), (2, 0), (0, 1)][ax]; base = len(P)
                for i, (p, q) in enumerate(((-1, -1), (1, -1), (1, 1), (-1, 1))):
                    v = np.zeros(3); v[ax] = sg*h[ax]; ra = 0 if 'xyz'[a]+('+' if p > 0 else '-') in sk else r; rb = 0 if 'xyz'[b]+('+' if q > 0 else '-') in sk else r; v[a] = p*(h[a]-ra); v[b] = q*(h[b]-rb)
                    if top != (1, 1): t = (v[1]/h[1]+1)/2 if h[1] > 0 else 0; v[0] *= lerp(1, top[0], t); v[2] *= lerp(1, top[1], t)
                    e = np.zeros(3, int); e[ax] = sg > 0; e[a] = p > 0; e[b] = q > 0
                    if jt is not None: v = v + jt[e[0], e[1], e[2]]
                    idx[(ax, sg, e[0], e[1], e[2])] = len(P); P.append(v); n = np.zeros(3); n[ax] = sg; N.append(n)
                    gi = 'xyz'.index(g); w = a if b == gi else b if a == gi else a; o = gi if gi != ax else (b if w == a else a); U.append((v[w], v[o]))
                F += [(base, base+1, base+2), (base, base+2, base+3)]
        P = A(P); N = A(N); U = A(U)*paint.us + (uo if paint.surf == WOOD else s.r.uniform(), vo)
        if r > 0:
            for ax in range(3):                       # 稜の面
                a, b = (ax+1) % 3, (ax+2) % 3
                for sa in (0, 1):
                    for sb in (0, 1):
                        q = []
                        for e in (0, 1):
                            k = [0, 0, 0]; k[ax] = e; k[a] = sa; k[b] = sb; q.append((idx.get((a, 1 if sa else -1, *k)), idx.get((b, 1 if sb else -1, *k))))
                        if None in q[0] or None in q[1]: continue
                        F += [(q[0][0], q[0][1], q[1][1]), (q[0][0], q[1][1], q[1][0])]
            for x in (0, 1):
                for y in (0, 1):
                    for z in (0, 1):
                        q = [idx.get((0, 1 if x else -1, x, y, z)), idx.get((1, 1 if y else -1, x, y, z)), idx.get((2, 1 if z else -1, x, y, z))]
                        if None not in q: F.append(tuple(q))
        elif not s.lo and h.max() > 2.4 and paint.surf in (STN, PLA, ROC, PAP, TIL):          # 大きな面は割る(遮蔽の濃淡を拾うため)
            P2, N2, U2, F2 = [], [], [], []
            for f in range(0, len(P), 4):
                q = P[f:f+4]; w = U[f:f+4]; na = max(1, int(np.ceil(np.linalg.norm(q[1]-q[0])/2.6))); nb = max(1, int(np.ceil(np.linalg.norm(q[3]-q[0])/2.6))); u, v = np.meshgrid(np.linspace(0, 1, na+1), np.linspace(0, 1, nb+1)); u = u.ravel()[:, None]; v = v.ravel()[:, None]; mix = lambda m: (m[0]*(1-u)+m[1]*u)*(1-v)+(m[3]*(1-u)+m[2]*u)*v; o = sum(map(len, P2)); P2.append(mix(q)); U2.append(mix(w)); N2.append(np.tile(N[f], (len(u), 1))); i = (np.arange(nb)[:, None]*(na+1)+np.arange(na)).ravel()+o; F2.append(np.concatenate([np.stack([i, i+1, i+na+2], 1), np.stack([i, i+na+2, i+na+1], 1)]))
            if P2: P, N, U, F = np.concatenate(P2), np.concatenate(N2), np.concatenate(U2), np.concatenate(F2)
        if rot is not None: P = P @ rot.T; N = N @ rot.T
        s.emit(P + c, N, U, F, paint, raw=True, shade=shade, var=var)
    def beam(s, a, b, w, h, paint, r=.02, up=(0, 1, 0), bend=0., jit=0., skip='', top=(1, 1), seg=None):
        """a→b の角材。w: 横幅 h: up 方向の厚み bend: 中ほどのたわみ(up方向)"""
        a, b = A(a), A(b); d = b-a; L = float(np.linalg.norm(d)); y = d/L; u = A(up); x = np.cross(y, u); x = unit(x) if np.linalg.norm(x) > 1e-5 else unit(np.cross(y, [1, 0, .01])); z = np.cross(x, y)
        if bend and not s.lo:
            n = seg or max(3, int(L/1.3)+2); t = np.linspace(0, 1, n); path = a + np.outer(t, d) + np.outer(np.sin(t*np.pi)*bend, z); s.rail(path, w, h, paint, r=r, up=z); return
        s.box((a+b)/2, (w, L, h), paint, r=r, rot=np.stack([x, y, z], 1), grain='y', jit=jit, skip=skip, top=top)
    def rail(s, path, w, h, paint, r=.02, up=(0, 1, 0), cap=True):
        """折れ線に沿う角材(八角断面)"""
        P = A(path); m = len(P); T = unit(np.gradient(P, axis=0)); u = np.tile(A(up), (m, 1)); X = unit(np.cross(T, u)); Z = np.cross(X, T); a, b = w/2, h/2; r = min(r, a*.8, b*.8); arc = np.concatenate([[0], np.cumsum(np.linalg.norm(np.diff(P, axis=0), axis=1))]); uo = .125+.25*s.r.integers(4)
        pr = [(a, -b+r, 1, 0), (a, b-r, 1, 0), (a-r, b, 0, 1), (-a+r, b, 0, 1), (-a, b-r, -1, 0), (-a, -b+r, -1, 0), (-a+r, -b, 0, -1), (a-r, -b, 0, -1)]
        V = []; N = []; U = []; F = []
        for i in range(m):
            for (x, z, nx, nz) in pr: V.append(P[i]+X[i]*x+Z[i]*z); N.append(X[i]*nx+Z[i]*nz); U.append(((x if nz else z)*paint.us+uo, arc[i]*paint.us))
        for i in range(m-1):
            for k in range(8): j = (k+1) % 8; p, q = i*8, i*8+8; F += [(p+k, p+j, q+j), (p+k, q+j, q+k)]
        if cap:
            for i, sg in ((0, -1), (m-1, 1)):
                o = len(V)
                for (x, z, _, _) in pr: V.append(P[i]+X[i]*x+Z[i]*z); N.append(T[i]*sg); U.append((x*paint.us+uo, z*paint.us))
                F += [(o, o+k, o+k+1) for k in range(1, 7)]
        s.emit(V, N, U, F, paint, raw=True)
    def grid(s, P, paint, closed=False, flip=False, uv=None, both=False, shade=None, flap=None, N=None, var=None, raw=False, crease=None):
        """格子面 P[m][k][3]。法線はなめらかに求める"""
        uv = A(uv) if uv is not None else None; N = A(N) if N is not None else None
        P = A(P); m, k = P.shape[:2]; Q = P
        if N is None:
            du = np.gradient(Q, axis=1) if not closed else (np.roll(Q, -1, 1)-np.roll(Q, 1, 1))/2; dv = np.gradient(Q, axis=0); N = np.cross(du, dv); l = np.linalg.norm(N, axis=2, keepdims=True); bad = l[..., 0] < 1e-9; N = N/np.maximum(l, 1e-9)
            if bad.any():
                av = N.sum((0, 1)) if not closed else None
                for i, j in zip(*np.where(bad)): w = N[max(0, i-1):i+2].reshape(-1, 3).sum(0) if closed else av; N[i, j] = unit(w)
        N = -N if flip else N
        if uv is None:
            su = np.concatenate([np.zeros((m, 1)), np.cumsum(np.linalg.norm(np.diff(Q, axis=1), axis=2), 1)], 1); sv = np.concatenate([np.zeros((1, k)), np.cumsum(np.linalg.norm(np.diff(Q, axis=0), axis=2), 0)], 0); su = np.tile(su.mean(0), (m, 1)); sv = np.tile(sv.mean(1)[:, None], (1, k)); uv = np.stack([su, sv], -1)
        if closed:                              # 継ぎ目の列を足す
            P = np.concatenate([P, P[:, :1]], 1); N = np.concatenate([N, N[:, :1]], 1); L = np.linalg.norm(Q[:, 0]-Q[:, -1], axis=1).mean(); w = uv[:, -1, 0].mean()+L; rep = max(1, round(w*(1 if raw else paint.us)))/(w*(1 if raw else paint.us)) if w > 0 else 1; uv = np.concatenate([uv, uv[:, -1:]+[[[L, 0]]]], 1)*[rep, 1]; k += 1
            if shade is not None: shade = np.concatenate([np.asarray(shade), np.asarray(shade)[:, :1]], 1)
        i = np.arange(m-1)[:, None]*k + np.arange(k-1); i = i.ravel(); F = np.concatenate([np.stack([i, i+1, i+k+1], 1), np.stack([i, i+k+1, i+k], 1)]); sh = None if shade is None else np.asarray(shade).reshape(m*k, -1); fl = None if flap is None else np.asarray(flap).reshape(-1)
        s.emit(P.reshape(-1, 3), N.reshape(-1, 3), uv.reshape(-1, 2), F, paint, shade=sh, flap=fl, var=var, raw=raw)
        if both: s.emit(P.reshape(-1, 3), -N.reshape(-1, 3), uv.reshape(-1, 2), F, paint, shade=sh, flap=fl, var=0 if var is None else var, raw=raw)
    def lathe(s, prof, paint, seg=12, arc=TAU, c=(0, 0, 0), sharp=40, start=0., sq=1., shade=None, losg=6):
        """回転体。prof=[(半径, 高さ)] 下から上へ。角ばった所は法線を分ける"""
        if s.lo: seg = min(seg, losg); prof = _dp(prof, max(.05, .06*max(p[0] for p in prof)))
        pr = A(prof); c = A(c); d = np.diff(pr, axis=0); sn = unit(np.stack([d[:, 1], -d[:, 0]], 1)); full = abs(arc-TAU) < 1e-6; th = start + np.arange(seg+1)/seg*arc; cs, sn2 = np.cos(th), np.sin(th); co = np.cos(np.radians(sharp)); rows = []; al = np.concatenate([[0], np.cumsum(np.linalg.norm(d, axis=1))])
        for i in range(len(d)):
            n0 = sn[i]; n1 = sn[i]
            if i > 0 and sn[i-1] @ sn[i] > co: n0 = unit(sn[i-1]+sn[i])
            if i < len(d)-1 and sn[i+1] @ sn[i] > co: n1 = unit(sn[i+1]+sn[i])
            rows.append((pr[i], n0, al[i], pr[i+1], n1, al[i+1]))
        V = []; N = []; U = []; F = []; rm = max(pr[:, 0].max(), .01); ulen = arc*rm*paint.us; ulen = max(1, round(ulen)) if full and ulen > .6 else ulen
        for (p0, n0, a0, p1, n1, a1) in rows:
            b = len(V)
            for p, n, a in ((p0, n0, a0), (p1, n1, a1)):
                for j in range(seg+1): V.append((c[0]+p[0]*cs[j], c[1]+p[1], c[2]+p[0]*sn2[j]*sq)); N.append((n[0]*cs[j], n[1], n[0]*sn2[j]/sq)); U.append((j/seg*ulen, a*paint.us))
            for j in range(seg):
                if p0[0] > 1e-6: F.append((b+j, b+j+1, b+seg+1+j+1 if p1[0] > 1e-6 else b+seg+1+j))
                if p1[0] > 1e-6: F.append((b+j, b+seg+1+j+1, b+seg+1+j))
        s.emit(V, unit(N), U, F, paint, raw=True, shade=None if shade is None else np.concatenate([np.concatenate([np.full(seg+1, shade(p0[1])), np.full(seg+1, shade(p1[1]))]) for (p0, _, _, p1, _, _) in rows]))
    def tube(s, path, rad, paint, seg=6, cap=True, sq=1., ph=0., shade=None, closed=False):
        """曲がった管"""
        P = A(path); m = len(P); R = np.full(m, float(rad)) if np.isscalar(rad) else A(rad); T = np.gradient(P, axis=0) if not closed else np.roll(P, -1, 0)-np.roll(P, 1, 0); T = unit(T); seg = max(3, seg//2) if s.lo else seg
        x = np.cross(T[0], [0, 1, 0]); x = unit(x) if np.linalg.norm(x) > .05 else unit(np.cross(T[0], [1, 0, 0])); X = [x]
        for i in range(1, m): x = X[-1] - T[i]*(X[-1] @ T[i]); X.append(unit(x))
        X = A(X); Y = np.cross(T, X); th = np.arange(seg)/seg*TAU + ph; D = X[:, None]*np.cos(th)[None, :, None] + Y[:, None]*np.sin(th)[None, :, None]*sq; G = P[:, None] + D*R[:, None, None]; dr = np.gradient(R)/np.maximum(np.linalg.norm(np.gradient(P, axis=0), axis=1), 1e-6); N = unit(D/(1, 1, 1) - T[:, None]*dr[:, None, None])
        if closed: G = np.concatenate([G, G[:1]]); N = np.concatenate([N, N[:1]])
        s.grid(G, paint, closed=True, N=N, shade=shade)
        if cap and not closed:
            for i, sg in ((0, -1), (m-1, 1)):
                if R[i] < .012: continue
                V = np.concatenate([P[i:i+1]+T[i:i+1]*sg*R[i]*.25, G[i]]); s.emit(V, np.concatenate([T[i:i+1]*sg, unit(D[i]*.6+T[i]*sg)]), np.concatenate([[[.5, .5]], np.stack([np.cos(th), np.sin(th)], 1)*R[i]+.5]), [(0, 1+j, 1+(j+1) % seg) for j in range(seg)], paint, var=0)
    def ball(s, c, r, paint, sub=1, shade=None, rough=0., cut=None):
        """丸(半径は数か xyz)。rough: でこぼこ"""
        V, F = _ico(0 if s.lo or np.max(r) < .055 else sub); R = A(r) if np.ndim(r) else np.full(3, float(r)); D = V.copy(); k = np.ones(len(V))
        if rough: k = 1 + rough*_bump(V*1.7 + s.r.uniform(-9, 9, 3))
        P = D*k[:, None]*R; N = unit(D/R) if not rough else _smooth_n(P, F); U = np.stack([np.arctan2(D[:, 0], D[:, 2])*R.mean(), D[:, 1]*R.mean()*1.5], 1); s.emit(P + A(c), N, U, F, paint, shade=shade)
    def rock(s, c, size, paint=STONE, sub=2, seed=None, flat=.55, yaw=None):
        """平らに欠けた岩。size=全幅"""
        r = np.random.default_rng(seed if seed is not None else int(s.r.integers(1 << 30))); V, F = _ico(1 if s.lo else sub); pl = unit(r.normal(size=(11, 3))); d = r.uniform(.62, .95, 11); K_ = np.ones(len(V))
        for n, k in zip(pl, d): q = V @ n; K_ = np.where(q > .05, np.minimum(K_, k/np.maximum(q, .05)), K_)
        K_ *= 1 + .05*_bump(V*2.3+r.uniform(-9, 9, 3)); P = V*K_[:, None]*A(size)/2; a = r.uniform(0, TAU) if yaw is None else yaw; R = np.array([[np.cos(a), 0, np.sin(a)], [0, 1, 0], [-np.sin(a), 0, np.cos(a)]]); P = P @ R.T
        # 面ごとと平均の中間の法線で、彫刻刀で欠いたような陰影に
        fn = unit(np.cross(P[F[:, 1]]-P[F[:, 0]], P[F[:, 2]]-P[F[:, 0]])); sn = _smooth_n(P, F); T = P[F].reshape(-1, 3); N = unit(np.repeat(fn, 3, 0)*flat + sn[F].reshape(-1, 3)*(1-flat)); ax = np.abs(N).argmax(1); U = np.where((ax == 0)[:, None], T[:, [2, 1]], np.where((ax == 1)[:, None], T[:, [0, 2]], T[:, [0, 1]])); s.emit(T + A(c), N, U, np.arange(len(T)).reshape(-1, 3), paint, shade=np.repeat(1+r.uniform(-.05, .05, len(F)), 3))
    def prism(s, poly, z0, z1, paint, r=.0, back=False, side=None, uvo=(0, 0), var=None, shade=None):
        """xy 平面の多角形(左回り)を z0→z1 に押し出す。表は z1 側、r で面取り"""
        Q = A(poly);
        if _area(Q) < 0: Q = Q[::-1]
        n = len(Q); e = np.roll(Q, -1, 0)-Q; en = unit(np.stack([e[:, 1], -e[:, 0]], 1)); r = 0. if s.lo else r
        if r > 0: m = np.roll(en, 1, 0)+en; m = m/np.maximum((m*en).sum(1, keepdims=True), .35); I = Q - m*r
        else: I = Q
        F = ear(I); sd = side or paint; V = [(x, y, z1) for x, y in I]; N = [(0, 0, 1)]*n; U = [(x+uvo[0], y+uvo[1]) for x, y in I]; T = list(map(tuple, F)); s.emit(V, N, U, T, paint, var=var, shade=shade)
        if back: s.emit([(x, y, z0) for x, y in Q], [(0, 0, -1)]*n, [(x+uvo[0], y+uvo[1]) for x, y in Q], T, paint, var=var)
        V = []; N = []; U = []; T = []; al = np.concatenate([[0], np.cumsum(np.linalg.norm(e, axis=1))])
        for i in range(n):
            j = (i+1) % n; b = len(V); nn = (en[i, 0], en[i, 1], 0.)
            V += [(Q[i, 0], Q[i, 1], z0), (Q[j, 0], Q[j, 1], z0), (Q[j, 0], Q[j, 1], z1-r), (Q[i, 0], Q[i, 1], z1-r)]; N += [nn]*4; U += [(al[i], z0), (al[i+1], z0), (al[i+1], z1), (al[i], z1)]; T += [(b, b+1, b+2), (b, b+2, b+3)]
            if r > 0: V += [(I[j, 0], I[j, 1], z1), (I[i, 0], I[i, 1], z1)]; N += [(0, 0, 1)]*2; U += [(al[i+1], z1+r), (al[i], z1+r)]; T += [(b+3, b+2, b+4), (b+3, b+4, b+5)]
        s.emit(V, N, U, T, sd, var=var)
    def quad(s, a, b, c, d, paint, n=(1, 1), both=False, shade=None, var=None, flap=None):
        """四隅 a b c d(左回り)の面。n で分割"""
        a, b, c, d = A(a), A(b), A(c), A(d); u = np.linspace(0, 1, n[0]+1)[None, :, None]; v = np.linspace(0, 1, n[1]+1)[:, None, None]; P = (a*(1-u)+b*u)*(1-v) + (d*(1-u)+c*u)*v; N = np.cross(b-a, d-a); N = N if np.linalg.norm(N) > 1e-9 else np.cross(c-b, d-b); N = np.broadcast_to(unit(N), P.shape); w = np.linalg.norm(b-a); h = np.linalg.norm(d-a); uv = np.stack(np.broadcast_arrays((u*w)[..., 0], (v*h)[..., 0]), -1); s.grid(P, paint, N=N, uv=uv, both=both, shade=shade, var=var, flap=flap)

    # ================= 建物の部品 =================
    def panel(s, w, h, holes, paint, y0=0., step=1.0, depth=.16, x0=None, reveal=None, top=None):
        """壁の面(手前 +z)。holes=[(x0,y0,x1,y1)] は窓や戸の穴、縁に厚みをつける。top(x): 上端の形"""
        x0 = -w/2 if x0 is None else x0; x1 = x0+w; step = 1e9 if s.lo else step
        def cuts(a, b, extra):
            c = {round(a, 4), round(b, 4)} | {round(e, 4) for e in extra if a < e < b}
            if not s.lo: c |= {round(a+min(.28, (b-a)/3), 4), round(b-min(.28, (b-a)/3), 4)}
            c = sorted(c); o = [c[0]]
            for q in c[1:]:
                if q-o[-1] < .05 and q not in (round(e, 4) for e in extra) and q != c[-1]: continue
                m = max(1, int(np.ceil((q-o[-1])/step-.25))); o += [o[-1]+(q-o[-1])*k/m for k in range(1, m)]+[q]
            return np.array(o)
        bends = [p[0] for p in _dp([(x, top(x)) for x in np.linspace(x0, x1, 49)], .12)[1:-1]] if s.lo and top is not None else []          # 遠景用: 屋根の下の三角の壁は、折れる所を必ず残す
        xs = cuts(x0, x1, [q for o in holes for q in (o[0], o[2])]+bends); ys = cuts(y0, h, [q for o in holes for q in (o[1], o[3])]); X, Y = np.meshgrid(xs, ys); k = len(xs)
        if top is not None: tp = np.array([top(x) for x in xs]); Y = y0 + (Y-y0)*((tp-y0)/(h-y0))[None, :]
        P = np.stack([X, Y, np.zeros_like(X)], -1).reshape(-1, 3); F = []
        for j in range(len(ys)-1):
            for i in range(k-1):
                cx, cy = (xs[i]+xs[i+1])/2, (ys[j]+ys[j+1])/2
                if any(o[0] < cx < o[2] and o[1] < cy < o[3] for o in holes): continue
                q = j*k+i; F += [(q, q+1, q+k+1), (q, q+k+1, q+k)]
        s.emit(P, np.tile([0, 0, 1.], (len(P), 1)), P[:, :2], F, paint)
        for o in holes:
            if s.lo: break
            a, b, c, d = o; rv = reveal or paint; dd = -depth
            for p, q, n in (((a, b), (a, d), (1, 0)), ((c, b), (c, d), (-1, 0)), ((a, b), (c, b), (0, 1)), ((a, d), (c, d), (0, -1))): s.emit([(p[0], p[1], 0), (q[0], q[1], 0), (q[0], q[1], dd), (p[0], p[1], dd)], [(n[0], n[1], 0)]*4, [(0, 0), (1, 0), (1, depth), (0, depth)], [(0, 1, 2), (0, 2, 3)], rv, shade=.92)
    def timber(s, a, b, w, paint=TIMB, z=.05, bend=0., back=.02, jit=.012, r=.022):
        """壁に埋まった木組み。a,b は壁の面の (x,y)"""
        if s.far: return
        a, b = A(a), A(b); d = b-a; L = float(np.linalg.norm(d)); t = d/L; n = np.array([t[1], -t[0]])
        if s.lo:
            q = [a-n*w/2, a+n*w/2, b+n*w/2, b-n*w/2]; s.emit([(p[0], p[1], z*.8) for p in q], [(0, 0, 1)]*4, [(0, 0), (w, 0), (w, L), (0, L)], [(0, 1, 2), (0, 2, 3)], paint, var=.03); return
        z = z*(1+s.u(-.25, .25)); r = min(r, w*.3, z*.8)
        # 断面は 側面・面取り・表・面取り・側面。端は隣の材に隠れるので張らない
        m = max(3, int(L/.7)+2) if bend else 2; q = np.linspace(0, 1, m); C = a+np.outer(q, d)+np.outer(np.sin(q*np.pi)*bend, n); T = unit(np.gradient(C, axis=0)); X = np.stack([T[:, 1], -T[:, 0]], 1); k = w/2*(1+s.r.uniform(-jit, jit, m)*2.2); o = s.r.uniform(-jit, jit, m)*.5; uo = .125+.25*s.r.integers(4); vo = s.u(); V = []; N = []; U = []; F = []
        for i in range(m):
            for e, zz, nx, nz in ((1, -back, 1, 0), (1, z-r, 1, 0), (1-r/k[i], z, 0, 1), (-1+r/k[i], z, 0, 1), (-1, z-r, -1, 0), (-1, -back, -1, 0)): p = C[i]+X[i]*(e*k[i]+o[i]); V.append((p[0], p[1], zz)); N.append((X[i, 0]*nx, X[i, 1]*nx, nz)); U.append(((e*k[i] if nz else zz)*paint.us+uo, q[i]*L*paint.us+vo))
        for i in range(m-1):
            for j in range(5): e = i*6+j; F += [(e, e+1, e+7), (e, e+7, e+6)]
        s.emit(V, N, U, F, paint, raw=True)
    def rim(s, x0, y0, x1, y1, o, z, paint, bottom=True, e=.12):
        """遠目用の枠。穴のふちを四辺の帯でふさぐ(一枚の板にすると、大半が戸やガラスのすぐ裏になり、裏返しの修理にまちがえられる)"""
        for a, b, c, d in [(x0-o, y0-(o if bottom else 0), x0+e, y1+o), (x1-e, y0-(o if bottom else 0), x1+o, y1+o), (x0+e, y1-e, x1-e, y1+o)]+([(x0+e, y0-o, x1-e, y0+e)] if bottom else []): s.quad((a, b, z), (c, b, z), (c, d, z), (a, d, z), paint, var=.02)
    def window(s, x, y, w, h, paint=TIMB, glass=GLASS, depth=.14, cross=(1, 1), sill=True, frame=.09, shutters=None, box=None, arch=False, lit=None, surround=None, open=2.5):
        """窓。x=中心 y=下端。穴の寸法を返す(panel に渡す)"""
        g = glass if (lit if lit is not None else s.u() < .8) else DARKGLASS
        if s.lo:
            if not s.far: s.rim(x-w/2, y, x+w/2, y+h, .07, .03, paint)
            s.quad((x-w/2+.04, y+.04, .05), (x+w/2-.04, y+.04, .05), (x+w/2-.04, y+h-.04, .05), (x-w/2+.04, y+h-.04, .05), g, var=.02)
            if shutters is not None and not s.far:
                for q in (-1, 1): cx = x+q*(w*.75+.10); s.quad((cx-w*.23, y, .05), (cx+w*.23, y, .05), (cx+w*.23, y+h, .05), (cx-w*.23, y+h, .05), shutters, var=.03)
            return (x-w/2, y, x+w/2, y+h)
        # ガラスは少し波うたせて一枚ごとに向きを変える
        z = -depth+.02; nx, ny = cross[0]+1, cross[1]+1; f = frame
        for i in range(nx):
            for j in range(ny):
                a0, a1 = x-w/2+w*i/nx, x-w/2+w*(i+1)/nx; b0, b1 = y+h*j/ny, y+h*(j+1)/ny; nn = unit((s.u(-.07, .07), s.u(-.05, .05), 1)); s.emit([(a0, b0, z), (a1, b0, z), (a1, b1, z), (a0, b1, z)], [nn]*4, [(0, 0), (1, 0), (1, 1), (0, 1)], [(0, 1, 2), (0, 2, 3)], g, raw=True)
        o = f/2
        for a, b in (((x-w/2, y-f*.4), (x-w/2, y+h+f*.4)), ((x+w/2, y-f*.4), (x+w/2, y+h+f*.4)), ((x-w/2-f*.7, y+h+o*.6), (x+w/2+f*.7, y+h+o*.6))): s.timber(a, b, f*1.25, paint, z=.055, back=depth*.6, jit=.006)
        zc = z+.02
        for i in range(1, nx): X = x-w/2+w*i/nx; s.box((X, y+h/2, zc), (.045, h, .04), paint, r=.008, skip='z- y+ y-')
        for j in range(1, ny): Y = y+h*j/ny; s.box((x, Y, zc), (w, .045, .04), paint, r=.008, skip='z- x+ x-')
        if sill: sp = surround or paint; s.box((x, y-.05, .05), (w+f*3.2, .10, .24), sp, r=.022, jit=.006)
        if shutters is not None:
            for q in (-1, 1):
                sw = w/2+.03; a = open + s.u(-.12, .12)
                with s.at(x+q*(w/2+.05), y+.01, .05, yaw=q*(np.pi/2-a)*-1 if False else 0):
                    ca, sa = np.cos(np.pi-a), np.sin(np.pi-a); dx, dz = q*ca, sa; c = np.array([dx*sw/2, h/2, dz*sw/2]); R = np.stack([(dx, 0, dz), (0, 1, 0), np.cross((dx, 0, dz), (0, 1, 0))], 1); s.box(c, (sw, h, .045), shutters, r=.010, rot=R, grain='y')
                    for yy in (.2, .8): s.box(c+(0, h*(yy-.5), 0)+R[:, 2]*.03*(1 if R[2, 2] > 0 else -1), (sw*.92, .07, .025), shutters.dim(.84), r=.006, rot=R, grain='x')
        if box is not None: s.flowerbox(x, y-.12, w+.12, box)
        return (x-w/2, y, x+w/2, y+h)
    def flowerbox(s, x, y, w, col='#d8563f', paint=None, z=.22):
        s.box((x, y-.10, z), (w, .20, .24), paint or TIMB, r=.015, jit=.006); s.box((x, y-.015, z), (w-.06, .03, .18), SOIL, r=0)
        cols = col if isinstance(col, (list, tuple)) else [col]
        for i in range(max(3, int(w/.17))):
            px = x + (s.u()-.5)*(w-.06); pz = z+s.u(-.05, .10); s.card((px, y+.13+s.u(-.03, .06), pz), (s.u(-.4, .4), .55, 1), .34, .34, 2, s.pick(cols), roll=s.u(0, 6), sway=.15)
        for i in range(max(2, int(w/.3))): s.card((x+(s.u()-.5)*w, y-.08, z+.14), (s.u(-.2, .2), .1, 1), .30, .36, 1, '#6a8f45', sway=.2)
    def door(s, x, w=1.05, h=2.15, paint=None, frame=TIMB, arch=False, y=0., depth=.20, ring=True, lit=False, stone=None, step=True, side=1):
        """板戸。穴の寸法を返す"""
        P = paint or Paint(WOOD, '#9a6442', var=.10)
        if s.lo:      # 遠目用: 枠の板を穴よりひとまわり大きく置く(穴と同じ大きさだと、斜めから見て、ふちに向こうが透ける)
            s.rim(x-w/2, y, x+w/2, y+h, .13, .055, stone or frame, bottom=False); s.quad((x-w/2-.03, y, .075), (x+w/2+.03, y, .075), (x+w/2+.03, y+h+.03, .075), (x-w/2-.03, y+h+.03, .075), P, var=.02, n=(1, 1 if s.far else 3))
            return (x-w/2, y, x+w/2, y+h)
        n = max(3, int(round(w/.24))); z = -depth+.03; r = w/2; ys = y+h-r*(1 if arch else 0)
        for i in range(n):
            a = x-w/2+w*i/n; b = a+w/n; m = (a+b)/2; t = h if not arch else (h-r+np.sqrt(max(0, r*r-(m-x)**2))); s.box((m, y+t/2, z), (w/n-.006, t, .06), P, r=.012, skip='z- y-', jit=.003, grain='y')
        for yy in ((.32, h-.55) if not arch else (.32, h-r-.05)): s.box((x-side*.03, y+yy, z+.045), (w*.86, .075, .025), IRON, r=.006, skip='z-')
        for yy in ((.32, h-.55) if not arch else (.32, h-r-.05)):
            for i in range(3): s.ball((x-w*.3+w*.3*i, y+yy, z+.06), .018, IRON, sub=0)
        if ring: s.tube([(x+side*(w*.33+.055*np.cos(t)), y+1.02+.055*np.sin(t), z+.075) for t in np.linspace(0, TAU, 9)], .011, BRASS, seg=4, cap=False); s.ball((x+side*w*.33, y+1.08, z+.05), .03, BRASS, sub=1)
        fr = stone or frame; f = .16 if stone is None else .24
        if arch:
            m = 7; q = [(x-r-f/2, y), (x-r-f/2, ys)]; s.timber((x-r-f*.35, y-.05), (x-r-f*.35, ys+.02), f, fr, z=.07, back=depth); s.timber((x+r+f*.35, y-.05), (x+r+f*.35, ys+.02), f, fr, z=.07, back=depth)
            for i in range(m):
                t0, t1 = np.pi*i/m+.01, np.pi*(i+1)/m-.01; R0, R1 = r-.02, r+f*(.95+.14*(i % 2)); s.prism([(x+R0*np.cos(t0), ys+R0*np.sin(t0)), (x+R1*np.cos(t0), ys+R1*np.sin(t0)), (x+R1*np.cos(t1), ys+R1*np.sin(t1)), (x+R0*np.cos(t1), ys+R0*np.sin(t1))], -depth, .07+s.u(-.012, .02), fr, r=.02)
            hh = y+h; s.arch_fill(x, ys, r, WALL if stone is None else WALL)
        else:
            s.timber((x-w/2-f*.35, y-.05), (x-w/2-f*.35, y+h+.03), f, fr, z=.07, back=depth); s.timber((x+w/2+f*.35, y-.05), (x+w/2+f*.35, y+h+.03), f, fr, z=.07, back=depth); s.timber((x-w/2-f, y+h+f*.42), (x+w/2+f, y+h+f*.42), f*1.15, fr, z=.09, back=depth)
        if step: s.box((x, y-.06, .22), (w+.5, .16, .55), STONE, r=.035, jit=.02)
        if lit: s.lantern(x+side*(w/2+.38), y+h*.92, 0)
        return (x-w/2, y, x+w/2, y+h)
    def arch_fill(s, x, ys, r, paint, z=0., n=8, back=False):
        """四角い穴の上の隅を、弧を残して埋める"""
        t = np.linspace(0, np.pi, n*2+1); A_ = np.stack([x+r*np.cos(t), ys+r*np.sin(t)], 1); T = np.stack([x+r*np.clip(np.cos(t)*1.45, -1, 1), np.full(len(t), ys+r)], 1); T[0] = (x+r, ys+r); T[-1] = (x-r, ys+r)
        P = np.concatenate([np.concatenate([A_, np.full((len(t), 1), z)], 1), np.concatenate([T, np.full((len(t), 1), z)], 1)]); k = len(t); F = []
        for i in range(k-1): F += [(i, i+1, k+i+1), (i, k+i+1, k+i)]
        s.emit(P, np.tile([0, 0, 1.], (len(P), 1)), P[:, :2], F, paint, var=0)
    def lantern(s, x, y, z=0., arm=.34, col='#ffbf6e', k=1.7, rng=8.5, post=False, size=1.):
        """壁から突き出た灯籠"""
        if not post and arm: s.tube([(x, y+.12, z), (x, y+.20, z+arm*.5), (x, y+.16, z+arm)], .016, IRON, seg=4); s.box((x, y+.10, z+.01), (.07, .22, .03), IRON, r=.008)
        c = (x, y, z+arm); q = size
        s.lathe([(0, -.17*q), (.085*q, -.17*q), (.10*q, -.13*q), (.075*q, -.12*q)], IRON, seg=6, c=c); s.lathe([(.062*q, -.12*q), (.078*q, .05*q)], GLASS.but(em=1., col=col), seg=6, c=c); s.lathe([(.115*q, .045*q), (.10*q, .07*q), (.03*q, .15*q), (.0, .19*q)], IRON, seg=6, c=c)
        for i in range(6 if not s.lo else 0): t = i/6*TAU; s.beam((c[0]+.066*q*np.cos(t), c[1]-.13*q, c[2]+.066*q*np.sin(t)), (c[0]+.083*q*np.cos(t), c[1]+.06*q, c[2]+.083*q*np.sin(t)), .012*q, .012*q, IRON, r=0)
        s.light(c[0], c[1]-.03, c[2]+.05, col, k, rng, 0, 1)

    # ---- 屋根 ----
    def tiles(s, a, b, c, d, paint=ROOF, tw=.56, te=.52, th=.055, shape='round', jit=1., deck=True, moss=.0, cut=None):
        """瓦を一枚ずつ葺く。a,b=軒の左右(外から見て) c,d=棟の右左"""
        a, b, c, d = A(a), A(b), A(c), A(d); e = b-a; n = unit(np.cross(e, (d+c)/2-(a+b)/2)); x = unit(e if np.linalg.norm(e) > 1e-6 else c-d); y = np.cross(n, x); H = float(((c+d)/2-(a+b)/2) @ y); o = a
        L = lambda t: ((a-o) @ x)*(1-t/H) + ((d-o) @ x)*t/H; R = lambda t: ((b-o) @ x)*(1-t/H) + ((c-o) @ x)*t/H
        if s.lo:      # 遠目用の一枚板。壁と同じゆがみに乗るように、いくつかに割る(4点だけだと、壁の頭が板を突き抜けて線になる)
            nu, nv = (1, 1) if s.far else (max(1, int(round(np.linalg.norm(b-a)/2.4))), max(1, int(round(H/2.4)))); u_, v_ = np.meshgrid(np.linspace(0, 1, nu+1), np.linspace(0, 1, nv+1), indexing='ij'); u_ = u_.ravel(); v_ = v_.ravel(); q = np.outer((1-u_)*(1-v_), a)+np.outer(u_*(1-v_), b)+np.outer(u_*v_, c)+np.outer((1-u_)*v_, d); k_ = np.arange(nu*(nv+1)).reshape(nu, nv+1)[:, :nv].ravel(); t = v_*H
            s.emit(q, [n]*len(q), np.stack([L(t)*(1-u_)+R(t)*u_, t], 1), np.concatenate([np.stack([k_, k_+nv+1, k_+nv+2], 1), np.stack([k_, k_+nv+2, k_+1], 1)]), paint.but(surf=TIL), var=.03); return
        if deck:                                                      # 瓦の下地。屋根のたわみに沿うように細かく割る
            nu, nv = max(2, int(np.ceil(np.linalg.norm(b-a)/1.3))), max(2, int(np.ceil(H/1.3))); u_, v_ = np.meshgrid(np.linspace(0, 1, nu+1), np.linspace(0, 1, nv+1), indexing='ij'); u_ = u_.ravel(); v_ = v_.ravel(); q = np.outer((1-u_)*(1-v_), a)+np.outer(u_*(1-v_), b)+np.outer(u_*v_, c)+np.outer((1-u_)*v_, d)-n*.026; k_ = np.arange(nu*(nv+1)).reshape(nu, nv+1)[:, :nv].ravel(); s.emit(q, [n]*len(q), np.stack([u_*np.linalg.norm(b-a), v_*H], 1), np.concatenate([np.stack([k_, k_+nv+1, k_+nv+2], 1), np.stack([k_, k_+nv+2, k_+1], 1)]), paint.dim(.55), var=0)
        rows = max(1, int(round(H/te))); te = H/rows; T = []
        for j in range(rows):
            t0 = j*te; t1 = min(H, t0+te*1.22); tm = t0+te*.4; l, r = L(tm), R(tm); W = r-l
            if W < tw*.35: continue
            m = max(1, int(round(W/tw))); w = W/m; off = .5*(j % 2)
            for i in range(m+(1 if off else 0)):
                s0 = l+(i-off)*w; s1 = s0+w
                if s1 < l+.03 or s0 > r-.03: continue
                T.append((max(s0, L(t0)-.02, l), min(s1, R(t0)+.02, r), max(s0, L(t1) if L(t1) > l else l), min(s1, R(t1) if R(t1) < r else r), t0, t1, j))
        T = np.array([q for q in T if q[1]-q[0] > .03]); k = len(T)
        if cut is not None: ctr = o + np.outer((T[:, 0]+T[:, 1])/2, x) + np.outer((T[:, 4]+T[:, 5])/2, y); T = T[[not cut(p) for p in ctr]]; k = len(T)
        if not k: return
        g = .012; s0, s1, u0, u1, t0, t1, row = T.T; rr = s.r; bot = th*(1.0+rr.uniform(-.25, .45, k)*jit); dt = rr.uniform(-.03, .03, k)*jit; sm = (s0+s1)/2
        def P(S, t, el): return o + np.outer(S, x) + np.outer(t, y) + np.outer(el, n)
        cor = te*.24 if shape == 'round' else te*.06; drop = rr.uniform(-.02, .02, k)*jit if shape != 'round' else 0
        V = [P(u0+g, t1, np.full(k, .012)), P(u1-g, t1, np.full(k, .012)), P(s1-g, t0+cor+dt, bot), P(sm, t0+dt+drop, bot*1.08), P(s0+g, t0+cor+dt, bot)]
        tn = unit(n + np.outer(rr.normal(0, .05*jit, k), x) + np.outer(-(bot-.012)/te*.8+rr.normal(0, .03*jit, k), y)*-1); ln = unit(-y + n*.25)
        W = [P(s1-g, t0+cor+dt+.01, np.zeros(k)), P(sm, t0+dt+drop+.01, np.zeros(k)), P(s0+g, t0+cor+dt+.01, np.zeros(k))]
        VV = np.stack(V+W, 1).reshape(-1, 3); NN = np.stack([tn]*2+[unit(tn+ln*.35)]*3+[np.tile(ln, (k, 1))]*3, 1).reshape(-1, 3); uo = rr.uniform(0, 1, (k, 2)); UU = np.stack([np.stack([S, t], 1)*paint.us+uo for S, t in ((u0, t1), (u1, t1), (s1, t0+cor), (sm, t0), (s0, t0+cor), (s1, t0-.05), (sm, t0-.05), (s0, t0-.05))], 1).reshape(-1, 2)
        f = np.array([(0, 1, 2), (0, 2, 3), (0, 3, 4), (2, 3, 6), (2, 6, 5), (3, 4, 7), (3, 7, 6)]); F = (f[None]+np.arange(k)[:, None, None]*8).reshape(-1, 3)
        br = 1 + rr.uniform(-paint.var, paint.var, k)*1.3; cl = br[:, None]*(1+rr.uniform(-paint.hue, paint.hue, (k, 3))); old = rr.uniform(size=k) < .07; cl[old] *= .78
        if moss: q = np.clip(_bump(np.stack([sm*.5+s.seed, t0*.5, np.zeros(k)], 1))*1.4+moss*1.6-.8, 0, 1)[:, None]*.75; cl = cl*(1-q)+cl*np.array([.62, .82, .42])*q
        sh = np.repeat(cl, 8, 0); sh = sh*np.tile([.80, .80, 1., 1.04, 1., .40, .40, .40], k)[:, None]
        s.emit(VV, NN, UU, F, paint, raw=True, shade=sh, var=0, lift=.10)
    def ridge(s, a, b, paint=ROOF, r=.13, ln=.62, up=(0, 1, 0)):
        """棟の丸瓦"""
        a, b = A(a), A(b); d = b-a; L = np.linalg.norm(d); t = d/L; x = unit(np.cross(A(up), t)); u = np.cross(t, x); m = max(1, int(round(L/ln))) if not s.lo else 1 if s.far else max(1, int(round(L/2.4)))      # 遠目用は、屋根の板と同じ割り方にして、たわみをそろえる
        for i in range(m):
            p0 = a+d*i/m; p1 = a+d*(i+(1. if s.lo else 1.10))/m if i < m-1 else b; k = 4 if not s.lo else 3; th = np.linspace(-.25, np.pi+.25, k); r0 = r*(1.12+s.u(-.05, .05)); r1 = r*.94
            if s.lo: r0 = r1 = r
            ring = lambda p, q: np.array([p+x*np.cos(v)*q+u*np.sin(v)*q*.85 for v in th]); G = np.stack([ring(p0, r0), ring(p1, r1)]); N = np.stack([np.array([x*np.cos(v)+u*np.sin(v) for v in th])]*2); s.grid(G, paint, N=N, shade=np.full((2, k), .96))
            if not s.lo: g2 = np.stack([ring(p0, r0), ring(p0, r0*.6)]); s.grid(g2, paint, N=np.tile(-t, (2, k, 1)), shade=np.full((2, k), .6))
    def gable(s, w, d, y, h, ox=.45, oz=.5, kind='tile', paint=None, trim=TIMB, rafters=True, tw=.56, te=.52, moss=.1, hip=0., ridge=True, soffit=True, th=.055, barge=.24, cut=None, vis=(1, 1)):
        """切妻の屋根。棟は x 方向。w,d=壁の外寸 y=軒桁の高さ h=棟の高さ(桁から) ox=けらば oz=軒の出 hip: 妻側を寄せる長さ"""
        P = paint or ROOF; W = w/2+ox; D = d/2; k = h/D; Z = D+oz; ye = y-oz*k; yr = y+h; rx = W-hip; up = .10
        shape = 'round' if kind == 'tile' else 'rect'
        for q in (1, -1):
            a, b = (-W*q, ye+up, Z*q), (W*q, ye+up, Z*q); c_, d_ = (rx*q, yr+up, 0), (-rx*q, yr+up, 0); s.tiles(a, b, c_, d_, P, tw=tw, te=te, th=th, shape=shape, moss=moss, cut=cut)
            if hip > 0: s.tiles((W*q, ye+up, Z*q), (W*q, ye+up, -Z*q), (rx*q, yr+up, 0), (rx*q, yr+up, 0), P, tw=tw, te=te, th=th, shape=shape, moss=moss)
            if soffit:
                so = trim.dim(.62); s.quad((W*q, ye-.02, Z*q), (-W*q, ye-.02, Z*q), (-rx*q, yr-.02, 0), (rx*q, yr-.02, 0), so, var=0)
                s.quad((-W*q, ye-.02, Z*q), (W*q, ye-.02, Z*q), (W*q, ye+up, Z*q), (-W*q, ye+up, Z*q), trim.dim(.8), var=0)
                if hip > 0: s.quad((W*q, ye-.02, -Z*q), (W*q, ye-.02, Z*q), (rx*q, yr-.02, 0), (rx*q, yr-.02, 0), so, var=0); s.quad((W*q, ye-.02, Z*q), (W*q, ye-.02, -Z*q), (W*q, ye+up, -Z*q), (W*q, ye+up, Z*q), trim.dim(.8), var=0)
        if hip > 0:
            for q in (1, -1):
                for z in (1, -1): s.ridge((W*q, ye+up+.05, Z*z), (rx*q, yr+up+.04, 0), P, r=.12)
        else:
            for q in (1, -1):                       # 破風板
                for z in (1, -1): s.beam((q*(W-.03), ye-.02, z*(Z+.03)), (q*(W-.03), yr+.02, z*.0), .07 if not s.lo else .1, barge, trim, r=.018, up=(0, 1, 0), bend=0 if s.lo else -.05)
            for z in (1, -1):
                for q in (1, -1): s.quad((q*W, ye-.02, z*Z), (q*W, ye+up, z*Z), (q*W, yr+up, 0), (q*W, yr-.02, 0), trim.dim(.7), var=0)
        if ridge: s.ridge((-rx-.02, yr+up+.04, 0), (rx+.02, yr+up+.04, 0), P, r=.15)
        if rafters and not s.lo:
            m = max(3, int(w/.75))
            for q in (1, -1):
                for i in range(m+1): X = lerp(-w/2+.05, w/2-.05, i/m); s.beam((X, ye-.11, q*(Z-.06)), (X, y-.09, q*(D-.05)), .09, .12, trim, r=.012, up=(0, 1, 0), skip='y+')
    def thatch(s, w, d, y, h, ox=.45, oz=.55, T=.34, paint=THATCH, nx=20, courses=4, round_=.55, brow=None, ends=.35, cap=True):
        """茅葺き。棟は x 方向。段々に重ねた茅、厚い軒、ふくらみ。brow: [(x, 側±1, 幅, 高さ)] 窓の上の眉。軒裏の高さを返す関数 under(x,z) を返す"""
        nz = (3 if brow and not s.far else 2) if s.lo else 6
        if s.lo: nx, cap = 5, False
        W = w/2+ox; Z = d/2+oz; k = h/(d/2); yr = y+h+T*.9
        def H(x, z):
            v = yr + round_*k*.35 - np.sqrt((k*z)**2 + (round_*k*.35)**2)*1.0; e = np.clip((np.abs(x)-(W-ends*2.2))/(ends*2.2), 0, 1); v = v - e**2*ends*.55 - .10*np.cos(x/W*1.4)*(1-np.abs(z)/Z)
            if brow:
                for bx, sd, bw, bh in brow: g = np.exp(-np.abs((x-bx)/bw)**2.6*1.3); q = np.clip(z*sd/Z, 0, 1); v = v + bh*g*sstep(.12, .85, q)
            return v
        xs = np.linspace(-W, W, nx+1)
        if brow and not s.far:                                     # 眉のまわりを細かく
            for bx, _, bw, _ in brow: xs = np.concatenate([xs, bx+np.linspace(-1.5, 1.5, 5 if s.lo else 9)*bw])
            xs = np.sort(xs); xs = xs[np.concatenate([[True], np.diff(xs) > (.3 if s.lo else .16)])]; xs[-1] = W; nx = len(xs)-1
        ns = lambda x, z: .035*_bump(np.stack([x*.9+s.seed, z*.9, x*0], -1).reshape(-1, 3)).reshape(np.shape(x))*(0 if s.lo else 1); q = np.linspace(-1, 1, nz*2+1); zs = np.sign(q)*np.abs(q)**.9*Z; X, Q = np.meshgrid(xs, zs); top = np.stack([X, H(X, Q)+ns(X, Q), Q], -1)
        if s.lo: s.grid(top, paint, flip=True)
        else:
            age = lambda x, z: 1+.10*_bump(np.stack([x*.7+s.seed*3, z*1.1, x*0+4], -1).reshape(-1, 3)).reshape(np.shape(x))
            for sd in (1, -1):
                for c in range(courses):
                    t0, t1 = c/courses, (c+1)/courses; last = c == courses-1; rag = s.r.uniform(-.07, .07, nx+1)*(0 if last else 1); up = [.004, .035, 0. if last else .065]; rows = []; sh = []; vv = []
                    for j, (t, o) in enumerate(zip((max(0, t0-.03), (t0+t1)/2, t1), up)): z = np.full(nx+1, Z*t)+(rag if j == 2 else 0); rows.append(np.stack([xs, H(xs, z*sd)+ns(xs, z*sd)+o, z*sd], 1)); sh.append(np.full(nx+1, (.74 if c else .95, .98, 1.07)[j])*age(xs, z)*(1+s.r.uniform(-.07, .07, nx+1))); vv.append(np.full(nx+1, float(np.mean(z))*np.hypot(1, k)))
                    s.grid(rows, paint, flip=sd > 0, uv=np.stack([np.tile(xs, (3, 1))+c*.37, A(vv)], -1), shade=A(sh), var=.03)
                    if not last: e = rows[2]; f = e-[0, .085, .02*sd]; s.grid([e, f], paint, flip=sd > 0, shade=np.stack([np.full(nx+1, .8), np.full(nx+1, .42)]), var=0, uv=np.stack([np.tile(xs, (2, 1)), np.tile([[0], [.08]], (1, nx+1))], -1))
        # 縁: 外へ少しふくらみ、下へまわり込む
        per = [top[0, i] for i in range(nx+1)] + [top[j, -1] for j in range(1, len(zs))] + [top[-1, i] for i in range(nx-1, -1, -1)] + [top[j, 0] for j in range(len(zs)-2, 0, -1)]; per = A(per); ex = np.zeros_like(per); ex[:, 0] = np.where(np.abs(np.abs(per[:, 0])-W) < 1e-6, np.sign(per[:, 0]), 0); ex[:, 2] = np.where(np.abs(np.abs(per[:, 2])-Z) < 1e-6, np.sign(per[:, 2]), 0); ex = unit(ex)
        rag = s.r.uniform(-.03, .03, len(per)) if not s.lo else 0*per[:, 0]
        rings = np.stack([per, per+ex*.05+np.array([0, -T*.35, 0]), per+ex*.02+np.stack([0*rag, -T*.95+rag, 0*rag], 1), per-ex*.16+np.array([0, -T*1.0, 0]), per-ex*(min(ox, oz)+.1)+np.stack([0*rag, -T*.95+np.where(ex[:, 2] != 0, (min(ox, oz)+.1)*k, 0), 0*rag], 1)])
        al = np.concatenate([[0], np.cumsum(np.linalg.norm(np.diff(per, axis=0), axis=1))]); s.grid(rings, paint, closed=True, flip=False, uv=np.stack([np.tile(al, (5, 1)), np.tile(np.array([0, .2, .5, .7, 1.2])[:, None], (1, len(al)))], -1), shade=np.tile(np.array([1.0, .92, .70, .5, .45])[:, None], (1, len(al)))*(1 if s.lo else np.repeat((1+s.r.uniform(-.10, .10, len(al)))[None], 5, 0)))
        if cap:                                      # 棟飾り: 波形のふちと押さえ竹
            m = 24; xs = np.linspace(-W-.04, W+.04, m+1); zz = np.array([-1, -.55, 0, .55, 1])*.62; rows = []
            for i, X_ in enumerate(xs): f = 1+.20*(i % 2); rows.append([(X_, H(X_, z*(f if abs(z) > .5 else 1))+.10+.03*(abs(z) < .1), z*(f if abs(z) > .5 else 1)) for z in zz])
            g = np.swapaxes(A(rows), 0, 1); s.grid(g, paint.dim(.80), flip=True, uv=np.stack(np.meshgrid(xs, zz), -1)); s.grid([g[0]-[0, .09, 0], g[0]], paint.dim(.5), flip=True); s.grid([g[-1], g[-1]-[0, .09, 0]], paint.dim(.5), flip=True)
            for z in (-.40, .40): s.tube([(X_, H(X_, z)+.14, z) for X_ in np.linspace(-W, W, 9)], .022, OAK, seg=4)
            for q in (-1, 1): s.grid(A([[(q*(W+.04), p[1], p[2]) for p in rows[0 if q < 0 else -1]], [(q*(W+.02), p[1]-.14, p[2]*.9) for p in rows[0 if q < 0 else -1]]]), paint.dim(.7), flip=q > 0)
        return lambda x, z: H(np.asarray(x, float), np.asarray(z, float))-T
    def chimney(s, x, z, y0, y1, w=.62, d=.62, paint=BRICKS, pots=1, smoke=True):
        """煙突"""
        s.box((x, (y0+y1)/2, z), (w, y1-y0, d), paint, r=.03, skip='y-', top=(.90, .90), jit=.02); s.box((x, y1+.05, z), (w*1.16, .16, d*1.16), STONE, r=.03, jit=.015); s.box((x, y1-.28, z), (w*1.05, .09, d*1.05), STONE, r=.02)
        if not s.lo:
            for i in range(5): t = s.u(.1, .85); q = s.pick([(1, 0), (-1, 0), (0, 1), (0, -1)]); s.box((x+q[0]*w*.47*(1-.1*t)+(s.u(-.15, .15) if q[1] else 0), lerp(y0, y1, t), z+q[1]*d*.47*(1-.1*t)+(s.u(-.15, .15) if q[0] else 0)), (.22, .13, .22), STONE, r=.03, jit=.02)
        for i in range(pots): px = x+(i-(pots-1)/2)*.30; s.lathe([(.10, 0), (.115, .05), (.085, .09), (.095, .34), (.12, .37), (.12, .42), (.075, .42), (.07, .3)], CLAY, seg=8, c=(px, y1+.13, z))
        if smoke: p = s.pt((x, y1+.6, z)); s.smoke.append([*p])
    def base(s, w, d, h=.45, out=.07, paint=STONE, down=1.4, step=.78):
        """石を並べた土台(四周)。down: 地面の下まで"""
        if s.lo: s.box((0, (h-down)/2+.01, 0), (w+out, h+down+.02, d+out), paint.dim(.72), r=0, skip='y-'); return      # 遠目用は、壁の足もとにすき間が出ないよう、上面まで閉じる
        s.box((0, (h-down)/2-.02, 0), (w+out, h+down-.04, d+out), paint.dim(.72), r=0, skip='y- y+')
        for (L, W, yaw) in ((w, d, 0), (w, d, np.pi), (d, w, np.pi/2), (d, w, -np.pi/2)):
            with s.at(yaw=yaw):
                x = -L/2-out
                while x < L/2+out-.05:
                    q = min(step*s.u(.65, 1.4), L/2+out-x); q = q if L/2+out-x-q > .22 else L/2+out-x; hh = h*s.u(.86, 1.12); s.box((x+q/2, hh/2-.25, W/2+out*.4), (q-.025, hh+.5, .26), paint, r=.05, skip='y- z-', jit=.018); x += q
    def corner(s, w, d, y0, y1, bw=.24, paint=TIMB):
        for a in (-1, 1):
            for b in (-1, 1): s.box((a*(w/2-bw*.30), (y0+y1)/2, b*(d/2-bw*.30)), (bw, y1-y0, bw), paint, r=.03, jit=.012, skip='y- y+')
    def quoins(s, w, d, y0, y1, paint=STONE, h=.34):
        """隅石"""
        n = max(1, int((y1-y0)/h)); h = (y1-y0)/n
        if s.lo: s.corner(w, d, y0, y1, .4, paint); return
        for a in (-1, 1):
            for b in (-1, 1):
                for i in range(n): k = i % 2; lx, lz = (.58, .34) if k else (.34, .58); s.box((a*(w/2-lx/2+.05), y0+h*(i+.5), b*(d/2-lz/2+.05)), (lx+s.u(-.04, .04), h-.02, lz+s.u(-.04, .04)), paint, r=.035, jit=.012, skip=('x- ' if a > 0 else 'x+ ')+('z-' if b > 0 else 'z+'))
    # ---- 布 ----
    def awning(s, w, d, drop, paint=CLOTH, stripe=CREAM, n=6, y=0., scallop=True, pole=True, sag=.08, poleh=None):
        """縞の日よけ。壁(z=0)から前へ"""
        if s.lo: n = 2
        for i in range(n):
            a, b = -w/2+w*i/n, -w/2+w*(i+1)/n; P = []; k = 5 if not s.lo else 2
            for j in range(k): t = j/(k-1); P.append([(a, y-drop*t-sag*np.sin(t*np.pi), d*t), ((a+b)/2, y-drop*t-sag*np.sin(t*np.pi)-.015, d*t), (b, y-drop*t-sag*np.sin(t*np.pi), d*t)])
            pt = paint if i % 2 == 0 or stripe is None else stripe; s.grid(P, pt, flip=True, both=True)
            if scallop: e = P[-1]; q = [(p[0], p[1]-(.17 if m == 1 else .10), p[2]+.01) for m, p in enumerate(e)]; s.grid([e, q], pt.but(slot=FLAP) if pt.slot == 0 else pt, flip=True, both=True, flap=np.array([[0, 0, 0], [.25, .35, .25]]))
        if pole:
            for q in (-1, 1): s.beam((q*(w/2-.04), -(poleh or 0) if poleh is not None else y-drop-1.95, d-.04), (q*(w/2-.04), y-drop-.03, d-.04), .075, .075, TIMB, r=.015)
            s.beam((-w/2, y-drop-.02, d-.03), (w/2, y-drop-.02, d-.03), .06, .06, TIMB, r=.012)
    def banner(s, x, y, w, h, paint=CLOTH, z=.12, tail=True, amp=.45, icon=None, rod=True, icol=None):
        """下げ旗"""
        k = 6 if not s.lo else 2; P = []; fl = []            # 布の枠(4)のままでも、mat.g があれば読み込み側がはためかせる
        for j in range(k+1): t = j/k; P.append([(x-w/2, y-h*t, z), (x, y-h*t, z+.02), (x+w/2, y-h*t, z)]); fl.append([(max(0, t-.62)/.38 if icon else t)*amp]*3)
        if tail: P[-1] = [(x-w/2, y-h, z), (x, y-h+w*.34, z+.02), (x+w/2, y-h, z)]
        s.grid(P, paint.but(slot=FLAP) if paint.slot == 0 else paint, flip=True, both=True, flap=np.array(fl))
        if rod: s.tube([(x-w/2-.1, y+.02, z), (x+w/2+.1, y+.02, z)], .022, TIMB, seg=5); s.ball((x-w/2-.12, y+.02, z), .04, BRASS); s.ball((x+w/2+.12, y+.02, z), .04, BRASS)
        if icon:
            with s.at(x, y-h*.42, z+.03): s.icon(icon, min(w*.62, h*.4), icol or GOLD, .015)
    def flag(s, x, y, z, L=1.6, h=.7, paint=CLOTH, yaw=0., amp=1.):
        """旗竿の旗(風になびく)"""
        with s.at(x, y, z, yaw):
            k = 8 if not s.lo else 3; P = [[(L*i/k, h/2*(1-.65*i/k), 0) for i in range(k+1)], [(L*i/k, 0, 0) for i in range(k+1)], [(L*i/k, -h/2*(1-.65*i/k), 0) for i in range(k+1)]]; s.grid(P, paint.but(slot=FLAP) if paint.slot == 0 else paint, both=True, flap=np.tile(np.linspace(0, 1, k+1)*amp, (3, 1)))
    # ---- 絵看板 ----
    def icon(s, name, size, paint=GOLD, t=.03):
        """読める字を使わない絵の印。中心が原点、+z が表"""
        for sh in ICON[name]:
            if s.lo and len(sh) > 14: sh = sh[::2]
            s.prism(A(sh)*size, 0, t, paint, r=min(.012, t*.4))
    def sign(s, name, size=.8, board=None, z=0., arm=1.0, y=0., paint=GOLD, frame=TIMB, both=True):
        """壁から突き出す吊り看板。原点は壁の取り付け点"""
        s.beam((0, y, -.05), (0, y, arm), .07, .07, frame, r=.014); s.tube([(0, y-.42, 0), (0, y-.30, arm*.30), (0, y-.04, arm*.62)], .018, IRON, seg=4)
        c = arm*.56; b = board or Paint(WOOD, '#5a3f33', var=.06, us=1.6)
        for q in (-1, 1): s.tube([(0, y-.03, c+q*size*.32), (0, y-.20, c+q*size*.32)], .010, IRON, seg=3)
        with s.at(0, y-.20-size*.45, c, np.pi/2):
            R = size*.5; poly = [(R*np.cos(t)*1.02, R*np.sin(t)*.88) for t in np.linspace(0, TAU, 17)[:-1]] if name in ('ring', 'coin', 'gear') else [(-R, -R*.62), (-R*.72, -R*.86), (R*.72, -R*.86), (R, -R*.62), (R, R*.72), (R*.8, R*.86), (-R*.8, R*.86), (-R, R*.72)]
            s.prism(poly, -.03, .03, b, r=.015, back=True)
            s.on((0, 0, .03), 'icon', name, size*.62, paint, .025)
            if both: s.on((0, 0, -.03, np.pi), 'icon', name, size*.62, paint, .025)
    # ---- 蔦や花 ----
    def ivy(s, x0, y0, x1, y1, n=30, col='#5d8440', z=.05, size=.62, dead=False, dens=None):
        """壁の面(xy)に這う蔦"""
        if s.lo: n = max(2, n//8); size *= 2.2
        for i in range(n):
            t = s.u()**.8; x = lerp(x0, x1, s.u()) ; y = lerp(y0, y1, t*(.45+.55*np.abs(np.sin(x*2.3+s.seed))))
            s.card((x, y, z+s.u(0, .05)), (s.u(-.35, .35), s.u(-.05, .35), 1), size*s.u(.7, 1.25), size*s.u(.7, 1.25), 4 if dead else 1, A(hexc(col))*s.u(.8, 1.18), roll=s.u(-.5, .5), ao=.62+.38*t, sway=.12)
    def bush(s, x, y, z, r, col='#5f8a3e', flower=None, n=None, h=.8):
        """低い植え込み。丸いまとまりに葉の面を貼る"""
        n = n or int(26*r*r+8); n = max(3, n//7) if s.lo else n
        for i in range(n):
            a = s.u(0, TAU); e = np.arccos(1-s.u()*1.05); d = np.array([np.sin(e)*np.cos(a), np.cos(e)*h, np.sin(e)*np.sin(a)]); q = s.u(.72, 1.0); p = A((x, y, z))+d*r*q; f = flower and s.u() < .4 and d[1] > .1
            s.card(p, d+(0, .25, 0), r*(.9 if not s.lo else 1.8)*s.u(.8, 1.2), r*(.9 if not s.lo else 1.8)*s.u(.8, 1.2), 2 if f else 0, flower if f else A(hexc(col))*s.u(.78, 1.2), roll=s.u(0, 6.28), bb=True, ao=np.clip(.45+.6*d[1], .4, 1), sway=.2)
    def hedge(s, L, h=.9, w=.6, col='#54803c', flower=None):
        """x 方向の生け垣"""
        n = int(L*h*16); n = max(2, n//7) if s.lo else n; s.box((0, h*.42, 0), (L, h*.84, w*.55), Paint(NON, '#2c4322', var=.02), r=.02)
        for i in range(n):
            q = s.r.integers(5); u = s.u(-L/2, L/2); v = s.u(.12, h); d = [(0, 0, 1), (0, 0, -1), (0, 1, 0), (0, 1, .5), (0, 1, -.5)][q]; p = (u, v if q < 2 else h, (w/2)*(1 if q == 0 else -1 if q == 1 else s.u(-.8, .8))); f = flower and s.u() < .22; s.card(p, A(d)+(s.u(-.3, .3), .15, 0), .52*(1 if not s.lo else 2), .52*(1 if not s.lo else 2), 2 if f else 0, flower if f else A(hexc(col))*s.u(.78, 1.2), roll=s.u(0, 6.28), bb=True, ao=.5+.5*v/h if q < 2 else 1, sway=.15)

    # ================= 仕上げ =================
    def pack(s, rays=44, ao=1.0, aomin=.20):
        """ゆがみ → 遮蔽 → 夜の灯り。(本体, 葉) の面データを返す"""
        body = _join(s.buf); lf = _leafs(s.leaf)
        for w in s.warps:
            if body: body['P'], body['N'] = _warp(w, body['P'], body['N'])
            if lf: p0 = lf['P'].copy(); lf['P'], lf['N'] = _warp(w, lf['P'], lf['N'])
            s.lights = [[*w(A([l[:3]]))[0], *l[3:]] for l in s.lights]; s.smoke = [[*w(A([q]))[0]] for q in s.smoke]
        if body and s.low is not None: body = mend(body, s.low, say=s.mended)          # 外から裏が見える面を直す
        if body:
            if s.lo: body['A'] = np.clip(.55+.45*sstep(0, 3.0, body['P'][:, 1]-s.ground), 0, 1)*np.where(body['N'][:, 1] < -.3, .6, 1); body['G'] = np.zeros(len(body['P']))
            else:
                thin = body['E'] < 0; body['E'] = np.where(thin, .012, body['E']); solid = {**body, 'F': body['F'][~thin[body['F'][:, 0]]]}          # 壁のすぐ前に引いた墨の線は、影を落とさない
                R = Rays(body['P'], solid['F']); a = R.ao(body['P']+body['N']*(body['E'][:, None]-.012), body['N'], s.aod, rays, s.ground) if rays else np.ones(len(body['P'])); a = np.clip(1-(1-a)*1.08*ao, aomin, 1); a = _unbury(R, solid, a) if rays else a; body['A'] = np.where(thin, 1., np.where(body['E'] > .09, np.maximum(a, .52), a))          # 瓦は、ほかの屋根の下にもぐった角のせいで一枚まるごと黒くならないように
                Lt = [l for l in s.lights if l[7]]; body['G'] = np.zeros(len(a))
                if Lt: body['G'] = np.clip(R.light(body['P'], body['N'], [(l[0], l[1], l[2], l[4], 0, 0, l[5]*.9, .05) for l in Lt], 3, wrap=.25)[:, 0]*.62, 0, 1)
                if lf: lf['A'] = lf['A']*np.clip(R.ao(lf['P']+lf['N']*.06, lf['N'], s.aod*.8, 20, s.ground)*.75+.25, .2, 1)
        if s.fade: body['A'] = s.fade(body['P'])
        if lf: lf['G'] = np.zeros(len(lf['P']))
        return body, lf

class _At:
    def __init__(s, k, x=0, y=0, z=0, yaw=0., pitch=0., roll=0., sc=1., M=None):
        s.k = k
        if M is None:
            c, q = np.cos(yaw), np.sin(yaw); Ry = np.array([[c, 0, q], [0, 1, 0], [-q, 0, c]]); c, q = np.cos(pitch), np.sin(pitch); Rx = np.array([[1, 0, 0], [0, c, -q], [0, q, c]]); c, q = np.cos(roll), np.sin(roll); Rz = np.array([[c, -q, 0], [q, c, 0], [0, 0, 1]]); M = np.eye(4); M[:3, :3] = Ry @ Rx @ Rz*sc if np.isscalar(sc) else Ry @ Rx @ Rz @ np.diag(sc); M[:3, 3] = (x, y, z)
        s.N = M; s.old = k.M
    def __enter__(s): s.old = s.k.M; s.k.M = s.old @ s.N; return s.k
    def __exit__(s, *a): s.k.M = s.old; return False

# ---------- 補助 ----------
def _unbury(R, m, a, far=9., iters=6):
    """ほかの塊の中に埋まった頂点は暗くなりすぎる。裏面ばかり見える点を探し、まわりの値で埋める"""
    P, N, F = m['P'], m['N'], m['F']; fn = np.cross(P[F[:, 1]]-P[F[:, 0]], P[F[:, 2]]-P[F[:, 0]]); t = np.where(np.abs(N[:, :1]) > .8, [[0, 1., 0]], [[1., 0, 0]]); x = unit(np.cross(N, t)); y = np.cross(N, x); c = np.zeros(len(P))
    for d in (N, N+x*.9, N-x*.9, N+y*.9, N-y*.9): d = unit(d); T, H = R.cast(P+N*.02, d, far); c += (H >= 0) & ((fn[np.maximum(H, 0)]*d).sum(1) > 0)
    bad = c >= 3; a = np.array(a, float)
    if not bad.any(): return a
    _, inv = np.unique(np.round(P*200).astype(np.int64), axis=0, return_inverse=True); inv = inv.ravel(); same = np.zeros((inv.max()+1,)); E = np.concatenate([F[:, [0, 1]], F[:, [1, 2]], F[:, [2, 0]]]); E = np.concatenate([E, E[:, ::-1]]); ok = ~bad
    for _ in range(iters):
        s_ = np.zeros(len(P)); w = np.zeros(len(P)); g = ok[E[:, 1]]; np.add.at(s_, E[g, 0], a[E[g, 1]]); np.add.at(w, E[g, 0], 1); q = ~ok & (w > 0)
        if not q.any(): break
        a[q] = s_[q]/w[q]; ok = ok | q
    a[~ok] = .8; return a
def _dp(P, tol):
    """折れ線を間引く(遠景用)"""
    P = [tuple(p) for p in P]
    if len(P) < 3: return P
    a, b = np.array(P[0]), np.array(P[-1]); d = b-a; L = np.linalg.norm(d); Q = np.array(P[1:-1])-a; h = np.abs(Q[:, 0]*d[1]-Q[:, 1]*d[0])/L if L > 1e-6 else np.linalg.norm(Q, axis=1); i = int(h.argmax())
    return [P[0], P[-1]] if h[i] < tol else _dp(P[:i+2], tol)[:-1]+_dp(P[i+1:], tol)
_ICO = {}
def _ico(sub):
    if sub not in _ICO:
        t = (1+5**.5)/2; V = A([(-1, t, 0), (1, t, 0), (-1, -t, 0), (1, -t, 0), (0, -1, t), (0, 1, t), (0, -1, -t), (0, 1, -t), (t, 0, -1), (t, 0, 1), (-t, 0, -1), (-t, 0, 1)]); F = [(0, 11, 5), (0, 5, 1), (0, 1, 7), (0, 7, 10), (0, 10, 11), (1, 5, 9), (5, 11, 4), (11, 10, 2), (10, 7, 6), (7, 1, 8), (3, 9, 4), (3, 4, 2), (3, 2, 6), (3, 6, 8), (3, 8, 9), (4, 9, 5), (2, 4, 11), (6, 2, 10), (8, 6, 7), (9, 8, 1)]; V = [tuple(unit(v)) for v in V]
        for _ in range(sub):
            mid = {}; G = []
            def m(a, b):
                k = (min(a, b), max(a, b))
                if k not in mid: mid[k] = len(V); V.append(tuple(unit(A(V[a])+A(V[b]))))
                return mid[k]
            for a, b, c in F: x, y, z = m(a, b), m(b, c), m(c, a); G += [(a, x, z), (b, y, x), (c, z, y), (x, y, z)]
            F = G
        _ICO[sub] = (A(V), np.array(F))
    return _ICO[sub]
def _smooth_n(P, F):
    n = np.cross(P[F[:, 1]]-P[F[:, 0]], P[F[:, 2]]-P[F[:, 0]]); o = np.zeros_like(P)
    for i in range(3): np.add.at(o, F[:, i], n)
    return unit(o)
def _bump(p):
    """なめらかな立体の揺らぎ(-1〜1)"""
    p = A(p); x, y, z = p[..., 0], p[..., 1], p[..., 2]; return (np.sin(x*1.3+1.7*np.sin(y*1.1+.4)+.3)+np.sin(y*1.7+1.3*np.sin(z*1.3+2.1)+1.9)+np.sin(z*1.5+1.5*np.sin(x*.9+4.2)+3.1)+.6*np.sin(x*3.1+z*2.7+1.1*np.sin(y*2.9)))/3.6
def _dirt(P, g, k):
    h = P[:, 1]-g; n = _bump(P*.9)*.5+.5; a = (1-sstep(0, .55+.9*n, h))*k; b = _bump(P*A([.35, .2, .35])+7)*.5+.5; m = 1-a[:, None]*A([.26, .24, .34]); return m*(1+(b[:, None]-.5)*A([.07, .06, .03])*k)
def _area(Q): x, y = Q[:, 0], Q[:, 1]; return .5*np.sum(x*np.roll(y, -1)-np.roll(x, -1)*y)
def ear(Q):
    """多角形の三角分割"""
    Q = A(Q); idx = list(range(len(Q))); T = []; cr = lambda a, b, c: (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    if len(idx) <= 3: return np.array([idx])
    g = 0
    while len(idx) > 3 and g < 4000:
        g += 1; n = len(idx); best = None; bq = -1
        for i in range(n):
            a, b, c = Q[idx[i-1]], Q[idx[i]], Q[idx[(i+1) % n]]; ar = cr(a, b, c)
            if ar <= 1e-12: continue
            if any(cr(a, b, Q[j]) > 1e-12 and cr(b, c, Q[j]) > 1e-12 and cr(c, a, Q[j]) > 1e-12 for j in idx if j not in (idx[i-1], idx[i], idx[(i+1) % n])): continue
            e = max(((b-a)**2).sum(), ((c-b)**2).sum(), ((a-c)**2).sum()); q = ar/e
            if q > bq: bq = q; best = i
        if best is None: best = int(np.argmax([cr(Q[idx[i-1]], Q[idx[i]], Q[idx[(i+1) % n]]) for i in range(n)]))
        i = best; T.append((idx[i-1], idx[i], idx[(i+1) % n])); idx.pop(i)
    T.append(tuple(idx)); return np.array(T)
def _join(buf):
    if not buf: return None
    n = 0; o = {k: [] for k in 'PNCMUFE'}
    for P, N, C, M, U, F, E in buf: o['P'].append(P); o['N'].append(N); o['C'].append(C); o['M'].append(M); o['U'].append(U); o['F'].append(F+n); o['E'].append(E); n += len(P)
    return {k: np.concatenate(v) for k, v in o.items()}
def _leafs(L):
    if not L: return None
    P = []; N = []; C = []; A_ = []; M = []; U = []; F = []
    for i, (p, n, c, ao, cell, bb, ctr, q, sway, em) in enumerate(L):
        # bb: 位置は中心、uv に角までのずれ(m)。固定: uv は 0〜1 の角
        P.append(np.tile(ctr, (4, 1)) if bb else p); N.append(n); C.append(np.tile(c, (4, 1))); A_.append(np.full(4, ao)); M.append(np.tile([32+cell+(16 if bb else 0), em*255, sway*255, 0], (4, 1))); U.append(q/8 if bb else A([(0, 0), (1, 0), (1, 1), (0, 1)])); F.append(A([(0, 1, 2), (0, 2, 3)]).astype(int)+i*4)
    return dict(P=np.concatenate(P), N=np.concatenate(N), C=np.concatenate(C), A=np.concatenate(A_), M=np.concatenate(M), U=np.concatenate(U), F=np.concatenate(F))
def _warp(f, P, N, e=.01):
    Q = f(P); J = np.stack([(f(P+A(d)*e)-f(P-A(d)*e))/(2*e) for d in np.eye(3)], 2); X = np.stack([np.cross(J[:, :, 1], J[:, :, 2]), np.cross(J[:, :, 2], J[:, :, 0]), np.cross(J[:, :, 0], J[:, :, 1])], 2); return Q, unit(np.einsum('nij,nj->ni', X, N))
def story(H, eave=None, w=8, flare=.05, lean=(.0, .0), wob=.04, sag=.14, seed=0, ridge='x', twist=0.):
    """手描きのゆがみ: 裾が広く、棟はたわみ、線はゆらぐ"""
    r = np.random.default_rng(seed+77); q = r.uniform(0, TAU, 9); L = w/2
    def f(P):
        P = A(P); x, y, z = P[:, 0].copy(), P[:, 1].copy(), P[:, 2].copy(); t = np.clip(y/H, 0, 1.3); k = 1+flare*(1-np.clip(t, 0, 1))**2*np.clip(y*4+1, 0, 1); a = x if ridge == 'x' else z
        if eave is not None: u = np.clip((y-eave*.9)/max(H-eave*.9, .1), 0, 1)**1.6; y = y - sag*(1-np.clip(np.abs(a)/L, 0, 1.2)**2)*u
        X = x*k + lean[0]*t*t*H + wob*(np.sin(P[:, 1]*1.35+q[0]+P[:, 2]*.55)+.6*np.sin(P[:, 0]*1.1+q[1]+P[:, 1]*.8))*np.clip(y, 0, 1); Z = z*k + lean[1]*t*t*H + wob*(np.sin(P[:, 1]*1.2+q[2]+P[:, 0]*.6)+.6*np.sin(P[:, 2]*1.2+q[3]))*np.clip(y, 0, 1); Y = y + wob*.8*(np.sin(P[:, 0]*.95+q[4])+np.sin(P[:, 2]*1.05+q[5]))*np.clip(y*.6, 0, 1)
        if twist: g = twist*t; c, s_ = np.cos(g), np.sin(g); X, Z = X*c+Z*s_, Z*c-X*s_
        return np.stack([X, Y, Z], 1)
    return f

# ---------- 絵の印(-0.5〜0.5) ----------
def _circ(r, n=20, x=0, y=0, a0=0, a1=TAU): return [(x+r*np.cos(t), y+r*np.sin(t)) for t in np.linspace(a0, a1, n, endpoint=abs(a1-a0) < TAU-.01)]
def _rect(x0, y0, x1, y1): return [(x0, y0), (x1, y0), (x1, y1), (x0, y1)]
def _rot(P, a, x=0, y=0): c, s = np.cos(a), np.sin(a); return [(c*p[0]-s*p[1]+x, s*p[0]+c*p[1]+y) for p in P]
def _gear(n=9, r0=.34, r1=.48):
    o = []
    for i in range(n):
        t = i/n*TAU; w = TAU/n
        for a, r in ((-.27, r0), (-.17, r1), (.17, r1), (.27, r0)): o.append((r*np.cos(t+a*w), r*np.sin(t+a*w)))
    return o
_sword = lambda a: [_rot([(-.045, -.18), (.045, -.18), (.045, .38), (0, .48), (-.045, .38)], a), _rot(_rect(-.16, -.25, .16, -.18), a), _rot(_rect(-.035, -.42, .035, -.25), a), _rot(_circ(.055, 8, 0, -.45), a)]
ICON = {
    'bed': [_rect(-.48, -.22, -.40, .26), _rect(-.40, -.10, .46, .04), _rect(.40, -.22, .48, .10), [(-.38, .05), (-.16, .05), (-.14, .14), (-.20, .18), (-.36, .18), (-.40, .12)], [(-.10, .05), (.40, .05), (.40, .11), (.10, .15), (-.08, .13)]],
    'sword': _sword(0.), 'swords': _sword(-.7)+_sword(.7),
    'shield': [[(-.34, .36), (0, .44), (.34, .36), (.33, .02), (.20, -.26), (0, -.44), (-.20, -.26), (-.33, .02)]],
    'bottle': [[(-.10, .46), (.10, .46), (.10, .22), (.26, .02), (.29, -.20), (.22, -.40), (-.22, -.40), (-.29, -.20), (-.26, .02), (-.10, .22)]],
    'book': [[(-.03, -.30), (-.03, .30), (-.20, .36), (-.44, .30), (-.44, -.30), (-.20, -.24)], [(.03, -.30), (.20, -.24), (.44, -.30), (.44, .30), (.20, .36), (.03, .30)]],
    'gear': [_gear()], 'coin': [_circ(.42, 22)], 'ring': [_circ(.44, 24, 0, 0, 0, np.pi*.98)+_circ(.30, 24, 0, 0, np.pi*.98, 0), _circ(.44, 24, 0, 0, np.pi, TAU*.995)+_circ(.30, 24, 0, 0, TAU*.995, np.pi), _circ(.10, 10)],
    'hammer': [_rot(_rect(-.05, -.46, .05, .16), -.6), _rot(_rect(-.28, .14, .28, .38), -.6)], 'mug': [[(-.28, -.36), (.18, -.36), (.20, .28), (-.30, .28)], [(.20, .16), (.42, .14), (.42, -.20), (.18, -.22), (.18, -.12), (.32, -.10), (.32, .05), (.20, .06)], [(-.32, .28), (-.26, .42), (-.10, .38), (.02, .46), (.14, .38), (.24, .40), (.24, .28)]],
    'leaf': [[(0, -.46), (.05, -.30), (.28, -.14), (.32, .12), (.16, .34), (0, .48), (-.16, .34), (-.32, .12), (-.28, -.14), (-.05, -.30)]],
    'star': [[(np.sin(i*np.pi/5)*(.46 if i % 2 == 0 else .20), np.cos(i*np.pi/5)*(.46 if i % 2 == 0 else .20)) for i in range(10)][::-1]],
    'anchor': [_rect(-.045, -.36, .045, .26), _rect(-.18, .14, .18, .21), _circ(.10, 10, 0, .34), [(-.38, -.10), (-.30, -.06), (-.22, -.28), (0, -.40), (.22, -.28), (.30, -.06), (.38, -.10), (.28, -.36), (0, -.48), (-.28, -.36)]],
    'bow': [[(-.10, .46), (.10, .36), (.22, .14), (.24, 0), (.22, -.14), (.10, -.36), (-.10, -.46), (.13, -.12), (.15, 0), (.13, .12)], _rect(-.42, -.02, .40, .02), [(-.44, 0), (-.32, .07), (-.32, -.07)]],
    'moon': [_circ(.44, 20, 0, 0, .9, TAU-.9)+_circ(.36, 14, .20, 0, TAU-1.35, 1.35)],
    'helm': [[(-.32, -.34), (-.10, -.40), (-.07, -.04), (.07, -.04), (.10, -.40), (.32, -.34), (.34, .06), (.24, .32), (0, .42), (-.24, .32), (-.34, .06)]],
    'key': [_circ(.18, 14, 0, .26), _rect(-.045, -.44, .045, .10), _rect(.045, -.42, .20, -.34), _rect(.045, -.28, .16, -.20)],
    'flask': [[(-.08, .46), (.08, .46), (.08, .14), (.34, -.28), (.28, -.42), (-.28, -.42), (-.34, -.28), (-.08, .14)]],
    'fish': [[(-.46, .18), (-.30, .03), (-.10, .17), (.16, .19), (.36, .09), (.46, -.02), (.34, -.12), (.14, -.18), (-.10, -.15), (-.30, -.03), (-.46, -.18), (-.40, 0)]],
}

# ---------- 書き出し ----------
def write(path, meshes, extra=None, coarse=False):
    """docs/design.md の .bin 形式。nrm.w に夜の灯り、uv は 1/1024 枚単位、lit は焼き込んだ光(平方根、上限4)。
    gzip がよく効くように enc=2 の置き方をする: 位置は min からの格子(メッシュごとの st m きざみ)、uv は uq きざみの整数にし、pos・uv・idx は一つ前との差を
    0,-1,1,-2,… の順の番号にして、同じ桁どうしを集める。nrm・col・lit も列ごとに集める。読む側は site.js の parseBin"""
    gn, gc, gu = (20, 12, 256) if coarse else (5, 5, 8)            # 遠景は粗く丸めて小さくする
    if not coarse: from arch_flat import settle; meshes = settle(meshes, os.path.basename(path))         # 重なった面のちらつきをほどく
    head = {'enc': 2, 'uq': gu, 'meshes': {}, 'skels': {}, **(extra or {})}; body = bytearray()
    def put(a): off = len(body); body.extend(np.ascontiguousarray(a).tobytes()); body.extend(b'\0'*(-len(body) % 4)); return off
    split = lambda a: np.ascontiguousarray(a).view(np.uint8).reshape(len(a), -1).T; 
    def delta(a, bits=16): d = np.diff(a.astype(np.int64), axis=0, prepend=np.zeros((1,)+a.shape[1:], np.int64)); h = 1 << (bits-1); d = (d+h) % (2*h)-h; return ((d << 1) ^ (d >> 63)).astype(np.uint64).astype(np.uint16 if bits == 16 else np.uint32)
    for k, m in meshes.items():
        P, F = m['P'], np.asarray(m['F'])
        if not len(F): continue
        if coarse and not k.endswith('_leaf'): m = {**m, 'U': np.tile([.5, .3], (len(P), 1))}       # 遠景は模様を貼らない(arch.js は uv の変わらない面を無地として塗る)
        # min も st の倍数にそろえる。区画ごとに目盛りがずれると、となりの区画との間に髪の毛ほどのすき間ができ、空の色が点々と見える
        lo, hi = P.min(0), P.max(0); sp = np.maximum(hi-lo, 1e-6); st = round(max(.06 if coarse else .003, float(sp.max())/65000), 5); lo = np.floor(lo/st+1e-6)*st; q = np.round((P-lo)/st).astype(np.uint16); qz = lambda a, n, g: (np.round(np.clip(a, -1, 1)*n/g)*g)
        nr = np.concatenate([qz(m['N'], 127, gn), np.round(np.clip(m['G'], 0, 1)[:, None]*127/gn)*gn], 1).clip(-127, 127).astype(np.int8)
        col = (np.round(np.clip(np.concatenate([m['C'], m['A'][:, None]], 1), 0, 1)*255/gc)*gc).clip(0, 255).astype(np.uint8); mat = np.round(np.clip(m['M'], 0, 255)).astype(np.uint8); uv = np.round(np.clip(m['U'], -31.9, 31.9)*1024/gu).astype(np.int16)
        key = np.concatenate([q.view(np.uint8).reshape(len(P), -1), nr.view(np.uint8), col, mat, np.ascontiguousarray(uv).view(np.uint8).reshape(len(P), -1)], 1); lit = None
        if m.get('L') is not None: lit = np.round(np.sqrt(np.clip(m['L']/4., 0, 1))*255/2)*2; lit = np.concatenate([lit, np.zeros((len(P), 1))], 1).clip(0, 255).astype(np.uint8); key = np.concatenate([key, lit], 1)
        _, first, inv = np.unique(np.ascontiguousarray(key).view([('', key.dtype)]*key.shape[1]).ravel(), return_index=True, return_inverse=True); order = np.argsort(first); rank = np.empty(len(first), int); rank[order] = np.arange(len(first)); first = first[order]; F = rank[inv.ravel()][F]; F = F[(F[:, 0] != F[:, 1]) & (F[:, 1] != F[:, 2]) & (F[:, 0] != F[:, 2])]
        if not len(F): continue
        # 使わない頂点を除き、出てくる順に並べる(縮みやすく、描画も速い)
        fl = F.ravel(); _, fi = np.unique(fl, return_index=True); seq = fl[np.sort(fi)]; mp = np.full(len(first), -1); mp[seq] = np.arange(len(seq)); F = mp[F]; first = first[seq]; big = len(first) > 65535
        at = {'pos': put(split(delta(q[first]))), 'nrm': put(split(nr[first])), 'col': put(split(col[first])), 'mat': put(mat[first]), 'uv': put(split(delta(uv[first])))}
        if lit is not None: at['lit'] = put(split(lit[first]))
        head['meshes'][k] = {'v': len(first), 'i': int(F.size), 'min': [round(float(x), 5) for x in lo], 'max': [round(float(x), 4) for x in hi], 'st': st, 'skel': None, 'attr': at, 'idx': put(split(delta(F.ravel(), 32 if big else 16))), 'i32': big, 'meta': m.get('meta', {})}
    h = json.dumps(head, ensure_ascii=False, separators=(',', ':')).encode(); h += b' '*(-len(h) % 4); os.makedirs(os.path.dirname(path), exist_ok=True); tmp = path+'.tmp'
    with open(tmp, 'wb') as fp: fp.write(gzip.compress(len(h).to_bytes(4, 'little')+h+bytes(body), 9, mtime=0))
    os.replace(tmp, path); return os.path.getsize(path)

# ---------- 地形 ----------
class Ground:
    """焼き込んだ地形の高さ(src/gfx/terrain.js と同じ補間)"""
    def __init__(s, path=None):
        b = gzip.decompress(open(path or os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../assets/world/terrain.bin'), 'rb').read()); hl = int.from_bytes(b[:4], 'little'); h = json.loads(b[4:4+hl]); R = h['res']; n = R*R; a = np.frombuffer(b, np.uint8, offset=4+hl); d = (a[:n].astype(np.uint32) | a[n:2*n].astype(np.uint32) << 8).reshape(R, R); H = np.cumsum(d, 1, dtype=np.uint64) & 65535
        s.H = h['lo'] + H.astype(np.float64)*(h['hi']-h['lo'])/65535; s.R = R; s.S = h['size']; s.ST = s.S/R; s.river = np.array(h['river']); rd = np.cumsum(a[2*n:3*n].reshape(R, R), 1, dtype=np.uint32) & 255; s.road = rd/255.
    def __call__(s, x, z):
        x, z = np.asarray(x, float), np.asarray(z, float); u = np.clip((x+s.S/2)/s.ST-.5, 0, s.R-1.001); v = np.clip((z+s.S/2)/s.ST-.5, 0, s.R-1.001); i, j = u.astype(int), v.astype(int); fx, fz = u-i, v-j; a, b, c, d = s.H[j, i], s.H[j, i+1], s.H[j+1, i], s.H[j+1, i+1]; r = np.where(fx+fz < 1, a+fx*(b-a)+fz*(c-a), d+(1-fx)*(c-d)+(1-fz)*(b-d)); return r if r.ndim else float(r)
    def normal(s, x, z, e=1.): return unit(np.stack([s(x-e, z)-s(x+e, z), np.full(np.shape(x), 2*e), s(x, z-e)-s(x, z+e)], -1))
