"""魔物・動物の造形。python beasts.py [名前…] で一体ずつ作り直せる(結果は __pycache__/beasts に置く)
体ごとに自分の骨格を持ち、assets/models/beasts/<名前>.bin に書き出す。長さは m、正面 +z、上 +y、足もと y=0。
共通の意匠: 墨に染まった先端(しずく)と、どこかに残る「書かれた」跡(読めない文字)。
配色枠: main 体 / sub 腹・うす色 / trim 角・爪・くちばし / hair 毛・羽・たてがみ / skin 膜・舌 / leather 墨 / metal 金具 / glow 光"""
import sys, os, json, time, pickle
from sdf import *
from numba import njit
from scipy.spatial import cKDTree
SL = dict(main=1, sub=2, trim=3, hair=4, skin=5, leather=6, metal=7, glow=8); SF = dict(none=0, cloth=1, leather=2, metal=3, wood=4, brick=5, tile=6, plaster=7, stone=8, bark=9, scale=10, fur=11, bone=12, soil=13, paper=14, hair=15)
SF_ = {v: k for k, v in SF.items()}
INK, PAPER, IVORY, TOOTH = '#15121d', '#efe6d2', '#d9cbab', '#f0e8d4'
ss = lambda a, b, x: (lambda t: t*t*(3-2*t))(np.clip((x-a)/(b-a), 0, 1))
nz = lambda v: A3(v)/max(float(np.linalg.norm(v)), 1e-9)
M_ = lambda q: A3([-q[0], q[1], q[2]])

# ================= 形の道具 =================
def spl(P, n, col=None):           # Catmull-Rom でなめらかな点列へ
    P = np.asarray(P, float); P = P[:, None] if P.ndim == 1 else P; m = len(P); Q = np.concatenate([[2*P[0]-P[1]], P, [2*P[-1]-P[-2]]]); t = np.linspace(0, m-1, n); i = np.minimum(t.astype(int), m-2); u = (t-i)[:, None]; a, b, c, d = Q[i], Q[i+1], Q[i+2], Q[i+3]; return .5*(2*b + (c-a)*u + (2*a-5*b+4*c-d)*u*u + (3*b-a-3*c+d)*u**3)
@njit(cache=True, fastmath=True)
def _pipes(p, P, R, Q, N, st, C, B, k):
    o = np.empty(len(p), np.float32)
    for i in range(len(p)):
        x, y, z = p[i, 0], p[i, 1], p[i, 2]; best = 1e9
        for g in range(len(st)-1):
            lb = np.sqrt((x-C[g, 0])**2+(y-C[g, 1])**2+(z-C[g, 2])**2) - B[g]
            if lb > best + k: continue
            d = 1e9
            for j in range(st[g], st[g+1]-1):
                bx, by, bz = P[j+1, 0]-P[j, 0], P[j+1, 1]-P[j, 1], P[j+1, 2]-P[j, 2]; l2 = bx*bx+by*by+bz*bz+1e-12; ax, ay, az = x-P[j, 0], y-P[j, 1], z-P[j, 2]; h = (ax*bx+ay*by+az*bz)/l2; h = min(max(h, 0.), 1.); vx, vy, vz = ax-h*bx, ay-h*by, az-h*bz; s = Q[j]+(Q[j+1]-Q[j])*h; r = R[j]+(R[j+1]-R[j])*h
                if s < .999: nx, ny, nz_ = N[j, 0]+(N[j+1, 0]-N[j, 0])*h, N[j, 1]+(N[j+1, 1]-N[j, 1])*h, N[j, 2]+(N[j+1, 2]-N[j, 2])*h; q = (vx*nx+vy*ny+vz*nz_)*(1/s-1); vx += q*nx; vy += q*ny; vz += q*nz_; e = (np.sqrt(vx*vx+vy*vy+vz*vz)-r)*max(s, .45)
                else: e = np.sqrt(vx*vx+vy*vy+vz*vz)-r
                if e < d: d = e
            if k > 0 and best < 1e8: h = max(k-abs(d-best), 0.)/k; best = min(best, d)-h*h*k*.25
            elif d < best: best = d
        o[i] = best
    return o
def pipes(L, k=0.0):
    """なめらかな管の集まり。L: [(点列, 半径列, 平たさ, 平たい向き, 分割数)]"""
    P, R, Q, N, st = [], [], [], [], [0]; C, B = [], []
    for q in L:
        p, r = np.asarray(q[0], float), q[1]; sq = q[2] if len(q) > 2 else None; nr = q[3] if len(q) > 3 else None; m = q[4] if len(q) > 4 else max(len(p), (len(p)-1)*3+1); f = np.linspace(0, len(p)-1, m)
        r = np.full(len(p), r) if np.isscalar(r) else np.asarray(r, float); sq = np.full(len(p), 1. if sq is None else sq) if sq is None or np.isscalar(sq) else np.asarray(sq, float); nr = np.tile([0, 0, 1.], (len(p), 1)) if nr is None else np.tile(np.asarray(nr, float), (len(p), 1)) if np.ndim(nr) == 1 else np.asarray(nr, float)
        pp = spl(p, m) if m > len(p) else p; ii = np.arange(len(p)); rr = np.maximum(spl(r, m)[:, 0], .0005) if m > len(p) else r; nn = np.stack([np.interp(f, ii, nr[:, j]) for j in range(3)], 1); nn /= np.maximum(np.linalg.norm(nn, axis=1, keepdims=True), 1e-9); P.append(pp); R.append(rr); Q.append(np.interp(f, ii, sq)); N.append(nn); st.append(st[-1]+m); c = (pp.min(0)+pp.max(0))/2; C.append(c); B.append(float((np.linalg.norm(pp-c, axis=1)+rr).max()))
    a = [np.concatenate(v).astype(F) for v in (P, R, Q, N)]; st = np.array(st); C = np.array(C, F); B = np.array(B, F); return S(lambda p: _pipes(p.astype(F), *a, st, C, B, float(k)))
def pipe(P, R, sq=None, nrm=None, n=None): return pipes([(P, R, sq, nrm) + ((n,) if n else ())])
@njit(cache=True, fastmath=True)
def _vn(p, f, sd):
    o = np.empty(len(p), np.float32)
    for i in range(len(p)):
        x, y, z = p[i, 0]*f+91.7+sd*7.31, p[i, 1]*f+47.3+sd*3.17, p[i, 2]*f+13.9+sd*5.71; a, b, c = np.floor(x), np.floor(y), np.floor(z); u, v, w = x-a, y-b, z-c; u, v, w = u*u*(3-2*u), v*v*(3-2*v), w*w*(3-2*w); r = 0.
        for q in range(8):
            i0, j0, k0 = q & 1, (q >> 1) & 1, q >> 2; h = np.sin((a+i0)*127.1+(b+j0)*311.7+(c+k0)*74.7)*43758.5453; h -= np.floor(h); r += h*(u if i0 else 1-u)*(v if j0 else 1-v)*(w if k0 else 1-w)
        o[i] = r
    return o
def noise(p, f, sd=0, oct=1): r = 0; a = 1.; t = 0; p = np.asarray(p, F); return sum((a := .5**i)*_vn(p, f*2.03**i, sd+i) for i in range(oct))/sum(.5**i for i in range(oct))
def rough(s, amp, f, sd=0, oct=2): return S(lambda p: s(p) - amp*(noise(p, f, sd, oct)*2-1))
def facet(c, r, n=9, sd=0, R=None, k=0.0):       # かどのある岩
    g = np.random.default_rng(sd); d = g.normal(size=(n, 3)); d = np.concatenate([d, -d*[1, 1, 1]+g.normal(size=(n, 3))*.4]); d /= np.linalg.norm(d, axis=1, keepdims=True); h = g.uniform(.72, 1.0, len(d)); d, h = d.astype(F), h.astype(F); c, r = A3(c), A3(r) if np.ndim(r) else A3([r]*3); m = float(r.min()); R = None if R is None else A3(R)
    def f(p): q = p - c; q = (q if R is None else q @ R)/r; e = q @ d.T - h; x = e.max(1); return (x if not k else x+np.log(np.exp((e-x[:, None])/k).sum(1))*k)*m
    return S(f)
def tuft(p, d, nrm, L, w, bend=.2, sq=.45, tip=.04, up=None):    # 毛束・炎・しずく(根もとが太くとがる)
    p, d = A3(p), nz(d); b = nz(nrm) if up is None else nz(up); t = np.linspace(0, 1, 5); return (np.stack([p + d*L*q + b*bend*L*q*q for q in t]), [w*.74, w, w*.76, w*.40, w*tip], sq, A3(nrm), 9)
def to(base, goal, k=1.0):            # 配色枠の色 base を goal に見せる頂点色の倍率
    l = lambda h: np.where((c := np.array(hexc(h))) < .04045, c/12.92, ((c+.055)/1.055)**2.4); q = l(goal)*k/np.maximum(l(base), 1e-3); return np.clip((-1+np.sqrt(1+8*q))/2, .06, 2.0)
def mix(d, m, c):                     # 明るさ d(N) の地に、割合 m(N) で色 c を重ねる
    m = np.clip(m, 0, 1)[:, None]; d = np.asarray(d); d = d[:, None] if d.ndim == 1 else d; return d*(1-m) + m*A3(c)
def brush(P, R, sq=None, nrm=None, k=11, amp=.10, sd=0, n=None):       # 筆の穂: 毛すじの溝が先へ向かって集まる
    base = pipe(P, R, sq, nrm, n); Q = spl(P, 40); L = np.linspace(0, 1, 40); t = cKDTree(Q); T = np.gradient(Q, axis=0); T /= np.linalg.norm(T, axis=1, keepdims=True); r = spl(np.asarray(R, float), 40)[:, 0]
    def f(p): _, i = t.query(p); q = p-Q[i]; u = nz(np.cross((0, 1, 0), T[20])); v = np.cross(T[20], u); a = np.arctan2(q @ u, q @ v); w = np.cos(a*k+3*np.sin(L[i]*7+sd)*.5)*.6+np.cos(a*(k*1.7//1)+sd+L[i]*5)*.4; return (base(p) - r[i]*amp*w*ss(.08, .3, L[i])).astype(F)
    return S(f)
def horn(P, r, tip=.004, n=None): m = len(P); return (P, [r*(1-(i/(m-1))**1.25)+tip for i in range(m)], None, None, n or (m-1)*4+1)
def jag(p, ax=(0, 2), f=9., sd=0): q = np.arctan2(p[:, ax[0]]-0, p[:, ax[1]]-0); return q
def drips(y0, amp, f=8., sd=0):          # 墨の染みのふち: y < y0+… の領域(上へ向かって舌のように伸びる)
    def g(p): q = np.stack([p[:, 0], p[:, 1]*.12, p[:, 2]], 1); a = noise(q, f, sd); b = noise(q, f*2.3, sd+5); return (p[:, 1] - y0 - amp*(np.clip(a*1.5-.35, 0, 1)**1.6*1.3 + b*.35 - .3))*.7
    return S(g)
def rev(c, prof, sx=1.0, sz=1.0, th=None):    # 回転体。prof: [(高さ, 半径)]。th を渡すと殻
    P = A3(prof); c = A3(c)
    def f(p): q = p - c; r = np.sqrt((q[:, 0]/sx)**2+(q[:, 2]/sz)**2); rr = np.interp(q[:, 1], P[:, 0], P[:, 1]); d = (r-rr)*.8*min(sx, sz, 1); d = np.maximum(d, np.maximum(P[0, 0]-q[:, 1], q[:, 1]-P[-1, 0])); return d if th is None else np.maximum(np.abs(r-rr)*.8*min(sx, sz, 1)-th, np.maximum(P[0, 0]-q[:, 1], q[:, 1]-P[-1, 0]))
    return S(f)

# 読めない文字。画(かく)の並び
GLY = [[[(-.46, .28), (.00, .36)], [(-.20, .50), (-.24, .04), (-.46, -.26)], [(.12, .46), (.18, -.10), (-.08, -.42), (-.36, -.44)], [(.04, .14), (.46, .22)], [(.30, -.02), (.46, -.16)], [(.20, -.28), (.46, -.46)]], [[(-.46, .10), (-.12, .18)], [(-.30, .46), (-.28, -.38), (-.06, -.24)], [(.08, .44), (.44, .34), (.30, .06), (.04, .04)], [(.24, .04), (.14, -.46)], [(.00, -.24), (.46, -.18)]],
    [[(-.34, .46), (-.40, -.38), (.12, -.46)], [(-.16, .30), (.42, .36)], [(.28, .34), (.24, -.24)], [(-.18, .06), (.08, .10)], [(-.12, -.18), (.44, -.12)]], [[(-.44, .46), (-.12, .32)], [(-.42, .12), (.40, .28)], [(.24, .50), (.08, -.06), (-.40, -.42)], [(-.32, -.04), (-.06, -.18)], [(.12, .04), (.46, -.02), (.24, -.24)], [(-.04, -.36), (.46, -.44)]],
    [[(-.44, .28), (.42, .36)], [(-.04, .50), (-.12, .10)], [(-.42, .00), (-.02, .08), (-.36, -.44)], [(.08, .06), (.42, .02), (.08, -.22), (.46, -.44)]], [[(-.06, .50), (.08, .36)], [(-.46, .14), (-.40, .28), (.44, .26)], [(-.20, .10), (-.30, -.46)], [(-.02, .06), (.30, .10), (.00, -.14)], [(-.10, -.18), (.40, -.12), (.10, -.46)]],
    [[(-.44, .40), (-.02, .46)], [(-.22, .46), (-.36, .06), (-.04, .12)], [(-.46, -.16), (.04, -.10)], [(-.18, .08), (-.14, -.46)], [(.32, .50), (.14, .16), (.48, .20)], [(.20, -.04), (.44, .00), (.12, -.44)], [(.32, -.24), (.48, -.42)]], [[(-.42, .42), (-.10, .46), (-.36, .14), (-.08, .16), (-.32, -.42)], [(.12, .48), (.02, .12)], [(.08, .28), (.46, .32)], [(.24, .26), (.30, -.18), (.08, -.46)], [(.00, -.08), (.46, -.02)]],
    [[(-.46, .34), (-.08, .42)], [(-.28, .40), (-.36, -.06), (-.10, -.16)], [(.08, .48), (.02, -.46)], [(.06, .14), (.46, .24), (.40, -.10)], [(-.44, -.38), (.46, -.30)]], [[(-.28, .50), (-.46, .12)], [(-.38, .30), (.02, .34), (-.12, .02)], [(-.46, -.12), (.08, -.06)], [(-.20, -.08), (-.32, -.46), (.04, -.38)], [(.16, .46), (.46, .38)], [(.32, .42), (.22, -.02)], [(.12, .10), (.48, .16), (.16, -.46)]]]
def letter(i, c, u, v, size, r=.006, sq=None):      # 立体の文字
    c, u, v = A3(c), nz(u), nz(v); n = np.cross(u, v); return pipes([([c + u*x*size + v*y*size for x, y in st], [r*1.25] + [r]*(len(st)-2) + [r*.55], sq or .6, n, 2*len(st)-1) for st in GLY[i % len(GLY)]])
def closest(V, T, N, W, q, k=14):      # 面の上のいちばん近い点 → 位置・法線・重み
    A, B, C = V[T[:, 0]], V[T[:, 1]], V[T[:, 2]]; _, ix = cKDTree((A+B+C)/3).query(q, k=min(k, len(T))); n, k = ix.shape; a, b, c = A[ix], B[ix], C[ix]; p = q[:, None]; ab, ac, ap = b-a, c-a, p-a; dt = lambda u, v: (u*v).sum(-1); d1, d2 = dt(ab, ap), dt(ac, ap); e00, e01, e11 = dt(ab, ab), dt(ab, ac), dt(ac, ac); dn = np.maximum(e00*e11-e01*e01, 1e-14); v = (e11*d1-e01*d2)/dn; w = (e00*d2-e01*d1)/dn; u = 1-v-w; bc = np.stack([u, v, w], -1); bc = np.clip(bc, 0, 1); bc /= bc.sum(-1, keepdims=True); pt = a*bc[..., :1]+b*bc[..., 1:2]+c*bc[..., 2:]; j = np.argmin(((pt-p)**2).sum(-1), 1); r = np.arange(n); t = T[ix[r, j]]; g = bc[r, j]; nn = (N[t]*g[..., None]).sum(1); nn /= np.maximum(np.linalg.norm(nn, axis=1, keepdims=True), 1e-9); return pt[r, j].astype(F), nn.astype(F), (W[t]*g[..., None]).sum(1)

# ================= 体を組み立てる =================
class Bst:
    def __init__(s, name, size=1.0, pal=None, **meta): s.name, s.size = name, size; s.bones = []; s.ix = {}; s.P = []; s.X = []; s.GL = []; s.CL = []; s.KP = {}; s.g = 'body'; s.meta = dict(pts={}, pal=pal or {}, **meta)
    # ---- 骨 ----
    def bone(s, n, par, p, tip=None, r=.08): s.ix[n] = len(s.bones); s.bones.append([n, par, A3(p), None if tip is None else A3(tip), r*s.size]); return n
    def pair(s, n, par, p, tip=None, r=.08):        # 左右一組。親にも左右があればそれに従う
        for k, q in (('L', 1), ('R', -1)): m = A3([q, 1, 1]); s.bone(n+k, par+k if par and par+k in s.ix else par, A3(p)*m, None if tip is None else A3(tip)*m, r)
    def chain(s, n, par, pts, r=.08, pair=False, i0=1):
        for i in range(len(pts)-1): (s.pair if pair else s.bone)(f'{n}{i+i0}', par, pts[i], pts[i+1], r if np.isscalar(r) else r[i]); par = f'{n}{i+i0}'
        return par
    def limb(s, n, par, pts, r):             # 脚: a 上腕 b 前腕 c 甲 d 指。左右一組
        for i, k in enumerate('abcde'[:len(pts)-1]): s.pair(n+k, par, pts[i], pts[i+1], r if np.isscalar(r) else r[i]); par = n+k
    def pos(s, n): return s.bones[s.ix[n]][2]
    def tip(s, n): b = s.bones[s.ix[n]]; return b[3] if b[3] is not None else next((c[2] for c in s.bones if c[1] == n), b[2])
    def skel(s): return [[b[0], -1 if b[1] is None else s.ix[b[1]], [round(float(x), 5) for x in b[2]]] for b in s.bones]
    def segs(s, names): return [(s.ix[n], s.pos(n), s.tip(n), s.bones[s.ix[n]][4]) for n in s.find(names)]
    def find(s, names):                     # 'fa' → faL,faR / 'n*' → n1,n2…
        o = []
        for n in ([names] if isinstance(names, str) else names):
            if n in s.ix: o.append(n)
            elif n[-1] == '*': o += [b[0] for b in s.bones if b[0].startswith(n[:-1]) and b[0][len(n)-1:len(n)].isdigit()]
            elif n+'L' in s.ix: o += [n+'L', n+'R']
            else: raise KeyError(n)
        return o
    def pt(s, name, bone, p): s.meta['pts'][name] = [bone] + [round(float(x), 4) for x in A3(p)-s.pos(bone)]
    # ---- 部品 ----
    def add(s, sdf, tris, slot='main', surf='none', bones=None, rigid=None, tone=.5, tint=None, gloss=.2, em=0.0, step=None, power=5, it=5, ao=.9, name=None, col=None, bb=None, sn=.0025): s.P.append(dict(sdf=sdf, tris=int(tris), slot=SL[slot] if slot else 0, surf=SF[surf], bones=bones, rigid=rigid, tone=tone, tint=tint, gloss=gloss, em=em, step=step or .016*s.size, power=power, it=it, ao=ao, name=name, col=col, bb=bb, sn=sn, g=s.g)); return sdf
    def wts(s, W, k):                        # {名前: 重み} の列、名前、行列 → 行列
        if isinstance(W, np.ndarray): return W
        o = np.zeros((k, len(s.bones)))
        if isinstance(W, str): o[:, s.ix[W]] = 1; return o
        for i, q in enumerate(W):
            for n, w in ({q: 1} if isinstance(q, str) else q).items(): o[i, s.ix[n]] += w
        return o
    def raw(s, v, f, n, c, mat, W, ao=None): s.X.append((A3(v), np.asarray(f), A3(n), c, mat, s.wts(W, len(v)), ao, s.g))
    def card(s, C, w, nrm, W, slot='hair', surf='paper', tone=.5, tone2=None, slot2=None, gloss=.1, em=0.0, ridge=.12, tint=None, ao=1.0, edge=.85, col=None, name=None):
        """細長い葉・羽根・紙片(両面)。C: 中心線, w: 半幅, nrm: 面の向き(点ごとも可)"""
        C = A3(C); n = len(C); w = np.full(n, w, F) if np.isscalar(w) else A3(w); N = np.tile(A3(nrm), (n, 1)) if np.ndim(nrm) == 1 else A3(nrm); T = np.gradient(C, axis=0); T /= np.maximum(np.linalg.norm(T, axis=1, keepdims=True), 1e-9); Sd = np.cross(N, T); Sd /= np.maximum(np.linalg.norm(Sd, axis=1, keepdims=True), 1e-9); N = np.cross(T, Sd); w1 = w[:, None]; V = np.stack([C-Sd*w1, C+N*ridge*w1, C+Sd*w1], 1).reshape(-1, 3); W = np.repeat(s.wts(W, n), 3, 0); F_ = []
        for i in range(n-1):
            for j in range(2):
                a, b, c, d = 3*i+j, 3*i+j+1, 3*i+3+j, 3*i+4+j
                if w[i] > 1e-5: F_.append((a, b, c) if w[i+1] > 1e-5 or j == 0 else (a, b, d))
                if w[i+1] > 1e-5: F_.append((b, d, c))
        F_ = np.array(F_); t0 = V[F_[0]];
        if np.dot(np.cross(t0[1]-t0[0], t0[2]-t0[0]), N[0]) < 0: F_ = F_[:, ::-1]
        nm = lambda sg: (np.stack([N*sg*(1-edge*.6)-Sd*edge, N*sg, N*sg*(1-edge*.6)+Sd*edge], 1)).reshape(-1, 3); nn = lambda a: a/np.maximum(np.linalg.norm(a, axis=1, keepdims=True), 1e-9); base = lambda t: np.array(hexc(col)) if col else np.array([t]*3); cv = lambda q: q[:, None] if q.ndim == 1 else q; tt = (lambda t, m: np.tile(base(t), (len(V), 1))*(1 if tint is None else cv(np.asarray(tint(np.repeat(np.linspace(0, 1, n), 3), np.tile([-1, 0, 1], n)))))); aa = np.full(len(V), ao, F)
        s.raw(V, F_, nn(nm(1)), tt(tone, 0), [SF[surf], em*255, gloss*255, SL[slot] if slot else 0], W, ao); s.raw(V, F_[:, ::-1], nn(nm(-1)), tt(tone2 or tone*.9, 1), [SF[surf], em*255, gloss*255, SL[slot2 or slot] if slot else 0], W, ao)
        if name: s.KP[name+'+'] = (V.astype(F), F_, nn(nm(1)).astype(F), W); s.KP[name] = (V.astype(F), F_[:, ::-1], nn(nm(-1)).astype(F), W)
    def sheet(s, P, W, slot='skin', slot2=None, surf='leather', tone=.5, tone2=.42, th=.004, tint=None, tint2=None, gloss=.2, rim=True, ao=None, hole=None, em=0.0, em2=None, name=None, one=False):
        """格子の膜(両面。one なら表だけ)。P: (nv+1, nu+1, 3), W: 同じ並びの重み, hole(j,i)=True の升を抜く"""
        P = A3(P); nv, nu = P.shape[0]-1, P.shape[1]-1; du, dv = np.gradient(P, axis=1), np.gradient(P, axis=0); N = np.cross(dv, du); ln = np.linalg.norm(N, axis=-1); bad = ln < max(1e-9, float(np.median(ln))*.02); N[~bad] /= ln[~bad][:, None]; N[bad] = 0
        for _ in range(12):
            if not bad.any(): break
            for j, i in zip(*np.nonzero(bad)): q = N[max(j-1, 0):j+2, max(i-1, 0):i+2].reshape(-1, 3).sum(0); N[j, i] = q/max(np.linalg.norm(q), 1e-9)
            bad = np.linalg.norm(N, axis=-1) < .5
        V, Nn = P.reshape(-1, 3), N.reshape(-1, 3); W = s.wts(W, len(V)); F_ = []; cell = lambda j, i: 0 <= j < nv and 0 <= i < nu and not (hole and hole(j, i))
        for j in range(nv):
            for i in range(nu):
                if not cell(j, i): continue
                a = j*(nu+1)+i; b, c, d = a+1, a+nu+1, a+nu+2
                for t in (((a, b, c), (b, d, c)) if np.linalg.norm(V[a]-V[d]) >= np.linalg.norm(V[b]-V[c]) else ((a, b, d), (a, d, c))):
                    if np.linalg.norm(np.cross(V[t[1]]-V[t[0]], V[t[2]]-V[t[0]])) > 1e-9: F_.append(t)
        F_ = np.array(F_); k = np.cross(V[F_[:, 1]]-V[F_[:, 0]], V[F_[:, 2]]-V[F_[:, 0]]); fl = (k*Nn[F_[:, 0]]).sum(1) < 0; F_[fl] = F_[fl][:, ::-1]; uu, vv = np.meshgrid(np.linspace(0, 1, nu+1), np.linspace(0, 1, nv+1)); T = lambda t, f: np.tile([t]*3, (len(V), 1))*(1 if f is None else np.atleast_2d(f(uu.ravel(), vv.ravel(), V).T).T.reshape(len(V), -1)); m = lambda sl, e=em: [SF[surf], e*255, gloss*255, SL[sl]]
        s.raw(V+Nn*th, F_, Nn, T(tone, tint), m(slot), W, ao); one or s.raw(V-Nn*th, F_[:, ::-1], -Nn, T(tone2, tint2 or tint), m(slot2 or slot, em if em2 is None else em2), W, ao)
        if name: s.KP[name] = ((V-Nn*th).astype(F), F_[:, ::-1], -Nn, W); s.KP[name+'+'] = ((V+Nn*th).astype(F), F_, Nn, W)
        if rim:                              # ふち: 片側だけの辺をつないで帯にする
            e = {}
            for t in F_:
                for a, b in ((t[0], t[1]), (t[1], t[2]), (t[2], t[0])): e[(a, b)] = 1
            E = [(a, b) for a, b in e if (b, a) not in e]; vs = []; fs_ = []; ns = []; ws = []; cl = T(tone, tint); cs = []
            acc = {}; cen = {}
            for t in F_:
                c = V[t].mean(0)
                for a, b in ((t[0], t[1]), (t[1], t[2]), (t[2], t[0])):
                    if (b, a) not in e: o = (V[a]+V[b])/2-c; o = o-Nn[a]*(o @ Nn[a]); d_ = V[b]-V[a]; o = o-d_*(o @ d_)/max(d_ @ d_, 1e-12); o = nz(o); acc[a] = acc.get(a, 0)+o; acc[b] = acc.get(b, 0)+o
            for a, b in E:
                i = len(vs); o = nz(acc[a]); q = nz(acc[b]); vs += [V[a]+Nn[a]*th, V[b]+Nn[b]*th, V[a]-Nn[a]*th, V[b]-Nn[b]*th]; ns += [o, q, o, q]; ws += [W[a], W[b], W[a], W[b]]; cs += [cl[a], cl[b], cl[a], cl[b]]; t = [(i, i+2, i+1), (i+1, i+2, i+3)]
                if np.dot(np.cross(vs[i+2]-vs[i], vs[i+1]-vs[i]), o) < 0: t = [q_[::-1] for q_ in t]
                fs_ += t
            s.raw(vs, fs_, ns, np.array(cs)*.9, m(slot), np.array(ws), ao)
    def tube(s, P, R, W, n=12, slot='main', surf='none', tone=.5, tint=None, gloss=.2, em=0.0, sq=1.0, up=(0, 1, 0), name=None, ao=None, cap=(True, True), flat=None):
        """きれいな輪切りの管(よく曲がる胴に)。P: 輪の中心, R: 半径, W: 輪ごとの重み, sq: 上下のつぶれ, flat: 腹を平たくする割合"""
        P = A3(P); m = len(P); R = np.broadcast_to(np.asarray(R, F), (m,)); sq = np.broadcast_to(np.asarray(sq, F), (m,)); T = np.gradient(P, axis=0); T /= np.maximum(np.linalg.norm(T, axis=1, keepdims=True), 1e-9); U = []; u = A3(up)
        for t in T: u = nz(u-t*(u @ t)); U.append(u)
        U = np.array(U); B = np.cross(T, U); a = np.arange(n)*2*np.pi/n; ca, sa = np.cos(a), np.sin(a); y = ca if flat is None else np.where(ca < 0, ca*(1-flat), ca); V = (P[:, None]+U[:, None]*(y[None, :, None]*(R*sq)[:, None, None])+B[:, None]*(sa[None, :, None]*R[:, None, None])).reshape(-1, 3); dr = np.gradient(R)/np.maximum(np.linalg.norm(np.gradient(P, axis=0), axis=1), 1e-9); N = (U[:, None]*(ca[None, :, None]/sq[:, None, None])+B[:, None]*sa[None, :, None]-T[:, None]*np.clip(dr, -2, 2)[:, None, None]).reshape(-1, 3); N /= np.linalg.norm(N, axis=1, keepdims=True); F_ = []; W = s.wts(W, m)
        for i in range(m-1):
            for j in range(n): p, q, r, t = i*n+j, i*n+(j+1) % n, i*n+n+j, i*n+n+(j+1) % n; F_ += [(p, q, r), (q, t, r)]
        Wv = np.repeat(W, n, 0)
        for c, i, d in ((cap[0], 0, -1), (cap[1], m-1, 1)):
            if c: k = len(V); V = np.concatenate([V, [P[i]+T[i]*d*R[i]*.35]]); N = np.concatenate([N, [T[i]*d]]); Wv = np.concatenate([Wv, W[i:i+1]]); F_ += [(i*n+j, i*n+(j+1) % n, k) for j in range(n)]
        F_ = np.array(F_); k = np.cross(V[F_[:, 1]]-V[F_[:, 0]], V[F_[:, 2]]-V[F_[:, 0]]); fl = (k*N[F_].sum(1)).sum(1) < 0; F_[fl] = F_[fl][:, ::-1]; V = V.astype(F); N = N.astype(F); c = np.full((len(V), 3), tone, F)
        if tint is not None: q = tint(V, N); c = c*(q if np.ndim(q) == 2 else q[:, None])
        s.raw(V, F_, N, c, [SF[surf], em*255, gloss*255, SL[slot] if slot else 0], Wv, (1-.38*ss(.1, -1, N[:, 1])).astype(F) if ao is None else ao)
        if name: s.KP[name] = (V, F_, N, Wv)
    def eye(s, bone, c, r, d, up=(0, 1, 0), rings=((1.0, '#f4efe2'),), n=14, flat=.6, wide=(1, 1), slit=None, hi=True, em=0.0, sh=None):
        """目玉。rings: 外側から [(半径の割合, 色か枠名, 光)]。slit: 縦長の瞳の (幅, 高さ, 色)"""
        c, d = A3(c), nz(d); u = nz(np.cross(up, d)); v = np.cross(d, u); r = float(r); dome = lambda x, y: c + u*x*r*wide[0] + v*y*r*wide[1] + d*r*flat*np.sqrt(np.maximum(1-x*x-y*y, 0)); nr = lambda x, y: nz(u*x+v*y+d*max(np.sqrt(max(1-x*x-y*y, 0)), .25))
        def disc(cx, cy, rx, ry, col, em_, lift, k=n, inner=None, gl=.9):
            sl = SL[col] if col in SL else 0; cc = [.5]*3 if sl else hexc(col); V, N_, T = [], [], []; R = [1.0] if inner is None else [1.0, inner];
            for q in R:
                for i in range(k): a = 2*np.pi*i/k; x, y = cx+np.cos(a)*rx*q, cy+np.sin(a)*ry*q; V.append(dome(x, y)+d*lift); N_.append(nr(x, y))
            if inner is None: V.append(dome(cx, cy)+d*lift); N_.append(nr(cx, cy)); T = [(i, (i+1) % k, k) for i in range(k)]
            else: T = [t for i in range(k) for t in ((i, (i+1) % k, k+i), ((i+1) % k, k+(i+1) % k, k+i))]
            T = np.array(T); V = A3(V);
            if np.dot(np.cross(V[T[0, 1]]-V[T[0, 0]], V[T[0, 2]]-V[T[0, 0]]), d) < 0: T = T[:, ::-1]
            s.raw(V, T, N_, cc, [0, em_*255, gl*255, sl], bone, 1.0)
        if sh:
            for i, q in enumerate(rings): disc(sh[0]*(i > 0), sh[1]*(i > 0), q[0], q[0], q[1], q[2] if len(q) > 2 else em, r*.014*i)
            if hi: disc(sh[0]+.26, sh[1]+.32, .19, .20, '#ffffff', .5, r*.09, 7); hi == 2 and disc(sh[0]-.30, sh[1]-.32, .09, .09, '#ffffff', .25, r*.09, 5)
            return
        for i, q in enumerate(rings): nx = rings[i+1][0] if i+1 < len(rings) else None; disc(0, 0, q[0], q[0], q[1], q[2] if len(q) > 2 else em, 0, inner=None if nx is None else nx/q[0])
        if slit: disc(0, 0, slit[0], slit[1], slit[2], 0, r*.03, 10)
        if hi: disc(.28, .36, .19, .20, '#ffffff', .5, r*.05, 7); hi == 2 and disc(-.34, -.36, .09, .09, '#ffffff', .25, r*.05, 5)
    def lid(s, bone, c, r, d, up=(0, 1, 0), wide=(1, 1), flat=.6, slot='main', surf='none', tone=.5, edge=.12, e0=42, e1=165, n=8, m=4, gloss=.3, k=1.10, tint=None):
        """上まぶた: 目の横の軸で回すと閉じる。骨は目の中心に置く。edge: ふちの明るさ(まつげの線)"""
        c, d = A3(c), nz(d); u = nz(np.cross(up, d)); v = np.cross(d, u); P = np.zeros((m+1, n+1, 3)); s.meta.setdefault('axis', {})[bone] = [round(float(x), 4) for x in u]
        for j in range(m+1):
            e = np.radians(e0+(e1-e0)*(j/m)**1.2)
            for i in range(n+1): a = np.pi*(.03+.94*i/n); q = np.sin(a)**.8; P[j, i] = c + r*k*(u*np.cos(a)*wide[0] + q*(v*np.sin(e)*wide[1] + d*np.cos(e)*(1.0 if e1 > 200 and np.cos(e) < 0 else max(flat, .75))))    # うしろ側は閉じたとき上に来るので、目の高さまで
        s.sheet(P, [bone]*((m+1)*(n+1)), slot, surf=surf, tone=tone, tone2=.10, th=r*.030, gloss=gloss, rim=True, ao=1.0, tint=lambda a_, b_, V: np.where(b_ < .2, edge/tone, 1.0) if tint is None else (np.where(b_ < .2, edge/tone, 1.0)*np.asarray(tint(V)).T).T)
    def clone(s, src, names, R, c, d=(0, 0, 0)): s.CL.append((src, s.g, names, A3(R), A3(c), A3(d)))
    def glyph(s, on, c, u, v, size, i=0, slot='glow', em=.35, w=.085, col=None, tone=.5, lift=None, gloss=.2): s.GL.append(dict(on=on, c=A3(c), u=nz(u), v=nz(v), size=size, i=i, slot=slot, em=em, w=w, col=col, tone=tone, lift=lift or .0025*s.size, g=s.g, gloss=gloss, st=None))
    def stroke(s, on, P, w, slot='leather', em=0.0, col=None, tone=.5, lift=None, gloss=.3, up=None, m=None): s.GL.append(dict(on=on, m=m, st=A3(P), w=w, slot=slot, em=em, col=col, tone=tone, lift=lift or .0025*s.size, g=s.g, gloss=gloss, up=up))    # 面に沿う一筆
    def dots(s, on, C, r, slot='sub', col=None, tone=.5, em=0.0, gloss=.2, lift=None, n=6): s.GL.append(dict(on=on, dots=A3(C), r=np.broadcast_to(r, len(C)), n=n, slot=slot, em=em, col=col, tone=tone, lift=lift or .0025*s.size, g=s.g, gloss=gloss, st=None))    # 面の上の斑点
    def column(s, on, c, u, v, size, ids, gap=1.18, **k): [s.glyph(on, A3(c)-nz(v)*size*gap*i, u, v, size, q, **k) for i, q in enumerate(ids)]
    # ---- 仕上げ ----
    def mesh_(s, q):
        try: return mesh(q['sdf'], *q['_bb'], q['step'], q['tris'], smooth_n=q['sn'])
        except ValueError as e: raise ValueError(f"{e}: {s.name} {q['name']} {SF_[q['surf']]} tris={q['tris']} bb={q['_bb']}")
    def build(s):
        t0 = time.time(); sz = s.size; ps = np.array([b[2] for b in s.bones]); lo, hi = ps.min(0)-.45*sz, ps.max(0)+.45*sz
        for q in s.P:
            if q['bb']: lo = np.minimum(lo, q['bb'][0]); hi = np.maximum(hi, q['bb'][1])
        lo[1] = max(lo[1], -.35*sz); h = float((hi-lo).max())/58; g = np.stack(np.meshgrid(*[np.arange(a, b+h, h) for a, b in zip(lo, hi)], indexing='ij'), -1).reshape(-1, 3).astype(F)
        for q in s.P:
            if q['bb']: q['_bb'] = (A3(q['bb'][0]), A3(q['bb'][1])); continue
            d = q['sdf'](g); m = np.abs(d) < h*1.3 if (d < 0).any() else d < d.min()+h*1.1; k = g[m]; q['_bb'] = (k.min(0)-h, k.max(0)+h)
        allg = [q for q in s.P]
        def scene(grp):
            use = [q for q in allg if q['g'] in ('body', grp)]
            def f(p):
                d = np.full(len(p), 9.*sz, F)
                for q in use:
                    a, b = q['_bb']; m = ((p > a-.2*sz) & (p < b+.2*sz)).all(1)
                    if m.any(): d[m] = np.minimum(d[m], q['sdf'](p[m]))
                return d
            return f
        G = {}; keep = s.KP; nb = len(s.bones); sc = {}
        for q in s.P:
            v, f, n = s.mesh_(q); fn = sc.setdefault(q['g'], scene(q['g'])); a = 1-(1-sao(fn, v, n, .16*sz))*q['ao']; k = len(v)
            if q['rigid']: bi = np.zeros((k, 4), np.uint8); bw = np.zeros((k, 4), np.uint8); bi[:, 0] = s.ix[q['rigid']]; bw[:, 0] = 255
            else: bi, bw = skin(v, f, s.segs(q['bones']), q['power'], q['it'])
            c = np.tile(np.array(hexc(q['col']) if q['col'] else [q['tone']]*3), (k, 1))
            if q['tint'] is not None: t = np.asarray(q['tint'](v, n)); c = c*(t[:, None] if t.ndim == 1 else t)
            G.setdefault(q['g'], Model()).raw(v, f, n, c, [q['surf'], q['em']*255, q['gloss']*255, q['slot']], bi, bw, a)
            if q['name']: W = np.zeros((k, nb)); r = np.arange(k); [np.add.at(W, (r, bi[:, j].astype(int)), bw[:, j]/255) for j in range(4)]; keep[q['name']] = (v, f, n, W)
        for v, f, n, c, mat, W, ao, gn in s.X:
            bi, bw = top4(W); a = np.full(len(v), ao, F) if ao is not None else 1-(1-sao(sc.setdefault(gn, scene(gn)), v+n*.01*sz, n, .14*sz))*.7; G.setdefault(gn, Model()).raw(v, f, n, c, mat, bi, bw, a)
        for q in s.GL:
            if q['g'] == 'both': s.ink(G.setdefault('whole', Model()), q, keep); s.ink(G.setdefault('scar', Model()), {**q, 'on': 'p2s'}, keep)
            else: s.ink(G.setdefault(q['g'], Model()), q, keep)
        out = {k: m.pack() for k, m in G.items()}; cl = {}
        for src, dst, names, R, c, d in s.CL:
            q = {k: np.array(x) for k, x in out[src].items()}; q['v'] = ((q['v']-c) @ R.T + c + d).astype(F); q['n'] = (q['n'] @ R.T).astype(F); mp = np.arange(256, dtype=np.uint8)
            for a_, b_ in names.items(): mp[s.ix[a_]] = s.ix[b_]
            q['b'] = mp[q['b']]; cl.setdefault(dst, []).append(q)
        for k, L in cl.items():
            o = 0; L = ([out[k]] if k in out else []) + L; f = []
            for q in L: f.append(q['f']+o); o += len(q['v'])
            out[k] = {j: np.concatenate([q[j] for q in L]) for j in 'vncmbw'}; out[k]['f'] = np.concatenate(f)
        for p in out.values(): p['skel'] = s.name
        s.meta['tips'] = {b[0]: [round(float(x), 4) for x in b[3]-b[2]] for b in s.bones if b[3] is not None}; out[next(iter(out))]['meta'] = s.meta; nt = {k: len(m['f']) for k, m in out.items()}; os.environ.get('TRI') and print([(SF_[int(m[0])], len(f)) for g_ in G.values() for f, m in zip(g_.f, [x[0] for x in g_.m])]); print(s.name, nt, sum(nt.values()), 'tris', round(time.time()-t0, 1), 's', flush=True); return out, s.skel()
    def ink(s, M, q, keep):                   # 筆の跡を面に貼る
        V = [keep[n] for n in ([q['on']] if isinstance(q['on'], str) else q['on'])]; o = 0; vv, ff, nn, ww = [], [], [], []
        for a in V: vv.append(a[0]); ff.append(a[1]+o); nn.append(a[2]); ww.append(a[3]); o += len(a[0])
        vv, ff, nn, ww = np.concatenate(vv), np.concatenate(ff), np.concatenate(nn), np.concatenate(ww); S_ = []
        if 'dots' in q:
            p, n, _ = closest(vv, ff, nn, ww, q['dots']); k = q['n']
            for i in range(len(p)): u = nz(np.cross(n[i], (0, 1, .3))); w = np.cross(n[i], u); a = np.arange(k)*2*np.pi/k; Q = p[i]+(u*np.cos(a)[:, None]+w*np.sin(a)[:, None]*1.25)*q['r'][i]; pp, nn2, W = closest(vv, ff, nn, ww, Q.astype(F)); f = np.array([(0, j, j+1) for j in range(1, k-1)]); f = f if np.dot(np.cross(pp[1]-pp[0], pp[2]-pp[0]), n[i]) > 0 else f[:, ::-1]; bi, bw = top4(W); M.raw(pp+nn2*q['lift'], f, nn2, hexc(q['col']) if q['col'] else [q['tone']]*3, [0, q['em']*255, q['gloss']*255, SL[q['slot']] if not q['col'] else 0], bi, bw, None)
            return
        if q['st'] is None:
            for st in GLY[q['i'] % len(GLY)]: S_.append((np.stack([q['c'] + q['u']*x*q['size'] + q['v']*y*q['size'] for x, y in st]), q['w']*q['size'], np.cross(q['u'], q['v'])))
        else: S_.append((q['st'], q['w'], None))
        for P, w, up in S_:
            L = float(np.linalg.norm(np.diff(P, axis=0), axis=1).sum()); m = q.get('m') or int(np.clip(L/(.05*s.size)+2, 4, 14)); C = spl(P, m); T = np.gradient(C, axis=0); T /= np.linalg.norm(T, axis=1, keepdims=True); _, n0, _ = closest(vv, ff, nn, ww, C.astype(F)); Sd = np.cross(n0 if up is None else np.tile(up, (m, 1)), T); Sd /= np.maximum(np.linalg.norm(Sd, axis=1, keepdims=True), 1e-9); t = np.linspace(0, 1, m); wd = (np.full(m, w) if np.isscalar(w) else np.interp(t, np.linspace(0, 1, len(w)), w)); wd = wd*(np.interp(t, [0, .12, .5, .86, 1], [.55, 1.1, .82, .74, .12]) if np.isscalar(w) else 1); Q = np.concatenate([C-Sd*wd[:, None], C+Sd*wd[:, None]]); p, n, W = closest(vv, ff, nn, ww, Q.astype(F)); f = []
            for i in range(m-1): f += [(i, i+1, m+i), (i+1, m+i+1, m+i)]
            f = np.array(f); e = p[f[len(f)//2]]
            if np.dot(np.cross(e[1]-e[0], e[2]-e[0]), n[f[len(f)//2][0]]) < 0: f = f[:, ::-1]
            bi, bw = top4(W); M.raw(p+n*q['lift'], f, n, hexc(q['col']) if q['col'] else [q['tone']]*3, [0, q['em']*255, q['gloss']*255, SL[q['slot']] if not q['col'] else 0], bi, bw, None)
OUT = {}
def beast(name):
    def d(fn): OUT[name] = fn; return fn
    return d

# ================= 体 =================
@beast('canine')
def canine():
    """狼。胸の毛は墨の筆あと、尾は墨をふくんだ太筆。頭を増やすと番犬になる"""
    b = Bst('canine', 1.0, dict(main='#8d94a8', sub='#e4dccb', trim='#2a2632', hair='#6d7590', skin='#a4545c', leather=INK, metal='#a08c5c', glow='#ffedb0')); WH = to('#8d94a8', '#e6dcc6')
    b.bone('root', None, (0, .80, -.42), (0, .82, -.20), .17); b.bone('s1', 'root', (0, .82, -.20), (0, .84, .08), .17); b.bone('chest', 's1', (0, .84, .08), (0, .88, .34), .22)
    b.chain('t', 'root', [(0, .86, -.55), (0, .84, -.74), (0, .77, -.93), (0, .70, -1.11), (0, .665, -1.40)], [.07, .09, .09, .07]); b.limb('f', 'chest', [(.135, .74, .24), (.145, .48, .13), (.145, .175, .20), (.150, .045, .245), (.150, .02, .34)], [.09, .055, .045, .05]); b.limb('h', 'root', [(.115, .76, -.44), (.145, .50, -.27), (.140, .255, -.55), (.145, .045, -.475), (.145, .02, -.37)], [.12, .07, .045, .05])
    HC, HK = A3((0, 1.10, .57)), 1.17; hp = lambda p: HC + (A3(p)-HC)*HK; X = lambda q: q.scl((HK,)*3, HC); NK = A3((0, .92, .26))
    for pre, yw, ox in (('', 0, 0), ('L', 40, .055), ('R', -40, -.055)):
        R = rotm((0, 1, 0), yw) @ rotm((1, 0, 0), 9 if yw else 0); w = lambda p: NK + R @ (A3(p)-NK) + A3((ox, 0, 0)); par = b.chain(pre+'n', 'chest', [w((0, .90, .32)), w((0, 1.00, .45)), w((0, 1.11, .56))], .13); b.bone(pre+'head', par, w((0, 1.11, .56)), w(hp((0, 1.10, .86))), .12); b.bone(pre+'jaw', pre+'head', w(hp((0, 1.065, .64))), w(hp((0, 1.02, .88))), .05)
        for k, sx in (('L', 1), ('R', -1)): b.bone(pre+'ear'+k, pre+'head', w(hp((sx*.070, 1.21, .555))), w(hp((sx*.105, 1.36, .52))), .04); b.bone(pre+'eye'+k, pre+'head', w(hp((sx*.066, 1.150, .715))))
    def head():
        N = ['chest', 'n1', 'n2', 'head']; nk = pipe([(0, .88, .20), (0, .96, .36), (0, 1.06, .48), (0, 1.13, .58)], [.220, .190, .155, .130], .82, (1, 0, 0)); sk = ell((0, 1.135, .610), (.106, .095, .125)); mz = pipe([(0, 1.118, .66), (0, 1.096, .80), (0, 1.084, .895)], [.074, .055, .041], .94, (0, 1, 0)); br = ell((.050, 1.186, .672), (.047, .026, .060), rotm((0, 0, 1), -27)).mir(); chk = pipe([(.060, 1.10, .60), (.105, 1.075, .545), (.125, 1.045, .50)], [.062, .046, .008], .6, (.6, 0, .8)).mir()
        base = U(.05, nk, X(U(.034, sk, mz, chk, br))); sock = ell((.070, 1.149, .730), (.032, .016, .026), rotm((0, 0, 1), -18)).mir(); mouth = pipe([(0, 1.058, .915), (0, 1.050, .78), (0, 1.055, .69)], [.056, .066, .054], .34, (0, 1, 0)); up = D(.008, D(.012, base, X(mouth)), X(sock))
        def tt(v, n): q = (v-HC)/HK+HC; m = np.clip(ss(.655, .72, q[:, 2])*ss(1.150, 1.105, q[:, 1]) + ss(-.1, -.7, n[:, 1])*.8 + ss(.07, .10, np.abs(q[:, 0]))*ss(1.13, 1.08, q[:, 1])*ss(.50, .56, q[:, 2])*.8, 0, 1)[:, None]; d = .95 - .36*ss(.30, .95, n[:, 1])*ss(.80, .68, q[:, 2]) - .30*ss(.045, .0, np.abs(q[:, 0]))*ss(1.12, 1.16, q[:, 1]) - .12*noise(v, 13, 3); return np.clip(d[:, None]*(1-m) + m*WH, .1, 2)
        b.add(up, 520, 'main', 'fur', N, tint=tt, name='head', step=.012); b.add(X(U(.012, pipe([(0, 1.045, .66), (0, 1.030, .78), (0, 1.028, .872)], [.050, .038, .029], .66, (0, 1, 0)), ell((0, 1.028, .66), (.050, .030, .05)))), 110, 'sub', 'fur', rigid='jaw', tone=.52, step=.010); b.add(X(U(.004, ell((0, 1.098, .912), (.034, .025, .021)))), 80, 'leather', 'none', rigid='head', gloss=.9, step=.008); b.add(X(pipe([(0, 1.046, .70), (0, 1.052, .79), (0, 1.048, .855)], [.028, .031, .018], .28, (0, 1, 0))), 70, 'skin', 'none', rigid='jaw', step=.009, gloss=.6)
        th = [((sx*.028, 1.070, .872), (sx*.031, 1.012, .880), .0125) for sx in (-1, 1)] + [((sx*.042, 1.066, z), (sx*.045, 1.036, z), .0095) for sx in (-1, 1) for z in (.815, .765)]; b.add(X(pipes([([p, q], [r, .0012], None, None, 2) for p, q, r in th])), 110, None, 'bone', rigid='head', col=TOOTH, step=.006, gloss=.5); b.add(X(pipes([([(sx*.021, 1.040, .858), (sx*.026, 1.069, .866)], [.0105, .0012], None, None, 2) for sx in (-1, 1)] + [([(sx*.034, 1.034, .79), (sx*.036, 1.056, .79)], [.0080, .0012], None, None, 2) for sx in (-1, 1)])), 70, None, 'bone', rigid='jaw', col=TOOTH, step=.006, gloss=.5)
        e = lambda k: pipe([(.060, 1.190, .565), (.082, 1.280, .552), (.108, 1.395, .515)], [.050*k, .044*k, .004], .36, nz((.35, -.10, 1))); b.add(X(D(.010, e(1), e(.70).mv((.006, -.014, .022)))).mir(), 130, 'hair', 'fur', ['ear'], tone=.42, step=.011, tint=lambda v, n: np.where((n[:, 2] > .3)[:, None], A3([[1.7, 1.5, 1.4]]), .8))
        for sx in (-1, 1): d = nz((sx*.66, .10, .76)); b.eye('eyeL' if sx > 0 else 'eyeR', hp((sx*.0650, 1.1480, .7220)), .032, d, nz((sx*-.52, 1, 0)), ((1.0, INK, 0), (.80, 'glow', .85)), 9, .42, (1.0, .52), hi=False)
        g = np.random.default_rng(1); L = []
        for r, (y, z, ry, rz, ln, wd, m) in enumerate(((.925, .275, .205, .20, .22, .046, 12), (.985, .36, .180, .175, .20, .042, 11), (1.05, .445, .150, .150, .18, .037, 10), (1.115, .525, .125, .125, .15, .030, 8))):
            for i in range(m): a = 2*np.pi*(i+.5*(r % 2))/m; ca, sa = np.cos(a), np.sin(a); nr = nz((sa, ca*.75+.05, -ca*.55+.1)); p = A3((sa*ry*.84, y+ca*rz*.90, z-ca*rz*.62)); d = nz(nr*.30 + A3((sa*.06, -.45-.30*max(0, -ca), -.80+.62*max(0, -ca)))); L.append(tuft(p-nr*.015, d, nr, ln*(1+.18*g.normal())*(1.35 if ca < -.3 else 1), wd, -.06, .50))
        tip = lambda v: ss(.0, .16, .285+.52*(v[:, 1]-.93)-v[:, 2]+.10*noise(v, 9, 7)); b.add(pipes(L, .010), 640, 'hair', 'fur', ['chest', 'n1', 'n2'], tone=.52, tint=lambda v, n: np.clip((1.12 - .55*tip(v) - .30*noise(v*[1, .4, .4], 26, 2))[:, None]*(1+ss(.98, .82, v[:, 1])[:, None]*ss(.16, .02, np.abs(v[:, 0]))[:, None]*A3([.55, .48, .32])), .2, 1.8), step=.013, power=3)
        b.stroke('head', [hp(q) for q in ((0, 1.236, .60), (0, 1.215, .68), (0, 1.178, .735))], .015, 'leather', 0, gloss=.7); [b.stroke('head', [hp((sx*.020, 1.214, .700)), hp((sx*.050, 1.208, .655))], .010, 'leather', 0, gloss=.7) for sx in (-1, 1)]
    torso = U(.09, pipe([(0, .84, .30), (0, .82, .10), (0, .838, -.14), (0, .838, -.36), (0, .82, -.52)], [.220, .228, .165, .160, .115], .80, (1, 0, 0)), ell((.085, .74, .20), (.080, .165, .125), rotm((1, 0, 0), 18)).mir(), ell((.090, .74, -.42), (.075, .165, .135), rotm((1, 0, 0), -14)).mir())
    fl = pipe([(.135, .72, .235), (.146, .60, .18), (.146, .48, .135), (.146, .33, .165), (.146, .175, .200), (.150, .055, .240)], [.088, .074, .057, .048, .043, .046]); hl = pipe([(.110, .74, -.43), (.140, .60, -.33), (.146, .50, -.285), (.143, .38, -.42), (.140, .265, -.545), (.142, .15, -.515), (.145, .05, -.470)], [.118, .100, .073, .054, .042, .040, .046])
    paw = lambda x, z: U(.012, ell((x, .045, z+.02), (.060, .042, .068)), *[ell((x+o, .029, z+.072+k), (.0235, .027, .038)) for o, k in ((-.041, -.008), (-.014, .011), (.014, .011), (.041, -.008))]); body = U(.05, torso, U(.015, fl, paw(.150, .245)).mir(), U(.015, hl, paw(.145, -.475)).mir())
    def tint(v, n): m = np.clip(ss(.0, -.7, n[:, 1])*ss(.50, .66, v[:, 1]) + ss(.5, 1, n[:, 2])*ss(.60, .72, v[:, 1])*ss(.1, .3, v[:, 2]), 0, 1)[:, None]*.9; d = 1.02 - .40*ss(.30, .95, n[:, 1])*ss(.70, .85, v[:, 1]) - .14*noise(v, 9, 4); k = ss(.34, .13, v[:, 1]+.09*noise(v*[1, .35, 1], 13, 1)); return np.clip((d[:, None]*(1-m) + m*WH)*(1-.86*k[:, None]), .09, 2)
    b.add(body, 1350, 'main', 'fur', ['root', 's1', 'chest', 'fa', 'fb', 'fc', 'fd', 'ha', 'hb', 'hc', 'hd'], tint=tint, name='body', step=.014)
    b.add(pipes([([(sx*(x+o), .024, z+.098+k), (sx*(x+o*1.1), .011, z+.138+k)], [.0110, .0015], None, None, 2) for sx in (-1, 1) for x, z in ((.150, .245), (.145, -.475)) for o, k in ((-.041, -.008), (-.014, .011), (.014, .011), (.041, -.008))]), 130, 'trim', 'none', ['fd', 'hd'], gloss=.8, step=.007, it=0)
    back = [tuft((.022*(-1)**i, .985-.012*i, .14-.075*i), (.12*(-1)**i, .40, -1), (0, 1, .2), .19, .040, .10) for i in range(8)] + [tuft((sx*.150, .48-.06*i, -.335-.065*i), (sx*.18, -.35, -1), (sx, 0, 0), .15, .030, .05) for sx in (-1, 1) for i in range(2)] + [tuft((sx*.150, .45-.06*i, .10+.01*i), (sx*.10, -.5, -1), (sx, 0, 0), .11, .024, .05) for sx in (-1, 1) for i in range(2)] + [tuft((sx*.05, .645, .02-.11*i), (sx*.1, -1, -.55), (0, -1, .3), .12, .032, .1) for sx in (-1, 1) for i in range(3)]
    b.add(pipes(back, .010), 420, 'hair', 'fur', ['root', 's1', 'chest', 'fa', 'fb', 'ha', 'hb', 'hc'], tone=.40, step=.013)
    TP = [(0, .86, -.50), (0, .855, -.64), (0, .80, -.82), (0, .735, -1.00), (0, .690, -1.16), (0, .665, -1.32), (0, .672, -1.46)]; g = np.random.default_rng(5); tf = [tuft((np.sin(a)*w, y+np.cos(a)*w, z), A3((np.sin(a)*.34, np.cos(a)*.34-.28, -1)), (np.sin(a), np.cos(a), 0), .23, .040, -.10) for z, y, w, m, o in ((-.70, .838, .070, 5, 0), (-.90, .765, .085, 6, .5), (-1.06, .715, .078, 5, .2)) for a in (np.arange(m)+o)*2*np.pi/m]
    b.add(U(.02, brush(TP, [.050, .080, .112, .114, .090, .046, .004], k=9, amp=.10), pipes(tf, .008)), 640, 'main', 'fur', ['t*'], tone=.50, step=.013, gloss=.35, tint=lambda v, n: np.clip((1.14-.30*noise(v*[1, 1, .25], 24, 3)-.34*ss(.2, 1, n[:, 1]))*(1-.93*ss(-1.02, -1.13, v[:, 2]+.17*(noise(v*[1, 1, .22], 17, 3)-.5))), .07, 1.4))
    b.g = 'head1'; head(); b.pt('head', 'head', (0, 1.14, .62)); b.pt('chest', 'chest', (0, .84, .20)); b.pt('center', 's1', (0, .80, 0)); b.pt('mouth', 'head', (0, 1.05, .98)); b.pt('tip', 't4', (0, .67, -1.46))
    def side(pre, yw, ox): R = rotm((0, 1, 0), yw) @ rotm((1, 0, 0), 9); b.clone('head1', {'n1': pre+'n1', 'n2': pre+'n2', 'head': pre+'head', 'jaw': pre+'jaw', 'earL': pre+'earL', 'earR': pre+'earR', 'eyeL': pre+'eyeL', 'eyeR': pre+'eyeR'}, R, NK, (ox, 0, 0))
    b.g = 'heads'; side('L', 40, .055); side('R', -40, -.055)
    b.g = 'collar'; ring = lambda k: torus((0, 1.02, .425), .175*k, .030, nz((0, .42, .9)))    # 番犬の首輪と名札(名は読めない)
    b.add(ring(1).scl((.92, 1, 1), (0, 1.02, .42)), 150, 'leather', 'leather', ['n1'], tone=1.3, gloss=.4, step=.013, name='ring'); b.add(U(.004, box((0, .800, .53), (.050, .060, .010), .008, rotm((1, 0, 0), -24))), 60, 'metal', 'metal', rigid='n1', gloss=.7, step=.011, name='tag'); b.add(pipes([([A3((np.sin(a)*.182*.92, 1.02, .425)) + (A3((0, np.cos(a)*.9, -np.cos(a)*.42)))*.182, A3((np.sin(a)*.25*.92, 1.02, .425)) + (A3((0, np.cos(a)*.9, -np.cos(a)*.42)))*.25], [.020, .002], None, None, 2) for a in np.linspace(0, 6.28, 9)[:-1]]), 160, 'metal', 'metal', rigid='n1', gloss=.7, step=.010); b.glyph('tag', (0, .800, .55), (1, 0, 0), (0, 1, .4), .07, 4, 'leather', 0, w=.10)
    b.g = 'collars'; [b.clone('collar', {'n1': p+'n1'}, rotm((0, 1, 0), y) @ rotm((1, 0, 0), 9), NK, (o, 0, 0)) for p, y, o in (('L', 40, .055), ('R', -40, -.055))]
    b.g = 'king'; P = [(-.105, .13), (-.055, .19), (0, .25), (.055, .19), (.105, .13)]          # 王: 折れた冠のような角と、長いたてがみ
    b.add(X(pipes([horn([(x, 1.205-abs(x)*.25, .60), (x*1.35, 1.205+h*.55, .575), (x*1.6, 1.205+h, .50)], .019, .003) for x, h in P], .004)), 260, 'trim', 'bone', rigid='head', tone=1.5, gloss=.6, step=.010, tint=lambda v, n: np.clip(2.2-1.7*ss(1.25, 1.45, v[:, 1]), .3, 2.2))
    b.add(pipes([tuft((x*sx, y, z), (sx*.30*(x > .01), .62, -1), (sx*x*3, 1, .2), l, .050, .10, .5) for sx in (-1, 1) for x, y, z, l in ((.0, 1.12, .42, .34), (.05, 1.05, .30, .36), (.0, 1.03, .16, .36), (.055, 1.0, .04, .32), (.0, .99, -.10, .28), (.10, 1.02, .34, .32), (.12, .96, .16, .30))], .012), 620, 'leather', 'none', ['chest', 's1', 'n1'], tone=.5, gloss=.75, step=.014)
    b.g = 'body'
    for sx in (-1, 1): b.column('body', (sx*.20, .905, -.10), (0, -.10, -sx*1.0), (0, 1, -.1), .098, (3, 6), slot='leather', em=0, w=.085, gloss=.7)
    return b

@beast('blob')
def blob():
    """こぼれたインクだまり。波のように立ちあがり、溶けかけた文字と、しみのついた紙片を抱えている"""
    b = Bst('blob', .8, dict(main='#3a4288', sub='#8fa4e0', trim='#e9dcb8', hair='#cfd6ea', skin='#efe4cc', leather=INK, metal='#b8a878', glow='#fff0c0'))
    b.bone('root', None, (0, 0, 0), (0, .1, 0), .3); b.bone('pud', 'root', (0, .01, 0), (0, .03, .3), .2); b.bone('s1', 'root', (0, .06, -.09), (0, .33, -.12), .24); b.bone('s2', 's1', (0, .33, -.12), (0, .58, 0), .2); b.bone('head', 's2', (0, .58, 0), (0, .66, .28), .14); b.bone('pap1', 's2', (0, .56, .20), (0, .34, .25), .05); b.bone('quill', 's2', (.13, .50, -.16), (.30, .95, -.34), .05)
    for i, q in enumerate(((-.27, .80, .02), (.24, .92, .10), (.02, 1.04, -.14))): b.bone(f'dr{i+1}', 'root', q, None, .05)
    def pud(p): a = np.arctan2(p[:, 0], p[:, 2]); r = np.hypot(p[:, 0], p[:, 2]); R = .47+.055*np.cos(3*a+1)+.055*np.cos(5*a+2.2)+.030*np.cos(9*a); return (np.sqrt((r/R)**2+(p[:, 1]/.078)**2)-1)*.075
    hump = pipe([(0, .0, -.10), (0, .20, -.14), (0, .42, -.11), (0, .60, .01), (0, .690, .15), (0, .665, .27)], [.35, .270, .215, .180, .125, .040], .86, (0, .35, -1)); L = []
    for i, (x, l, w) in enumerate(((-.150, .20, .036), (-.080, .27, .042), (-.005, .33, .048), (.070, .25, .040), (.140, .22, .036))): L.append(tuft((x, .675-abs(x)*.45, .165-abs(x)*.35), (x*.9, -.04, 1), (0, 1, .35), l, w, -.62, .55, .12))
    for a, h, w in ((.7, .17, .05), (1.9, .24, .062), (2.7, .30, .075), (3.7, .27, .07), (4.6, .20, .056), (5.6, .15, .045)): s_, c_ = np.sin(a), np.cos(a); L.append(tuft((s_*.30, .02, c_*.30), (s_*.40, 1, c_*.40), (s_, 0, c_), h, w, -.45, .7, .10))
    body = U(.10, S(pud), hump); body = U(.030, body, pipes(L, .02)); edge = lambda v: np.clip(ss(.20, .02, v[:, 1]) + ss(.12, .36, v[:, 2])*ss(.50, .62, v[:, 1]) + ss(.10, .26, np.abs(v[:, 0]))*ss(.45, .62, v[:, 1])*.6, 0, 1)
    b.add(body, 1500, 'main', 'none', ['pud', 's1', 's2', 'head'], gloss=1.0, step=.016, name='ink', it=9, power=3, ao=.6, tint=lambda v, n: np.clip(.62 + .85*edge(v) + .25*ss(.3, 1, n[:, 1]) - .55*ss(.45, .15, np.hypot(v[:, 0], v[:, 2]+.08))*ss(.34, .10, v[:, 1])*0 - .28*noise(v*[1, .5, 1], 9, 2), .2, 1.9)[:, None]*mix(np.ones(len(v)), edge(v), [1.05, 1.12, 1.18]))
    # 紙片(顔のかわり): しみが目のように見える
    P = np.zeros((5, 5, 3)); g = np.random.default_rng(4); W = []
    for j in range(5):
        for i in range(5): u, t = i/4-.5, j/4; jx, jy = (g.uniform(-.5, 1, 2)*.022 if i in (0, 4) or j in (0, 4) else (0, 0)); P[j, i] = (u*(.30-.03*t)+np.sign(u)*jx*0+jx, .585-.27*t+jy, .190+.035*t+.050*(1-4*u*u)+.012*np.sin(i*2+j)); W.append({'pap1': 1-.55*(1-t), 's2': .55*(1-t)})
    b.sheet(P, W, 'trim', surf='paper', tone=.55, tone2=.40, th=.004, tint=lambda u, t, V: np.clip(1.08-.62*ss(.72, 1.02, t+.16*np.sin(u*17))-.16*noise(V, 30, 2), .3, 1.2), ao=1.0, em=.05); pz = lambda x, y: .190+.035*(.585-y)/.27+.050*(1-4*(x/.29)**2)+.012
    for x, y, r, w in ((-.062, .495, .034, (1.0, .82)), (.058, .505, .027, (.90, 1.18))): b.eye('pap1', (x, y, pz(x, y)), r, nz((x*1.2, .12, 1)), rings=((1.0, INK, 0),), n=9, flat=.12, wide=w, hi=False)
    b.X[-1][5][:] = b.wts({'pap1': .75, 's2': .25} and [{'pap1': .75, 's2': .25}]*len(b.X[-1][0]), len(b.X[-1][0])); b.X[-2][5][:] = b.wts([{'pap1': .75, 's2': .25}]*len(b.X[-2][0]), len(b.X[-2][0]))
    b.card(np.array([(-.064, .468, pz(-.06, .468)+.004), (-.068, .43, pz(-.06, .43)+.005), (-.062, .385, pz(-.06, .385)+.005)]), [.010, .007, .0015], (0, 0, 1), ['pap1']*3, 'leather', 'none', gloss=.8, ridge=.2)
    b.card(np.array([(.10-.035*i, .432-.004*(i % 2), pz(.10-.035*i, .43)+.005) for i in range(5)]), [.0045, .005, .003, .005, .002], (0, 0, 1), ['pap1']*5, 'leather', 'none', gloss=.8, ridge=.1)
    # 羽根ペン・浮かぶ文字・しずく
    q0, q1 = A3((.13, .50, -.16)), A3((.31, .98, -.35)); b.add(pipe([q0-(q1-q0)*.12, q0+(q1-q0)*.5, q1], [.010, .007, .002]), 60, 'trim', 'none', rigid='quill', step=.012, gloss=.4); C = np.stack([q0+(q1-q0)*t+A3((.05, 0, -.03))*np.sin(t*2.6)*.5 for t in np.linspace(.24, 1.06, 7)]); b.card(C, [.012, .046, .058, .056, .046, .030, .0], (.62, .1, .78), ['quill']*7, 'hair', 'paper', tone=.62, tint=lambda t, k: 1.15-.95*ss(.75, 1.0, t)+0*k)
    for i, (k, z) in enumerate(((3, .125), (6, .105), (0, .115))): c = b.pos(f'dr{i+1}'); b.add(letter(k, c, (1, 0, .25-.3*i), (0, 1, .1), z, .0085), 130, 'glow', 'none', rigid=f'dr{i+1}', em=.55, step=.008, ao=0); b.add(ball(c+A3((.05, -.075, .01)), .013), 24, 'main', 'none', rigid=f'dr{i+1}', gloss=1, tone=.8, step=.008, ao=0)
    for i, (x, y, k, z) in enumerate(((.17, .30, 1, .10), (-.19, .24, 7, .12), (-.10, .14, 2, .09), (.05, .17, 8, .085), (.24, .13, 5, .08))): b.glyph('ink', (x, y, .14), nz((1, 0, -x*3)), (0, 1, -.2), z, k, slot='sub', em=.10, w=.10, gloss=.9)
    for i, (x, y, k, z) in enumerate(((.10, .42, 4, .13), (-.09, .26, 0, .14), (.12, .20, 9, .11))): b.glyph('ink', (x, y, -.32), nz((-1, 0, x)), (0, 1, .1), z, k, slot='sub', em=.10, w=.10, gloss=.9)
    b.pt('head', 'head', (0, .66, .12)); b.pt('chest', 's1', (0, .32, 0)); b.pt('center', 's1', (0, .28, 0)); b.pt('mouth', 'head', (0, .62, .30)); b.pt('tip', 'head', (0, .60, .46)); return b

@beast('boss_dragon')
def boss_dragon():
    """母竜。りんどう色の体、羊皮紙の腹。翼の内側は文字のかすれた頁のよう。首には、昔ともに暮らした坑夫の灯り。
    組: body + scar(左の翼に古い傷) または whole(傷つく前)"""
    SZ = 3.0; MN = '#6168ae'; b = Bst('boss_dragon', SZ, dict(main=MN, sub='#eee0be', trim='#dccba6', hair='#a69cec', skin='#f0e0ba', leather=INK, metal='#b58d4a', glow='#ffd48a'), tex=.42); PC, LV = to(MN, '#efe1c0'), to(MN, '#a79ee6')
    b.bone('root', None, (0, 2.05, -1.45), (0, 2.08, -.75), .55); b.bone('s1', 'root', (0, 2.08, -.75), (0, 2.08, -.05), .58); b.bone('s2', 's1', (0, 2.08, -.05), (0, 2.12, .55), .62); b.bone('chest', 's2', (0, 2.12, .55), (0, 2.32, 1.40), .66)
    NP = [(0, 2.36, 1.35), (0, 2.78, 1.86), (0, 3.28, 2.20), (0, 3.78, 2.46), (0, 4.20, 2.80), (0, 4.42, 3.26)]; b.chain('n', 'chest', NP, [.46, .38, .32, .28, .26]); K = 1.24; H0 = A3(NP[-1]); HR = rotm((1, 0, 0), 11); hp = lambda q: H0 + HR @ (A3(q)*K); hd = lambda q: HR @ A3(q); X = lambda q: q.scl((K, K, K)).rot(HR).mv(H0)
    b.bone('head', 'n5', H0, hp((0, -.02, 1.05)), .28); b.bone('jaw', 'head', hp((0, -.10, .20)), hp((0, -.20, .95)), .14); EC, ED, ER = (.205, .108, .435), nz((.88, .12, .44)), .122
    for k, q in (('L', 1), ('R', -1)): m = A3((q, 1, 1)); b.bone('eye'+k, 'head', hp(A3(EC)*m), None, .1); b.bone('lid'+k, 'head', hp(A3(EC)*m), None, .1); b.bone('ear'+k, 'head', hp(A3((.215, .165, .10))*m), hp(A3((.66, .20, -.20))*m), .12)
    TP = [(0, 2.02, -1.95), (0, 1.92, -2.55), (0, 1.70, -3.15), (0, 1.42, -3.75), (0, 1.14, -4.35), (0, .92, -4.95), (0, .80, -5.50), (0, .78, -6.02)]; b.chain('t', 'root', TP, [.40, .36, .31, .26, .22, .18, .18])
    b.limb('f', 'chest', [(.50, 2.02, 1.12), (.62, 1.26, .72), (.60, .54, 1.02), (.62, .15, 1.16), (.62, .08, 1.50)], [.36, .23, .17, .19]); b.limb('h', 'root', [(.44, 1.92, -1.42), (.64, 1.18, -.90), (.56, .64, -1.80), (.58, .15, -1.56), (.58, .08, -1.20)], [.44, .26, .17, .19])
    WS, WE, WW = (.40, 2.80, .98), (1.30, 3.28, .36), (2.45, 3.62, 1.16); FT = [[WW, (3.80, 3.92, 1.40), (5.15, 3.70, .92)], [WW, (3.85, 3.80, .36), (5.05, 3.18, -.80)], [WW, (3.38, 3.62, -.38), (4.10, 2.80, -1.95)], [WW, (2.66, 3.40, -.66), (2.72, 2.62, -2.40)]]
    b.pair('wa', 'chest', WS, WE, .20); b.pair('wb', 'wa', WE, WW, .15)
    for k, f in zip('cdef', FT): b.pair('w'+k, 'wb', WW, f[-1], .08)
    b.chain('mn', 'n5', [hp((.20, .16, -.10)), hp((.34, .06, -.46)), hp((.42, -.12, -.80))], .1, pair=True); LC = A3((0, 2.50, 2.47)); b.bone('lan1', 'n1', LC, LC-A3((0, .42, 0)), .1)
    # ---- 胴と首 ----
    tor = pipe([(0, 2.02, -1.98), (0, 2.04, -1.45), (0, 1.94, -.65), (0, 1.88, .25), (0, 1.98, 1.02), (0, 2.38, 1.52)], [.38, .60, .68, .78, .76, .52], .84, (1, 0, 0)); nk = pipe([(0, 2.10, 1.10), (0, 2.42, 1.50), (0, 2.80, 1.88), (0, 3.28, 2.20), (0, 3.78, 2.47), (0, 4.20, 2.80), (0, 4.42, 3.24)], [.62, .54, .42, .350, .312, .300, .315], .90, (1, 0, 0)); mus = U(.15, ell((.36, 2.02, 1.10), (.30, .62, .48), rotm((1, 0, 0), 20)), ell((.34, 1.86, -1.36), (.32, .62, .54), rotm((1, 0, 0), -22)), ell((.30, 2.62, .98), (.22, .24, .42), rotm((1, 0, 0), 8))).mir()
    fl = pipe([(.46, 1.95, 1.12), (.58, 1.55, .90), (.62, 1.24, .74), (.61, .88, .86), (.60, .56, 1.01), (.62, .22, 1.13)], [.36, .31, .230, .205, .180, .200]); hl = pipe([(.40, 1.88, -1.40), (.58, 1.52, -1.10), (.64, 1.20, -.93), (.60, .92, -1.36), (.56, .66, -1.77), (.57, .38, -1.68), (.58, .20, -1.55)], [.44, .37, .260, .205, .165, .165, .195])
    TO = ((-.165, -.03), (-.056, .045), (.056, .045), (.165, -.03)); paw = lambda x, z: U(.05, ell((x, .16, z+.06), (.250, .155, .27)), *[pipe([(x+o*.8, .15, z+.12), (x+o, .115, z+.30+k), (x+o*1.04, .075, z+.40+k)], [.090, .085, .066]) for o, k in TO]); tl = pipe([(0, 2.03, -1.5)]+TP[:-1]+[(0, .78, -5.75)], [.52, .42, .37, .31, .25, .195, .150, .115, .085], .92, (1, 0, 0))
    body = U(.18, tor, nk, mus, tl); body = U(.10, body, U(.05, fl, paw(.62, 1.16)).mir(), U(.05, hl, paw(.58, -1.56)).mir())
    ink = lambda v, y0=.60, w=.50: ss(y0, y0-w, v[:, 1]+.30*(noise(v*[1, .3, 1], 3.6, 1)-.5)); up_ = lambda n: ss(.25, .95, n[:, 1])
    def bt(v, n): d = 1.04-.34*up_(n)-.20*noise(v, 2.4, 4, 2); m = .50*ss(.15, -.75, n[:, 1])+.34*ss(.50, .72, noise(v, 1.5, 9, 2))*ss(.9, .2, np.abs(n[:, 1])); return np.clip(mix(d, m, LV)*(1-.84*ink(v)[:, None])*(1-.6*ss(-4.6, -5.8, v[:, 2])[:, None]), .09, 1.8)
    b.add(body, 3700, 'main', 'scale', ['root', 's1', 's2', 'chest', 'n*', 'head', 't*', 'fa', 'fb', 'fc', 'fd', 'ha', 'hb', 'hc', 'hd'], name='body', gloss=.32, step=.050, power=5, it=7, tint=bt)
    BP = [(0, 4.08, 3.10), (0, 3.70, 2.74), (0, 3.18, 2.48), (0, 2.66, 2.24), (0, 2.12, 1.92), (0, 1.62, 1.42), (0, 1.27, .70), (0, 1.20, -.10), (0, 1.36, -.85), (0, 1.60, -1.55), (0, 1.66, -2.15), (0, 1.58, -2.70)]; BR = [.16, .175, .195, .225, .28, .36, .43, .43, .36, .27, .20, .10]; BN = np.gradient(A3(BP), axis=0); BN = np.stack([0*BN[:, 0], BN[:, 2], -BN[:, 1]], 1); bq = spl(BP, 160); bl = np.concatenate([[0], np.cumsum(np.linalg.norm(np.diff(bq, axis=0), axis=1))]); btr = cKDTree(bq); bp0 = pipe(BP, BR, .52, BN)
    def plates(p): _, i = btr.query(p); w = (bl[i]/.235) % 1; return (bp0(p) - .030*(w**2.2) + .012).astype(F)
    b.add(S(plates), 900, 'sub', 'scale', ['root', 's1', 's2', 'chest', 'n*', 't1', 't2'], name='belly', gloss=.3, step=.042, it=6, tint=lambda v, n: np.clip(1.02-.20*noise(v, 3, 2)-.26*ss(.16, .36, np.abs(v[:, 0])), .3, 1.3))
    b.add(pipes([([(sx*(x+o*1.04), .085, z+.42+k), (sx*(x+o*1.08), .075, z+.52+k), (sx*(x+o*1.1), .022, z+.585+k)], [.052, .042, .006], None, None, 5) for sx in (-1, 1) for x, z in ((.62, 1.16), (.58, -1.56)) for o, k in TO]), 300, 'trim', 'bone', ['fd', 'hd'], gloss=.6, step=.022, it=0, tint=lambda v, n: .55+.4*noise(v, 9, 2))
    g = np.random.default_rng(21); DT = [(sx*g.uniform(.5, 1), g.uniform(1.75, 2.75), z) for sx in (-1, 1) for z in np.linspace(-2.2, 1.5, 13)] + [(sx*.4, 2.35+(z-1.5)*1.55+g.uniform(-.25, .15), z) for sx in (-1, 1) for z in np.linspace(1.75, 2.75, 5)]; b.dots('body', DT, g.uniform(.022, .055, len(DT)), 'hair', tone=.66, gloss=.3, lift=.008)
    # ---- 花びらのたてがみ ----  うなじに三重のえり、背すじから尾へ小さく続く
    L = []; NQ = spl([hp((0, .19, -.02)), (0, 4.42, 2.86), (0, 4.02, 2.38), (0, 3.44, 1.96), (0, 2.98, 1.50), (0, 2.78, 1.00)], 9)
    for i, q in enumerate(NQ):
        T = nz(NQ[max(i-1, 0)]-NQ[min(i+1, 8)]); back = nz(np.cross((1, 0, 0), T)); back = back if back[2] < 0 or back[1] > .6 else -back; k = [.92, 1.12, 1.16, 1.12, 1.02, .92, .82, .72, .60][i]; rad = [.26, .29, .30, .33, .38, .40, .36, .30, .24][i]
        for sx, o, l in ((0, 0, 1.0), (1, .62, .95), (-1, .62, .95), (1, 1.22, .86), (-1, 1.22, .86), (1, 1.80, .70), (-1, 1.80, .70)):
            if (i > 6 and o > 1) or (i > 2 and o > 1.5): continue
            nr = nz(back*np.cos(o)+A3((sx*np.sin(o), 0, 0))); d = nz(-T*.80+nr*.50+A3((0, -.10*o, -.10))); L.append(tuft(q+nr*rad*[.2, .55, .8][min(int(o/.6), 2)]-T*.05, d, nz(nr-d*(nr @ d)), .60*k*l*(1+.08*g.normal()), .168*k, -.10+.16*(i < 3), .24, .06))
    petal = lambda v, n: np.clip(1.12-.42*noise(v, 4.4, 5, 2)-.22*ss(.2, .9, n[:, 2]), .35, 1.5); b.add(pipes(L, .012), 1500, 'hair', 'none', ['n*', 'head', 'chest'], tone=.54, gloss=.35, step=.034, power=3, tint=petal)
    L = [tuft((0, y, z), (0, .62, -1), (0, 1, .6), l, w, .05, .30, .06) for y, z, l, w in ((2.72, .60, .42, .12), (2.67, .22, .38, .115), (2.62, -.18, .35, .11), (2.60, -.58, .33, .11), (2.60, -.98, .33, .11), (2.58, -1.38, .33, .11), (2.50, -1.78, .33, .11), (2.34, -2.20, .32, .10), (2.14, -2.62, .30, .10), (1.96, -3.02, .28, .09), (1.72, -3.42, .26, .085), (1.52, -3.82, .24, .08), (1.32, -4.22, .22, .075), (1.13, -4.62, .20, .07))]
    TT = A3((0, .79, -5.60)); L2 = [tuft(TT+A3((np.sin(a)*.06, np.cos(a)*.06, -z)), (np.sin(a)*w, np.cos(a)*w+.06, -1), (np.sin(a), np.cos(a), .2), l, .175, -.16, .26, .05) for a, l, w, z in [(q, 1.05, .30, 0) for q in np.arange(5)*2*np.pi/5]+[(q+.6, .80, .62, .06) for q in np.arange(5)*2*np.pi/5]]
    b.add(pipes(L+L2, .012), 950, 'hair', 'none', ['root', 's1', 's2', 'chest', 't*'], tone=.52, gloss=.35, step=.034, power=4, tint=lambda v, n: np.clip(1.08-.35*noise(v, 5, 5)-.86*ss(-6.05, -6.50, v[:, 2]), .1, 1.4))
    # ---- 顔 ----
    sk = ell((0, .10, .14), (.262, .235, .335)); mz = pipe([(0, .07, .28), (0, .005, .58), (0, -.045, .86), (0, -.055, 1.00)], [.232, .170, .145, .134], .94, (1, 0, 0)); nos = ell((0, -.030, 1.03), (.132, .102, .108)); brw = pipe([(.112, .205, .62), (.180, .232, .47), (.232, .204, .29), (.248, .120, .12)], [.012, .034, .040, .016]).mir(); chk = ell((.150, -.025, .20), (.115, .165, .215)).mir(); fc = U(.045, U(.07, sk, mz, U(.05, nos), chk), brw)
    soc = ell(A3(EC)+ED*.03, (ER*1.02, ER*.74, ER*.9), np.stack([nz(np.cross((0, 1, 0), ED)), np.cross(ED, nz(np.cross((0, 1, 0), ED))), ED], 1)).mir(); nst = ell((.068, .002, 1.108), (.028, .018, .045), rotm((0, 1, 0), 30)).mir(); mth = pipe([(0, -.150, 1.20), (0, -.156, .82), (0, -.146, .50), (0, -.172, .22)], [.19, .19, .22, .20], .10, (0, 1, 0)); fc = D(.010, D(.020, fc, soc, nst), mth, box((0, -.302, .70), (.4, .145, .62), 0))
    lp = lambda v: ((v-H0) @ HR)/K
    def ft(v, n): q = lp(v); m = np.clip(ss(-.02, -.12, q[:, 1]+.10*ss(.25, .05, q[:, 2])) + .95*ss(.66, 1.0, q[:, 2])*ss(.12, -.01, q[:, 1]) + .85*ss(.070, .030, np.abs(q[:, 0]))*ss(.34, .60, q[:, 2])*ss(-.05, .05, q[:, 1]), 0, 1); d = 1.06-.24*up_(n)*ss(.6, .3, q[:, 2])-.12*noise(v, 6, 2); e = np.linalg.norm((q*[0, 1, 1])-A3((0, EC[1]-.02, EC[2])), axis=1); return np.clip(mix(mix(d, .5*ss(.25, .1, np.abs(q[:, 1]-.02))*ss(.1, .2, np.abs(q[:, 0])), LV), m, PC)*(1-.46*ss(.17, .10, e)*(np.abs(q[:, 0]) > .1))[:, None], .1, 2)
    b.add(X(fc), 1200, 'main', 'none', ['n5', 'head'], name='head', gloss=.35, step=.030, tint=ft, sn=.004)
    jw = U(.05, pipe([(0, -.165, .14), (0, -.205, .44), (0, -.218, .74), (0, -.196, .97)], [.165, .134, .116, .098], .52, (0, 1, 0)), ell((0, -.188, .985), (.094, .046, .080))); jw = D(.012, jw, box((0, .02, .62), (.4, .172, .62), 0)); b.add(X(jw), 380, 'sub', 'none', rigid='jaw', gloss=.3, step=.027, tint=lambda v, n: np.clip(1.02-.2*noise(v, 6, 2)-.35*ss(.3, .9, n[:, 1]), .3, 1.3)); b.add(X(pipe([(0, -.170, .28), (0, -.158, .60), (0, -.166, .88)], [.085, .085, .05], .30, (0, 1, 0))), 80, None, 'none', rigid='jaw', col='#a8606c', gloss=.6, step=.027)
    tt = [((sx*x, -.130, z), (sx*x*1.02, -.130-l, z+.01), r) for sx in (-1, 1) for x, z, l, r in ((.060, 1.055, .046, .019), (.106, .945, .070, .023))]; b.add(X(pipes([([p, q], [r, .004], None, None, 3) for p, q, r in tt])), 150, None, 'bone', rigid='head', col=TOOTH, gloss=.5, step=.016); b.add(X(pipes([([(sx*x, -.185, z), (sx*x, -.185+l, z)], [r, .004], None, None, 3) for sx in (-1, 1) for x, z, l, r in ((.046, 1.02, .046, .018), (.086, .875, .050, .018))])), 70, None, 'bone', rigid='jaw', col=TOOTH, gloss=.5, step=.016)
    for sx, k in ((1, 'L'), (-1, 'R')):
        m = A3((sx, 1, 1)); c = hp(A3(EC)*m); d = hd(ED*m); u = hd((sx*.16, 1, .10)); b.eye('eye'+k, c, ER*K, d, u, ((1.0, '#1c1220', 0), (.90, '#6e3412', .03), (.80, '#b8661c', .12), (.60, '#e09a38', .20)), 16, .62, (1.02, .84), slit=(.36, .52, '#120c14'), hi=2); b.lid('lid'+k, c, ER*K, d, u, (1.10, .96), .62, 'main', tone=.50, edge=.05, e0=52, k=1.12)
        n0 = nz((sx*-.25, .62, .75)); Q = np.zeros((6, 5, 3)); AX = spl([A3(q)*m for q in ((.205, .165, .10), (.40, .235, .04), (.64, .225, -.12), (.84, .10, -.34))], 6); Tx = np.gradient(AX, axis=0)
        for j in range(6):
            t = nz(Tx[j]); w = nz(np.cross(n0, t)); hw = [.045, .115, .130, .108, .062, .004][j]
            for i in range(5): f = i/2-1; Q[j, i] = hp(AX[j]+w*f*hw+np.cross(t, w)*(f*f*.45-.2)*hw)
        n_ = np.cross(Q[1, 0]-Q[2, 0], Q[2, 4]-Q[2, 0]); Q = Q if n_ @ hd(n0) < 0 else Q[:, ::-1]; b.sheet(Q, ['ear'+k]*30, 'sub', 'main', surf='none', tone=.44, tone2=.50, th=.014, gloss=.3, ao=1.0, tint=lambda u_, t, V: np.clip(.92-.35*ss(.5, .0, np.abs(u_-.5)*2)*ss(.6, .1, t)-.5*ss(.8, 1, t), .2, 1.2), tint2=lambda u_, t, V: np.clip(1.05-.75*ss(.72, 1, t), .2, 1.2))
    cH = [(.115, .265, .10), (.185, .47, -.12), (.285, .66, -.48), (.375, .72, -.92), (.415, .66, -1.36), (.400, .56, -1.70)]; rh = [.092, .080, .066, .050, .032, .006]; ring = lambda s_: S(lambda p: s_(p)-.006*np.sin(p[:, 2]*52+p[:, 1]*30)); brk = [A3(q) for q in cH[:3]]; brk[2] = A3((.262, .600, -.33)); b.add(X(U(.01, ring(pipe([A3(q)*[-1, 1, 1] for q in cH], rh)), D(.004, ring(pipe(brk, [.092, .080, .070])), facet((.285, .70, -.44), (.13, .12, .12), 7, 5)))), 560, 'trim', 'bone', rigid='head', gloss=.45, step=.032, sn=.004, tint=lambda v, n: np.clip(1.05-.66*ss(-.2, .20, lp(v)[:, 2])-.25*noise(v, 6, 1), .2, 1.2))
    L = [tuft(A3((sx*x, y, z)), (sx*a, -.30, -1), (sx, .15, .2), l, w, -.12, .26, .05) for sx in (-1, 1) for x, y, z, a, l, w in ((.200, .02, .02, .80, .50, .120), (.170, -.10, .10, .55, .42, .105), (.110, -.18, .12, .30, .34, .09))] + [tuft((sx*x, -.262, z), (sx*.2, -.75, -.7), (0, -.6, .8), l, .052, .1, .35, .05) for sx, x, z, l in ((0, 0, .92, .24), (1, .045, .80, .20), (-1, .045, .80, .20))]; b.add(X(pipes(L[:6], .01)), 300, 'hair', 'none', ['head', 'n5'], tone=.60, gloss=.35, step=.028, tint=petal); b.add(X(pipes(L[6:], .008)), 100, 'hair', 'none', rigid='jaw', tone=.60, gloss=.35, step=.022)
    for k, sx in (('L', 1), ('R', -1)): MQ = [hp((sx*.17, .18, -.02)), b.pos('mn2'+k), b.tip('mn2'+k), b.tip('mn2'+k)+A3((sx*.03, -.24, -.16))]; b.add(pipes([(MQ, [.05, .125, .095, .006], .26, nz((sx, .4, .2))), ([q+A3((sx*.05, -.12, .03)) for q in MQ[:3]], [.04, .095, .006], .26, nz((sx, .4, .2)))], .02), 200, 'hair', 'none', ['mn1'+k, 'mn2'+k], tone=.66, gloss=.35, step=.030, tint=petal)
    for sx in (-1, 1): b.stroke('head', [hp((sx*.232, .020, .50)), hp((sx*.222, -.045, .55)), hp((sx*.200, -.110, .58))], [.020, .014, .002], 'leather', gloss=.8, lift=.007); b.stroke('head', [hp((sx*.250, -.010, .43)), hp((sx*.247, -.085, .45))], [.014, .002], 'leather', gloss=.8, lift=.007)
    # ---- 翼 ----
    BA = [A3((.40, 2.62, .55)), A3((.52, 2.46, -.35)), A3((.50, 2.30, -1.30))]; NPg = 6; IC = [WE, (1.02, 2.98, -.35), tuple(BA[2])]; TOPt = lambda u, t, V: np.clip(1.04-.34*noise(V, 2.4, 3, 2)-.66*ss(.74, 1.02, t), .12, 1.4); UNt = lambda u, t, V: np.clip(1.04-.22*noise(V, 3.2, 6)-.42*ss(.80, 1.0, t), .2, 1.3)
    for k, sx in (('L', 1), ('R', -1)):
        m = A3((sx, 1, 1)); arm = pipes([([A3(q)*m for q in ((.30, 2.62, 1.00), WS, (.88, 3.12, .62), WE)], [.17, .20, .150, .125]), ([A3(q)*m for q in (WE, (1.88, 3.50, .72), WW)], [.125, .105, .100])] + [([A3(q)*m for q in f], [.082, .052, .010], None, None, 9) for f in FT] + [([A3(WW)*m, A3((2.52, 3.90, 1.38))*m, A3((2.40, 4.02, 1.56))*m], [.075, .045, .005])], .05)
        b.add(arm, 620, 'main', 'none', ['chest', 'wa'+k, 'wb'+k]+['w'+c+k for c in 'cdef'], gloss=.35, step=.040, power=7, it=3, tone=.44, tint=lambda v, n: np.clip(1.05-.2*noise(v, 4, 2), .3, 1.3))
        wt = lambda a, b_, t: {a: 1-t, b_: t} if 0 < t < 1 else {a if t <= 0 else b_: 1}
        def put(P, W, nu, name=None, rim=True, hole=None, th=.011): P = P*m; W = [{a: v/sum(q.values()) for a, v in q.items() if v > 1e-6} for q in W]; nv = len(P)-1; c = np.cross(P[nv, 0]-P[nv//2, 0], P[nv//2, -1]-P[nv//2, 0]); fl_ = c[1] < 0; Q = P[:, ::-1] if fl_ else P; W = [W[j*(nu+1)+nu-i] for j in range(nv+1) for i in range(nu+1)] if fl_ else W; hh = (lambda j, i: hole(j, nu-1-i)) if hole and fl_ else hole; b.sheet(Q, W, 'main', 'skin', surf='paper', tone=.52, tone2=.52, th=th, gloss=.12, name=name, ao=1.0, rim=rim, hole=hh, tint=TOPt, tint2=UNt, em2=.07)
        def panel(A, Bc, wa, wb, nu, nv, sc, name, notch=False):
            A, Bc = spl(A, nv+1), spl(Bc, nv+1); P = np.zeros((nv+1, nu+1, 3)); W = []
            for j in range(nv+1):
                for i in range(nu+1): u, t = i/nu, j/nv; q = t*(1-sc*4*u*(1-u)*t); f = q*nv; a = min(int(f), nv-1); r = f-a; pa, pb = A[a]*(1-r)+A[a+1]*r, Bc[a]*(1-r)+Bc[a+1]*r; P[j, i] = (pa*(1-u)+pb*u) + A3((0, -.16*4*u*(1-u)*t, 0)); W.append(wt(wa, wb, u))
            hole = None
            if notch: hole = lambda j, i: (j >= nv-1 and i in (2, 3)) or (j == nv-2 and i == 2); c_ = P[nv-2, 3].copy(); P[nv-1, 2] = P[nv-1, 2]*.7+P[nv-1, 1]*.3; P[nv-1, 4] = P[nv-1, 4]*.75+c_*.25; P[nv-1, 3] = P[nv-1, 3]*.6+c_*.4
            put(P, W, nu, name, hole=hole)
        panel(FT[0], FT[1], 'wc'+k, 'wd'+k, 4, NPg, .16, 'p1'+k); panel(FT[2], FT[3], 'we'+k, 'wf'+k, 4, NPg, .16, 'p3'+k)
        if sx > 0: b.g = 'scar'; panel(FT[1], FT[2], 'wdL', 'weL', 6, NPg, .17, 'p2s', True); b.g = 'whole'; panel(FT[1], FT[2], 'wdL', 'weL', 5, NPg, .17, 'p2L'); b.g = 'body'
        else: panel(FT[1], FT[2], 'wdR', 'weR', 5, NPg, .17, 'p2R')
        nu, nv = 5, 6; A, C = spl(FT[3], nv+1), spl(IC, nv+1); P = np.zeros((nv+1, nu+1, 3)); W = []       # 前腕から体まで
        for j in range(nv+1):
            for i in range(nu+1): u, t = i/nu, j/nv; q = t*(1-.13*4*u*(1-u)*t); f = q*nv; a = min(int(f), nv-1); r = f-a; P[j, i] = (A[a]*(1-r)+A[a+1]*r)*(1-u)+(C[a]*(1-r)+C[a+1]*r)*u + A3((0, .02-.18*4*u*(1-u)*t, 0)); W.append({'wf'+k: (1-u)*min(1, t*3), 'wb'+k: (1-u)*max(0, 1-t*3)+u*max(0, 1-t*2)*.5, 'wa'+k: u*(max(0, 1-t*2)*.5+min(t*2, 2-2*t)*.6), 's1': u*max(0, min(t*2, 1)-min(t*2, 2-2*t)*.6) if t > 0 else 0})
        put(P, W, nu, 'p4'+k); C, G_ = spl(IC, 5), spl([WS]+[tuple(q) for q in BA], 5); put(np.stack([np.stack([C[j]*(1-i/3)+G_[j]*(i/3) for i in range(4)]) for j in range(5)]), [{'wa'+k: (1-i/3)*(1-j/4)+i/3*(1-j/4)*.5, 's1': j/4*.9, 'chest': i/3*(1-j/4)*.5+j/4*.1} for j in range(5) for i in range(4)], 3, rim=False)
        put(np.stack([np.stack([(A3(WE)*(1-u)+A3(WS)*u)*(1-t)+(A3(WW)*(1-u)+A3(WS)*u+A3((0, .02, .10))*4*u*(1-u))*t for u in np.linspace(0, 1, 5)]) for t in np.linspace(0, 1, 3)]), [{'wb'+k: (1-u)*t, 'wa'+k: 1-(1-u)*t} for t in np.linspace(0, 1, 3) for u in np.linspace(0, 1, 5)], 4)
        # 頁の字: かすれた行(内がわ)と、いくつかの大きな字
        g2 = np.random.default_rng(12 if sx > 0 else 13)
        for pn, A, C, rows in (('p1'+k, FT[0], FT[1], 4), ('p2'+k, FT[1], FT[2], 5), ('p3'+k, FT[2], FT[3], 4), ('p4'+k, FT[3], IC, 5)):
            Aq, Cq = spl(A, 60), spl(C, 60); b.g = 'both' if pn == 'p2L' else 'body'
            for r in range(rows):
                u = (r+.9)/(rows+.8); t = .24+g2.uniform(0, .1)
                while t < .80-.12*np.sin(np.pi*u):
                    l = g2.uniform(.05, .15); a = lambda t_: (Aq[int(t_*59)]*(1-u)+Cq[int(t_*59)]*u)*m-A3((0, .16*4*u*(1-u)*t_*.6, 0))
                    if g2.random() > .16: b.stroke(pn, [a(t), a(min(t+l, .98))], [.024, .015], None, col='#7d6a58', lift=.006, gloss=.05, m=2)
                    t += l+.035
        b.g = 'body'
        for q, i, pn in (((3.98, 3.62, .30), 3, 'p1'+k), ((3.55, 3.50, -.75), 5, 'p2'+k), ((2.95, 3.35, -1.10), 0, 'p3'+k)): b.g = 'both' if pn == 'p2L' else 'body'; b.glyph(pn, A3(q)*m, (sx*.35, 0, .94), (sx*.94, .1, -.35), .30, i, slot=None, col='#5a4a48', em=0, w=.07, lift=.008)
        b.g = 'body'
    b.g = 'scar'
    for j in range(6): t = j/5; c = A3((4.36-.72*t, 3.12+.36*t, -1.00+.92*t)); d = nz((.72, 0, .72)); b.stroke('p2s+', [c-d*.11, c, c+d*.11], [.015, .017, .014], None, col='#efe2c4', lift=.018, gloss=.1, m=3); b.stroke('p2s', [c-d*.11, c, c+d*.11], [.015, .017, .014], None, col='#3a2c34', lift=.014, gloss=.1, m=3)
    b.stroke('p2s+', [(4.42, 3.08, -1.06), (4.0, 3.32, -.52), (3.60, 3.50, -.04)], [.012, .018, .006], None, col='#241c38', lift=.012); b.g = 'body'
    # ---- 坑夫の灯り: 色あせた赤い布で首に結んである ----
    nb = lambda a: A3((np.sin(a)*.43, 2.86-.20*np.cos(a), 1.93+.45*np.cos(a))); rd = lambda a: nz(A3((np.sin(a), 0, 0))+A3((0, -.42, .9))*np.cos(a)); band = [nb(a) for a in np.linspace(0, 2*np.pi, 15)]; b.add(U(.02, pipes([(band, .058, .42, np.stack([rd(a) for a in np.linspace(0, 2*np.pi, 15)]), 29)]), ell(LC+A3((0, .06, -.05)), (.085, .075, .065)), pipe([LC+A3((.05, .05, -.03)), LC+A3((.17, -.10, .0)), LC+A3((.20, -.33, -.05))], [.035, .062, .02], .3, (0, .2, 1)), pipe([LC+A3((-.05, .05, -.03)), LC+A3((-.15, -.08, .0)), LC+A3((-.17, -.24, -.04))], [.035, .055, .02], .3, (0, .2, 1))), 420, None, 'cloth', ['n1', 'n2'], col='#b04a3e', step=.030, gloss=.1, tint=lambda v, n: np.clip(1.05-.35*noise(v, 9, 2), .4, 1.2))
    lc = LC-A3((0, .30, -.03)); kk = 1.45; q3 = lambda x, y, z: lc+A3((x, y, z))*kk; b.add(U(.005, cyl(q3(0, .105, 0), q3(0, .125, 0), .080*kk, .008), cyl(q3(0, -.125, 0), q3(0, -.100, 0), .084*kk, .008), rev(lc, [(.12*kk, .070*kk), (.19*kk, .022*kk), (.20*kk, .020*kk)]), torus(q3(0, .225, 0), .032*kk, .009*kk, (0, 0, 1)), *[cap(q3(np.sin(a)*.070, -.11, np.cos(a)*.070), q3(np.sin(a)*.070, .11, np.cos(a)*.070), .0095*kk) for a in np.arange(4)*np.pi/2+.4]), 330, 'metal', 'metal', rigid='lan1', gloss=.6, step=.018, tone=.44); b.add(ell(lc, (.052*kk, .085*kk, .052*kk)), 60, 'glow', 'none', rigid='lan1', em=.95, step=.026, ao=0)
    for sx in (-1, 1): b.column('body', (sx*.80, 2.42, .05), (0, .02, -sx*1.0), (0, 1, 0), .24, (0, 3, 7), slot='glow', em=.22, w=.075, lift=.010); b.column('body', (sx*.80, 2.34, -.36), (0, .02, -sx*1.0), (0, 1, 0), .20, (5, 1), slot='glow', em=.14, w=.07, lift=.010)
    b.pt('head', 'head', hp((0, .12, .25))); b.pt('chest', 'chest', (0, 2.05, 1.05)); b.pt('center', 's2', (0, 2.0, 0)); b.pt('mouth', 'head', hp((0, -.14, 1.12))); b.pt('tip', 't7', (0, .78, -6.3)); b.pt('lantern', 'lan1', lc); return b

def flip(s): return S(lambda p: s(p*A3([-1, 1, 1])))
def side(s, sx): return s if sx > 0 else flip(s)

@beast('beetle')
def beetle():
    """大きなかぶと虫。さやばねは漆ぬりの本の表紙。ひらくと、刷りかけの頁が翅になって震える"""
    b = Bst('beetle', 1.0, dict(main='#7a3f2c', sub='#4a2c26', trim='#e0b95e', hair='#c9803c', skin='#f0e6cc', leather=INK, metal='#c79a4c', glow='#ffe09a')); DK = to('#7a3f2c', INK)
    b.bone('root', None, (0, .46, -.06), (0, .48, .12), .30); b.bone('chest', 'root', (0, .50, .08), (0, .52, .34), .26); b.bone('head', 'chest', (0, .45, .38), (0, .47, .62), .16); b.pair('eye', 'head', (.128, .47, .505)); b.pair('el', 'root', (.05, .74, .03), (.20, .66, -.70), .2); b.pair('wa', 'root', (.10, .66, -.02), (.66, .80, -.12), .10); b.pair('wb', 'wa', (.66, .80, -.12), (1.24, .84, -.34), .10); b.pair('an', 'head', (.085, .46, .60), (.26, .52, .74), .02)
    LG = [((.23, .36, .20), (.56, .62, .40), (.76, .02, .68)), ((.27, .34, -.05), (.68, .60, -.04), (.94, .02, -.02)), ((.25, .34, -.30), (.62, .58, -.52), (.80, .02, -.90))]
    for i, (h, k, f) in enumerate(LG): b.pair(f'p{i+1}a', 'root', h, k, .07); b.pair(f'p{i+1}b', f'p{i+1}a', k, f, .05)
    gl = dict(gloss=.85)
    # 胴
    ab = S(lambda p: ell((0, .47, -.36), (.37, .235, .49))(p)+.012*np.abs(np.sin(p[:, 2]*20))); b.add(U(.03, ab, ell((0, .44, .05), (.29, .19, .26))), 420, 'sub', 'none', ['root', 'chest'], step=.024, tint=lambda v, n: 1.05-.3*noise(v, 10, 2), gloss=.6)
    # さやばね(表紙): 額ぶちの線と、背の金
    E0 = ell((0, .475, -.37), (.435, .350, .565)); E1 = ell((0, .460, -.36), (.395, .312, .525)); el = D(.004, I(.016, E0, S(lambda p: .011-p[:, 0]), S(lambda p: .500-.10*ss(-.2, -.9, p[:, 2])-p[:, 1])), E1); up = lambda x, z: .475+.350*np.sqrt(max(1-(x/.435)**2-((z+.37)/.565)**2, 0))
    fr = [(.085, .02), (.20, .015), (.315, -.08), (.365, -.28), (.340, -.50), (.250, -.70), (.130, -.80), (.075, -.74), (.075, -.50), (.075, -.25), (.085, .02)]; fr = pipe([(x, up(x, z)+.003, z) for x, z in fr], [.0125]*len(fr)); rb = lambda x: pipe([(x*k, up(x*k, z)+.002, z) for z, k in ((.0, 1), (-.25, 1.05), (-.5, 1.0), (-.72, .8))], [.010]*4)
    for sx, k in ((1, 'L'), (-1, 'R')):
        b.add(side(U(.010, el, fr), sx), 430, 'main', 'none', rigid='el'+k, step=.0165, name='ely'+k, tint=lambda v, n: np.clip((1.12-.34*noise(v*[1, 1, .3], 16, 4, 2))[:, None]*(1-.85*ss(-.74, -.90, v[:, 2]+.10*noise(v*[1, 1, .3], 18, 3))[:, None]), .08, 1.6), **gl); b.add(side(cap((.014, .815, .0), (.014, .800, -.52), .013), sx), 40, 'trim', 'metal', rigid='el'+k, step=.018, gloss=.85, tone=.45)
        for i, (z, g_) in enumerate(((-.06, 3 if sx > 0 else 1), (-.24, 8 if sx > 0 else 5), (-.42, 6 if sx > 0 else 0))): b.glyph('ely'+k, (sx*.205, .80, z), nz((sx*.1+1, -.35*sx, 0)), (0, 0, 1), .150, g_, 'trim', .06, w=.095, gloss=.85, lift=.010)
    # 翅(頁)
    nu, nv = 6, 3; P = np.zeros((nv+1, nu+1, 3)); W = []
    for j in range(nv+1):
        for i in range(nu+1): u = i/nu; t = j/nv; a = np.array([np.interp(u, (0, .5, 1), c) for c in ((.10, .66, 1.24), (.66, .80, .84), (-.02, -.12, -.34))]); w_ = .36*np.sin(np.pi*(.18+.72*u))**.8*(1+.12*np.sin(u*9)*(j == nv)); P[j, i] = a+A3((-.10*t*u, -.05*t+.02*np.sin(u*8+t*3), -w_*t)); k = ss(.42, .60, u); W.append((k, ))
    for sx, k in ((1, 'L'), (-1, 'R')): b.sheet(P*[sx, 1, 1], [{'wa'+k: 1-w[0], 'wb'+k: float(w[0])} for w in W], 'skin', surf='paper', tone=.55, tone2=.48, th=.003, name='pg'+k, em=.03, tint=lambda u, t, V: np.clip(1.1-.65*ss(.80, 1.02, u+.10*np.sin(t*9))-.10*noise(V, 12, 2), .2, 1.2)); [b.stroke('pg'+k+o, [(sx*(x0+.02*q), .80, -.12-.055*q-.10*x0), (sx*(x0+l*.5+.02*q), .81, -.13-.055*q-.10*x0), (sx*(x0+l+.02*q), .81, -.14-.055*q-.10*x0)], .010, 'leather', m=3) for o in ('+',) for q in range(4) for x0, l in ((.28, .20), (.54, .26), (.86, .14))]
    # 前胸と胸の角
    pn = U(.03, ell((0, .505, .185), (.395, .290, .235)), ell((0, .52, .02), (.405, .285, .11))); hn = pipes([([(0, .72, .20), (0, .86, .29), (0, .945, .44)], [.085, .050, .030]), ([(0, .92, .40), (.045, .985, .50), (.055, 1.03, .565)], [.030, .022, .003]), ([(0, .92, .40), (-.045, .985, .50), (-.055, 1.03, .565)], [.030, .022, .003])], .03)
    b.add(U(.035, pn, hn), 560, 'main', 'none', ['chest'], step=.019, tint=lambda v, n: np.clip((1.10-.30*noise(v, 9, 4, 2))[:, None]*(1-.88*ss(.93, 1.0, v[:, 1]))[:, None], .08, 1.6), name='pro', **gl); b.stroke('pro', [(np.sin(a)*.34, .60+np.cos(a)*.20, .40) for a in np.linspace(-1.9, 1.9, 9)], .016, 'trim', gloss=.85, m=20)
    # 頭と大角(先は二またに分かれ、墨にひたしたよう)
    hd = U(.03, ell((0, .440, .490), (.150, .115, .165)), ell((.10, .46, .47), (.058, .060, .070)).mir()); H = [([(0, .475, .56), (0, .565, .80), (0, .745, 1.01), (0, .93, 1.10)], [.086, .062, .052, .050])]
    for sx in (-1, 1): H += [([(0, .90, 1.09), (sx*.11, 1.00, 1.14), (sx*.215, 1.14, 1.15)], [.052, .042, .004]), ([(sx*.09, .98, 1.13), (sx*.20, 1.00, 1.20), (sx*.285, 1.055, 1.265)], [.036, .028, .003])]
    ik = lambda v: ss(.96, 1.06, v[:, 1]+.10*noise(v*[1, .3, 1], 16, 4)-.10*ss(.1, .0, np.abs(v[:, 0]))); b.add(U(.03, hd, pipes(H, .02)), 640, 'main', 'none', ['head'], step=.0155, name='head', tint=lambda v, n: np.clip((1.12-.30*noise(v, 9, 4, 2))[:, None]*(1-ik(v)[:, None])+ik(v)[:, None]*DK, .06, 1.6), **gl)
    for sx in (-1, 1): b.eye('eyeL' if sx > 0 else 'eyeR', (sx*.138, .475, .520), .040, nz((sx*.80, .22, .55)), (0, 1, 0), ((1.0, INK, 0), (.80, 'glow', .8)), 9, .55, (1.0, .90), hi=False)
    b.add(pipes([q for sx in (-1, 1) for q in (([(sx*.085, .46, .60), (sx*.15, .50, .68), (sx*.215, .53, .72)], [.010, .008, .009]), ([(sx*.21, .53, .715), (sx*.262, .545, .775)], [.018, .022], .6, (0, 1, 0), 3))]), 90, 'leather', 'none', ['an'], step=.0095, gloss=.6); b.add(pipes([tuft((x, .37, .60), (x*1.5, -.35, 1), (1, 0, 0), .11, .030, -.2, .7, .1) for x in (-.05, 0, .05)], .01), 70, 'hair', 'fur', rigid='head', step=.013, tone=.62)
    # 脚
    for i, (h, k, f) in enumerate(LG):
        h, k, f = A3(h), A3(k), A3(f); o = nz((f-k)*[1, 0, 1]); m = k+(f-k)*.86; fw = A3((0, 0, 1)); L = [([h-(k-h)*.10, h+(k-h)*.5, k], [.070, .066, .046], .78, nz(np.cross(k-h, (0, 1, 0)))), ([k, k+(f-k)*.55, m], [.050, .040, .026]), ([m, f+o*.02+A3((0, .010, 0))], [.022, .016], None, None, 2)] + [([k+(f-k)*t, k+(f-k)*(t+.09)+o*.075+A3((0, .02, 0))], [.020, .002], None, None, 2) for t in (.34, .58, .78)] + [([f+A3((0, .016, 0)), f+o*.07+np.cross(o, (0, 1, 0))*q*.045+A3((0, -.012, 0))], [.017, .003], None, None, 2) for q in (-1, 1)]
        b.add(pipes(L, .012).mir(), 380, 'main', 'none', [f'p{i+1}a', f'p{i+1}b'], step=.0165, tint=lambda v, n: np.clip((1.06-.25*noise(v, 9, 4))[:, None]*(1-.90*ss(.26, .10, v[:, 1]+.10*(noise(v*[1, .3, 1], 14, 2)-.5)))[:, None], .07, 1.5), gloss=.75, name=f'leg{i}')
    b.pt('head', 'head', (0, .50, .50)); b.pt('chest', 'chest', (0, .52, .15)); b.pt('center', 'root', (0, .52, -.1)); b.pt('mouth', 'head', (0, .40, .66)); b.pt('tip', 'head', (0, 1.06, 1.18)); return b

SRP = dict(n=18, L=.2233)                 # 蛇の胴: 尾の骨の数と長さ(anim/acts-mon.js の SERP と同じ値)
def srad(z): return np.interp(-np.asarray(z, float), (0, .4, 1.1, 2.0, 2.8, 3.4, 3.8, 4.02), (.150, .168, .190, .182, .140, .088, .045, .012))
@beast('serpent')
def serpent():
    """大蛇。背のもようは、途切れずにつづく長い筆記体の一行。どこで文が終わるのか、だれも知らない。頭を替えるとバジリスク(石にする王)になる"""
    BS = '#5f8069'; b = Bst('serpent', 1.0, dict(main=BS, sub='#e6dbb4', trim='#d9c48c', hair='#c9563f', skin='#c25a62', leather=INK, metal='#cfa650', glow='#fff0a8'), tex=.5); BL = to(BS, '#e2d8b0'); DK = to(BS, INK); ST = to(BS, '#a7a398')
    NP = [(0, .165, .0), (0, .40, .115), (0, .66, .090), (0, .92, .020), (0, 1.13, .060)]; b.bone('root', None, (0, .165, 0), (0, .165, .12), .17); b.chain('n', 'root', NP, .15); HC = A3((0, 1.15, .10)); b.bone('head', 'n4', NP[-1], (0, 1.15, .46), .14); b.bone('jaw', 'head', (0, 1.095, .115), (0, 1.06, .46), .06); b.bone('tong', 'jaw', (0, 1.080, .30), (0, 1.075, .56), .02); b.pair('eye', 'head', (.092, 1.195, .285))
    n, L = SRP['n'], SRP['L']; b.chain('t', 'root', [(0, .165, -L*i) for i in range(n+1)], .17); b.chain('fr', 'n3', [(0, .92, -.10), (0, 1.10, -.24), (0, 1.20, -.42)], .08)
    # 胴(腹は平たく)
    def fw(v): z = np.where(v[:, 1] > .34, v[:, 1]-.34+.10, np.minimum(-v[:, 2], 9)*-1); return z          # 体にそった長さ(首が +)
    def belly(v, n): return np.clip(ss(-.45, -.80, n[:, 1])*ss(.42, .30, v[:, 1])+ss(.25, .75, n[:, 2])*ss(.24, .40, v[:, 1]), 0, 1)
    def tint(v, n):
        z = fw(v); d = 1.06-.24*noise(v, 9, 3, 2); k = ss(-3.15, -3.55, v[:, 2]+.35*(noise(v*[1, 1, .3], 8, 5)-.5)); band = .14*ss(.45, .62, noise(v*[1, 1, .8], 5, 21, 2)); return np.clip(mix(d-band, belly(v, n), BL*(1-.18*(np.sin(z*46) > .55)[:, None]))*(1-k[:, None])+k[:, None]*DK, .06, 1.8)
    zs = np.concatenate([np.linspace(-n*L, -.30, 38), [-.17, -.05]]); C = [(0, float(max(srad(z)*.90, .02)), z) for z in zs[:-2]]+[(0, .150, -.17), (0, .165, -.055)]; ny = np.array([(.045, .245), (.085, .33), (.115, .42), (.112, .54), (.090, .66), (.055, .79), (.020, .92), (.028, 1.03), (.060, 1.12), (.105, 1.155)]); C += [(0, y, z) for z, y in ny]; R = [float(srad(z)) for z in zs[:-2]]+[.150, .150]+[.150, .148, .144, .138, .133, .129, .123, .115, .107, .095]
    def wz(z, y):
        if y < .20 and z <= -.0: i = -z/L; j = int(np.clip(np.floor(i-.5), -1, n-2)); f = float(np.clip(i-.5-j, 0, 1)); f = f*f*(3-2*f); return {('t%d' % (j+1) if j >= 0 else 'root'): 1-f, 't%d' % (j+2): f}
        k = np.interp(y, (.165, .40, .66, .92, 1.13, 1.2), (.0, 1.0, 2.0, 3.0, 4.0, 4.4))+.5; j = int(min(np.floor(k), 4)); f = float(k-j); nm = ['root', 'n1', 'n2', 'n3', 'n4', 'head']; f = f*f*(3-2*f); return {nm[j]: 1-f, nm[j+1]: f}
    b.tube(C, R, [wz(c[2], c[1]) for c in C], 12, 'main', 'scale', tint=tint, gloss=.55, sq=.93, name='body', flat=.12)
    # 背の一行: 筆記体の輪がつづく
    T = np.linspace(0, 1, 150); z = -.46-2.75*T; w = .100*ss(0, .06, T)*(1-.60*ss(.55, 1, T)); ph = T*2*np.pi*10; q = np.stack([np.sin(ph)*w*(1+.35*np.sin(T*37)), np.full(len(T), .42), z+.105*np.cos(ph)*(1-.4*T)], 1); [b.stroke('body', q[i*50:i*50+51], .0170, 'leather', gloss=.8, m=50, lift=.010) for i in range(3)]
    q = np.stack([np.sin(T[:60]*2*np.pi*11)*.050, .56+.50*T[:60]/T[59], np.full(60, -.13)], 1); b.stroke('body', q, .013, 'leather', gloss=.8, m=46, lift=.008)
    # 尾の先: ペン先
    b.add(U(.004, pipe([(0, .030, -3.92), (0, .032, -4.06), (0, .034, -4.20)], [.022, .040, .002], .40, (0, 1, 0))), 60, 'metal', 'metal', rigid=f't{n}', step=.012, gloss=.85)
    def head(k, mk):
        X = lambda f: f
        hd = U(.04, ell((0, 1.165, .165), (.132, .082, .150)), pipe([(0, 1.160, .16), (0, 1.158, .32), (0, 1.140, .450)], [.110, .098, .062], .72, (0, 1, 0)), ell((.082, 1.210, .240), (.040, .022, .085), rotm((0, 0, 1), -18)).mir(), ell((.100, 1.120, .130), (.062, .050, .095)).mir()); up = D(.010, hd, S(lambda p: np.maximum(p[:, 1]-1.108-.018*np.sin((p[:, 2]-.1)*13), .13-p[:, 2]))); up = D(.010, up, ell((.092, 1.182, .290), (.028, .020, .040)).mir()); up = D(.003, up, ell((.026, 1.170, .452), (.010, .008, .012)).mir())
        th = lambda v, n: np.clip(mix(1.05-.22*noise(v, 14, 3, 2)-.35*ss(.035, .0, np.abs(v[:, 0]))*(v[:, 1] > 1.19), np.clip(ss(-.1, -.6, n[:, 1])+ss(1.155, 1.125, v[:, 1])*ss(.2, .3, v[:, 2]), 0, 1), BL), .1, 1.8); b.add(up, 620, 'main', 'scale', ['n4', 'head'], tint=th, step=.0145, name='hd'+k, gloss=.55); jw = U(.02, pipe([(-.105, 1.092, .12), (-.078, 1.080, .30), (0, 1.075, .425), (.078, 1.080, .30), (.105, 1.092, .12)], [.032, .036, .036, .036, .032], .72, (0, 1, 0)), ell((0, 1.082, .24), (.088, .026, .15))); b.add(D(.004, jw, slab(1, 1.100, 3)), 190, 'sub', 'scale', rigid='jaw', tone=.48, step=.014, gloss=.4)
        b.add(ell((0, 1.105, .27), (.085, .020, .15)), 40, 'skin', 'none', rigid='head', tone=.36, step=.018, gloss=.6); b.add(pipes([([(sx*.048, 1.118, .395), (sx*.052, 1.075, .405), (sx*.050, 1.030, .385)], [.015, .011, .001], None, None, 5) for sx in (-1, 1)]+[([(sx*.074, 1.112, z_), (sx*.076, 1.085, z_)], [.008, .001], None, None, 2) for sx in (-1, 1) for z_ in (.33, .27)]), 90, None, 'bone', rigid='head', col=TOOTH, step=.008, gloss=.6)
        for sx in (-1, 1): d = nz((sx*.78, .22, .60)); b.eye('eyeL' if sx > 0 else 'eyeR', (sx*.0900, 1.1860, .2900), .033, d, nz((sx*-.35, 1, 0)), ((1.0, INK, 0), (.84, 'glow', .8 if not mk else .95)), 10, .42, (1.0, .72), slit=(.14, .62, INK) if mk else None, hi=False)
        # 栞のような二またの舌
        b.card(np.array([(0, 1.092, .30), (0, 1.092, .42), (0, 1.088, .52)]), [.010, .010, .012], (0, 1, 0), ['tong']*3, 'hair', 'cloth', tone=.55, ridge=0); [b.card(np.array([(sx*.004, 1.088, .515), (sx*.020, 1.090, .58), (sx*.034, 1.098, .63)]), [.009, .007, 0], (0, 1, 0), ['tong']*3, 'hair', 'cloth', tone=.55, ridge=0) for sx in (-1, 1)]
    b.g = 'snake'; head('s', 0); b.stroke('hds', [(0, 1.30, .06), (0, 1.30, .20)], .012, 'leather', gloss=.8, m=3); b.stroke('hds', [(-.030, 1.30, .30), (0, 1.30, .245), (.030, 1.30, .30)], .011, 'leather', gloss=.8, m=4)
    hood = U(.02, pipe([(.02, .58, .075), (.090, .72, .045), (.140, .90, .010), (.090, 1.07, .040)], [.050, .068, .072, .045], .40, nz((.1, .1, 1)))).mir(); b.add(hood, 260, 'main', 'scale', ['n2', 'n3', 'n4'], tint=lambda v, n: np.clip(mix(1.0-.2*noise(v, 9, 3), ss(.2, .7, n[:, 2]), BL), .1, 1.8), step=.019, gloss=.5, name='hood')
    # バジリスク: 紙のとさか・小さな冠・石のうろこ
    b.g = 'basi'; head('b', 1); fan = []
    for i, a in enumerate(np.linspace(-1.02, 1.02, 9)): p0 = A3((np.sin(a)*.060, 1.205+.030*np.cos(a), .06)); d = nz((np.sin(a)*1.05, np.cos(a)*1.0, -.55)); l = (.34+.10*np.cos(a*1.0))*(1+.12*(-1)**i); b.card(np.stack([p0+d*l*t+A3((0, 0, -.10*t*t)) for t in (0, .35, .72, 1)]), [.018, .048, .050, .012], nz((np.sin(a)*.3, .5, .8)), ['head']*4, 'hair', 'paper', tone=.60-.06*(i % 2), tone2=.42, tint=lambda t, k: 1.15-.80*ss(.66, 1.0, t), ridge=.25)
    for sx in (-1, 1): [b.card(np.stack([A3((sx*.105, 1.13-.04*j, .13))+A3((sx*(.17-.02*j), .06-.10*j, -.10))*t+A3((0, 0, -.03*t)) for t in (0, .5, 1)]), [.016, .042, .004], (0, .2, 1), ['head']*3, 'hair', 'paper', tone=.56, tone2=.40, tint=lambda t, k: 1.15-.8*ss(.62, 1.0, t), ridge=.25) for j in range(3)]
    b.add(U(.003, torus((0, 1.255, .165), .062, .012, nz((0, 1, -.12)), 1.1), pipes([([(np.sin(a)*.064, 1.255, .165+np.cos(a)*.064), (np.sin(a)*.074, 1.255+(.075 if i % 2 == 0 else .045), .160+np.cos(a)*.074)], [.015, .003], .7, (np.sin(a), 0, np.cos(a)), 2) for i, a in enumerate(np.linspace(0, 6.283, 9)[:-1])])), 240, 'metal', 'metal', rigid='head', step=.0095, gloss=.9)
    g = np.random.default_rng(3); pl = [facet((np.sin(a)*srad(z)*.95, srad(z)*.93+np.cos(a)*srad(z)*.90, z), (.075*k, .040*k, .095*k), 7, i, rotm((0, 0, 1), -np.degrees(a))) for i, (z, a, k) in enumerate((-.16-.262*j, .55*(-1)**j*(1+.3*g.normal()), 1.25-.045*j) for j in range(12))]; b.add(U(0, *pl), 420, 'trim', 'stone', ['root', 't*'], tone=.5, step=.020, gloss=.15, tint=lambda v, n: A3([[.86, .92, 1.02]])*(1.1-.3*noise(v, 11, 2))[:, None], power=8)
    b.pt('head', 'head', (0, 1.17, .16)); b.pt('chest', 'n2', (0, .66, .09)); b.pt('center', 'n1', (0, .40, .10)); b.pt('mouth', 'head', (0, 1.09, .50)); b.pt('tip', 'head', (0, 1.10, .46)); return b

# ================= 鳥の仲間 =================
def lerpc(q, P): t = np.linspace(0, 1, len(P)); return np.array([np.interp(q, t, A3(P)[:, i]) for i in range(3)])
def fwing(b, par, S_, E, W, H, L, w, n=(6, 6, 3), ang=(8, 74, 92, 104), slot='hair', surf='paper', ink=.64, cov=(.50, 1.0), cslot='main', r=.034, tone=.5, tint=None, camber=.10, up=(0, 1, 0), seg=5, asurf='fur', atone=.5, jag_=.0, tris=150, ao=1.0, gloss=.12, name='', skip=None, inkv=None, prof=None, rows=()):
    """羽の翼(左右)。S_ 肩 E ひじ W 手首 H 手先: ひらいた形で左側を書く。L 羽の長さ(手先, 手首, ひじ, 肩)、ang 羽の向き(度: 0 真横 90 後ろ)
    骨: wa wb wc 腕、wd we wf wg は手先・手首・ひじ・肩にある羽の束(たたむと重なって閉じる)"""
    S_, E, W, H = map(A3, (S_, E, W, H)); J = [H, W, E, S_]; up = nz(up); bk = nz(np.cross((1, 0, 0), up)); ot = np.cross(up, bk); D_ = lambda a: ot*np.cos(np.radians(a))+bk*np.sin(np.radians(a))
    if 'waL' not in b.ix:
        b.pair('wa', par, S_, E, r*2); b.pair('wb', 'wa', E, W, r*2); b.pair('wc', 'wb', W, H, r*2)
        for k, p, i in (('wd', 'wc', 0), ('we', 'wb', 1), ('wf', 'wa', 2), ('wg', 'wa', 3)): b.pair(k, p, J[i], J[i]+D_(ang[i])*L[i], r)
    fr = ['wd', 'we', 'wf', 'wg']; N = sum(n); tint = tint or (lambda t, k, i: 1.06-.16*(i % 2)-.10*np.abs(k))
    Q = [i/n[0] for i in range(n[0])]+[1+i/n[1] for i in range(n[1])]+[2+i/max(n[2]-1, 1) for i in range(n[2])]
    def feather(q, i, l, wd, lift, sl, tn, ink_, sg):
        j = min(int(q), 2); f = q-j; p = J[j]*(1-f)+J[j+1]*f; a = ang[j]*(1-f)+ang[j+1]*f; d = D_(a); C = np.stack([p+d*l*t-up*camber*l*t*t+up*lift for t in np.linspace(0, 1, sg)]); W_ = {fr[j]: 1-f, fr[j+1]: f}; wv = np.interp(np.linspace(0, 1, sg), *(prof or ((0, .25, .7, .9, 1), (.45, .92, 1.0, .72, .10))))*wd
        for sx, k in ((1, 'L'), (-1, 'R')):
            if skip and skip(i, sx, sl == slot): continue
            M__ = A3([sx, 1, 1]); wt = {x+k: y for x, y in W_.items() if y > .01}; b.card(C*M__, wv, (up+D_(a+90)*.16)*M__, [wt]*sg, sl, surf, tone=tn, tone2=tn*.84, ridge=.16, gloss=gloss, ao=ao, tint=lambda t, kk, i=i: (lambda d, q: np.clip(d*(1-.90*q) if inkv is None else mix(d, q, inkv), .05, 1.6))(tint(t, kk, i), ss(ink_-.07, ink_+.10, t+.10*np.sin(kk*2.2+i*1.9)+.05*np.sin(i*2.7))))
    for i, q in enumerate(Q): l = np.interp(q, (0, 1, 2, 3), L)*(1+jag_*np.sin(i*2.39)); feather(q, i, l, w*np.interp(q, (0, 1, 3), (.86, 1, 1.05)), -.0035*i*(L[0]/.8), slot, tone, ink, seg)
    if cov:
        m = max(5, int(N*.62))
        for i in range(m): q = .12+2.80*i/(m-1); l = np.interp(q, (0, 1, 2, 3), L)*cov[0]*(1+.12*np.sin(i*1.7)); feather(q, i+3, l, w*1.12*cov[1], .012*(L[0]/.8), cslot, atone, 9, 4)
    for m, kl, kw, lf, sl, tn, sg in rows:      # 上に重ねる短い羽の列 (枚数, 長さ, 幅, 浮き, 色, 明るさ, 区切り)
        for i in range(m): q = .02+2.94*i/(m-1); feather(q, i+3, np.interp(q, (0, 1, 2, 3), L)*kl*(1+.12*np.sin(i*1.7)), w*kw, lf*(L[0]/.8), sl, tn, 9, sg)
    b.add(pipe([S_-(E-S_)*.12, S_*.5+E*.5, E, E*.5+W*.5+up*r*.2, W, W*.35+H*.65, H+(H-W)*.10], [r*1.75, r*1.6, r*1.3, r*1.12, r*1.15, r*.80, r*.25], .72, up).mir(), tris*2, cslot, asurf, ['wa', 'wb', 'wc'], tone=atone, step=r*.46, tint=lambda v, n_: 1.05-.25*noise(v, 14, 5), name=('arm'+name) if name else None)
def birdleg(b, hp_, kn_, an, ba, to_, r, slot='trim', surf='scale', toes=(28, -6, -40), L=.11, tone=.5, claw=INK, tris=260, tint=None, back=.7, spur=False):
    """鳥の脚(すねから下)。骨 ha もも hb すね hc 甲 hd 指"""
    P = list(map(A3, (hp_, kn_, an, ba, to_))); b.limb('h', 'root', P, [r*3, r*1.6, r, r]); f = P[3]; T = [([P[1]*.55+P[2]*.45, P[2]], [r*1.15, r], None, None, 3), ([P[2], P[2]*.5+f*.5, f+A3((0, .012, 0))], [r*1.12, r*.95, r*1.05])]; C = []
    for a in toes: d = A3((np.sin(np.radians(a)), 0, np.cos(np.radians(a)))); T.append(([f+A3((0, .012, 0)), f+d*L*.5+A3((0, r*.55, 0)), f+d*L+A3((0, r*.12-f[1]+r*.6, 0))], [r*.95, r*.72, r*.66])); C.append(([f+d*L*.97+A3((0, r*.9-f[1], 0)), f+d*(L*1.22)+A3((0, r*1.25-f[1], 0)), f+d*(L*1.45)+A3((0, -f[1]+.004, 0))], [r*.62, r*.46, .002]))
    d = A3((.10, 0, -1)); T.append(([f+A3((0, .014, 0)), f+d*L*.40*back/.7+A3((0, r*.4-f[1]*.4, 0))], [r*.9, r*.6], None, None, 3)); C.append(([f+d*L*.38*back/.7+A3((0, r*.4-f[1]*.4, 0)), f+d*L*.85*back/.7+A3((0, .004-f[1], 0))], [r*.55, .002], None, None, 3)); spur and C.append(([P[2]*.45+f*.55+A3((0, 0, -r*.6)), P[2]*.55+f*.45+A3((0, r*.4, -r*3.2))], [r*.7, .002], None, None, 3))
    b.add(pipes(T, r*.35).mir(), tris, slot, surf, ['hb', 'hc', 'hd'], tone=tone, step=r*.50, tint=tint, gloss=.35, name='shin'); b.add(pipes(C, 0).mir(), 40+20*len(C), None if claw else 'leather', 'bone', ['hc', 'hd'], col=claw, step=r*.40, gloss=.7, it=0)

@beast('harpy')
def harpy():
    """歌をなくした鳥の役者。割れた白い面をつけ、紙のひだえりを巻く。面のあごは人形のようにかたりと開く"""
    BS = '#b8657c'; b = Bst('harpy', 1.0, dict(main=BS, sub='#f0dcc6', trim='#d99a45', hair='#6d4a86', skin='#c23f4c', leather=INK, metal='#c8a45c', glow='#fff0b8')); CR = to(BS, '#f0dcc6')
    b.bone('root', None, (0, .86, -.09), (0, .98, -.06), .13); b.bone('s1', 'root', (0, .98, -.055), (0, 1.10, -.02), .13); b.bone('chest', 's1', (0, 1.10, -.02), (0, 1.27, .02), .15); b.bone('n1', 'chest', (0, 1.31, .02), (0, 1.42, .06), .07); b.bone('head', 'n1', (0, 1.43, .065), (0, 1.60, .10), .11); b.bone('jaw', 'head', (0, 1.462, .100), (0, 1.40, .205), .04); b.pair('eye', 'head', (.041, 1.530, .172)); b.chain('t', 'root', [(0, .86, -.17), (0, .68, -.33), (0, .42, -.52)], .08); b.chain('pl', 'head', [(.070, 1.590, .02), (.135, 1.520, -.13), (.175, 1.350, -.27), (.180, 1.120, -.36)], .03, pair=True)
    # 体: 胸はクリーム色の羽、腰から下は房
    g = np.random.default_rng(3); tf = [tuft((np.sin(a)*.118*k, y, np.cos(a)*.112*k+z0), (np.sin(a)*.62, -1, np.cos(a)*.62), (np.sin(a), 0, np.cos(a)), l, .040, -.10, .55, .06) for y, z0, k, l, m, o in ((1.20, .015, 1.06, .13, 9, 0), (1.09, -.01, 1.08, .13, 9, .35), (.97, -.045, .98, .13, 8, 0)) for a in np.linspace(-2.7, 2.7, m)+o]
    bd = U(.05, ell((0, .935, -.06), (.120, .150, .118)), ell((0, 1.150, .012), (.142, .165, .128)), pipe([(0, 1.22, .005), (0, 1.33, .025), (0, 1.43, .06)], [.092, .062, .060]), cap((.05, 1.265, -.02), (.150, 1.255, -.03), .062, .055).mir()); th = U(.022, pipe([(.070, .895, -.05), (.112, .75, .045), (.114, .60, .005)], [.092, .092, .046]).mir(), pipes([tuft((.112+np.sin(a)*.050, .665, .015+np.cos(a)*.050), (np.sin(a)*.35, -1, np.cos(a)*.35-.2), (np.sin(a), 0, np.cos(a)), .13, .036, 0, .6, .05) for a in np.linspace(0, 5.3, 6)], .012).mir())
    cm = lambda v, n: ss(.02, .10, v[:, 2]-(-.02)+.03*(noise(v, 20, 5)-.5))*ss(.115, .055, np.abs(v[:, 0])+.05*(noise(v, 18, 9)-.5))*ss(.84, .93, v[:, 1])
    b.add(U(.018, bd, pipes(tf, .008)), 1050, 'main', 'fur', ['root', 's1', 'chest', 'n1'], step=.0165, name='body', tint=lambda v, n: np.clip(mix(1.08-.32*noise(v*[1, .5, 1], 20, 3, 2)-.16*ss(.0, -.6, n[:, 1]), cm(v, n), CR), .1, 2)); b.add(th, 420, 'main', 'fur', ['root', 'ha', 'hb'], step=.0165, tint=lambda v, n: np.clip(1.06-.30*noise(v*[1, .5, 1], 20, 3, 2)-.35*ss(.66, .55, v[:, 1]), .2, 1.3))
    birdleg(b, (.085, .84, -.06), (.112, .66, .065), (.110, .345, -.075), (.110, .070, -.005), (.112, .025, .13), .0215, L=.115, tint=lambda v, n: np.clip(1.05-.86*ss(.115, .045, v[:, 1]+.05*(noise(v, 22, 2)-.5)), .12, 1.2))
    # 紙のひだえり
    nu = 34; P = np.zeros((3, nu+1, 3)); a = np.linspace(0, 2*np.pi, nu+1); zg = np.where(np.arange(nu+1) % 2, 1, -1.)
    for j, (r, h, y) in enumerate(((.062, .010, 1.345), (.118, .021, 1.352), (.172, .030, 1.338))): P[j] = np.stack([np.sin(a)*r*1.05, y+zg*h-.018*np.cos(a)*(r/.17), .030+np.cos(a)*r], 1)
    b.sheet(P, [{'chest': .45, 'n1': .55}]*((nu+1)*3), 'sub', surf='paper', tone=.60, tone2=.50, th=.0022, gloss=.08, name='ruff', tint=lambda u, v, V: np.clip(1.12-.24*(np.round(u*nu) % 2 == 0)-.75*ss(.90, 1.06, v+.10*np.sin(u*41)), .15, 1.3))
    # 面(白塗り、左の額から目へひび、右ほおに墨のなみだ)
    fc = lambda e: U(.045, ell((0, 1.542, .100), (.098+e, .102+e, .088+e)), ell((0, 1.452, .118), (.066+e, .090+e, .066+e))); nose = pipe([(0, 1.548, .188), (0, 1.505, .204), (0, 1.492, .199)], [.0075, .0125, .010], None, None, 7); brow = pipe([(.016, 1.560, .184), (.045, 1.574, .176), (.078, 1.562, .150)], [.007, .010, .006]).mir()
    ho = ell((.041, 1.527, .19), (.0265, .0125, .05), rotm((0, 0, 1), 12)).mir(); sh = D(.004, U(.012, fc(0), nose, brow), fc(-.012)); sh = I(.006, sh, S(lambda p: .088-p[:, 2])); mo = lambda p: np.maximum(p[:, 1]-1.4535, np.abs(p[:, 0])-.044); top = D(.0035, sh, ho, S(lambda p: mo(p)-.0025)); chin = I(.0035, sh, S(mo))
    lip = lambda v: ss(.030, .022, np.abs(v[:, 0]))*ss(1.436, 1.442, v[:, 1])*ss(1.4685, 1.4625, v[:, 1]+.22*np.abs(v[:, 0])-.10*np.abs(np.abs(v[:, 0])-.012))*ss(.15, .16, v[:, 2])
    mk = lambda v, n: np.clip(mix(1.04-.10*noise(v, 24, 2, 2)-.30*ss(.10, .080, v[:, 2]), lip(v), A3([.62, .11, .13])*1.1), .05, 1.2)
    b.add(top, 640, None, 'plaster', rigid='head', col='#f1e9dc', step=.0066, name='mask', gloss=.55, tint=mk, sn=.0035); b.add(chin, 120, None, 'plaster', rigid='jaw', col='#f1e9dc', step=.0060, name='chin', gloss=.55, tint=mk, sn=.0035)
    b.add(U(.01, ell((0, 1.530, .060), (.088, .104, .082)), ell((0, 1.455, .085), (.052, .055, .060))), 170, 'leather', 'fur', rigid='head', tone=.7, step=.016)
    for sx in (-1, 1): b.eye('eyeL' if sx > 0 else 'eyeR', (sx*.0405, 1.5265, .1600), .0150, nz((sx*.22, 0, 1)), (0, 1, 0), ((1.0, 'glow', .9),), 9, .3, hi=False)
    ms = dict(gloss=.35, lift=.0025); b.stroke('mask', [(-.030, 1.645, .10), (-.044, 1.612, .16), (-.028, 1.590, .18), (-.048, 1.560, .18), (-.040, 1.545, .19)], (.0012, .0032, .0024, .0022, .0008), 'leather', m=12, **ms); b.stroke('mask', [(-.044, 1.612, .16), (-.070, 1.600, .15)], (.0020, .0004), 'leather', m=5, **ms); b.stroke('mask', [(.044, 1.511, .19), (.047, 1.490, .19), (.047, 1.466, .185)], (.0012, .0036, .0062), 'leather', m=8, **ms); b.dots('mask', [(.047, 1.458, .185)], .0085, 'leather', lift=.0028, n=9, gloss=.35)
    for sx in (-1, 1): b.stroke('mask', [(sx*.018, 1.5215, .19), (sx*.040, 1.5455, .19), (sx*.066, 1.5405, .18), (sx*.086, 1.5520, .165)], (.0008, .0036, .0034, .0008), 'leather', m=12, **ms)
    b.glyph('mask', (0, 1.603, .185), (1, 0, 0), (0, 1, -.25), .036, 3, 'skin', 0, w=.10, lift=.0028)
    # 髪がわりの長い羽根(額から後ろへ、左右の房)
    def plume(C, w, W, i, sl='hair', tn=.52, ink=.72): b.card(C, np.interp(np.linspace(0, 1, len(C)), (0, .3, .75, 1), (.35, .95, 1, .08))*w, nz((C[0]-A3((0, 1.52, .04)))*[1, 1, .4]), W, sl, 'paper', tone=tn, tone2=tn*.8, ridge=.18, tint=lambda t, k: np.clip((1.12-.16*np.abs(k))*(1-.88*ss(ink-.06, ink+.10, t+.10*np.sin(k*2+i))), .06, 1.3))
    for i, (x, l, up, b_) in enumerate(((0, .30, .95, -.9), (.034, .27, .75, -1), (-.034, .27, .75, -1), (.062, .22, .52, -1), (-.062, .22, .52, -1))): p = A3((x, 1.622, .085)); d = nz((x*5, up, b_*.8)); C = np.stack([p+d*l*t+A3((x*1.2*t*t, -.16*t*t, -.05*t*t)) for t in np.linspace(0, 1, 6)]); plume(C, .034, ['head']*6, i, 'hair' if i % 2 == 0 else 'main')
    for sx, k in ((1, 'L'), (-1, 'R')):
        for i, (ox, oy, oz, l) in enumerate(((0, 0, 0, 1), (.016, -.030, .030, .82), (-.022, .022, -.02, .90), (-.020, -.045, -.020, .72))):
            Q = [(.072, 1.585, .035), (.112, 1.560, -.050), (.142, 1.500, -.150), (.172, 1.385, -.250), (.186, 1.240, -.320), (.182, 1.090, -.370)]; C = np.stack([A3(q)*[sx, 1, 1]+A3((ox*sx, oy, oz))*(.5+.5*t) for t, q in zip(np.linspace(0, 1, 6), spl(np.array(Q)[:, :], 6))]); C = C[0]+(C-C[0])*l; b.card(C, np.array([.012, .030, .036, .036, .026, .003]), (sx*1, .25, .1), [{'head': 1}, {'pl1'+k: 1}, {'pl1'+k: .5, 'pl2'+k: .5}, {'pl2'+k: 1}, {'pl2'+k: .3, 'pl3'+k: .7}, {'pl3'+k: 1}], 'hair' if i != 1 else 'main', 'paper', tone=.54-.04*(i % 2), tone2=.42, ridge=.18, tint=lambda t, kk, i=i: np.clip((1.12-.16*np.abs(kk))*(1-.88*ss(.70, .88, t+.08*np.sin(kk*2+i))), .06, 1.3))
    # 尾羽
    for i, a in enumerate((-34, -17, 0, 17, 34, -9, 9)): s_, c_ = np.sin(np.radians(a)), np.cos(np.radians(a)); l = (.60 if i < 5 else .42)*(1-.10*abs(a)/34); C = np.stack([A3((s_*.03, .885-.003*i, -.145))+A3((s_, -c_*.80, -c_*.62))*l*t+A3((0, .10*t*t, -.02*t*t)) for t in np.linspace(0, 1, 6)]); b.card(C, np.array([.014, .034, .048, .052, .042, .004])*(1 if i < 5 else .9), (0, .62, -.80), [{'root': 1}, {'t1': 1}, {'t1': .7, 't2': .3}, {'t1': .3, 't2': .7}, {'t2': 1}, {'t2': 1}], 'hair' if i < 5 else 'main', 'paper', tone=.52, tone2=.44, ridge=.16, tint=lambda t, k, i=i: np.clip((1.10-.14*np.abs(k)-.10*(i % 2))*(1-.88*ss(.70, .86, t+.10*np.sin(k*2+i*2))), .06, 1.3))
    fwing(b, 'chest', (.130, 1.255, -.035), (.47, 1.370, -.130), (.89, 1.455, .015), (1.17, 1.430, -.060), (.84, .66, .50, .40), .062, up=(0, 1, 0))
    b.pt('head', 'head', (0, 1.53, .10)); b.pt('chest', 'chest', (0, 1.2, .1)); b.pt('center', 'chest', (0, 1.1, 0)); b.pt('mouth', 'head', (0, 1.455, .20)); b.pt('tip', 'wcL', (1.17, 1.43, -.06)); return b

@beast('crow')
def crow():
    """差し出し人をなくした手紙をくわえ歩いた大がらす。首から、封を切られない手紙をさげている"""
    BS = '#3b3d55'; b = Bst('crow', 1.0, dict(main=BS, sub='#6a6780', trim='#c9b98f', hair='#33344a', skin='#9c3540', leather=INK, metal='#b89a55', glow='#ffe6a0')); DK = to(BS, INK)
    b.bone('root', None, (0, .62, -.16), (0, .64, -.02), .13); b.bone('s1', 'root', (0, .64, -.02), (0, .68, .12), .14); b.bone('chest', 's1', (0, .68, .10), (0, .74, .24), .15); b.chain('n', 'chest', [(0, .75, .22), (0, .85, .30), (0, .93, .345)], .10); b.bone('head', 'n2', (0, .93, .345), (0, .96, .48), .10); b.bone('jaw', 'head', (0, .915, .415), (0, .86, .68), .04); b.pair('eye', 'head', (.070, .965, .425)); b.chain('t', 'root', [(0, .635, -.33), (0, .60, -.58), (0, .56, -.92)], .10); b.chain('ev', 'chest', [(0, .700, .335), (0, .600, .365), (0, .440, .370)], .03)
    tf = [tuft((np.sin(a)*rx, y0+np.cos(a)*ry, z), (np.sin(a)*.42, np.cos(a)*.35-dn, -1), (np.sin(a), np.cos(a), 0), l, .050, .05, .5, .05) for z, y0, rx, ry, l, m, o, dn in ((.26, .80, .085, .085, .17, 8, 0, .5), (.15, .73, .120, .115, .19, 10, .3, .45), (.02, .67, .130, .120, .20, 10, 0, .35), (-.12, .64, .110, .100, .21, 8, .4, .2)) for a in np.arange(m)*2*np.pi/m+o]
    th_ = [tuft((x, .70, .30-.02*abs(x)*10), (x*2, -1, .25), (0, 0, 1), l, .036, .10, .5, .05) for x, l in ((0, .20), (.045, .17), (-.045, .17), (.085, .13), (-.085, .13))]
    bd = U(.05, ell((0, .690, .10), (.138, .135, .190)), ell((0, .640, -.10), (.108, .105, .200)), pipe([(0, .72, .14), (0, .84, .27), (0, .935, .35)], [.120, .092, .082]), cap((.05, .745, .09), (.125, .735, .08), .062, .052).mir()); hd = U(.03, ell((0, .958, .365), (.082, .080, .102)), ell((.045, .993, .415), (.036, .020, .050), rotm((0, 0, 1), -18)).mir())
    ln = lambda v, n: np.clip((1.10-.42*noise(v*[1, 1, .5], 18, 3, 2))[:, None]*(1+.55*ss(.25, .9, n[:, 1])[:, None]*A3([[.8, .95, 1.5]])), .12, 2.0)
    b.add(U(.016, bd, hd, pipes(tf+th_, .006)), 1300, 'main', 'fur', ['root', 's1', 'chest', 'n*', 'head'], step=.0165, name='body', tint=ln, gloss=.45); b.add(U(.02, pipe([(.062, .62, -.07), (.096, .50, .015), (.100, .38, -.02)], [.076, .066, .030]).mir(), pipes([tuft((.098+np.sin(a)*.035, .43, -.005+np.cos(a)*.035), (np.sin(a)*.35, -1, np.cos(a)*.3-.2), (np.sin(a), 0, np.cos(a)), .11, .030, 0, .6, .05) for a in np.linspace(0, 5.0, 5)], .01).mir()), 300, 'main', 'fur', ['root', 'ha', 'hb'], step=.0165, tint=ln, gloss=.4)
    birdleg(b, (.080, .58, -.07), (.098, .47, .020), (.100, .235, -.075), (.100, .055, -.015), (.100, .02, .09), .0165, L=.095, tone=.34, tint=lambda v, n: np.clip(1.0-.80*ss(.12, .05, v[:, 1]), .15, 1.2), tris=240)
    # くちばし(骨色。先は墨つぼに漬けたように黒い)
    bk = pipe([(0, .952, .415), (0, .948, .50), (0, .922, .60), (0, .862, .700)], [.058, .050, .038, .004], .88, (1, 0, 0)); cut = lambda p: p[:, 1]-(.918-.20*np.maximum(p[:, 2]-.55, 0)); bt = lambda v, n: np.clip((1.04-.20*noise(v, 20, 4))*(1-.88*ss(.60, .665, v[:, 2]+.05*(noise(v, 26, 2)-.5))), .08, 1.2)
    b.add(I(.005, bk, S(lambda p: -cut(p))), 210, 'trim', 'bone', rigid='head', step=.0105, tint=bt, gloss=.6, name='beak'); b.add(pipe([(0, .908, .41), (0, .899, .50), (0, .882, .59), (0, .855, .655)], [.042, .034, .023, .003], .70, (0, 1, 0)), 130, 'trim', 'bone', rigid='jaw', step=.0105, tint=bt, gloss=.6, tone=.44); b.add(cap((0, .918, .43), (0, .905, .56), .026, .010, .35, (0, 1, 0)), 40, 'skin', 'none', rigid='jaw', step=.012, tone=.4)
    for sx in (-1, 1): d = nz((sx*.80, .10, .50)); b.eye('eyeL' if sx > 0 else 'eyeR', (sx*.0725, .9630, .4210), .0230, d, (0, 1, 0), ((1.0, INK, 0), (.78, 'glow', 1.0), (.30, INK, 0)), 11, .5, (1.0, .86), hi=False)
    # 手紙と封ろう
    ca = np.linspace(0, 2*np.pi, 13)[:-1]; ck = [(np.sin(a)*.118, .775+.075*-np.cos(a), .235+.100*np.cos(a)*.95) for a in ca]; b.add(pipes([(ck+[ck[0]], [.0085]*13, None, None, 37)]), 170, 'metal', 'leather', ['chest', 'n1'], tone=.48, step=.0095, name='cord'); P = np.array([[(x, y, .372+.010*np.sin(x*18)+.004*(j % 2)) for x in np.linspace(-.105, .105, 4)] for j, y in enumerate(np.linspace(.665, .505, 3))]); b.sheet(P, ['ev1']*4+['ev1']*4+['ev2']*4, 'trim', surf='paper', tone=.62, tone2=.55, th=.006, name='let', tint=lambda u, v, V: np.clip(1.08-.25*noise(V, 24, 3)-.65*ss(.92, 1.05, v+.08*np.sin(u*9)), .2, 1.2))
    kp = 'let+' if True else 'let'; [b.stroke(o, q, .0042, 'leather', m=7, lift=.0035) for o in ('let+', 'let') for q in ([(-.10, .662, .39), (0, .580, .39), (.10, .662, .39)],)]; b.add(rough(cyl((0, .582, .366), (0, .582, .396), .030), .003, 40, 2), 70, 'skin', 'none', rigid='ev2', step=.0085, gloss=.75, tone=.62)
    for i, (y, l) in enumerate(((.548, .10), (.531, .07))): b.stroke('let+', [(-.085, y, .39), (-.085+l*.5, y+.003, .39), (-.085+l, y, .39)], .0030, 'leather', m=5, lift=.0035); b.stroke('let', [(-.085, y, .39), (-.085+l*.5, y+.003, .39), (-.085+l, y, .39)], .0030, 'leather', m=5, lift=.0035)
    b.add(pipes([([(sx*.040, .706, .328), (sx*.030, .69, .352), (0, .664, .372)], [.007, .006, .005]) for sx in (-1, 1)]), 50, 'metal', 'leather', ['chest', 'ev1'], tone=.40, step=.009)
    # 尾羽(くさび形)
    for i, a in enumerate((-30, -18, -7, 7, 18, 30)): s_, c_ = np.sin(np.radians(a)), np.cos(np.radians(a)); l = .66*(1-.22*abs(a)/30); C = np.stack([A3((s_*.05, .640-.004*(i % 3), -.27))+A3((s_, -.10, -c_))*l*t for t in np.linspace(0, 1, 6)]); b.card(C, np.array([.022, .044, .056, .056, .042, .004]), (0, 1, 0), [{'root': 1}, {'t1': 1}, {'t1': .7, 't2': .3}, {'t1': .3, 't2': .7}, {'t2': 1}, {'t2': 1}], 'hair', 'paper', tone=.54, tone2=.46, ridge=.16, gloss=.4, tint=lambda t, k, i=i: np.clip((1.12-.14*np.abs(k)-.12*(i % 2))*(1-.70*ss(.62, .85, t+.12*np.sin(k*2+i*2))), .08, 1.3))
    fwing(b, 'chest', (.115, .745, .09), (.42, .815, .000), (.82, .870, .130), (1.12, .850, .050), (.90, .74, .60, .48), .070, slot='hair', cslot='main', jag_=.13, ink=.58, gloss=.4, tint=lambda t, k, i: 1.14-.16*(i % 2)-.12*np.abs(k), r=.032)
    b.pt('head', 'head', (0, .96, .40)); b.pt('chest', 'chest', (0, .72, .2)); b.pt('center', 'chest', (0, .69, .05)); b.pt('mouth', 'head', (0, .90, .66)); b.pt('tip', 'head', (0, .87, .69)); return b

@beast('cocka')
def cocka():
    """石にする鶏。とさかは固まりかけた封ろう、脚とくちばしはもう石。蛇の尾が、かわりに見張っている"""
    BS = '#c78f3f'; b = Bst('cocka', 1.0, dict(main=BS, sub='#efe0b8', trim='#a9a59b', hair='#3f7468', skin='#c2392f', leather=INK, metal='#c9a24a', glow='#fff2a0'), tex=.8); CR, GR, DK, ST = to(BS, '#f2e6c4'), to(BS, '#3f7468'), to(BS, INK), to(BS, '#a5a196')
    b.bone('root', None, (0, .86, -.12), (0, .90, .04), .18); b.bone('s1', 'root', (0, .90, .03), (0, .96, .16), .19); b.bone('chest', 's1', (0, .97, .15), (0, 1.08, .26), .19); b.chain('n', 'chest', [(0, 1.10, .24), (0, 1.27, .285), (0, 1.43, .295)], .12); b.bone('head', 'n2', (0, 1.43, .295), (0, 1.50, .42), .10); b.bone('jaw', 'head', (0, 1.435, .370), (0, 1.385, .54), .04); b.pair('eye', 'head', (.075, 1.500, .375)); b.pair('wt', 'head', (.022, 1.395, .400), (.030, 1.255, .410), .03); b.bone('cb', 'head', (0, 1.55, .33), (0, 1.75, .28), .05)
    TP = [(0, .95, -.34), (0, 1.13, -.56), (0, 1.10, -.86), (0, .88, -1.08), (0, .68, -1.33), (0, .62, -1.63), (0, .74, -1.90)]; b.chain('t', 'root', TP, [.10, .09, .075, .065, .055, .045]); b.chain('sk', 'root', [(0, 1.04, -.30), (0, 1.36, -.55), (0, 1.38, -.86), (0, 1.12, -1.04)], .09)
    tf = [tuft((np.sin(a)*rx, y+np.cos(a)*.02, z0+np.cos(a)*rz), (np.sin(a)*.45, -1, np.cos(a)*.45), (np.sin(a), 0, np.cos(a)), l, .050, -.08, .5, .05) for y, z0, rx, rz, l, m, o in ((1.40, .29, .085, .080, .20, 8, 0), (1.29, .28, .110, .098, .22, 9, .35), (1.17, .25, .140, .120, .23, 10, 0), (1.05, .20, .175, .150, .22, 11, .3)) for a in np.arange(m)*2*np.pi/m+o]
    bt_ = [tuft((np.sin(a)*rx, y0+np.cos(a)*ry, z), (np.sin(a)*.40, np.cos(a)*.3-.25, -1), (np.sin(a), np.cos(a), 0), .20, .056, .05, .5, .05) for z, y0, rx, ry, m, o in ((.06, .92, .175, .185, 9, 0), (-.10, .90, .165, .175, 9, .35), (-.24, .92, .125, .130, 7, 0)) for a in np.arange(m)*2*np.pi/m+o if np.cos(a) > -.75]
    bd = U(.07, ell((0, .945, .10), (.185, .195, .200)), ell((0, .890, -.12), (.165, .165, .200)), ell((0, .985, -.28), (.09, .10, .10)), pipe([(0, 1.02, .17), (0, 1.20, .265), (0, 1.36, .295), (0, 1.47, .315)], [.150, .118, .092, .080])); hd = U(.03, ell((0, 1.488, .330), (.082, .085, .098)))
    nk = lambda v: ss(1.02, 1.12, v[:, 1]+.10*(noise(v*[1, .4, 1], 14, 6)-.5)); st = lambda v: ss(.62, .76, noise(v, 6, 12, 2))*ss(1.05, .9, v[:, 1])
    ct = lambda v, n: np.clip(mix(mix(mix(1.10-.36*noise(v*[1, .5, 1], 17, 3, 2)-.18*ss(-.1, -.7, n[:, 1]), .85*nk(v), CR*(1.05-.22*noise(v*[1, .4, 1], 22, 8)[:, None])), ss(.93, .80, v[:, 1]+.08*(noise(v, 12, 2)-.5))*.75, GR), st(v), ST), .08, 2)
    b.add(U(.016, bd, hd, pipes(tf+bt_, .006)), 1500, 'main', 'fur', ['root', 's1', 'chest', 'n*', 'head'], step=.020, name='body', tint=ct); b.add(U(.02, pipe([(.105, .85, -.03), (.150, .68, .075), (.152, .50, .0)], [.120, .112, .046]).mir(), pipes([tuft((.150+np.sin(a)*.060, .585, .035+np.cos(a)*.060), (np.sin(a)*.35, -1, np.cos(a)*.35-.2), (np.sin(a), 0, np.cos(a)), .16, .046, 0, .6, .05) for a in np.linspace(0, 5.3, 6)], .012).mir()), 380, 'hair', 'fur', ['root', 'ha', 'hb'], step=.020, tint=lambda v, n: 1.08-.34*noise(v*[1, .5, 1], 17, 3, 2))
    birdleg(b, (.115, .80, -.04), (.152, .61, .085), (.150, .305, -.095), (.152, .080, -.015), (.153, .03, .16), .0310, surf='stone', L=.165, spur=True, tris=420, tint=lambda v, n: np.clip(1.10-.35*noise(v, 12, 3, 2)-.55*ss(.10, .03, v[:, 1]), .2, 1.3), claw='#2b2933')
    # くちばし(石)・とさか・肉だれ(封ろう)
    bk = pipe([(0, 1.484, .390), (0, 1.480, .455), (0, 1.452, .525), (0, 1.395, .565)], [.050, .043, .030, .004], .85, (1, 0, 0)); cut = lambda p: p[:, 1]-(1.452-.35*np.maximum(p[:, 2]-.47, 0)); b.add(I(.004, bk, S(lambda p: -cut(p))), 170, 'trim', 'stone', rigid='head', step=.0105, gloss=.35, tone=.58); b.add(pipe([(0, 1.438, .38), (0, 1.428, .455), (0, 1.398, .515)], [.036, .028, .003], .72, (0, 1, 0)), 100, 'trim', 'stone', rigid='jaw', step=.0105, gloss=.35, tone=.50); b.add(cap((0, 1.446, .40), (0, 1.434, .47), .020, .008, .4, (0, 1, 0)), 30, 'skin', 'none', rigid='jaw', step=.011, tone=.36)
    cm = pipes([([(0, 1.545, .405-.055*i), (0, 1.60+.015*i, .400-.060*i), (0, 1.60+h, .385-.075*i)], [.034, .036, .012 if i % 2 else .016], .55, (1, 0, 0)) for i, h in enumerate((.055, .115, .150, .115, .050))]+[([(sx*.030, 1.53, .34+z), (sx*.052, 1.49, .33+z), (sx*.054, 1.46-d, .33+z)], [.018, .013, .011], .6, (1, 0, 0)) for sx in (-1, 1) for z, d in ((-.03, .02), (.0, .05))], .03); b.add(cm, 420, 'skin', 'none', rigid='cb', step=.0115, gloss=.85, tone=.55, name='comb'); b.glyph('comb', (.04, 1.655, .325), (0, 0, -1), (0, 1, 0), .075, 7, 'leather', 0, w=.12, lift=.006); b.glyph('comb', (-.04, 1.655, .325), (0, 0, 1), (0, 1, 0), .075, 7, 'leather', 0, w=.12, lift=.006)
    b.add(pipe([(.020, 1.415, .400), (.026, 1.345, .415), (.030, 1.275, .412), (.030, 1.235, .408)], [.016, .026, .030, .010], .55, (1, 0, 0)).mir(), 150, 'skin', 'none', ['wt'], step=.0115, gloss=.85, tone=.55)
    for sx in (-1, 1): d = nz((sx*.86, .04, .45)); b.eye('eyeL' if sx > 0 else 'eyeR', (sx*.0735, 1.4970, .3700), .0300, d, (0, 1, 0), ((1.0, 'skin', 0), (.80, INK, 0), (.70, 'glow', 1.0), (.26, INK, 0)), 12, .5, hi=False)
    # 蛇の尾: うろこ、先は墨のしずく
    C = spl(np.array(TP), 22); q = np.linspace(0, 1, 22); R = np.interp(q, (0, .12, .4, .75, .92, 1), (.105, .095, .070, .046, .034, .006)); k = lambda i: (np.clip(q[i]*6-.5, -1, 5)); Wt = []
    for i in range(22): j = int(np.floor(k(i))); f = float(k(i)-j); f = f*f*(3-2*f); Wt.append({('t%d' % (j+1) if j >= 0 else 'root'): 1-f, 't%d' % (j+2): f} if j < 5 else {'t6': 1})
    b.tube(C, R, Wt, 9, 'hair', 'scale', tone=.5, gloss=.5, name='tail', cap=(False, True), tint=lambda v, n: np.clip((1.12-.22*noise(v, 9, 3))[:, None]*(1-.88*ss(-1.50, -1.72, v[:, 2])[:, None])+(ss(-.35, -.8, n[:, 1])*ss(-1.6, -1.4, v[:, 2]))[:, None]*.35, .06, 1.6)); [b.stroke('tail', [(x*s_, yy, z), (x*s_*.2, yy+.05, z-.02), (-x*s_, yy, z-.03)], .016, 'sub', m=6, lift=.006, tone=.45) for s_ in (1,) for x, yy, z in ((.06, 1.24, -.62), (.055, 1.21, -.80), (.05, 1.02, -1.00), (.045, .84, -1.20), (.04, .73, -1.42))]
    # 弓なりの尾羽
    for i, (x, l, h) in enumerate(((.0, 1.0, .02), (.045, .92, -.03), (-.045, .92, -.03), (.085, .78, -.10), (-.085, .78, -.10), (.025, .70, .06), (-.025, .70, .06))): Q = spl(np.array([(0, 1.02, -.28), (0, 1.32, -.44), (0, 1.47, -.70), (0, 1.32, -.98), (0, 1.02, -1.10)]), 7); C = np.stack([Q[0]+(p-Q[0])*l+A3((x*(1+2.2*t), h*t, 0)) for t, p in zip(np.linspace(0, 1, 7), Q)]); b.card(C, np.array([.020, .045, .056, .056, .050, .034, .003]), (np.sign(x)*1+.2*(x == 0), .35, .10), [{'root': 1}, {'sk1': 1}, {'sk1': .6, 'sk2': .4}, {'sk2': 1}, {'sk2': .5, 'sk3': .5}, {'sk3': 1}, {'sk3': 1}], 'hair', 'paper', tone=.56-.05*(i % 2), tone2=.46, ridge=.16, gloss=.4, tint=lambda t, k, i=i: np.clip((1.12-.16*np.abs(k))*(1-.88*ss(.70, .88, t+.10*np.sin(k*2+i*2))), .06, 1.3))
    fwing(b, 'chest', (.165, 1.045, .10), (.38, 1.090, -.04), (.60, 1.150, .060), (.77, 1.130, .010), (.46, .40, .32, .26), .050, n=(5, 4, 2), slot='hair', cslot='main', r=.030, cov=(.55, 1.0), tris=110, seg=4)
    b.pt('head', 'head', (0, 1.49, .36)); b.pt('chest', 'chest', (0, 1.05, .2)); b.pt('center', 'chest', (0, .95, .05)); b.pt('mouth', 'head', (0, 1.43, .55)); b.pt('tip', 'head', (0, 1.40, .57)); return b

# ================= 大きな四つ足 =================
def mwing(b, par, S_, E, W, tips, base, bb_, r=.05, slot='main', under='skin', surf='paper', nu=4, nv=5, sc=.16, sag=.10, tone=.52, tone2=.52, tint=None, tint2=None, th=.006, holes=(), claw=None, rag=.0, lines=0, lcol='#7d6a58', gl=(), arms='main', atone=.46, asurf='none', tris=300, gloss=.12, em2=0.0, sd=1, lw=.012, inner=None):
    """皮の翼(左右)。S_ 肩 E ひじ W 手首 tips 指の先(前から順) base 体につく点(肩がわ→腰がわ) bb_ そこの骨。骨 wa wb と指 wc wd …"""
    S_, E, W = map(A3, (S_, E, W)); tips = [A3(q) for q in tips]; base = [A3(q) for q in base]; nf = len(tips); K = 'cdefg'[:nf]; 'waL' in b.ix or (b.pair('wa', par, S_, E, r*2), b.pair('wb', 'wa', E, W, r*2), [b.pair('w'+k, 'wb', W, t, r) for k, t in zip(K, tips)])
    mid = lambda t: (W*.62+t*.38)+A3((0, r*.9, 0)); FT = [np.stack([W, W*.5+t*.5+A3((0, r*1.1, 0)), t]) for t in tips]; IC = np.stack([E, E*.45+base[-1]*.55+(inner if inner is not None else A3((np.sign(E[0])*r*1.5, 0, -r*2))), base[-1]]); tint = tint or (lambda u, t, V: np.clip(1.06-.34*noise(V, 5, 3, 2)-.70*ss(.74, 1.02, t), .10, 1.4)); tint2 = tint2 or (lambda u, t, V: np.clip(1.04-.22*noise(V, 6, 6)-.55*ss(.78, 1.0, t), .15, 1.3))
    for k, sx in (('L', 1), ('R', -1)):
        m = A3((sx, 1, 1)); L = [([S_*m-(E-S_)*m*.12, S_*m, (S_*.5+E*.5)*m+A3((0, r*.3, 0)), E*m], [r*1.5, r*1.7, r*1.35, r*1.15]), ([E*m, (E*.5+W*.5)*m+A3((0, r*.3, 0)), W*m], [r*1.15, r*.95, r*.95])]+[([p*m for p in f], [r*.78, r*.48, r*.09], None, None, 7) for f in FT]
        if claw: L.append(([W*m, (W+nz(claw)*r*2.2)*m, (W+nz(claw)*r*4.6+A3((0, r*.6, 0)))*m], [r*.8, r*.5, r*.06], None, None, 7))
        b.add(pipes(L, r*.5), tris, arms, asurf, [par, 'wa'+k, 'wb'+k]+['w'+c+k for c in K], step=r*.50, power=7, it=3, tone=atone, gloss=.3, tint=lambda v, n: np.clip(1.08-.25*noise(v, 6, 2), .3, 1.3), name='wbone'+k)
        def put(P, W_, nu_, name, rim=True, hole=None, tt=None):
            P = P*m; W_ = [{a: v/sum(q.values()) for a, v in q.items() if v > 1e-6} for q in W_]; nv_ = len(P)-1; c = np.cross(P[nv_, 0]-P[nv_//2, 0], P[nv_//2, -1]-P[nv_//2, 0]); fl_ = c[1] < 0; Q = P[:, ::-1] if fl_ else P; W_ = [W_[j*(nu_+1)+nu_-i] for j in range(nv_+1) for i in range(nu_+1)] if fl_ else W_; hh = (lambda j, i: hole(j, nu_-1-i)) if hole and fl_ else hole; b.sheet(Q, W_, slot, under, surf=surf, tone=tone, tone2=tone2, th=th, gloss=gloss, name=name, ao=1.0, rim=rim, hole=hh, tint=tint, tint2=tint2, em2=em2)
        wt = lambda a, b_, t: {a: 1-t, b_: t} if 0 < t < 1 else {a if t <= 0 else b_: 1}; g = np.random.default_rng(sd+(sx < 0))
        for f in range(nf-1):
            A, C = spl(FT[f], nv+1), spl(FT[f+1], nv+1); P = np.zeros((nv+1, nu+1, 3)); WW = []; jg = g.uniform(-1, 1, nu+1)*rag
            for j in range(nv+1):
                for i in range(nu+1): u, t = i/nu, j/nv; q = float(np.clip(t*(1-sc*4*u*(1-u)*t+(jg[i]*t**3 if 0 < i < nu else 0)), 0, 1)); h = q*nv; a = min(int(h), nv-1); w = h-a; P[j, i] = (A[a]*(1-w)+A[a+1]*w)*(1-u)+(C[a]*(1-w)+C[a+1]*w)*u+A3((0, -sag*4*u*(1-u)*t, 0)); WW.append(wt('w'+K[f]+k, 'w'+K[f+1]+k, u))
            hs = {(j, i) for f_, j, i in holes if f_ == f}; put(P, WW, nu, f'mp{f}{k}', hole=(lambda j, i, hs=hs: (j, i) in hs) if hs else None)
        A, C = spl(FT[-1], nv+1), spl(IC, nv+1); P = np.zeros((nv+1, nu+1, 3)); WW = []; lf = 'w'+K[-1]+k; jg = g.uniform(-1, 1, nu+1)*rag
        for j in range(nv+1):
            for i in range(nu+1): u, t = i/nu, j/nv; q = float(np.clip(t*(1-sc*.8*4*u*(1-u)*t+(jg[i]*t**3 if 0 < i < nu else 0)), 0, 1)); h = q*nv; a = min(int(h), nv-1); w = h-a; P[j, i] = (A[a]*(1-w)+A[a+1]*w)*(1-u)+(C[a]*(1-w)+C[a+1]*w)*u+A3((0, -sag*4*u*(1-u)*t, 0)); WW.append({lf: (1-u)*min(1, t*3), 'wb'+k: (1-u)*max(0, 1-t*3)+u*max(0, 1-t*2)*.5, 'wa'+k: u*(max(0, 1-t*2)*.5+min(t*2, 2-2*t)*.6), bb_: u*max(0, min(t*2, 1)-min(t*2, 2-2*t)*.6) if t > 0 else 0})
        hs = {(j, i) for f_, j, i in holes if f_ == nf-1}; put(P, WW, nu, f'mp{nf-1}{k}', hole=(lambda j, i: (j, i) in hs) if hs else None)
        C, G_ = spl(IC, 4), spl([S_]+base, 4); put(np.stack([np.stack([C[j]*(1-i/2)+G_[j]*(i/2) for i in range(3)]) for j in range(4)]), [{'wa'+k: (1-i/2)*(1-j/3)+i/2*(1-j/3)*.5, bb_: j/3*.9, par: i/2*(1-j/3)*.5+j/3*.1} for j in range(4) for i in range(3)], 2, 'mpi'+k, rim=False)
        put(np.stack([np.stack([(E*(1-u)+S_*u)*(1-t)+(W*(1-u)+S_*u+A3((0, .01, r*.8))*4*u*(1-u))*t for u in np.linspace(0, 1, 4)]) for t in (0, 1)]), [{'wb'+k: (1-u)*t, 'wa'+k: 1-(1-u)*t} for t in (0, 1) for u in np.linspace(0, 1, 4)], 3, 'mpf'+k)
        # 頁の字: かすれた行
        for f in range(nf):
            Aq, Cq = spl(FT[f], 40), spl(FT[f+1] if f < nf-1 else IC, 40)
            for q in range(lines):
                u = (q+.9)/(lines+.8); t = .26+g.uniform(0, .1); a = lambda t_: (Aq[int(t_*39)]*(1-u)+Cq[int(t_*39)]*u)*m-A3((0, sag*4*u*(1-u)*t_*.6, 0))
                while t < .78-.14*np.sin(np.pi*u):
                    l = g.uniform(.06, .17)
                    if g.random() > .16: b.stroke(f'mp{f}{k}', [a(t), a(min(t+l, .98))], [lw, lw*.65], None, col=lcol if isinstance(lcol, str) else lcol[sx < 0], lift=th*.55, gloss=.05, m=2)
                    t += l+.045
        for f, t, u, size, i, col in gl:
            Aq, Cq = FT[f], (FT[f+1] if f < nf-1 else IC); c = (Aq[0]*(1-t)+Aq[2]*t)*(1-u)+(Cq[0]*(1-t)+Cq[2]*t)*u; d = nz(((Aq[2]-Aq[0])*(1-u)+(Cq[2]-Cq[0])*u)*m); s_ = nz(np.cross(A3((0, 1, 0)), d)); [b.glyph(f'mp{f}{k}'+o, c*m, s_*(1 if o else -1), -d, size, i, slot=None, col=col if isinstance(col, str) else col[sx < 0], em=0, w=.08, lift=th*.7) for o in ('', '+')]
def paw(d, t, w, h=.05, n=4, claw=.05, sp=.9):       # 足先の形とつめ。d つけ根 t 指先の向きの点
    d, t = A3(d), A3(t); f = nz((t-d)*[1, 0, 1]); s = np.cross((0, 1, 0), f); L = float(np.linalg.norm((t-d)*[1, 0, 1])); T = [ell(d+f*L*.15+A3((0, h*.10, 0)), (w*.92, h*1.05, L*.72), np.stack([s, A3((0, 1, 0)), f], 1))]; C = []
    for i in range(n): q = (i-(n-1)/2)/max((n-1)/2, 1); p = d+f*L*(.82-.16*q*q)+s*w*.70*q*sp; p[1] = h*.62; T.append(ell(p, (w*.30, h*.64, L*.34), np.stack([s, A3((0, 1, 0)), f], 1))); C.append(([p+f*L*.22+A3((0, h*.16, 0)), p+f*L*.42+A3((0, h*.02, 0)), p+f*(L*.42+claw)-A3((0, h*.46, 0))], [h*.24, h*.20, .002], None, None, 5))
    return U(h*.45, *T), C
def lionhead(b, c, k, slot='main', mane=None, cream=None, tris=720, bone='head', jaw='jaw', eyes=('eyeL', 'eyeR'), rows=1, dark=None, col=None, step=.0135, tfn=None, erK=1.0):
    """獅子の頭。c 頭の中心 k 倍率"""
    c = A3(c); X = lambda p: c+A3(p)*k; sk = U(.045*k, ell(X((0, .03, .0)), A3((.135, .122, .150))*k), ell(X((0, -.030, .185)), A3((.088, .072, .105))*k), pipe([X((0, .085, .07)), X((0, .045, .18)), X((0, .012, .265))], [.056*k, .046*k, .040*k]), ell(X((.080, -.035, .085)), A3((.066, .070, .085))*k).mir(), ell(X((.062, .078, .120)), A3((.056, .027, .050))*k, rotm((0, 0, 1), -16)).mir())
    mouth = I(.004, slab(1, c[1]-.115*k, c[1]-.060*k), S(lambda p: c[2]+.045*k-p[:, 2]), S(lambda p: np.abs(p[:, 0])-.105*k)); sk = D(.010*k, sk, mouth); sk = D(.012*k, sk, ell(X((.070, .040, .160)), A3((.036, .020, .040))*k, rotm((0, 0, 1), -14)).mir()); base = tfn or (lambda v, n: 1.08-.28*noise(v, 11/k, 3, 2)-.18*ss(.3, .9, n[:, 1])*ss(.05*k, .0, np.abs(v[:, 0])))
    def tt(v, n): q = (v-c)/k; m = np.clip(ss(.10, .17, q[:, 2])*ss(.005, -.045, q[:, 1])+ss(-.25, -.75, n[:, 1])*.6, 0, 1); d = mix(base(v, n), m if cream is not None else m*0, cream if cream is not None else (1, 1, 1)); return np.clip(d*(1-.80*ss(.030, .012, np.abs(np.abs(q[:, 0])-.070+.10*(q[:, 1]-.03)))*ss(.10, .14, q[:, 2])*ss(.055, .03, np.abs(q[:, 1]-.045)))[:, None], .08, 2)
    b.add(sk, tris, slot, 'fur', rigid=bone, tint=tt, step=step*k, name=bone, gloss=.2); jw = U(.018*k, pipe([X((0, -.098, .02)), X((0, -.115, .13)), X((0, -.100, .225))], [.072*k, .056*k, .040*k], .72, (0, 1, 0)), ell(X((0, -.135, .175)), A3((.036, .040, .045))*k)); b.add(I(.006*k, jw, S(lambda p: p[:, 1]-c[1]+.075*k)), 190, slot, 'fur', rigid=jaw, tint=lambda v, n: base(v, n)[:, None]*(A3([1, 1, 1]) if cream is None else A3(cream)*.92), step=.0125*k, gloss=.2); b.add(ell(X((0, -.082, .13)), A3((.052, .014, .085))*k), 40, 'skin', 'none', rigid=jaw, tone=.36, step=.014*k, gloss=.6)
    b.add(U(.006*k, ell(X((0, .022, .282)), A3((.038, .024, .020))*k), cap(X((0, .005, .288)), X((0, -.045, .285)), .008*k, .006*k)), 80, 'leather', 'none', rigid=bone, tone=1.0 if dark is None else dark, gloss=.9, step=.0085*k)
    T = [([X((sx*.046, -.050, .245)), X((sx*.050, -.090, .252)), X((sx*.046, -.142, .246))], [.0155*k, .0125*k, .0015], None, None, 5) for sx in (-1, 1)]+[([X((sx*x, -.056, z)), X((sx*x, -.056-h, z))], [.0095*k, .001], None, None, 2) for sx in (-1, 1) for r in range(rows) for x, z, h in ((.018-.004*r, .272-.03*r, .024), (.062-.010*r, .205, .030), (.068-.010*r, .160, .026), (.070-.010*r, .115, .022))]; B = [([X((sx*.038, -.085, .222)), X((sx*.042, -.030, .232))], [.0125*k, .0012], None, None, 2) for sx in (-1, 1)]+[([X((sx*x, -.086, z)), X((sx*x, -.086+h, z))], [.0090*k, .001], None, None, 2) for sx in (-1, 1) for x, z, h in ((.052, .185, .024), (.056, .145, .022), (.014, .232, .018))]
    b.add(pipes(T), 130+40*(rows-1), None, 'bone', rigid=bone, col=TOOTH, step=.0066*k, gloss=.5); b.add(pipes(B), 90, None, 'bone', rigid=jaw, col=TOOTH, step=.0066*k, gloss=.5)
    for sx, e in ((1, eyes[0]), (-1, eyes[1])): b.eye(e, X((sx*.0690, .0410, .1500)), .0300*k, nz((sx*.50, .12, .85)), nz((sx*-.30, 1, 0)), ((1.0, INK, 0), (.80, 'glow', .9)), 10, .45, (1.0, .60), hi=False)
    er = U(.008*k, D(.008*k, ell(X((.112, .148, .000)), A3((.050, .062, .026))*k*erK, rotm((0, 0, 1), -24)), ell(X((.114, .150, .024)), A3((.032, .042, .022))*k*erK, rotm((0, 0, 1), -24))), pipes([tuft(X((.112, .175, .0)), (.35, 1, -.1), (0, 0, 1), .07*k, .022*k, .1, .5, .05)], .01)); b.add(er.mir(), 150, slot, 'fur', rigid=bone, step=.0125*k, tint=lambda v, n: np.where((n[:, 2] > .5), .60, 1.02))
    return X
def lionmane(c, k, rows, r0=(.150, .165), sd=1, back=.75, sq=.5, tip=.05, lo=0.0):       # たてがみ: 顔のまわりの房 rows: [(z, 広がり, 長さ, 太さ, 本数)]
    g = np.random.default_rng(sd); c = A3(c); L = []
    for j, (z, s_, l, w, m) in enumerate(rows):
        for i in range(m): a = 2*np.pi*(i+.5*(j % 2)+g.uniform(-.18, .18))/m; u = A3((np.sin(a), np.cos(a), 0)); f = 1+lo*ss(.1, -1, np.cos(a)); L.append(tuft(c+A3((u[0]*r0[0]*s_, u[1]*r0[1]*s_, z))*k, u*[1, 1, 1]+A3((0, -.18, -back)), nz(np.cross(u, (0, 0, 1))+A3((0, 0, 0))), l*k*f*g.uniform(.86, 1.14), w*k, g.uniform(-.1, .2), sq, tip, up=u))
    return L
def quadlegs(b, F_, H_, rf, rh, w, soft=.03):           # 四つ足の脚の骨と肉。F_, H_: [肩 ひじ 手首 足 指先]
    F_, H_ = [A3(q) for q in F_], [A3(q) for q in H_]; b.limb('f', 'chest', F_, [rf[0], rf[1], rf[2], rf[3]]); b.limb('h', 'root', H_, [rh[0], rh[1], rh[2], rh[3]])
    f = pipes([([F_[0], F_[0]*.45+F_[1]*.55+A3((0, 0, .02)), F_[1], F_[1]*.45+F_[2]*.55, F_[2], F_[3]+A3((0, .03, -.005))], [rf[0]*1.25, rf[0]*1.05, rf[1]*1.2, rf[1]*.95, rf[2]*1.05, rf[3]], [.8, .85, .9, 1, 1, 1], (1, 0, 0))]); h = pipes([([H_[0], H_[0]*.45+H_[1]*.55+A3((0, 0, .03)), H_[1], H_[1]*.45+H_[2]*.55, H_[2], H_[3]+A3((0, .03, -.005))], [rh[0]*1.25, rh[0]*1.10, rh[1]*1.2, rh[1]*.85, rh[2]*1.05, rh[3]], [.7, .75, .85, 1, 1, 1], (1, 0, 0))]); return f, h

@beast('griffon')
def griffon():
    """紋章からぬけ出した獣。胸にさげた盾の図がらは、もう色あせて読めない"""
    BS = '#c4934e'; b = Bst('griffon', 1.0, dict(main=BS, sub='#f3ead4', trim='#e3a53a', hair='#7b5738', skin='#a63f3c', leather=INK, metal='#c2a869', glow='#fff2bf'), tex=.75); CR, DK, BR = to(BS, '#f3ead4'), to(BS, INK), to(BS, '#8a5f38')
    b.bone('root', None, (0, 1.03, -.64), (0, 1.05, -.32), .20); b.bone('s1', 'root', (0, 1.05, -.32), (0, 1.07, .05), .20); b.bone('chest', 's1', (0, 1.07, .05), (0, 1.12, .40), .24); b.chain('n', 'chest', [(0, 1.18, .40), (0, 1.38, .575), (0, 1.56, .680)], [.18, .14]); b.bone('head', 'n2', (0, 1.56, .680), (0, 1.60, .92), .13); b.bone('jaw', 'head', (0, 1.535, .800), (0, 1.47, 1.04), .05); b.pair('eye', 'head', (.094, 1.625, .850)); b.pair('ear', 'head', (.085, 1.700, .700), (.140, 1.900, .600), .04)
    b.chain('t', 'root', [(0, 1.08, -.88), (0, .98, -1.12), (0, .82, -1.36), (0, .72, -1.64), (0, .76, -1.96)], [.07, .05, .05, .07]); b.bone('es', 'chest', (0, 1.150, .640), (0, .92, .70), .08)
    FL = [(.165, 1.00, .32), (.200, .625, .135), (.195, .270, .290), (.200, .070, .345), (.200, .03, .50)]; HL = [(.150, .98, -.66), (.195, .660, -.420), (.190, .345, -.800), (.195, .070, -.700), (.195, .03, -.545)]
    fl, hl = quadlegs(b, FL, HL, (.100, .062, .042, .042), (.135, .072, .050, .055), 0)
    tor = U(.09, ell((0, 1.030, .260), (.225, .280, .330)), ell((0, 1.050, -.170), (.180, .205, .380)), ell((0, 1.030, -.600), (.195, .225, .270)), pipe([(0, 1.12, .30), (0, 1.36, .53), (0, 1.56, .66)], [.235, .165, .120])); hp_, hc = paw(HL[3], HL[4], .095, .055); hd = U(.03, ell((0, 1.595, .735), (.118, .112, .150)), ell((.066, 1.664, .832), (.050, .021, .078), rotm((0, 0, 1), -24)).mir()); hd = D(.010, hd, ell((.104, 1.622, .858), (.028, .018, .036)).mir())
    g = np.random.default_rng(5); tf = [tuft((np.sin(a)*rx, y+np.cos(a)*ry, z+(-np.cos(a))*sl), (np.sin(a)*.42, np.cos(a)*.25-.62, -.55-.25*np.cos(a)), (np.sin(a), np.cos(a), .2), l*g.uniform(.85, 1.1), wd, -.04, .5, .05) for z, y, rx, ry, sl, l, wd, m, o in ((.690, 1.555, .110, .095, .05, .19, .042, 9, 0), (.600, 1.440, .135, .120, .07, .22, .050, 10, .3), (.500, 1.300, .170, .155, .09, .25, .056, 11, 0), (.400, 1.150, .212, .215, .10, .28, .062, 12, .25)) for a in np.arange(m)*2*np.pi/m+o]
    leg_ = lambda v: ss(.40, .16, v[:, 1]+.16*(noise(v*[1, .25, 1], 13, 2)-.5))*ss(-.2, -.35, v[:, 2])
    ch = lambda v, n: np.clip(mix(1.10-.34*noise(v*[1, .5, 1], 15, 8, 2)-.10*ss(.0, -.7, n[:, 1]), ss(.62, .40, v[:, 2]+.6*(v[:, 1]-1.15))*.0, (1, 1, 1)), .2, 1.3)
    b.add(U(.020, tor, hl.mir(), hp_.mir()), 1300, 'main', 'fur', ['root', 's1', 'chest', 'n*', 'ha', 'hb', 'hc', 'hd'], step=.0235, name='body', tint=lambda v, n: np.clip(mix(1.10-.30*noise(v, 9, 3, 2)-.22*ss(.55, .95, n[:, 1])*ss(.10, .0, np.abs(v[:, 0]))*ss(.2, 0, v[:, 2])+.18*ss(-.2, -.8, n[:, 1]), leg_(v), DK), .06, 2))
    b.add(U(.020, pipe([(0, 1.14, .33), (0, 1.36, .53), (0, 1.56, .66)], [.222, .172, .126]), hd, pipes(tf, .010)), 1250, 'sub', 'fur', ['chest', 'n*', 'head'], step=.0215, name='neck', tint=ch); b.add(pipes(hc).mir(), 90, 'trim', 'bone', ['hd'], tone=.42, step=.0105, gloss=.6, it=0)
    # 前脚: 羽のすそと、鷲の足
    b.add(U(.02, pipe([FL[0], (.190, .80, .24), FL[1], (.198, .50, .19)], [.135, .115, .082, .050]).mir(), pipes([tuft((.198+np.sin(a)*.055, .560, .160+np.cos(a)*.055), (np.sin(a)*.32, -1, np.cos(a)*.32), (np.sin(a), 0, np.cos(a)), .17, .046, 0, .6, .05) for a in np.linspace(0, 5.3, 6)], .012).mir()), 420, 'main', 'fur', ['chest', 'fa', 'fb'], step=.022, tint=lambda v, n: 1.10-.30*noise(v, 10, 3, 2)+.30*ss(.70, .52, v[:, 1]))
    T = [([A3(FL[1])*.35+A3(FL[2])*.65, FL[2], A3(FL[3])+A3((0, .015, 0))], [.044, .044, .040])]; C = []; f = A3(FL[3])
    for a, l in ((26, 1), (0, 1.1), (-26, 1), (180, .62)): d = A3((np.sin(np.radians(a)), 0, np.cos(np.radians(a)))); T.append(([f+A3((0, .012, 0)), f+d*.095*l+A3((0, .020, 0)), f+d*.185*l+A3((0, -.030, 0))], [.036, .029, .026])); C.append(([f+d*.180*l+A3((0, -.012, 0)), f+d*.235*l+A3((0, .000, 0)), f+d*.290*l+A3((0, -.062, 0))], [.022, .018, .002], None, None, 7))
    b.add(pipes(T, .012).mir(), 420, 'trim', 'scale', ['fb', 'fc', 'fd'], step=.0165, tone=.5, gloss=.4, tint=lambda v, n: np.clip(1.06-.88*ss(.15, .05, v[:, 1]+.06*(noise(v, 18, 2)-.5)), .12, 1.2)); b.add(pipes(C).mir(), 150, None, 'bone', ['fd'], col=INK, step=.0125, gloss=.8, it=0)
    # くちばし・目・耳羽
    bt = lambda v, n: np.clip((1.06-.25*noise(v, 14, 4))*(1-.86*ss(1.02, 1.085, v[:, 2]-.35*(v[:, 1]-1.54)+.05*(noise(v, 18, 2)-.5))), .08, 1.2); bk = pipe([(0, 1.602, .840), (0, 1.606, .930), (0, 1.575, 1.030), (0, 1.480, 1.080)], [.078, .068, .048, .005], .86, (1, 0, 0)); cut = lambda p: p[:, 1]-(1.553-.42*np.maximum(p[:, 2]-.98, 0)); b.add(I(.006, bk, S(lambda p: -cut(p))), 280, 'trim', 'bone', rigid='head', step=.0145, tint=bt, gloss=.65, name='beak'); b.add(pipe([(0, 1.540, .820), (0, 1.526, .910), (0, 1.490, 1.005)], [.058, .044, .004], .70, (0, 1, 0)), 130, 'trim', 'bone', rigid='jaw', step=.0145, tone=.42, gloss=.65); b.add(cap((0, 1.550, .84), (0, 1.532, .95), .034, .012, .35, (0, 1, 0)), 40, 'skin', 'none', rigid='jaw', step=.0145, tone=.42, gloss=.6)
    for sx in (-1, 1): b.eye('eyeL' if sx > 0 else 'eyeR', (sx*.0885, 1.6230, .8500), .0300, nz((sx*.72, .04, .68)), nz((sx*-.45, 1, 0)), ((1.0, INK, 0), (.80, 'glow', .95), (.34, INK, 0)), 12, .5, (1.0, .58), hi=False)
    b.add(pipes([tuft((.086, 1.690, .715), (.42, 1, -.50), (0, .4, 1), .26, .040, .15, .4, .04), tuft((.066, 1.700, .690), (.20, 1, -.85), (0, .4, 1), .20, .036, .15, .4, .04)], .012).mir(), 170, 'hair', 'fur', ['ear'], step=.0135, tone=.52, tint=lambda v, n: np.clip(1.1-.85*ss(1.84, 1.92, v[:, 1]), .1, 1.2))
    # 尾: 先は墨をふくんだ筆
    tp = [b.pos('t1')+A3((0, 0, .08))]+[b.pos(f't{i}') for i in (2, 3, 4)]; b.add(pipe(tp, [.052, .040, .034, .034]), 170, 'main', 'fur', ['root', 't*'], step=.018, tint=lambda v, n: 1.02-.3*noise(v, 9, 3)); b.add(brush([(0, .735, -1.58), (0, .715, -1.72), (0, .735, -1.86), (0, .800, -2.02)], [.036, .075, .062, .003], k=9, amp=.14), 230, 'hair', 'hair', ['t3', 't4'], step=.0150, tint=lambda v, n: np.clip(1.15-1.0*ss(-1.74, -1.84, v[:, 2]+.10*(noise(v*[1, 1, .3], 20, 2)-.5)), .10, 1.2), gloss=.4)
    # 盾
    P = lambda x, y, z: A3((x, 1.150+y, .690+z)); R = rotm((1, 0, 0), -14); o = P(0, -.125, .015); sh = lambda e: S(lambda p: (lambda q: np.maximum(np.maximum(q[:, 1]-(.115+e), np.sqrt((np.abs(q[:, 0])+.075)**2+np.maximum(-q[:, 1]-.0, 0)**2*1.05)-(.180+e)), np.abs(q[:, 0])-(.104+e)))((p-o) @ R)); T_ = lambda a, c: S(lambda p: np.abs(((p-o) @ R)[:, 2]-c)-a)
    b.add(I(.006, D(.005, sh(.012), sh(-.010)), T_(.017, .004)), 260, 'metal', 'metal', rigid='es', step=.0125, gloss=.85, tone=.56, tint=lambda v, n: 1.05-.3*noise(v, 13, 3)); b.add(I(.004, sh(-.004), T_(.010, .0)), 90, 'skin', 'paper', rigid='es', step=.0135, tone=.52, name='esc', tint=lambda v, n: np.clip(mix(1.1-.45*noise(v, 11, 5, 2), ss(.50, .62, noise(v, 7, 9, 2))*.55, (1.7, 1.6, 1.4)), .3, 2.0)); b.glyph('esc', o+R @ A3((0, .015, .012)), (1, 0, 0), R @ A3((0, 1, 0)), .135, 6, 'metal', 0, w=.10, tone=.62, lift=.004)
    nk = [(np.sin(a)*.245, 1.265+.085*-np.cos(a)-.04, .445+.245*np.cos(a)) for a in np.linspace(0, 2*np.pi, 13)]; b.add(pipes([(nk, .021, .5, np.stack([nz((np.sin(a), 0, np.cos(a))) for a in np.linspace(0, 2*np.pi, 13)]), 37)]), 220, 'skin', 'leather', ['chest', 'n1'], step=.0165, tone=.42, gloss=.4)
    fwing(b, 'chest', (.180, 1.240, .200), (.60, 1.480, .000), (1.18, 1.640, .220), (1.56, 1.610, .110), (1.16, .92, .72, .56), .092, n=(7, 7, 3), slot='hair', cslot='main', r=.050, tint=lambda t, k, i: (1.12-.16*(i % 2)-.10*np.abs(k))*(1+.55*ss(.36, .42, t)*ss(.56, .50, t)), tris=170, ink=.66)
    b.pt('head', 'head', (0, 1.62, .80)); b.pt('chest', 'chest', (0, 1.1, .4)); b.pt('center', 's1', (0, 1.05, 0)); b.pt('mouth', 'head', (0, 1.55, 1.04)); b.pt('tip', 'head', (0, 1.52, 1.08)); return b

@beast('manticore')
def manticore():
    """物語を食べすぎた獣。たてがみは墨をふくんだ太い筆、尾の先は刺すペン。口には三列の歯"""
    BS = '#b2543a'; b = Bst('manticore', 1.0, dict(main=BS, sub='#e9d3b2', trim='#d8c08a', hair='#3a2230', skin='#c9a58c', leather=INK, metal='#c9a552', glow='#ffdf8a'), tex=.75); CR, DK, MN = to(BS, '#d99c76'), to(BS, INK), to(BS, '#6e2f2c')
    b.bone('root', None, (0, 1.00, -.64), (0, 1.03, -.32), .20); b.bone('s1', 'root', (0, 1.03, -.32), (0, 1.06, .05), .20); b.bone('chest', 's1', (0, 1.06, .05), (0, 1.10, .40), .26); b.chain('n', 'chest', [(0, 1.16, .42), (0, 1.26, .60), (0, 1.36, .755)], [.18, .15]); HC, K = A3((0, 1.385, .860)), 1.18; hp = lambda p: HC+A3(p)*K; b.bone('head', 'n2', (0, 1.36, .755), hp((0, .0, .29)), .15); b.bone('jaw', 'head', hp((0, -.075, .03)), hp((0, -.10, .24)), .05); b.pair('eye', 'head', hp((.069, .041, .150)))
    TP = [(0, 1.05, -.86), (0, 1.10, -1.18), (0, 1.29, -1.48), (0, 1.60, -1.66), (0, 1.94, -1.66), (0, 2.22, -1.47), (0, 2.38, -1.17)]; b.chain('t', 'root', TP, [.08, .07, .07, .06, .06, .06])
    FL = [(.180, .98, .34), (.215, .600, .200), (.210, .250, .300), (.215, .075, .345), (.215, .03, .53)]; HL = [(.150, .95, -.66), (.200, .640, -.420), (.195, .335, -.800), (.200, .070, -.690), (.200, .03, -.52)]
    fl, hl = quadlegs(b, FL, HL, (.115, .080, .066, .062), (.135, .076, .054, .058), 0); pf, cf = paw(FL[3], FL[4], .118, .066, claw=.07); ph, ch = paw(HL[3], HL[4], .102, .060, claw=.06)
    tor = U(.09, ell((0, 1.010, .280), (.245, .290, .330)), ell((0, 1.030, -.170), (.180, .200, .380)), ell((0, 1.000, -.600), (.200, .225, .260)), pipe([(0, 1.10, .30), (0, 1.26, .56), (0, 1.37, .76)], [.24, .19, .15]))
    ft = lambda v: ss(.40, .14, v[:, 1]+.17*(noise(v*[1, .25, 1], 13, 2)-.5)); st = lambda v: ss(.30, .55, np.sin(v[:, 2]*19+2.2*noise(v, 4, 9)))*ss(.80, 1.0, v[:, 1])*ss(.30, .1, v[:, 2])
    ct = lambda v, n: np.clip(mix(mix(mix(1.12-.30*noise(v, 9, 3, 2), .75*st(v), MN), np.clip(ss(-.35, -.85, n[:, 1])*ss(.55, .75, v[:, 1]), 0, 1), CR), ft(v), DK), .06, 2)
    b.add(U(.020, tor, fl.mir(), hl.mir(), pf.mir(), ph.mir()), 1900, 'main', 'fur', ['root', 's1', 'chest', 'n*', 'fa', 'fb', 'fc', 'fd', 'ha', 'hb', 'hc', 'hd'], step=.0235, name='body', tint=ct); b.add(pipes(cf+ch).mir(), 200, 'trim', 'bone', ['fd', 'hd'], tone=.50, step=.0115, gloss=.6, it=0)
    lionhead(b, HC, K, 'main', cream=CR, rows=3, tris=700, erK=1.1)
    # たてがみ: 太い筆
    mn = lionmane(HC, K, ((.06, .92, .26, .046, 13), (-.03, 1.12, .38, .058, 14), (-.13, 1.22, .50, .066, 13), (-.24, 1.18, .58, .070, 11)), sd=4, back=.95, lo=.25); b.add(U(.02, pipes(mn, .012), pipe([(0, 1.25, .50), (0, 1.36, .78)], [.20, .17])), 1500, 'hair', 'hair', ['head', 'n*', 'chest'], power=3, step=.0215, name='mane', gloss=.45, tint=lambda v, n: np.clip(mix(1.15-.35*noise(v*[1, 1, .4], 15, 5, 2), ss(.24, .14, np.linalg.norm((v-HC)*[1, 1, 0], axis=1))*ss(.70, .86, v[:, 2]), (2.0, 1.0, .75)), .15, 2.0))
    # 尾: 節のある管と、ペン先の針
    C = spl(np.array(TP), 26); C[0] += A3((0, -.02, .07)); q = np.linspace(0, 1, 26); k = np.clip(q*6-.5, -1, 5); Wt = []
    for i in range(26): j = int(np.floor(k[i])); f = float(k[i]-j); f = f*f*(3-2*f); Wt.append({('t%d' % (j+1) if j >= 0 else 'root'): 1-f, 't%d' % (j+2): f} if j < 5 else {'t6': 1})
    b.tube(C, np.interp(q, (0, .2, .8, 1), (.078, .062, .060, .040))*(1+.16*np.abs(np.sin(q*np.pi*9))), Wt, 9, 'main', 'none', gloss=.6, name='tail', cap=(False, True), tint=lambda v, n: np.clip(1.05-.25*noise(v, 9, 3)-.75*ss(1.70, 2.15, v[:, 1]+.2*(noise(v*[1, .4, 1], 8, 2)-.5)), .14, 1.3))
    tp, td = A3(TP[-1]), nz((0, -.20, 1)); up = nz(np.cross(td, (1, 0, 0))); b.add(U(.02, ell(tp+td*.03, (.075, .085, .110), rotm((1, 0, 0), 11))), 120, 'leather', 'none', rigid='t6', gloss=.85, step=.016); nibw = lambda t: np.interp(t, (0, .28, .55, 1), (.045, .095, .075, .001)); o = tp+td*.09; b.add(D(.004, S(lambda p: (lambda x, y, z: np.maximum(np.abs(y+x*x*4.5+.16*z*z)-.013, np.maximum((np.abs(x)-nibw(z/.50))*.8, np.maximum(-z, z-.50))))(p[:, 0], (p-o) @ up, (p-o) @ td)), box(o+td*.34-up*.02, (.0045, .09, .14), 0, np.stack([A3((1, 0, 0)), up, td], 1)), ball(o+td*.19-up*.006, .021)), 300, 'metal', 'metal', rigid='t6', step=.0125, gloss=.9, tint=lambda v, n: np.clip(1.08-.9*ss(.36, .43, (v-o) @ td), .1, 1.2)); b.pt('tip', 't6', o+td*.46)
    # 翼: 文字のかすれた古い頁
    mwing(b, 'chest', (.170, 1.235, .180), (.56, 1.620, -.060), (1.10, 1.960, .150), [(1.98, 1.860, -.10), (1.62, 1.620, -.66), (1.02, 1.440, -.92)], [(.12, 1.20, -.12), (.13, 1.12, -.42)], 's1', r=.040, slot='skin', under='sub', nu=4, nv=5, sc=.24, sag=.07, tone=.46, tone2=.60, em2=.07, rag=.16, lines=4, arms='main', atone=.40, claw=(.35, .55, .75), holes=((1, 3, 1),), lw=.013, th=.005, gl=((0, .52, .5, .17, 3, '#5a3a34'), (1, .55, .45, .19, 8, '#5a3a34')))
    b.pt('head', 'head', HC); b.pt('chest', 'chest', (0, 1.05, .4)); b.pt('center', 's1', (0, 1.02, 0)); b.pt('mouth', 'head', hp((0, -.06, .28))); return b

def threads(b, on, C, d, n, l, w, col='#efe6d2', lift=.007, em=0):       # とじ糸: 線 C に沿って渡る縫い目 d: 渡る向き
    P = spl(C, n); d = A3(d)
    for i, p in enumerate(P): dd = (d if d.ndim == 1 else d[min(i, len(d)-1)])*(1 if i % 2 else 1.0)+A3((0, 0, .02*(-1)**i)); b.stroke(on, [p-dd*l*.5, p, p+dd*l*.5], [w*.9, w*1.1, w*.9], None, col=col, lift=lift, gloss=.2, m=4, em=em)
@beast('chimera')
def chimera():
    """三つの物語を、だれかが一冊にとじてしまった獣。獅子と山羊と蛇のつなぎ目に、とじ糸が残っている"""
    BS = '#cf9a45'; b = Bst('chimera', 1.0, dict(main=BS, sub='#ddd5c8', trim='#8d7a5c', hair='#8c4a24', skin='#5b8a66', leather=INK, metal='#c9a552', glow='#ffe58a'), tex=.75); CR, DK = to(BS, '#e4bd80'), to(BS, INK)
    b.bone('root', None, (0, 1.02, -.64), (0, 1.04, -.32), .20); b.bone('s1', 'root', (0, 1.04, -.32), (0, 1.06, .05), .20); b.bone('chest', 's1', (0, 1.06, .05), (0, 1.10, .40), .26); b.chain('n', 'chest', [(0, 1.16, .42), (0, 1.27, .60), (0, 1.38, .755)], [.18, .15]); HC, K = A3((0, 1.405, .860)), 1.12; hp = lambda p: HC+A3(p)*K; b.bone('head', 'n2', (0, 1.38, .755), hp((0, .0, .29)), .15); b.bone('jaw', 'head', hp((0, -.075, .03)), hp((0, -.10, .24)), .05); b.pair('eye', 'head', hp((.069, .041, .150)))
    # 山羊の頭(背から)
    GN = [(0, 1.18, -.08), (0, 1.44, -.075), (0, 1.72, -.055), (0, 1.94, .010)]; b.chain('Ln', 'chest', GN, [.12, .10, .09]); GC = A3((0, 1.980, .050)); b.bone('Lhead', 'Ln3', GN[-1], (0, 1.88, .35), .10); b.bone('Ljaw', 'Lhead', (0, 1.920, .090), (0, 1.815, .30), .04); b.pair('Leye', 'Lhead', (.072, 1.985, .115)); b.pair('Lear', 'Lhead', (.085, 1.985, .010), (.235, 1.925, -.030), .03); GO_ = A3((0, .08, -.07)); up_ = lambda s_: s_.mv(tuple(GO_))
    TP = [(0, 1.10, -.86), (0, 1.22, -1.10), (0, 1.22, -1.38), (0, 1.12, -1.62), (0, 1.14, -1.88), (0, 1.34, -2.02), (0, 1.60, -1.98), (0, 1.76, -1.80)]; b.chain('t', 'root', TP, [.09, .08, .075, .07, .065, .06, .06]); b.bone('tj', 't7', (0, 1.735, -1.80), (0, 1.67, -1.58), .03)
    FL = [(.180, .99, .34), (.215, .610, .200), (.210, .255, .300), (.215, .075, .345), (.215, .03, .53)]; HL = [(.145, .97, -.66), (.190, .680, -.430), (.180, .380, -.780), (.185, .120, -.700), (.185, .03, -.640)]
    fl, hl = quadlegs(b, FL, HL, (.115, .080, .066, .062), (.130, .066, .040, .040), 0); pf, cf = paw(FL[3], FL[4], .118, .066, claw=.06)
    hf = U(.010, *[pipe([(.185+o, .135, -.695), (.185+o*1.5, .060, -.660), (.185+o*1.7, .012, -.632)], [.040, .046, .050], .72, (1, 0, 0)) for o in (-.026, .026)]); hf = I(.004, hf, S(lambda p: .002-p[:, 1]))
    tor = U(.09, ell((0, 1.020, .280), (.245, .285, .330)), ell((0, 1.040, -.170), (.185, .205, .380)), ell((0, 1.020, -.600), (.195, .220, .260)), pipe([(0, 1.11, .30), (0, 1.27, .56), (0, 1.39, .76)], [.24, .19, .15])); gn = pipe([(0, 1.08, -.12), (0, 1.30, -.085), (0, 1.58, -.070), (0, 1.88, -.015)], [.150, .122, .100, .090]); g = np.random.default_rng(8)
    wl = [tuft((sx*(.17+.02*g.random()), y, z), (sx*.35, -1, -.35), (sx, 0, 0), .20, .050, -.05, .5, .05) for sx in (-1, 1) for z, y in ((-.30, .98), (-.42, .92), (-.54, .96), (-.68, .90), (-.80, .98), (-.46, .80), (-.62, .76))]; wn = [tuft((sx*.018, 1.40+.09*i, -.140+.010*i), (sx*.30, -.35, -1), (0, 1, 0), .15, .040, .1, .5, .05) for sx in (-1, 1) for i in range(6)]
    ft = lambda v: ss(.38, .14, v[:, 1]+.17*(noise(v*[1, .25, 1], 13, 2)-.5)); bel = lambda v, n: np.clip(ss(-.35, -.85, n[:, 1])*ss(.55, .75, v[:, 1]), 0, 1); zc = lambda p: p[:, 2]+.225+.018*np.sin(p[:, 1]*21); yc = lambda p: p[:, 1]-1.285-.014*np.sin(np.arctan2(p[:, 0], p[:, 2]+.08)*5)
    b.add(U(.018, I(.004, U(.018, tor, I(.01, gn, S(yc))), S(lambda p: -zc(p))), fl.mir(), pf.mir()), 1350, 'main', 'fur', ['s1', 'chest', 'n*', 'Ln1', 'fa', 'fb', 'fc', 'fd'], step=.0235, name='body', tint=lambda v, n: np.clip(mix(mix(1.12-.30*noise(v, 9, 3, 2), bel(v, n), CR), ft(v), DK), .06, 2))
    gc = lambda v, n: np.clip((1.10-.38*noise(v*[1, .5, 1], 16, 7, 2)-.12*bel(v, n))*(1-.90*ft(v)), .08, 1.4); b.add(U(.018, I(.004, tor, S(zc)), hl.mir(), pipes(wl, .008)), 900, 'sub', 'fur', ['root', 's1', 'ha', 'hb', 'hc'], step=.0235, name='rear', tint=gc); b.add(U(.014, I(.004, gn, S(lambda p: -yc(p)+.004)), pipes(wn, .008)), 420, 'sub', 'fur', ['chest', 'Ln*'], step=.0215, name='gneck', tint=gc)
    b.add(pipes(cf).mir(), 90, 'trim', 'bone', ['fd'], tone=.60, step=.0115, gloss=.6, it=0); b.add(hf.mir(), 200, None, 'bone', ['hd'], col='#2c2730', step=.0135, gloss=.6, it=0)
    lionhead(b, HC, K, 'main', cream=CR, rows=1, tris=700); mn = lionmane(HC, K, ((.05, .92, .20, .052, 13), (-.04, 1.14, .27, .064, 14), (-.14, 1.24, .33, .072, 13), (-.25, 1.18, .36, .076, 11)), sd=6, back=.55, lo=.35); b.add(U(.02, pipes(mn, .014), pipe([(0, 1.25, .50), (0, 1.37, .78)], [.20, .17])), 1150, 'hair', 'fur', ['head', 'n*', 'chest'], power=3, step=.0225, name='mane', tint=lambda v, n: np.clip(mix(1.15-.35*noise(v*[1, 1, .4], 13, 5, 2), ss(.26, .15, np.linalg.norm((v-HC)*[1, 1, 0], axis=1))*ss(.68, .86, v[:, 2]), (2.0, 1.75, 1.3)), .15, 2.0))
    # 山羊の顔・角・ひげ
    gh = U(.028, ell((0, 1.895, .115), (.082, .082, .100)), pipe([(0, 1.890, .16), (0, 1.850, .27), (0, 1.805, .385)], [.074, .056, .044], .88, (0, .3, 1)), ell((.050, 1.930, .165), (.032, .018, .036)).mir()); gh = D(.007, gh, S(lambda p: np.maximum(np.abs((p[:, 1]-1.800)+.38*(p[:, 2]-.30))-.006, .235-p[:, 2]))); b.add(up_(gh), 420, 'sub', 'fur', rigid='Lhead', step=.0145, name='gface', tint=lambda v, n: np.clip(1.08-.30*noise(v, 13, 3, 2)-.70*ss(.275, .330, v[:, 2])*ss(-.5, .4, n[:, 2]), .15, 1.3)); b.add(up_(pipe([(0, 1.815, .17), (0, 1.775, .27), (0, 1.750, .355)], [.048, .038, .030], .75, (0, 1, .3))), 100, 'sub', 'fur', rigid='Ljaw', step=.0140, tone=.46)
    b.add(brush([(0, 1.815, .265), (0, 1.74, .275), (0, 1.63, .245), (0, 1.55, .205)], [.030, .038, .024, .002], k=7, amp=.15), 110, 'sub', 'hair', rigid='Ljaw', step=.0125, tint=lambda v, n: np.clip(1.15-1.0*ss(1.68, 1.60, v[:, 1]), .08, 1.2)); b.add(up_(pipe([(.036, 1.955, .110), (.085, 2.105, .040), (.150, 2.150, -.110), (.215, 2.060, -.215), (.265, 1.915, -.190), (.300, 1.850, -.095)], [.040, .040, .034, .027, .018, .003]).mir()), 420, 'trim', 'bone', rigid='Lhead', step=.0150, gloss=.4, tone=.52, tint=lambda v, n: np.clip(1.08-.34*(np.sin(np.linalg.norm(v-A3((0, 2.03, -.14)), axis=1)*150) > .2)-.25*noise(v, 9, 2), .3, 1.2)); b.add(up_(pipe([(.078, 1.905, .080), (.150, 1.885, .060), (.235, 1.835, .040)], [.024, .040, .004], .38, (0, .5, 1)).mir()), 100, 'sub', 'fur', ['Lear'], step=.0135, tone=.50)
    for sx in (-1, 1): b.eye('LeyeL' if sx > 0 else 'LeyeR', (sx*.0700, 1.9860, .1160), .0265, nz((sx*.82, .12, .52)), (0, 1, 0), ((1.0, INK, 0), (.82, 'glow', .75)), 10, .5, (1.0, .80), slit=(.62, .16, INK), hi=False)
    # 蛇の尾
    C = spl(np.array(TP), 28); q = np.linspace(0, 1, 28); k = np.clip(q*7-.5, -1, 6); Wt = []
    for i in range(28): j = int(np.floor(k[i])); f = float(k[i]-j); f = f*f*(3-2*f); Wt.append({('t%d' % (j+1) if j >= 0 else 'root'): 1-f, 't%d' % (j+2): f} if j < 6 else {'t7': 1})
    b.tube(C, np.interp(q, (0, .15, .7, .92, 1), (.090, .078, .062, .050, .046)), Wt, 9, 'skin', 'scale', gloss=.5, name='tail', cap=(False, True), tint=lambda v, n: np.clip(1.08-.24*noise(v, 9, 3)-.30*ss(.45, .6, noise(v*[1, 1, .8], 7, 21, 2))+.45*ss(-.5, -.9, n[:, 1]), .2, 1.6))
    hd = A3((0, 1.755, -1.785)); f = nz((0, -.22, 1)); u = nz(np.cross(f, (1, 0, 0))); R = np.stack([A3((1, 0, 0)), u, f], 1); X = lambda x, y, z: hd+R @ A3((x, y, z)); sh = D(.004, U(.02, ell(X(0, .012, .05), (.072, .048, .095), R), ell(X(0, .004, .15), (.050, .034, .075), R)), S(lambda p: np.maximum(np.abs((p-hd) @ u+.012)-.004, .03-(p-hd) @ f))); b.add(I(.003, sh, S(lambda p: -.012-(p-hd) @ u)), 200, 'skin', 'scale', rigid='t7', step=.0125, gloss=.55, name='shead', tint=lambda v, n: 1.02-.2*noise(v, 12, 3)); b.add(U(.01, ell(X(0, -.022, .06), (.060, .022, .085), R), ell(X(0, -.020, .145), (.042, .018, .062), R)), 100, 'skin', 'scale', rigid='tj', step=.0125, gloss=.5, tone=.72)
    for sx in (-1, 1): b.eye('t7', X(sx*.052, .030, .110), .0165, nz(R @ A3((sx*.85, .30, .35))), u, ((1.0, INK, 0), (.76, 'glow', .9)), 8, .5, hi=False)
    b.add(pipes([([X(sx*.024, -.006, .185), X(sx*.025, -.050, .190)], [.007, .001], None, None, 2) for sx in (-1, 1)]), 24, None, 'bone', rigid='t7', col=TOOTH, step=.0062, gloss=.5); b.add(pipes([([X(0, -.012, .19), X(0, -.012, .26)], [.0062, .005], .5, u, 2)]+[([X(0, -.012, .255), X(sx*.018, -.010, .31)], [.005, .001], .5, u, 2) for sx in (-1, 1)]), 40, None, 'none', rigid='tj', col='#7c2438', step=.0062)
    # とじ糸
    a = np.linspace(-2.45, 2.45, 13); threads(b, ['body', 'rear'], np.array([(np.sin(q_)*.24, 1.04+np.cos(q_)*.27, -.222) for q_ in a]), (0, 0, 1), 13, .105, .0085); a = np.linspace(0, 2*np.pi, 12)[:-1]; threads(b, ['body', 'gneck'], np.array([(np.sin(q_)*.17, 1.285, -.080+np.cos(q_)*.17) for q_ in a]), (0, 1, 0), 11, .085, .0080); a = np.linspace(0, 2*np.pi, 8)[:-1]; threads(b, 'tail', np.array([(np.sin(q_)*.10, 1.125+np.cos(q_)*.10, -.915) for q_ in a]), (0, .3, -1), 7, .075, .0070)
    b.glyph('body', (.24, 1.06, .02), (0, 0, -1), (0, 1, 0), .17, 1, 'leather', 0, w=.09, lift=.007); b.glyph('body', (-.24, 1.06, .02), (0, 0, 1), (0, 1, 0), .17, 1, 'leather', 0, w=.09, lift=.007); b.glyph('rear', (.24, 1.04, -.56), (0, 0, -1), (0, 1, 0), .15, 7, 'leather', 0, w=.09, lift=.007); b.glyph('rear', (-.24, 1.04, -.56), (0, 0, 1), (0, 1, 0), .15, 7, 'leather', 0, w=.09, lift=.007)
    b.pt('head', 'head', HC); b.pt('chest', 'chest', (0, 1.05, .4)); b.pt('center', 's1', (0, 1.03, 0)); b.pt('mouth', 'head', hp((0, -.06, .28))); b.pt('goat', 'Lhead', (0, 1.88, .35)); b.pt('snake', 't7', X(0, 0, .22)); b.pt('tip', 'head', hp((0, -.06, .28))); return b

# ================= 竜の仲間 =================
@beast('baby_dragon')
def baby_dragon():
    """竜の子。頭でっかちで、羽はまだ飛べない小ささ。尾に、かえった石の卵のかけら(坑夫の歌がひと節彫ってある)をはめたまま"""
    MN = '#a3abdf'; b = Bst('baby_dragon', .5, dict(main=MN, sub='#f7eed8', trim='#d9cdb2', hair='#c3bcf6', skin='#f6e2c6', leather=INK, metal='#c9a35a', glow='#ffd9a0'), tex=1.9); LV = to(MN, '#7a80c8')
    b.bone('root', None, (0, .165, -.115), (0, .175, -.04), .07); b.bone('s1', 'root', (0, .175, -.04), (0, .185, .045), .07); b.bone('chest', 's1', (0, .185, .045), (0, .215, .115), .07); b.chain('n', 'chest', [(0, .215, .110), (0, .255, .140), (0, .300, .158)], [.06, .055]); b.bone('head', 'n2', (0, .300, .158), (0, .345, .34), .11); b.bone('jaw', 'head', (0, .305, .205), (0, .285, .325), .05)
    EC, ED, ER = (.0800, .3800, .2560), nz((.62, .08, .78)), .0475
    for k, q in (('L', 1), ('R', -1)): m = A3((q, 1, 1)); b.bone('eye'+k, 'head', A3(EC)*m, None, .04); b.bone('lid'+k, 'head', A3(EC)*m, None, .04); b.bone('ear'+k, 'head', A3((.112, .405, .130))*m, A3((.235, .455, .030))*m, .04)
    TP = [(0, .155, -.165), (0, .135, -.235), (0, .108, -.305), (0, .082, -.375), (0, .070, -.445), (0, .082, -.525)]; b.chain('t', 'root', TP, [.05, .042, .034, .028, .025])
    b.limb('f', 'chest', [(.060, .165, .075), (.082, .108, .042), (.080, .052, .072), (.082, .020, .088), (.084, .010, .128)], [.042, .032, .028, .032]); b.limb('h', 'root', [(.056, .155, -.105), (.092, .108, -.050), (.084, .058, -.132), (.088, .020, -.108), (.090, .010, -.066)], [.052, .040, .028, .034])
    bod = pipe([(0, .150, -.160), (0, .160, -.110), (0, .160, -.035), (0, .176, .050), (0, .222, .112), (0, .305, .160)], [.052, .084, .098, .086, .070, .072]); tl = pipe([(0, .158, -.130)]+TP, [.066, .052, .043, .034, .026, .020, .010], .92, (1, 0, 0))
    skl = U(.030, ell((0, .384, .184), (.128, .110, .122)), ell((.064, .336, .222), (.056, .048, .056)).mir(), ell((0, .336, .292), (.064, .042, .060)), ell((.022, .356, .332), (.018, .014, .016)).mir(), ell((.062, .430, .232), (.044, .022, .040), rotm((0, 0, 1), -14)).mir()); mouth = pipe([(0, .306, .368), (0, .300, .290), (.060, .312, .215)], [.050, .054, .012], .20, (0, 1, 0)).mir()
    skl = D(.006, skl, ell(tuple(A3(EC)-ED*.012), (.043, .044, .043)).mir()); skl = D(.004, skl, mouth)
    TO = ((-.020, -.004), (0, .006), (.020, -.004)); paw_ = lambda x, z: U(.010, ell((x, .023, z+.010), (.033, .023, .038)), *[ell((x+o, .016, z+.040+q), (.013, .014, .018)) for o, q in TO])
    fl = pipe([(.052, .172, .076), (.080, .110, .046), (.080, .056, .070), (.082, .024, .086)], [.046, .036, .029, .030]); hl = pipe([(.046, .158, -.104), (.088, .112, -.056), (.085, .062, -.124), (.088, .024, -.106)], [.062, .049, .028, .030]); body = U(.030, bod, tl, U(.012, fl, paw_(.082, .088)).mir(), U(.012, hl, paw_(.088, -.108)).mir())
    ink = lambda v: ss(.052, .008, v[:, 1]+.030*(noise(v*[1, .4, 1], 34, 1)-.5))
    def bt(v, n): d = 1.10-.20*ss(.3, .95, n[:, 1])-.18*noise(v, 20, 4, 2); m = .55*ss(.62, .78, noise(v, 17, 9, 2))*ss(-.2, .4, n[:, 1])+.5*ss(-.1, -.8, n[:, 1]); return np.clip(mix(d, m, LV)*(1-.80*ink(v)[:, None])*(1-.78*ss(-.455, -.515, v[:, 2])[:, None]), .09, 1.9)
    b.add(body, 1050, 'main', 'none', ['root', 's1', 'chest', 'n*', 't*', 'fa', 'fb', 'fc', 'fd', 'ha', 'hb', 'hc', 'hd'], name='body', step=.0092, gloss=.30, tint=bt)
    b.add(skl, 900, 'main', 'none', rigid='head', name='head', step=.0080, gloss=.30, tint=lambda v, n: np.clip(mix(1.12-.16*ss(.4, .95, n[:, 1])-.14*noise(v, 20, 4, 2), .62*ss(.62, .76, noise(v, 19, 5, 2))*ss(.40, .46, v[:, 1])+.7*ss(.345, .315, v[:, 1])*ss(.18, .24, v[:, 2]), LV)*(1-.45*ss(.060, .046, np.linalg.norm(np.abs(v)*[1, 1, 1]-A3(EC), axis=1))[:, None]), .1, 1.9), it=5)
    b.add(U(.006, I(.004, U(.010, pipe([(0, .308, .200), (0, .298, .258), (0, .302, .304)], [.050, .041, .027], .60, (0, 1, 0))), S(lambda p: p[:, 1]-.302))), 130, 'sub', 'none', rigid='jaw', tone=.50, step=.0072, gloss=.2); b.add(ell((0, .304, .268), (.030, .0085, .040)), 40, None, 'none', rigid='jaw', col='#d98a86', step=.0075, gloss=.7)
    b.add(pipes([([(sx*.030, .318, .333), (sx*.031, .302, .336)], [.0058, .0008], None, None, 2) for sx in (-1, 1)]), 24, None, 'bone', rigid='head', col=TOOTH, step=.0035, gloss=.5, it=0); [b.stroke('head', [(sx*.0165, .3640, .346), (sx*.0245, .3625, .342)], .0070, 'leather', 0, gloss=.8, lift=.0016) for sx in (-1, 1)]
    # おなか: 羊皮紙の色のうろこ板
    BP = [(0, .262, .222), (0, .205, .180), (0, .140, .130), (0, .082, .060), (0, .062, -.030), (0, .074, -.110), (0, .098, -.170), (0, .098, -.240)]; bq = spl(BP, 80); bl = np.concatenate([[0], np.cumsum(np.linalg.norm(np.diff(bq, axis=0), axis=1))]); btr = cKDTree(bq); BN = np.gradient(A3(BP), axis=0); BN = np.stack([0*BN[:, 0], BN[:, 2], -BN[:, 1]], 1)
    scu = lambda p: (bl[btr.query(p)[1]]/.034) % 1; b.add(I(.004, bod.off(.0045), pipe(BP, [.058, .064, .074, .080, .078, .062, .046, .026], .62, BN)), 380, 'sub', 'none', ['root', 's1', 'chest', 'n*'], name='belly', step=.0082, gloss=.25, tint=lambda v, n: np.clip(1.04-.34*ss(.80, .97, scu(v))-.20*ss(.12, .0, scu(v))*0, .4, 1.2))
    for i, t in enumerate((.10, .23, .36, .49, .62)): q = A3([np.interp(t, np.linspace(0, 1, 80), bq[:, k]) for k in range(3)]); m_ = A3([np.interp(t, np.linspace(0, 1, 8), BN[:, k]) for k in range(3)]); m_ = nz(m_); r_ = np.interp(t, np.linspace(0, 1, 8), [.058, .064, .074, .080, .078, .062, .046, .026])*.86; b.stroke('belly', [q-m_*.03+A3((np.sin(a)*r_*.92, 0, 0))-m_*r_*.30*(1-np.cos(a)) for a in np.linspace(-1.0, 1.0, 7)], [.0015, .0036, .0044, .0046, .0044, .0036, .0015], None, col='#c7b391', lift=.0012, gloss=.1)
    # 角のつぼみ・ひれ耳・背のひれ
    b.add(pipes([([(sx*.046, .468, .172), (sx*.053, .504, .156), (sx*.056, .526, .132)], [.0220, .0180, .0080], None, None, 6) for sx in (-1, 1)]), 130, 'trim', 'bone', rigid='head', step=.0072, gloss=.5, tint=lambda v, n: np.clip(1.15-.70*ss(.490, .540, v[:, 1]), .3, 1.2))
    for k, sx in (('L', 1), ('R', -1)):
        P = np.zeros((4, 8, 3)); R0, R1 = A3((sx*.108, .432, .140)), A3((sx*.106, .358, .124)); th_ = np.linspace(68, -46, 8)
        for i in range(8):
            q = np.radians(th_[i]); d_ = A3((sx*np.cos(q)*.80, np.sin(q)*.90, -.62+.25*np.sin(q))); L_ = .150*(1.0 if i % 2 == 0 else .80)*(1-.28*(i/7)); r_ = R0*(1-i/7)+R1*(i/7)
            for j in range(4): t = j/3; P[j, i] = r_+d_*L_*t+A3((0, 0, .010))*np.sin(np.pi*t)*(1 if i % 2 else -.6)
        if sx < 0: P = P[:, ::-1]
        rb = lambda u: .74+.26*np.abs(np.cos(u*7*np.pi/2)); b.sheet(P, ['ear'+k]*32, 'hair', 'skin', surf='none', tone=.52, tone2=.50, th=.0022, tint=lambda u, t, V: np.clip((1.12-.85*ss(.74, 1.02, t))*rb(u), .10, 1.2), tint2=lambda u, t, V: np.clip((1.08-.85*ss(.74, 1.02, t))*rb(u), .10, 1.2), gloss=.2, ao=1.0)
    CR = [(0, .490, .150, 'head', .040), (0, .478, .095, 'head', .038), (0, .428, .062, 'head', .036), (0, .345, .082, 'n2', .032), (0, .286, .048, 'n1', .032), (0, .262, -.012, 'chest', .032), (0, .256, -.075, 's1', .030), (0, .240, -.140, 'root', .028), (0, .196, -.205, 't1', .024), (0, .158, -.270, 't2', .020)]
    for i, (x, y, z, bn, h) in enumerate(CR): h = h*1.25; p = A3((x, y, z)); d = nz(A3((0, 1, -.75)) if i > 2 else A3((0, 1-.5*i, -.4-.5*i))); f = A3((0, d[2], -d[1])); b.add(D(.002, pipe([p-d*h*.35, p+d*h*.5, p+d*h*1.05-A3((0, 0, h*.35))], [h*.42, h*.30, h*.04], .32, (1, 0, 0))), 40, 'hair', 'none', rigid=bn, tone=.52, step=.0078, gloss=.25, it=1, tint=lambda v, n, y0=y+h*.4: np.clip(1.1-.6*ss(y0, y0+.03, v[:, 1]), .3, 1.2))
    # 尾にはめたままの卵のかけら
    cs = A3((0, .098, -.330)); ax = nz(A3((0, -.34, -1))); ux = A3((1, 0, 0)); uy = np.cross(ax, ux); ang = lambda p: np.arctan2((p-cs) @ uy, (p-cs) @ ux); hh = lambda p: (p-cs) @ ax; rr = lambda p: np.linalg.norm((p-cs)-np.outer(hh(p), ax), axis=1); jag = lambda a: .010*np.abs(((a/(2*np.pi)*7) % 1)-.5)*4+.006*np.sin(3*a); prof = lambda h: .036+.026*ss(-.036, .034, h)
    b.add(S(lambda p: np.maximum(np.abs(rr(p)-prof(hh(p)))-.0062, np.maximum(-hh(p)-.036, hh(p)-.016-jag(ang(p))))), 420, 'trim', 'stone', rigid='t3', name='shell', step=.0066, gloss=.15, tint=lambda v, n: np.clip(1.08-.20*noise(v, 40, 2, 2)-.45*ss(.0, -.5, np.einsum('ij,ij->i', n, (v-cs)-np.outer(hh(v), ax)))-.20*ss(.012, .034, hh(v)-jag(ang(v))+.012), .3, 1.2), power=2)
    for i, a in enumerate(np.arange(5)*2*np.pi/5+.55): d = ux*np.cos(a)+uy*np.sin(a); b.glyph('shell', cs+d*.052-ax*.006, np.cross(ax, d), -ax, .026, (3, 8, 0, 6, 2)[i], slot='leather', em=0, w=.11, gloss=.3, lift=.0016)
    # 小さな翼
    mwing(b, 'chest', (.052, .232, .030), (.112, .282, -.012), (.158, .318, .026), [(.262, .330, -.020), (.238, .268, -.098), (.168, .222, -.130)], [(.046, .205, -.070)], 's1', r=.0125, slot='hair', under='skin', nu=2, nv=3, sc=.22, sag=.012, tone=.50, tone2=.54, th=.0020, claw=(.2, .8, 1), arms='main', tris=210, lw=.004, tint=lambda u, t, V: np.clip(1.10-.80*ss(.70, 1.02, t), .10, 1.2), tint2=lambda u, t, V: np.clip(1.06-.72*ss(.74, 1.02, t), .15, 1.2))
    # 目
    for k, sx in (('L', 1), ('R', -1)):
        c = A3(EC)*A3((sx, 1, 1)); d = ED*A3((sx, 1, 1)); u = nz(A3((sx*-.10, 1, 0))); b.eye('eye'+k, c, ER, d, u, ((1.0, '#f6efe6', .05), (.86, '#3b2f7a', .04), (.76, '#c0813e', .10), (.60, '#e8b465', .14), (.50, '#17121f', 0)), 16, .62, (.94, 1.02), hi=2, sh=(sx*-.13, -.01)); b.lid('lid'+k, c, ER, d, u, (.96, 1.02), .62, slot='main', surf='none', tone=.50, edge=.10, e0=50, e1=168, n=8, m=3, k=1.12)
    for o in (-.016, 0, .016): pass
    b.add(pipes([([(sx*(.082+o), .016, .088+.048+q), (sx*(.082+o*1.1), .009, .088+.068+q)], [.0068, .001], None, None, 2) for sx in (-1, 1) for o, q in TO]+[([(sx*(.088+o), .016, -.108+.048+q), (sx*(.088+o*1.1), .009, -.108+.068+q)], [.0068, .001], None, None, 2) for sx in (-1, 1) for o, q in TO]), 90, 'trim', 'none', ['fd', 'hd'], tone=.42, gloss=.7, step=.0048, it=0)
    b.pt('head', 'head', (0, .40, .20)); b.pt('chest', 'chest', (0, .20, .07)); b.pt('center', 's1', (0, .19, 0)); b.pt('mouth', 'head', (0, .312, .36)); b.pt('tip', 't5', (0, .082, -.52)); return b

# ---- 竜の体のひな型 ----
def drakebones(b, R0, NP, nr, TP, tr, H0, HR, K, EC, r=.2, ear=None, jaw=(.20, .95)):      # R0: 胴の点(腰→胸) NP 首 TP 尾。頭の中は小さな座標(母竜と同じ)で書き、H0,HR,K で置く
    hp = lambda q: H0+HR @ (A3(q)*K); ns = ['root']+[f's{i}' for i in range(1, len(R0)-2)]+['chest']; [b.bone(n, ns[i-1] if i else None, R0[i], R0[i+1], r) for i, n in enumerate(ns)]; b.chain('n', 'chest', NP, nr); b.bone('head', f'n{len(NP)-1}', H0, hp((0, -.02, 1.05)), .28*K); b.bone('jaw', 'head', hp((0, -.10, jaw[0])), hp((0, -.20, jaw[1])), .14*K)
    for k, q in (('L', 1), ('R', -1)):
        m = A3((q, 1, 1)); b.bone('eye'+k, 'head', hp(A3(EC)*m), None, .1*K)
        if ear: b.bone('ear'+k, 'head', hp(A3(ear[0])*m), hp(A3(ear[1])*m), .12*K)
    b.chain('t', 'root', TP, tr); return hp
def dhead(b, H0, HR, K, sk, mz, EC, ED, ER, jaw, up=(), dn=(), brow=None, add=(), mth=None, tint=None, jt=None, slot='main', jslot='sub', tris=1000, surf='none', nost=(.060, .010, 1.02), cut=(-.302, .145), step=.030, soc=(1.02, .72), rings=None, wide=(1.0, .62), pre='', eyes=True, gloss=.35, tooth=TOOTH, k=.05, sh=None, sq=.94, jtris=300, mn=(1, 0, 0), jw_=1.0, holes=()):
    """竜の頭。sk: 頭がい[(中心, 半径)…] mz: 鼻づら(点列, 太さ) up, dn: 歯 [(x, z, 長さ, 太さ)]。色は小さな座標での tint(q, n)"""
    X = lambda q: q.scl((K,)*3).rot(HR).mv(A3(H0)); hp = lambda q: H0+HR @ (A3(q)*K); hd = lambda q: HR @ A3(q); lp = lambda v: ((v-H0) @ HR)/K; ED = nz(ED); bn = lambda n: pre+n
    fc = U(k*1.5, *[ell(c, r).mir() if c[0] else ell(c, r) for c, r in sk], pipe(mz[0], mz[1], sq, mn))
    if brow: fc = U(k*.8, fc, pipe(*brow).mir())
    if add: fc = U(k*.5, fc, *add)
    so = ell(A3(EC)+ED*.03, (ER*soc[0], ER*soc[1], ER*.9), np.stack([nz(np.cross((0, 1, 0), ED)), np.cross(ED, nz(np.cross((0, 1, 0), ED))), ED], 1)).mir(); mt = mth or ([(0, -.150, 1.25), (0, -.156, .82), (0, -.146, .50), (0, -.172, .22)], [.19, .19, .22, .20]); fc = D(.010, D(.018, fc, so, ell(nost, (.026, .017, .042), rotm((0, 1, 0), 30)).mir()), pipe(mt[0], mt[1], .10, (0, 1, 0)), box((0, cut[0], .70), (.5, cut[1], .62), 0), *holes)
    tt = tint or (lambda q, n: 1.05-.2*noise(q, 6, 2)); b.add(X(fc), tris, slot, surf, rigid=bn('head'), name=bn('head'), gloss=gloss, step=step*K, tint=lambda v, n: tt(lp(v), n), sn=.004)
    jw = D(.012, U(.05, pipe(jaw[0], jaw[1], .52, (0, 1, 0))), box((0, .02, .62), (.5, .172, .66), 0)); b.add(X(jw), jtris, jslot, surf, rigid=bn('jaw'), gloss=gloss, step=step*K*.92, name=bn('jaw'), tint=(lambda v, n: jt(lp(v), n)) if jt else (lambda v, n: np.clip(1.02-.2*noise(v, 6, 2)-.35*ss(.3, .9, n[:, 1]), .3, 1.3)))
    if up: b.add(X(pipes([([(sx*x, -.128, z), (sx*x*1.03, -.128-l, z+.015)], [r, .004], None, None, 3) for sx in (-1, 1) for x, z, l, r in up])), 22*len(up), None, 'bone', rigid=bn('head'), col=tooth, gloss=.5, step=.0165*K, it=1)
    if dn: b.add(X(pipes([([(sx*x, -.190, z), (sx*x*1.03, -.190+l, z+.01)], [r, .004], None, None, 3) for sx in (-1, 1) for x, z, l, r in dn])), 22*len(dn), None, 'bone', rigid=bn('jaw'), col=tooth, gloss=.5, step=.0165*K, it=1)
    if eyes:
        for sx in (1, -1): m = A3((sx, 1, 1)); b.eye(bn('eye'+('L' if sx > 0 else 'R')), hp(A3(EC)*m), ER*K, hd(ED*m), hd((sx*.16, 1, .10)), rings or ((1.0, '#17101a', 0), (.80, 'glow', .85), (.34, '#17101a', 0)), 12, .6, wide, slit=(.30, .60, '#120c14') if rings is None else None, hi=False, **({'sh': sh} if sh else {}))
    return X, hp, hd, lp
def dbelly(b, BP, BR, bones, tris=560, d=.17, slot='sub', surf='scale', tint=None, step=.034, sq=.52, off=0.0, sag=.020):       # 腹の板
    BN = np.gradient(A3(BP), axis=0); BN = np.stack([0*BN[:, 0], BN[:, 2], -BN[:, 1]], 1); bq = spl(BP, 160); bl = np.concatenate([[0], np.cumsum(np.linalg.norm(np.diff(bq, axis=0), axis=1))]); tr = cKDTree(bq); f0 = pipe(BP, BR, sq, BN)
    def f(p): w = (bl[tr.query(p)[1]]/d) % 1; return (f0(p)-sag*w**2.2+sag*.4-off).astype(F)
    b.add(S(f), tris, slot, surf, bones, name='belly', gloss=.3, step=step, it=6, tint=tint or (lambda v, n: np.clip(1.02-.20*noise(v, 4, 2)-.30*ss(.10, .26, np.abs(v[:, 0])), .3, 1.3)))
def spines(L, k=.3): return [tuft(p, d, (0, 1, .5), l, w, .05, k, .05) for p, d, l, w in L]
@beast('dark_dragon')
def dark_dragon():
    """読むことを禁じられた書に棲む竜。墨が乾かず、飛ぶたびに黒いしずくが落ちる"""
    MN = '#40395a'; b = Bst('dark_dragon', 1.9, dict(main=MN, sub='#8a7f9e', trim='#cfc3a6', hair='#2d2740', skin='#7b5fb4', leather=INK, metal='#8a7d6a', glow='#e2b8ff'), tex=.6); LV, HI = to(MN, '#7d6fa6'), to(MN, '#a493cf')
    H0 = A3((0, 2.58, 1.50)); HR = rotm((1, 0, 0), 14); K = .74; EC, ED, ER = (.178, .112, .360), (.80, .06, .58), .092
    TP = [(0, 1.30, -1.24), (0, 1.20, -1.62), (0, 1.04, -2.04), (0, .86, -2.46), (0, .72, -2.88), (0, .66, -3.30), (0, .70, -3.72)]; NP = [(0, 1.56, .72), (0, 1.88, 1.00), (0, 2.20, 1.14), (0, 2.44, 1.28), tuple(H0)]
    hp = drakebones(b, [(0, 1.34, -.86), (0, 1.36, -.36), (0, 1.36, .14), (0, 1.48, .72)], NP, [.24, .19, .17, .16], TP, [.22, .18, .14, .11, .08, .07], H0, HR, K, EC, .30)
    F_ = [(.30, 1.30, .54), (.40, .82, .28), (.385, .37, .50), (.40, .10, .58), (.40, .05, .82)]; H_ = [(.26, 1.26, -.86), (.42, .78, -.50), (.36, .42, -1.08), (.37, .10, -.94), (.37, .05, -.70)]; fl, hl = quadlegs(b, F_, H_, (.185, .110, .072, .082), (.235, .130, .078, .086), 0); fp, fc = paw(F_[3], F_[4], .150, .085, 4, .105, 1.05); hp_, hc = paw(H_[3], H_[4], .145, .080, 4, .095, 1.0)
    tor = pipe([(0, 1.28, -1.16), (0, 1.32, -.82), (0, 1.29, -.28), (0, 1.22, .26), (0, 1.38, .66)], [.24, .345, .315, .425, .355], .82, (1, 0, 0)); nk = pipe([(0, 1.34, .50), (0, 1.60, .78), (0, 1.90, 1.02), (0, 2.20, 1.14), (0, 2.44, 1.28), tuple(H0+A3((0, .01, .08)))], [.37, .270, .205, .178, .168, .180], .86, (1, 0, 0)); mus = U(.08, ell((.23, 1.32, .52), (.17, .36, .28), rotm((1, 0, 0), 20)), ell((.20, 1.18, -.82), (.19, .36, .32), rotm((1, 0, 0), -22)), ell((.17, 1.62, .42), (.13, .14, .25), rotm((1, 0, 0), 14))).mir(); tl = pipe([(0, 1.30, -.95)]+TP, [.30, .235, .185, .140, .102, .070, .046, .020], .92, (1, 0, 0))
    ink = lambda v: ss(.44, .10, v[:, 1]+.20*(noise(v*[1, .3, 1], 6, 1)-.5)); rib = lambda v: .5+.5*np.sin(v[:, 2]*17+v[:, 1]*4)
    def bt(v, n): d = 1.02-.32*noise(v, 4.5, 4, 2)+.20*ss(.3, 1, n[:, 1]); m = .60*ss(.52, .72, noise(v, 3.2, 9, 2))+.25*ss(-.1, -.8, n[:, 1]); return np.clip(mix(d, m, LV)*(1-.86*ink(v)[:, None])*(1-.7*ss(-3.0, -3.6, v[:, 2])[:, None]), .07, 2)
    b.add(U(.05, U(.09, tor, nk, mus, tl), U(.03, fl, fp).mir(), U(.03, hl, hp_).mir()), 2300, 'main', 'scale', ['root', 's1', 'chest', 'n*', 'head', 't*', 'fa', 'fb', 'fc', 'fd', 'ha', 'hb', 'hc', 'hd'], name='body', gloss=.50, step=.035, tint=bt, it=6); b.add(pipes(fc+hc).mir(), 240, 'trim', 'bone', ['fd', 'hd'], gloss=.6, step=.016, it=0, tint=lambda v, n: .85+.4*noise(v, 9, 2))
    dbelly(b, [tuple(hp((0, -.17, .02))), (0, 2.24, 1.36), (0, 1.90, 1.24), (0, 1.52, 1.10), (0, 1.12, .82), (0, .87, .40), (0, .90, -.12), (0, 1.02, -.62), (0, 1.10, -1.10), (0, 1.02, -1.55)], [.085, .10, .125, .165, .235, .275, .235, .180, .125, .070], ['root', 's1', 'chest', 'n*', 't1'], 620, .150)
    # 角とげ: 背からうなじへ、羽ペンの軸のような長いとげ
    SP = spl([hp((0, .20, -.06)), (0, 2.44, 1.10), (0, 2.12, .92), (0, 1.80, .66), (0, 1.74, .34), (0, 1.68, -.10), (0, 1.66, -.52), (0, 1.60, -.92), (0, 1.42, -1.34), (0, 1.24, -1.74), (0, 1.03, -2.16), (0, .87, -2.56), (0, .75, -2.98)], 19); L = []
    for i, q in enumerate(SP): T_ = nz(SP[max(i-1, 0)]-SP[min(i+1, 18)]); u = nz(np.cross((1, 0, 0), T_)); u = u if u[1]-u[2] > 0 else -u; f = np.interp(i, (0, 3, 9, 18), (.85, 1.15, .95, .34)); L.append((q-u*.03, nz(-T_*.72+u*.70), .52*f, .054*f+.012))
    b.add(pipes(spines(L), .006), 620, 'hair', 'none', ['root', 's1', 'chest', 'n*', 'head', 't*'], tone=.55, gloss=.6, step=.019, power=4, tint=lambda v, n: np.clip(1.2-.4*noise(v, 9, 2), .3, 1.6))
    # 頭
    def ft(q, n): e = np.linalg.norm((q*[0, 1, 1])-A3((0, EC[1], EC[2])), axis=1); d = 1.02-.25*noise(q, 6, 2, 2)+.25*ss(.4, 1, n[:, 1]); m = np.clip(.75*ss(.050, .015, np.abs(np.abs(q[:, 0])-.02-.10*ss(.9, .2, q[:, 2])))*ss(.0, .06, q[:, 1])+.4*ss(-.02, -.12, q[:, 1]), 0, 1); return np.clip(mix(d, m, LV)*(1-.6*ss(.17, .09, e)*(np.abs(q[:, 0]) > .08))[:, None]*(1-.75*ss(.80, 1.06, q[:, 2])[:, None]), .07, 2)
    X, hp, hd, lp = dhead(b, H0, HR, K, [((0, .085, .10), (.205, .185, .30)), ((.115, -.02, .16), (.105, .14, .20))], ([(0, .055, .24), (0, .0, .56), (0, -.040, .86), (0, -.090, 1.08)], [.195, .138, .118, .060]), EC, ED, ER, ([(0, -.150, .10), (0, -.190, .44), (0, -.198, .74), (0, -.178, .98)], [.140, .108, .090, .062]), up=[(.040, 1.045, .120, .022), (.092, .900, .060, .018), (.110, .770, .085, .022), (.122, .640, .050, .018)], dn=[(.036, .985, .085, .018), (.076, .820, .060, .016), (.092, .690, .050, .015)], brow=([(.055, .130, .72), (.150, .170, .52), (.236, .166, .32), (.285, .190, .02)], [.012, .034, .044, .010]), tint=ft, tris=950, wide=(1.25, .46), soc=(1.1, .52), k=.045, jt=lambda q, n: np.clip((1.0-.3*noise(q, 6, 2)-.4*ss(.3, .9, n[:, 1]))*(1-.7*ss(.75, 1.0, q[:, 2])), .1, 1.3))
    H1 = [([(.120, .195, .06), (.205, .300, -.22), (.290, .320, -.62), (.330, .250, -1.04), (.300, .230, -1.42)], .076), ([(.190, .080, .00), (.300, .100, -.20), (.390, .060, -.48), (.420, -.020, -.74)], .050), ([(.165, -.080, .06), (.255, -.130, -.10), (.310, -.200, -.30)], .038)]; b.add(X(pipes([horn(p, r) for p, r in H1]).mir()), 560, 'trim', 'bone', rigid='head', gloss=.5, step=.026*K, tint=lambda v, n: np.clip(.95-.72*ss(-.15, -.55, lp(v)[:, 2])-.25*noise(v, 9, 1), .12, 1.2))
    b.add(X(pipes([tuft((sx*x, -.235, z), (sx*.3, -.6, -.9), (0, -.6, .8), l, .040, .1, .35, .05) for sx, x, z, l in ((0, 0, .90, .22), (1, .05, .72, .19), (-1, .05, .72, .19), (1, .08, .52, .24), (-1, .08, .52, .24))], .006)), 130, 'hair', 'none', rigid='jaw', tone=.55, gloss=.6, step=.020*K)
    # 翼: 墨のしみた皮。内がわに、読めない行が紫に透ける
    TP_ = lambda u, t, V: np.clip(1.08-.36*noise(V, 4, 3, 2)-.72*ss(.52, 1.0, t+.22*(noise(V, 5, 5)-.5)), .08, 1.4); UN = lambda u, t, V: np.clip(1.12-.40*noise(V, 4, 6, 2)-.85*ss(.50, 1.0, t+.22*(noise(V, 5, 5)-.5)), .06, 1.4)
    mwing(b, 'chest', (.24, 1.72, .46), (.80, 2.10, .04), (1.52, 2.42, .56), [(3.34, 2.52, .28), (3.10, 1.98, -.78), (2.40, 1.62, -1.46), (1.56, 1.58, -1.60)], [(.26, 1.58, .16), (.24, 1.50, -.44)], 's1', r=.070, nu=5, nv=6, sc=.24, sag=.11, tint=TP_, tint2=UN, th=.008, claw=(.1, .8, .55), rag=.13, holes=((1, 5, 2), (1, 5, 3)), lines=4, lcol='#b99ae6', em2=.16, tris=420, lw=.016, gl=((1, .48, .5, .24, 0, '#d9bcff'), (2, .46, .5, .22, 5, '#d9bcff')), tone=.46, sd=5)
    for sx in (-1, 1): b.column('body', (sx*.50, 1.62, .30), (0, .02, -sx*1.0), (0, 1, 0), .150, (6, 1, 9), slot='glow', em=.55, w=.075, lift=.008); b.column('body', (sx*.42, 1.50, -.10), (0, .02, -sx*1.0), (0, 1, 0), .125, (4, 2), slot='glow', em=.45, w=.07, lift=.008)
    b.pt('head', 'head', hp((0, .12, .25))); b.pt('chest', 'chest', (0, 1.36, .5)); b.pt('center', 's1', (0, 1.3, 0)); b.pt('mouth', 'head', hp((0, -.14, 1.08))); b.pt('tip', 't6', (0, .70, -3.8)); return b

@beast('wyvern')
def wyvern():
    """尾がペン先になった飛竜。空に書いた線は、風がすぐに消してしまう"""
    MN = '#4f8f86'; b = Bst('wyvern', 1.7, dict(main=MN, sub='#f0dfb8', trim='#d9b36a', hair='#c8603c', skin='#e39a4e', leather=INK, metal='#8a8f8a', glow='#fff0b8'), tex=.75); LT, DK = to(MN, '#8fc4a8'), to(MN, '#2c5560')
    H0 = A3((0, 2.44, 1.10)); HR = rotm((1, 0, 0), 12); K = .56; EC, ED, ER = (.168, .110, .330), (.84, .10, .53), .100
    TP = [(0, 1.30, -.62), (0, 1.24, -.98), (0, 1.12, -1.36), (0, .98, -1.74), (0, .88, -2.12), (0, .84, -2.52), (0, .90, -2.98)]; NP = [(0, 1.62, .46), (0, 1.88, .74), (0, 2.14, .82), (0, 2.34, .90), tuple(H0)]
    hp = drakebones(b, [(0, 1.32, -.34), (0, 1.38, -.06), (0, 1.46, .20), (0, 1.60, .50)], NP, [.16, .13, .12, .11], TP, [.14, .11, .09, .07, .06, .07], H0, HR, K, EC, .22, ear=((.17, .14, -.02), (.46, .30, -.50)))
    H_ = [(.19, 1.30, -.12), (.31, .86, .20), (.265, .44, -.30), (.28, .085, -.12), (.28, .04, .12)]; b.limb('h', 'root', H_, [.19, .11, .07, .08]); hl = pipe([H_[0], (.26, 1.06, .08), H_[1], (.285, .64, -.02), H_[2], (.272, .26, -.21), H_[3]], [.215, .190, .115, .078, .058, .056, .062], .82, (1, 0, 0)); hp_, hc = paw(H_[3], H_[4], .125, .065, 3, .125, 1.35); sp = [([(.28, .10, -.17), (.28, .10, -.26), (.28, .035, -.33)], [.040, .032, .004])]
    tor = pipe([(0, 1.30, -.60), (0, 1.33, -.32), (0, 1.38, .0), (0, 1.47, .28), (0, 1.62, .48)], [.17, .245, .275, .305, .225], .86, (1, 0, 0)); nk = pipe([(0, 1.56, .36), (0, 1.76, .64), (0, 2.02, .80), (0, 2.22, .85), (0, 2.36, .93), tuple(H0+A3((0, .01, .04)))], [.245, .175, .128, .112, .110, .118], .9, (1, 0, 0)); keel = ell((0, 1.22, .22), (.10, .16, .30), rotm((1, 0, 0), -18)); tl = pipe([(0, 1.31, -.45)]+TP[:-1]+[(0, .86, -2.70)], [.21, .165, .130, .098, .072, .052, .040, .034], .95, (1, 0, 0))
    ink = lambda v: ss(.36, .08, v[:, 1]+.16*(noise(v*[1, .3, 1], 7, 1)-.5))
    def bt(v, n): d = 1.06-.30*noise(v, 6, 4, 2)-.16*ss(.3, 1, n[:, 1]); m = .7*ss(.1, -.7, n[:, 1])+.4*ss(.55, .72, noise(v, 4.5, 9, 2)); k = ss(.45, .95, n[:, 1])*ss(.42, .60, noise(v*[.4, 1, 3.2], 3.2, 6))*.75; c = mix(d, m*(1-k), LT); return np.clip((c*(1-k[:, None])+k[:, None]*DK)*(1-.85*ink(v)[:, None])*(1-.80*ss(-2.2, -2.6, v[:, 2])[:, None]), .07, 2)
    b.add(U(.045, U(.07, tor, nk, keel, tl), U(.025, hl, hp_, pipes([(sp[0][0][:2], sp[0][1][:2])])).mir()), 1850, 'main', 'scale', ['root', 's1', 'chest', 'n*', 'head', 't*', 'ha', 'hb', 'hc', 'hd'], name='body', gloss=.35, step=.029, tint=bt, it=6); b.add(pipes(hc+[(sp[0][0][1:], [.030, .004])]).mir(), 170, None, 'bone', ['hd', 'hc'], col=INK, gloss=.8, step=.015, it=0)
    dbelly(b, [tuple(hp((0, -.16, .04))), (0, 2.20, 1.00), (0, 1.94, .92), (0, 1.64, .78), (0, 1.32, .58), (0, 1.12, .26), (0, 1.10, -.10), (0, 1.14, -.46), (0, 1.13, -.86)], [.052, .062, .072, .095, .135, .150, .135, .100, .055], ['root', 's1', 'chest', 'n*', 't1'], 420, .105, step=.027, sag=.013)
    # ペン先の尾
    nb = I(.004, pipe([(0, .845, -2.56), (0, .85, -2.70), (0, .875, -2.90), (0, .945, -3.26)], [.040, .118, .096, .004], .34, (0, 1, 0)), S(lambda p: -(np.hypot(p[:, 0], p[:, 2]+2.80)-.024)), S(lambda p: -np.maximum(np.abs(p[:, 0])-.0045, np.maximum(p[:, 2]+2.80, -p[:, 2]-3.3)))); b.add(nb, 300, 'trim', 'metal', rigid='t6', name='nib', step=.0125, gloss=.85, tone=.52, tint=lambda v, n: np.clip(1.05-.95*ss(-2.93, -3.06, v[:, 2]+.05*(noise(v, 20, 3)-.5)), .06, 1.2)); b.add(pipe([(0, .845, -2.48), (0, .845, -2.60)], [.058, .062], .8, (0, 1, 0)), 60, 'hair', 'none', ['t5', 't6'], step=.02, gloss=.5)
    SP = spl([hp((0, .20, .0)), (0, 2.28, .74), (0, 2.02, .64), (0, 1.82, .42), (0, 1.76, .14), (0, 1.62, -.18), (0, 1.54, -.52), (0, 1.40, -.94), (0, 1.22, -1.36), (0, 1.05, -1.74)], 14); L = []
    for i, q in enumerate(SP): T_ = nz(SP[max(i-1, 0)]-SP[min(i+1, 13)]); u = nz(np.cross((1, 0, 0), T_)); u = u if u[1]-u[2] > 0 else -u; f = np.interp(i, (0, 3, 8, 13), (.9, 1.0, .75, .4)); L.append((q-u*.02, nz(-T_*.85+u*.52), .30*f, .050*f+.008))
    b.add(pipes(spines(L, .24), .005), 420, 'hair', 'none', ['root', 's1', 'chest', 'n*', 'head', 't*'], tone=.52, gloss=.35, step=.0165, power=4, tint=lambda v, n: np.clip(1.15-.4*noise(v, 9, 2), .3, 1.4))
    def ft(q, n): e = np.linalg.norm((q*[0, 1, 1])-A3((0, EC[1], EC[2])), axis=1); d = 1.06-.22*noise(q, 6, 2, 2)-.12*ss(.4, 1, n[:, 1]); m = np.clip(ss(.0, -.10, q[:, 1]+.05*(noise(q, 9, 4)-.5)), 0, 1); return np.clip(mix(d, m, LT)*(1-.55*ss(.19, .10, e)*(np.abs(q[:, 0]) > .07))[:, None]*(1-.85*ss(.84, 1.04, q[:, 2]-.3*(q[:, 1]))[:, None]), .06, 2)
    X, hp, hd, lp = dhead(b, H0, HR, K, [((0, .085, .10), (.190, .180, .28)), ((.095, -.02, .16), (.095, .13, .19))], ([(0, .065, .22), (0, .030, .54), (0, -.010, .86), (0, -.085, 1.12), (0, -.175, 1.20)], [.180, .118, .090, .055, .012]), EC, ED, ER, ([(0, -.145, .10), (0, -.180, .44), (0, -.186, .74), (0, -.170, .94)], [.125, .092, .070, .040]), up=[(.066, .860, .055, .017), (.082, .740, .070, .018), (.094, .620, .050, .016)], dn=[(.052, .800, .050, .015), (.068, .680, .045, .014)], brow=([(.060, .150, .62), (.140, .195, .46), (.205, .205, .26), (.235, .180, .06)], [.010, .026, .032, .010]), tint=ft, tris=800, wide=(1.2, .50), soc=(1.1, .58), k=.04, jt=lambda q, n: np.clip((1.0-.3*noise(q, 6, 2)-.4*ss(.3, .9, n[:, 1]))*(1-.8*ss(.74, .92, q[:, 2])), .1, 1.3))
    b.add(X(pipes([horn(p, r) for p, r in (([(.110, .215, .02), (.150, .330, -.22), (.180, .370, -.56), (.200, .350, -.90)], .056), ([(.175, .110, -.02), (.270, .150, -.20), (.330, .150, -.44)], .038))]).mir()), 260, 'trim', 'bone', rigid='head', gloss=.5, step=.026*K, tint=lambda v, n: np.clip(1.05-.75*ss(-.35, -.70, lp(v)[:, 2])-.25*noise(v, 9, 1), .12, 1.2))
    for k, sx in (('L', 1), ('R', -1)):       # 頬のひれ
        m = A3((sx, 1, 1)); Q = np.zeros((4, 7, 3)); R0, R1 = A3((.185, .150, -.02)), A3((.150, -.120, .02))
        for i in range(7):
            q = np.radians(np.linspace(38, -44, 7)[i]); d_ = A3((.62, np.sin(q)*.95, -.95+.2*abs(np.sin(q)))); L_ = (.50, .34, .56, .36, .50, .28, .34)[i]
            for j in range(4): Q[j, i] = hp((R0*(1-i/6)+R1*(i/6)+d_*L_*(j/3)+A3((0, 0, .04))*np.sin(np.pi*j/3)*(1 if i % 2 else -.5))*m)
        Q = Q if sx > 0 else Q[:, ::-1]; b.sheet(Q, ['ear'+k]*28, 'hair', 'skin', surf='none', tone=.50, tone2=.50, th=.006, gloss=.25, ao=1.0, tint=lambda u, t, V: np.clip(1.10-.85*ss(.70, 1.02, t), .08, 1.2), tint2=lambda u, t, V: np.clip(1.08-.8*ss(.72, 1.02, t), .1, 1.2))
    UP = lambda u, t, V: np.clip(1.06-.34*noise(V, 5, 3, 2)-.75*ss(.74, 1.02, t+.12*(noise(V, 7, 5)-.5)), .08, 1.4)
    mwing(b, 'chest', (.22, 1.66, .34), (.78, 2.02, -.10), (1.46, 2.30, .40), [(3.52, 2.34, .06), (3.10, 1.80, -.94), (2.16, 1.48, -1.30), (1.24, 1.46, -1.12)], [(.24, 1.54, .10), (.20, 1.44, -.34)], 's1', r=.062, nu=4, nv=6, sc=.20, sag=.10, tint=UP, tint2=UP, th=.007, claw=(.1, .6, .75), rag=.03, lines=4, lcol='#8a5a34', em2=.05, tris=420, lw=.015, gl=((0, .46, .5, .20, 7, '#7a4a30'), (1, .48, .5, .22, 1, '#7a4a30')), tone=.48, sd=9)
    b.pt('head', 'head', hp((0, .12, .25))); b.pt('chest', 'chest', (0, 1.5, .3)); b.pt('center', 's1', (0, 1.4, 0)); b.pt('mouth', 'head', hp((0, -.14, 1.04))); b.pt('tip', 't6', (0, .94, -3.24)); return b

def tablet(c, u, v, w, h, th, sd=0, chip=.35):      # 石板: 頭のまるい板。c 下のまんなか u 右 v 上
    c, u, v = A3(c), nz(u), nz(v); n = np.cross(u, v); g = np.random.default_rng(sd); K = [(g.choice([-1, 1])*g.uniform(.5, 1), g.uniform(.5, 1), g.uniform(.80, 1.02)) for _ in range(2)]
    def f(p): q = p-c; x, y, z = q @ u, q @ v, q @ n; d = np.where(y > h-w, np.hypot(x, y-(h-w))-w, np.abs(x)-w); d = np.maximum(np.maximum(d, -y), np.abs(z)-th); return np.maximum.reduce([d]+[(x*a/w+(y/h)*e)*.7*w/1.2-k*w*.62 for a, e, k in K]) if chip else d
    return S(f)
@beast('sand_dragon')
def sand_dragon():
    """砂に埋もれた石板を背負って生まれる竜。えりを広げると、裏に古い碑文がならぶ"""
    MN = '#c8ad80'; b = Bst('sand_dragon', 1.8, dict(main=MN, sub='#ecdcb2', trim='#b98d62', hair='#9a5f42', skin='#4f9f95', leather=INK, metal='#8a8f8a', glow='#a4fff0'), tex=.6); LT, DK = to(MN, '#efe2c2'), to(MN, '#94603f')
    H0 = A3((0, 1.30, 1.66)); HR = rotm((1, 0, 0), 9); K = .84; EC, ED, ER = (.215, .150, .400), (.66, .46, .60), .078
    TP = [(0, .84, -1.36), (0, .74, -1.78), (0, .58, -2.22), (0, .42, -2.66), (0, .32, -3.10), (0, .30, -3.54)]; NP = [(0, 1.02, .70), (0, 1.14, 1.04), (0, 1.25, 1.36), tuple(H0)]
    hp = drakebones(b, [(0, .86, -.95), (0, .90, -.45), (0, .90, .08), (0, .98, .66)], NP, [.30, .26, .24], TP, [.26, .21, .17, .13, .12], H0, HR, K, EC, .34, ear=((.24, .06, -.04), (.80, .30, -.50)))
    F_ = [(.38, .86, .58), (.66, .66, .34), (.62, .31, .58), (.66, .095, .66), (.68, .04, .92)]; H_ = [(.36, .84, -.96), (.68, .64, -.66), (.62, .33, -1.14), (.66, .095, -1.02), (.68, .04, -.76)]; fl, hl = quadlegs(b, F_, H_, (.205, .135, .100, .110), (.245, .150, .100, .110), 0); fp, fc = paw(F_[3], F_[4], .200, .090, 4, .125, 1.05); hp_, hc = paw(H_[3], H_[4], .190, .085, 4, .110, 1.0)
    tor = pipe([(0, .84, -1.32), (0, .88, -.94), (0, .84, -.28), (0, .84, .34), (0, .98, .74)], [.29, .45, .54, .51, .41], .74, (0, 1, 0)); nk = pipe([(0, .96, .50), (0, 1.06, .92), (0, 1.20, 1.28), tuple(H0+A3((0, -.02, .02)))], [.43, .345, .290, .280], .84, (0, 1, 0)); tl = pipe([(0, .88, -1.0)]+TP[:-1]+[(0, .30, -3.36)], [.42, .335, .260, .195, .145, .105, .085], .86, (0, 1, 0)); mus = U(.06, ell((.32, .92, .56), (.22, .24, .28)), ell((.30, .90, -.98), (.24, .27, .30))).mir()
    st = lambda v: .5+.5*np.sin(v[:, 2]*8.5+1.4*np.abs(v[:, 0])+2.2*noise(v, 2.2, 8)); ink = lambda v: ss(.26, .06, v[:, 1]+.12*(noise(v*[1, .3, 1], 7, 1)-.5))
    def bt(v, n): d = 1.08-.30*noise(v, 5, 4, 2)-.10*ss(.3, 1, n[:, 1]); k = ss(.70, .92, st(v))*ss(-.1, .5, n[:, 1])*.75; m = np.clip(.8*ss(.0, -.7, n[:, 1])+.45*ss(.55, .7, noise(v, 3.4, 9, 2)), 0, 1)*(1-k); return np.clip((mix(d, m, LT)*(1-k[:, None])+k[:, None]*DK)*(1-.84*ink(v)[:, None]), .07, 2)
    b.add(U(.05, U(.09, tor, nk, tl, mus), U(.03, fl, fp).mir(), U(.03, hl, hp_).mir()), 2250, 'main', 'scale', ['root', 's1', 'chest', 'n*', 'head', 't*', 'fa', 'fb', 'fc', 'fd', 'ha', 'hb', 'hc', 'hd'], name='body', gloss=.22, step=.036, tint=bt, it=6); b.add(pipes(fc+hc).mir(), 240, None, 'bone', ['fd', 'hd'], col=INK, gloss=.75, step=.018, it=0)
    dbelly(b, [tuple(hp((0, -.20, .10))), (0, 1.00, 1.44), (0, .80, 1.06), (0, .58, .66), (0, .465, .20), (0, .45, -.34), (0, .55, -.90), (0, .60, -1.34), (0, .52, -1.80)], [.17, .20, .24, .30, .34, .33, .27, .20, .13], ['root', 's1', 'chest', 'n*', 't1'], 460, .20, sag=.018)
    # 背の石板
    g = np.random.default_rng(4); BK = [(1.36, 1.10, .10, .20), (1.52, .72, .13, .28), (1.44, .34, .17, .38), (1.42, -.08, .19, .46), (1.42, -.52, .18, .42), (1.36, -.94, .155, .34), (1.18, -1.34, .125, .26), (.98, -1.74, .10, .20), (.76, -2.18, .08, .15), (.56, -2.62, .065, .12)]; bn_ = ['n2', 'n1', 'chest', 's1', 's1', 'root', 't1', 't2', 't3', 't4']; yb = lambda z: np.interp(z, (-2.7, -2.2, -1.75, -1.34, -.94, -.5, 0, .35, .72, 1.10), (.50, .71, .93, 1.13, 1.26, 1.26, 1.24, 1.24, 1.26, 1.30))
    for i, (_, z, w, h) in enumerate(BK):
        for sx in (1, -1):
            zz = z+(.10 if sx > 0 else -.08); tl_ = np.radians(20+4*g.normal())*sx; vv = nz((np.sin(tl_), np.cos(tl_), -.38)); uu = nz(np.cross(vv, (np.cos(tl_)*sx, -np.sin(tl_)*sx, 0))); uu = nz((0.0, .38*np.cos(tl_), 1.0)); c = A3((sx*(.11+.20*w), yb(zz)-.07, zz)); hh = h*g.uniform(.86, 1.12); nm = f'tb{i}{"L" if sx > 0 else "R"}'; tone_ = g.uniform(.44, .56)
            b.add(tablet(c, uu, vv, w*g.uniform(.9, 1.05), hh, .030+.03*w, i*2+(sx > 0)), 46 if i < 7 else 28, 'trim', 'stone', rigid=bn_[i], name=nm, tone=tone_, step=.026 if i < 7 else .020, gloss=.08, power=3, tint=lambda v, n, c=c, hh=hh: np.clip(1.08-.30*noise(v, 12, 2, 2)-.45*ss(c[1]+.10, c[1]-.02, v[:, 1]), .3, 1.3))
            if 1 < i < 6: n_ = np.cross(uu, vv)*sx; [b.glyph(nm, c+vv*(hh*.62-q*w*.78)+n_*.05, uu*sx, vv, w*.66, (i*3+q*4+(sx > 0)) % 10, slot='glow' if (i+q) % 3 == 0 else 'leather', em=.55 if (i+q) % 3 == 0 else 0, w=.10, lift=.005) for q in range(2 if i in (3, 4) else 1)]
    # 頭: 砂をすくう広い鼻づら
    def ft(q, n): d = 1.08-.26*noise(q, 6, 2, 2)-.10*ss(.4, 1, n[:, 1]); m = np.clip(.9*ss(.02, -.12, q[:, 1]), 0, 1); k = ss(.55, .72, noise(q, 4.5, 6, 2))*ss(.02, .10, q[:, 1])*.7*(1-m); e = np.linalg.norm(q*[0, 1, 1]-A3((0, EC[1], EC[2])), axis=1); return np.clip((mix(d, m, LT)*(1-k[:, None])+k[:, None]*DK)*(1-.55*ss(.15, .07, e)*(np.abs(q[:, 0]) > .1))[:, None]*(1-.80*ss(.98, 1.12, q[:, 2]+.05*(noise(q, 9, 4)-.5)))[:, None], .06, 2)
    X, hp, hd, lp = dhead(b, H0, HR, K, [((0, .05, .08), (.275, .165, .28)), ((.150, -.03, .18), (.140, .140, .24)), ((.200, .120, .38), (.080, .075, .100))], ([(0, .035, .22), (0, -.010, .54), (0, -.045, .84), (0, -.060, 1.04)], [.255, .215, .215, .165]), EC, ED, ER, ([(0, -.165, .10), (0, -.200, .44), (0, -.208, .78), (0, -.196, 1.00)], [.215, .190, .180, .135]), up=[(.060, 1.120, .060, .020), (.130, 1.040, .095, .024), (.175, .900, .060, .020), (.180, .760, .080, .022), (.180, .620, .055, .019)], dn=[(.100, 1.000, .075, .020), (.148, .860, .055, .018), (.155, .720, .055, .018)], brow=([(.130, .170, .52), (.195, .225, .42), (.225, .200, .28), (.225, .130, .12)], [.012, .030, .034, .012]), mth=([(0, -.165, 1.30), (0, -.160, .82), (0, -.150, .50), (0, -.176, .20)], [.26, .26, .28, .26]), tint=ft, tris=900, wide=(1.1, .62), sq=.56, mn=(0, 1, 0), nost=(.075, .035, 1.10), jt=lambda q, n: np.clip((1.02-.3*noise(q, 6, 2)-.4*ss(.3, .9, n[:, 1]))*(1-.7*ss(.86, 1.05, q[:, 2])), .1, 1.3))
    b.add(X(pipes([horn([(0, .040, .84), (0, .130, .90), (0, .260, .86)], .058)]+[horn([(sx*.150, .160, .06), (sx*.200, .270, -.10), (sx*.220, .300, -.32)], .046) for sx in (-1, 1)])), 170, 'trim', 'bone', rigid='head', gloss=.4, step=.026*K, tone=.60, tint=lambda v, n: np.clip(1.08-.25*noise(v, 9, 1), .2, 1.2))
    # えり: 開くと裏に碑文
    for k, sx in (('L', 1), ('R', -1)):
        m = A3((sx, 1, 1)); N_ = 13; Q = np.zeros((6, N_, 3)); AN = np.radians(np.linspace(96, -58, N_))
        for i in range(N_):
            a_ = AN[i]; r0 = A3((.10+.14*np.cos(a_), .02+.15*np.sin(a_), -.02)); d_ = A3((np.cos(a_)*.96, np.sin(a_)*.98, -.42)); L_ = .92*(1.0 if i % 2 == 0 else .82)*(1-.26*(i/(N_-1)))
            for j in range(6): t = j/5; Q[j, i] = hp((r0+d_*L_*t+A3((0, 0, .10))*np.sin(np.pi*t*.8)+A3((0, 0, .022*t if i % 2 else -.022*t)))*m)
        fl_ = np.cross(Q[3, 3]-Q[1, 3], Q[3, 8]-Q[3, 3]) @ hd((0, 0, 1)) < 0; Q = Q[:, ::-1] if fl_ else Q; rb = lambda u: .72+.28*np.abs(np.cos(u*(N_-1)*np.pi/2))
        b.sheet(Q, ['ear'+k]*(6*N_), 'skin', 'main', surf='none', tone=.52, tone2=.50, th=.012, gloss=.2, ao=1.0, name='fr'+k, em=.10, tint=lambda u, t, V, rb=rb: np.clip((1.10-.72*ss(.78, 1.0, t)-.55*ss(.22, .0, t))*rb(u), .08, 1.3), tint2=lambda u, t, V, rb=rb: np.clip((1.08-.70*ss(.80, 1.0, t))*rb(u), .08, 1.3))
        for i in range(1, N_-1, 2):
            for q in range(2 if i < 9 else 1): a_ = AN[i]; r0 = A3((.10+.14*np.cos(a_), .02+.15*np.sin(a_), -.02)); d_ = A3((np.cos(a_)*.96, np.sin(a_)*.98, -.42)); p_ = r0+d_*(.60-.21*q)*(1-.26*(i/(N_-1)))+A3((0, 0, .10)); vv = nz(hd(d_*m)); uu = nz(np.cross(vv, hd((0, 0, 1)))); b.glyph('fr'+k+'+', hp(p_*m), uu, vv, .165-.02*q, (i+q*5+(sx > 0)*3) % 10, slot='glow', em=.25, w=.10, lift=.010)
    # 尾のこん棒: 石板のかたまり
    b.add(U(0, *[tablet((0, .31, -3.40-.02*i), nz((np.sin(a_), np.cos(a_), 0)), nz((np.cos(a_)*.8, -np.sin(a_)*.8, -.75)), .12, .30-.03*(i % 2), .034, 40+i) for i, a_ in enumerate(np.arange(5)*2*np.pi/5+.3)], facet((0, .31, -3.44), (.13, .12, .17), 8, 3)), 210, 'trim', 'stone', rigid='t5', step=.026, gloss=.08, tone=.48, power=3, tint=lambda v, n: np.clip(1.05-.3*noise(v, 10, 2, 2)-.75*ss(-3.52, -3.72, v[:, 2]), .1, 1.2))
    b.pt('head', 'head', hp((0, .12, .25))); b.pt('chest', 'chest', (0, .95, .5)); b.pt('center', 's1', (0, .9, 0)); b.pt('mouth', 'head', hp((0, -.14, 1.10))); b.pt('tip', 't5', (0, .31, -3.62)); return b

@beast('dragon_zombie')
def dragon_zombie():
    """骨になってもまだ、あばらの中に一冊の本を守っている竜。続きを読んでくれる人を待っている"""
    MN = '#6d705a'; b = Bst('dragon_zombie', 1.9, dict(main=MN, sub='#a39f86', trim='#d8cfb0', hair='#5f7048', skin='#8d8468', leather=INK, metal='#a8894a', glow='#b4ff9a'), tex=.6); DK = to(MN, '#2f3a2c')
    H0 = A3((0, 1.98, 1.76)); HR = rotm((1, 0, 0), 20); K = .78; EC, ED, ER = (.165, .100, .350), (.80, .12, .56), .100
    TP = [(0, 1.30, -1.24), (0, 1.18, -1.62), (0, 1.00, -2.04), (0, .80, -2.46), (0, .64, -2.88), (0, .56, -3.30), (0, .58, -3.72)]; NP = [(0, 1.54, .70), (0, 1.80, 1.04), (0, 2.02, 1.30), (0, 2.08, 1.54), tuple(H0)]
    hp = drakebones(b, [(0, 1.36, -.86), (0, 1.42, -.36), (0, 1.44, .14), (0, 1.52, .70)], NP, [.15, .13, .12, .12], TP, [.13, .11, .09, .08, .07, .06], H0, HR, K, EC, .26)
    F_ = [(.30, 1.34, .50), (.42, .82, .26), (.40, .37, .50), (.42, .09, .58), (.42, .05, .82)]; H_ = [(.24, 1.28, -.88), (.42, .78, -.50), (.36, .42, -1.08), (.38, .09, -.94), (.38, .05, -.70)]; quadlegs(b, F_, H_, (.13, .10, .08, .09), (.15, .11, .08, .09), 0); BT = lambda v, n: np.clip(1.06-.34*noise(v, 9, 3, 2)-.30*ss(.0, -.8, n[:, 1])-.62*ss(.22, .04, v[:, 1]), .10, 1.2)
    # 骨: 背骨と、あばらと、脚
    AX = spl([tuple(H0-A3((0, .0, .02)))]+NP[-2:0:-1]+[(0, 1.60, .60), (0, 1.56, .14), (0, 1.52, -.36), (0, 1.44, -.86)]+TP, 47); K_ = []; vr = np.interp(np.arange(47), (0, 12, 20, 26, 46), (.066, .078, .092, .080, .020)); K_.append((AX, list(vr*.52), None, None, 90))
    for i in range(1, 46): T_ = nz(AX[i-1]-AX[i+1]); u = nz(np.cross((1, 0, 0), T_)); u = u if u[1]-u[2]*.5 > 0 else -u; r = vr[i]; K_.append(([AX[i]-T_*r*.42, AX[i]+T_*r*.42], [r, r], None, None, 2)); i % 2 or K_.append(([AX[i]+u*r*.5, AX[i]+u*r*1.6-T_*r*.7, AX[i]+u*r*(3.0 if i < 30 else 2.1)-T_*r*2.0], [r*.55, r*.42, .004], .5, (1, 0, 0), 5))
    b.add(pipes(K_, .006), 1750, 'trim', 'bone', ['root', 's1', 'chest', 'n*', 'head', 't*'], step=.0215, name='spine', tint=BT, gloss=.3, it=6)
    RB = []
    for i, z in enumerate(np.linspace(.60, -.46, 7)): w = (.30, .37, .40, .40, .37, .32, .25)[i]; yb = (.86, .80, .80, .84, .92, 1.02, 1.14)[i]; y0 = np.interp(z, (-.5, .14, .6), (1.50, 1.55, 1.60)); cl = i < 4; RB.append(([(.03, y0, z), (w*.72, y0-.02, z-.06), (w, (y0+yb)/2+.10, z-.10), (w*.80, yb+.10, z-.02), ((.05 if cl else w*.50), yb, z+.06)], [.034, .036, .033, .029, .022 if cl else .008], .8, (1, 0, 0), 15))
    b.add(U(.01, pipes(RB, .004).mir(), pipe([(0, .84, .70), (0, .80, .36), (0, .84, .06)], [.030, .052, .020], .5, (0, 1, 0)), pipe([(.06, 1.60, .52), (.24, 1.62, .46), (.33, 1.40, .50)], [.05, .115, .06], .28, (.9, .3, 0)).mir(), pipe([(0, 1.46, -.86), (.17, 1.42, -.92), (.24, 1.26, -.90)], [.07, .100, .075], .55, (.2, 1, 0)).mir(), pipe([(.20, 1.34, -.86), (.10, 1.10, -1.06), (.0, 1.06, -1.10)], [.05, .032, .03]).mir()), 1300, 'trim', 'bone', ['root', 's1', 'chest'], step=.0225, name='ribs', tint=BT, gloss=.3, it=6)
    LG = []
    for P_, r in ((F_, .062), (H_, .066)):
        P_ = [A3(q) for q in P_]
        for i in range(3): p, q = P_[i], P_[i+1]; LG.append(([p, p*.86+q*.14, p*.5+q*.5, p*.14+q*.86, q], [r*1.35, r*1.02, r*.62, r*.95, r*1.20], None, None, 11)); i == 1 and LG.append(([p*.9+q*.1+A3((.05, 0, .02)), p*.5+q*.5+A3((.055, 0, .035)), p*.1+q*.9+A3((.03, 0, .02))], [r*.35, r*.30, r*.35], None, None, 7))
        d = nz(P_[4]-P_[3]); LG += [([P_[3]+A3((o*.4, .0, .02)), P_[3]+A3((o, .035, .15)), P_[3]+A3((o*1.25, .0, .27)), P_[3]+A3((o*1.35, -.055, .35))], [.040, .030, .030, .004], None, None, 10) for o in (-.085, 0, .085)]
    b.add(pipes(LG, .010).mir(), 1150, 'trim', 'bone', ['fa', 'fb', 'fc', 'fd', 'ha', 'hb', 'hc', 'hd', 'chest', 'root'], step=.0215, name='legs', tint=BT, gloss=.3)
    # 皮の残り
    hide = U(.05, pipe([(0, 1.36, -1.06), (0, 1.36, -.70), (0, 1.32, -.20), (0, 1.28, .30), (0, 1.40, .66), (0, 1.70, .92), (0, 1.94, 1.20), (0, 2.02, 1.46)], [.22, .30, .33, .40, .33, .20, .150, .120], .86, (1, 0, 0)), pipe([(.26, 1.24, -.86), (.36, 1.00, -.66)], [.21, .15]).mir()); hol = lambda p: (.52+.30*ss(1.35, 1.0, p[:, 1])-.10*ss(1.5, 1.7, p[:, 1])-noise(p*[1, .55, 1], 4.4, 17, 2))*.16; b.add(I(.004, D(.002, hide.off(.012), hide.off(-.004)), S(hol), S(lambda p: 1.02-p[:, 1]+.18*(noise(p*[1, .2, 1], 8, 5)-.5))), 760, 'main', 'scale', ['root', 's1', 'chest', 'n*', 'ha'], step=.0275, name='hide', gloss=.2, tint=lambda v, n: np.clip(1.05-.40*noise(v, 6, 4, 2)-.5*ss(1.25, 1.02, v[:, 1]), .2, 1.3), power=3, it=2)
    # あばらの中の本
    BR = rotm((1, 0, 0), 14) @ rotm((0, 1, 0), 18); bc = A3((0, 1.20, .16)); bx = lambda c, h, r=.006: box(tuple(bc+BR @ A3(c)), h, r, BR); b.add(U(0, bx((-.072, 0, 0), (.012, .200, .150)), bx((.072, 0, 0), (.012, .200, .150)), bx((0, 0, -.148), (.080, .200, .013))), 70, None, 'leather', rigid='s1', step=.022, col='#9a4a3c', gloss=.35, name='book'); b.add(bx((0, 0, .004), (.060, .185, .138)), 24, 'trim', 'paper', rigid='s1', step=.03, tone=.60, tint=lambda v, n: .92+.16*np.sin(v @ BR[:, 0]*420)); b.glyph('book', bc+BR @ A3((.09, .03, 0)), BR @ A3((0, 0, -1)), BR @ A3((0, 1, 0)), .17, 3, slot='glow', em=.8, w=.09); b.glyph('book', bc+BR @ A3((-.09, .03, 0)), BR @ A3((0, 0, 1)), BR @ A3((0, 1, 0)), .17, 6, slot='glow', em=.8, w=.09)
    b.card([tuple(bc+BR @ A3((0, -.18, .10))), tuple(bc+BR @ A3((.01, -.30, .14))), tuple(bc+A3((.02, -.44, .15))), tuple(bc+A3((-.01, -.56, .13)))], [.022, .022, .022, .022], (0, 0, 1), ['s1']*4, 'metal', 'cloth', tone=.52, ridge=0, edge=1, tint=lambda t, k: 1-.8*ss(.7, 1, t))
    # 頭: どくろ
    def ft(q, n): e = np.linalg.norm(q*[0, 1, 1]-A3((0, EC[1], EC[2])), axis=1); return np.clip((1.08-.36*noise(q, 7, 2, 2)-.30*ss(.0, -.8, n[:, 1])-.40*ss(-.05, -.25, q[:, 2]))*(1-.80*ss(.140, .085, e)*(np.abs(q[:, 0]) > .06)), .08, 1.2)
    X, hp, hd, lp = dhead(b, H0, HR, K, [((0, .085, .10), (.185, .165, .27)), ((.130, -.035, .20), (.060, .070, .20))], ([(0, .045, .28), (0, .005, .60), (0, -.020, .90), (0, -.060, 1.10)], [.145, .105, .100, .050]), EC, ED, ER, ([(0, -.150, .06), (0, -.205, .40), (0, -.205, .74), (0, -.178, 1.00)], [.120, .052, .070, .056]), up=[(.036, 1.060, .110, .019), (.074, .950, .080, .018), (.084, .840, .110, .021), (.088, .730, .070, .017), (.092, .620, .085, .017), (.098, .510, .055, .015)], dn=[(.034, .990, .095, .017), (.060, .880, .075, .016), (.068, .770, .085, .016), (.074, .660, .055, .014)], brow=([(.070, .130, .56), (.130, .180, .46), (.200, .180, .28), (.225, .110, .10)], [.010, .026, .030, .014]), tint=ft, slot='trim', jslot='trim', surf='bone', tris=950, soc=(1.15, 1.05), wide=(.62, .62), rings=((1.0, 'glow', .9), (.55, '#f2ffe0', 1.0)), k=.035, holes=(ell((.040, .040, .96), (.026, .050, .085), rotm((0, 0, 1), 18)).mir(), ell((.165, -.030, .10), (.05, .045, .11)).mir()), jt=lambda q, n: np.clip(1.05-.35*noise(q, 7, 2, 2)-.3*ss(.0, -.8, n[:, 1]), .2, 1.2), tooth='#e6dcbc')
    H1 = [([(.115, .190, .04), (.200, .300, -.20), (.280, .330, -.56), (.310, .270, -.94)], .064), ([(.185, .070, .00), (.290, .080, -.20), (.360, .030, -.44)], .044)]; b.add(X(U(0, pipes([horn(p, r) for p, r in H1]), pipes([horn([M_(q) for q in H1[1][0]], H1[1][1])]), D(.004, pipes([([M_(q) for q in H1[0][0][:3]], [.064, .058, .046])]), facet((-.285, .330, -.52), (.12, .12, .16), 7, 8)))), 420, 'trim', 'bone', rigid='head', gloss=.4, step=.026*K, tone=.42, tint=lambda v, n: np.clip(1.05-.7*ss(-.45, -.85, lp(v)[:, 2])-.25*noise(v, 9, 1), .12, 1.2))
    b.add(X(pipes([tuft((sx*x, -.215, z), (sx*.1, -1, -.1), (0, 0, 1), l, .026, .02, .6, .08) for sx, x, z, l in ((1, .02, .96, .26), (-1, .05, .80, .16), (1, .06, .60, .34), (-1, .06, .46, .22))], .004)), 130, 'leather', 'none', rigid='jaw', gloss=.85, step=.018*K)
    UP = lambda u, t, V: np.clip(1.02-.46*noise(V, 5, 3, 2)-.62*ss(.56, 1.0, t+.3*(noise(V, 6, 5)-.5)), .12, 1.3)
    mwing(b, 'chest', (.22, 1.70, .44), (.80, 2.06, .02), (1.50, 2.36, .52), [(3.20, 2.44, .24), (2.98, 1.90, -.80), (2.30, 1.54, -1.44), (1.50, 1.50, -1.56)], [(.24, 1.56, .16), (.22, 1.48, -.44)], 's1', r=.052, slot='main', under='skin', nu=6, nv=6, sc=.22, sag=.10, tint=UP, tint2=UP, th=.007, claw=(.1, .8, .55), rag=.30, holes=((0, 5, 1), (0, 5, 2), (0, 4, 2), (0, 3, 4), (1, 5, 3), (1, 5, 4), (1, 4, 4), (1, 3, 1), (2, 5, 1), (2, 5, 2), (2, 4, 1), (2, 2, 3), (2, 3, 3), (3, 5, 2), (3, 4, 2), (3, 5, 3)), lines=4, lcol='#4a4636', arms='trim', atone=.46, asurf='bone', tris=460, lw=.014, gl=((1, .40, .5, .20, 2, '#3d3a2c'),), tone=.46, sd=7)
    b.pt('head', 'head', hp((0, .12, .25))); b.pt('chest', 'chest', (0, 1.36, .5)); b.pt('center', 's1', (0, 1.3, 0)); b.pt('mouth', 'head', hp((0, -.14, 1.08))); b.pt('tip', 't6', (0, .58, -3.7)); return b

@beast('chaos_dragon')
def chaos_dragon():
    """べつべつの物語の頁を、まちがえて一冊に綴じてしまった竜。白い頭は初めから、黒い頭は終わりから、同時に語ろうとする"""
    MN = '#bfb5ae'; b = Bst('chaos_dragon', 2.0, dict(main=MN, sub='#a79db4', trim='#d9cfb6', hair='#6a5a94', skin='#bfb5ae', leather=INK, metal='#b08a4c', glow='#ffcfe8'), tex=.55); PP, IK = to(MN, '#f0e8d6'), to(MN, '#241f33'); GR = to(MN, '#7d749a')
    H0 = A3((-.36, 2.66, 1.46)); HR = rotm((0, 1, 0), -9) @ rotm((1, 0, 0), 12); K = .74; EC, ED, ER = (.178, .112, .360), (.80, .06, .58), .092; H2 = A3((.42, 2.20, 1.84)); R2 = rotm((0, 1, 0), 11) @ rotm((1, 0, 0), 18); K2 = .70
    TP = [(0, 1.38, -1.28), (0, 1.27, -1.68), (0, 1.10, -2.12), (0, .92, -2.56), (0, .78, -3.00), (0, .74, -3.44), (0, .82, -3.90)]; NP = [(-.10, 1.66, .66), (-.24, 1.96, .94), (-.32, 2.28, 1.08), (-.35, 2.54, 1.22), tuple(H0)]; N2 = [(.11, 1.60, .70), (.28, 1.80, 1.04), (.37, 1.98, 1.30), (.41, 2.12, 1.56), tuple(H2)]
    hp = drakebones(b, [(0, 1.42, -.90), (0, 1.45, -.38), (0, 1.46, .14), (0, 1.58, .70)], NP, [.24, .19, .17, .16], TP, [.23, .19, .15, .12, .09, .08], H0, HR, K, EC, .32)
    b.chain('Ln', 'chest', N2, [.23, .18, .16, .15]); h2 = lambda q: H2+R2 @ (A3(q)*K2); b.bone('Lhead', 'Ln4', H2, h2((0, -.02, 1.05)), .28*K2); b.bone('Ljaw', 'Lhead', h2((0, -.10, .20)), h2((0, -.20, .95)), .14*K2); [b.bone('Leye'+k, 'Lhead', h2(A3(EC)*A3((q, 1, 1))), None, .07) for k, q in (('L', 1), ('R', -1))]; b.bone('ring', 's1', (0, 1.75, -.10), (0, 2.1, -.10), .05)
    F_ = [(.33, 1.38, .52), (.44, .88, .26), (.42, .39, .50), (.44, .105, .58), (.44, .05, .84)]; H_ = [(.28, 1.34, -.90), (.45, .83, -.52), (.39, .45, -1.12), (.40, .105, -.98), (.40, .05, -.72)]; fl, hl = quadlegs(b, F_, H_, (.200, .120, .080, .090), (.250, .140, .084, .094), 0); fp, fc = paw(F_[3], F_[4], .160, .090, 4, .115, 1.05); hp_, hc = paw(H_[3], H_[4], .155, .085, 4, .105, 1.0)
    tor = pipe([(0, 1.36, -1.20), (0, 1.40, -.86), (0, 1.37, -.30), (0, 1.30, .26), (0, 1.46, .62)], [.26, .37, .345, .47, .40], .86, (1, 0, 0)); nk = U(.05, pipe([(-.06, 1.46, .48)]+NP[1:4]+[tuple(H0+HR @ A3((0, .01, .06)))], [.34, .220, .178, .165, .170], .88, (1, 0, 0)), pipe([(.07, 1.42, .52)]+N2[1:4]+[tuple(H2+R2 @ A3((0, .01, .06)))], [.33, .210, .170, .158, .162], .88, (1, 0, 0))); mus = U(.08, ell((.25, 1.40, .50), (.18, .38, .30), rotm((1, 0, 0), 20)), ell((.22, 1.26, -.86), (.20, .38, .34), rotm((1, 0, 0), -22)), ell((.19, 1.72, .40), (.14, .15, .26), rotm((1, 0, 0), 14))).mir(); tl = pipe([(0, 1.38, -1.0)]+TP, [.33, .255, .200, .152, .112, .078, .052, .022], .92, (1, 0, 0))
    seam = lambda v: v[:, 0]+.20*(noise(v, 3.4, 5, 2)-.5)+.05*np.sin(v[:, 2]*4)*ss(.9, .7, v[:, 2]); hd_side = lambda v: np.where((v[:, 1] > 1.72) & (v[:, 2] > .86), v[:, 0]-.02, seam(v))
    def two(v, n, a=1.0):
        x = hd_side(v); i = ss(-.012, .012, x)[:, None]; e = (ss(.035, .0, -x)*(x < 0))[:, None]; d = (1.04-.26*noise(v, 5, 4, 2))[:, None]; bl = (ss(.60, .72, noise(v, 3.0, 9, 2)))[:, None]; pa = d*(PP*(1-.62*bl)+.62*bl*GR); dk = d*(IK*(1-.55*bl)+.55*bl*GR*.7); return np.clip((pa*(1-i)+dk*i)*(1+.25*e), .05, 2)
    ft_ = lambda v: ss(.34, .10, v[:, 1]+.16*(noise(v*[1, .3, 1], 6, 1)-.5))
    bt = lambda v, n: np.clip(two(v, n)*(1-.86*ft_(v)[:, None])*(1-.8*ss(-3.2, -3.7, v[:, 2])[:, None]), .05, 2)
    b.add(U(.05, U(.09, tor, nk, mus, tl), U(.03, fl, fp).mir(), U(.03, hl, hp_).mir()), 2500, 'main', 'scale', ['root', 's1', 'chest', 'n*', 'head', 'Ln*', 'Lhead', 't*', 'fa', 'fb', 'fc', 'fd', 'ha', 'hb', 'hc', 'hd'], name='body', gloss=.35, step=.036, tint=bt, it=6); b.add(pipes(fc+hc).mir(), 240, 'metal', 'metal', ['fd', 'hd'], gloss=.8, step=.017, it=0)
    dbelly(b, [(0, 1.44, 1.00), (0, 1.19, .82), (0, .925, .40), (0, .955, -.12), (0, 1.075, -.66), (0, 1.16, -1.14), (0, 1.07, -1.60)], [.13, .235, .29, .25, .190, .130, .075], ['root', 's1', 'chest', 't1'], 420, .150)
    # 綴じ糸: 白と黒の境を、金の糸で縫いとめてある
    def edge(y0, y1, z0, z1, top=1): return [(-.10*(noise(A3([[0, y, z]]), 3.4, 5, 2)[0]-.5)*2-.05*np.sin(z*4), y, z) for y, z in zip(np.linspace(y0, y1, 9), np.linspace(z0, z1, 9))]
    threads(b, 'body', edge(1.86, 1.86, .40, -.30), (1, 0, 0), 9, .10, .011, '#c79a4e', .012); threads(b, 'body', edge(1.86, 1.70, -.40, -1.20), (1, 0, 0), 9, .10, .011, '#c79a4e', .012); threads(b, 'body', edge(1.56, 1.30, -1.40, -2.10), (1, 0, 0), 6, .08, .010, '#c79a4e', .012); threads(b, 'belly', [(0, 1.44, 1.2), (0, 1.15, 1.1), (0, .9, .7)], (1, 0, 0), 8, .09, .011, '#c79a4e', .012)
    # 背: 黒い面には白い、白い面には黒い、羽ペンの列
    g = np.random.default_rng(3); L = {0: [], 1: []}
    for i, z in enumerate(np.linspace(.42, -2.6, 13)):
        y = np.interp(z, (-2.6, -2.1, -1.7, -1.28, -.9, -.3, .42), (1.02, 1.25, 1.44, 1.60, 1.76, 1.72, 1.84)); f = np.interp(i, (0, 3, 12), (1.05, 1.0, .36))
        for j, sx in enumerate((-1, 1)): L[j].append(tuft((sx*.075*f, y-.03, z+.06*j), (sx*(.34+.1*g.normal()), .72, -.80), (0, 1, .5), .50*f*g.uniform(.8, 1.15), .058*f+.010, .05, .26, .05))
    for NPq, j in ((NP, 0), (N2, 1)):
        SP = spl(NPq, 8)
        for i in range(1, 7): T_ = nz(SP[i-1]-SP[i+1]); u = nz(np.cross((1, 0, 0), T_)); u = u if u[1]-u[2] > 0 else -u; L[j].append(tuft(SP[i]+u*(.15-.004*i), nz(-(-T_)*1.0*.0+T_*.75+u*.62), (0, 1, .5), .34, .052, .05, .26, .05))
    b.add(pipes(L[0], .005), 520, 'leather', 'none', ['root', 's1', 'chest', 'n*', 't*'], gloss=.8, step=.019, power=4); b.add(pipes(L[1], .005), 520, 'trim', 'paper', ['root', 's1', 'chest', 'Ln*', 't*'], tone=.58, gloss=.2, step=.019, power=4, tint=lambda v, n: 1.1-.3*noise(v, 12, 2))
    # ふたつの頭
    base_sk = [((0, .085, .10), (.205, .185, .30)), ((.115, -.02, .16), (.105, .14, .20))]; mzz = ([(0, .055, .24), (0, .0, .56), (0, -.040, .86), (0, -.090, 1.08)], [.195, .138, .118, .060]); jj = ([(0, -.150, .10), (0, -.190, .44), (0, -.198, .74), (0, -.178, .98)], [.140, .108, .090, .062]); br = ([(.055, .130, .72), (.150, .170, .52), (.236, .166, .32), (.285, .190, .02)], [.012, .034, .044, .010]); tU = [(.040, 1.045, .120, .022), (.092, .900, .060, .018), (.110, .770, .085, .022), (.122, .640, .050, .018)]; tD = [(.036, .985, .085, .018), (.076, .820, .060, .016), (.092, .690, .050, .015)]
    ew = lambda q: ss(.17, .09, np.linalg.norm(q*[0, 1, 1]-A3((0, EC[1], EC[2])), axis=1))*(np.abs(q[:, 0]) > .08)
    X1, hp, hd, lp = dhead(b, H0, HR, K, base_sk, mzz, EC, ED, ER, jj, up=tU, dn=tD, brow=br, tint=lambda q, n: np.clip((1.02-.24*noise(q, 6, 2, 2))[:, None]*PP*(1-.80*ew(q))[:, None]*(1-.80*ss(.84, 1.08, q[:, 2]))[:, None], .05, 2), tris=900, wide=(1.25, .50), soc=(1.1, .55), k=.045, jslot='main', jt=lambda q, n: np.clip((1.0-.3*noise(q, 6, 2)-.4*ss(.3, .9, n[:, 1]))[:, None]*PP*(1-.7*ss(.75, 1.0, q[:, 2]))[:, None], .05, 2), rings=((1.0, INK, 0), (.55, '#efe6ff', .7), (.22, INK, 0)))
    X2, _, d2, l2 = dhead(b, H2, R2, K2, base_sk, mzz, EC, ED, ER, jj, up=tU, dn=tD, brow=br, pre='L', tint=lambda q, n: np.clip((1.05-.24*noise(q, 6, 2, 2)+.5*ss(.4, 1, n[:, 1]))[:, None]*IK*(1+1.6*ew(q))[:, None], .05, 2), tris=900, wide=(1.25, .50), soc=(1.1, .55), k=.045, jslot='main', jt=lambda q, n: np.clip((1.0-.3*noise(q, 6, 2))[:, None]*IK, .05, 2), rings=((1.0, 'glow', .95), (.36, INK, 0)))
    HA = [([(.120, .195, .06), (.205, .300, -.22), (.290, .320, -.62), (.330, .250, -1.04), (.300, .230, -1.42)], .076), ([(.190, .080, .00), (.300, .100, -.20), (.390, .060, -.48), (.420, -.020, -.74)], .050)]; HB = [([(.110, .200, .10), (.190, .360, .02), (.250, .560, -.10), (.240, .760, -.10), (.170, .900, .02)], .066), ([(.170, .150, -.02), (.300, .270, -.14), (.410, .430, -.22), (.440, .610, -.16)], .050), ([(.050, .235, .20), (.060, .380, .20), (.050, .500, .27)], .036)]
    b.add(X1(pipes([horn(p, r) for p, r in HA]).mir()), 420, 'leather', 'none', rigid='head', gloss=.85, step=.026*K); b.add(X2(pipes([horn(p, r) for p, r in HB]).mir()), 520, 'trim', 'bone', rigid='Lhead', gloss=.4, step=.026*K, tone=.60, tint=lambda v, n: np.clip(1.1-.25*noise(v, 9, 1), .2, 1.2))
    for i, (z, l) in enumerate(((.18, .30), (.02, .34), (-.14, .30))): b.stroke('head', [hp((.03+.02*i, .275, z)), hp((.03+l*.4, .25, z-.01))], [.010, .006], 'leather', gloss=.4, lift=.006, m=4)
    # 翼: 左は墨、右は白い頁
    TT = lambda u, t, V: np.where(V[:, 0] > 0, .16+.10*noise(V, 5, 3), np.clip(1.62-.30*noise(V, 5, 3, 2)-1.35*ss(.72, 1.0, t+.16*(noise(V, 6, 5)-.5)), .08, 1.8))
    mwing(b, 'chest', (.26, 1.84, .42), (.86, 2.26, .00), (1.62, 2.60, .54), [(3.62, 2.74, .26), (3.36, 2.14, -.86), (2.60, 1.74, -1.58), (1.70, 1.68, -1.72)], [(.28, 1.70, .12), (.26, 1.62, -.48)], 's1', r=.074, nu=5, nv=6, sc=.22, sag=.12, tint=TT, tint2=TT, slot='main', under='skin', th=.008, claw=(.1, .8, .55), rag=.12, holes=((1, 5, 2), (2, 5, 3)), lines=5, lcol=('#c9bfe6', '#2c2638'), em2=.03, arms='hair', tris=420, lw=.015, gl=((1, .46, .5, .26, 7, ('#f0e6ff', '#2c2638')), (2, .46, .5, .24, 2, ('#f0e6ff', '#2c2638')), (0, .55, .5, .22, 9, ('#f0e6ff', '#2c2638'))), tone=.50, sd=12)
    # まわりを回る、行き場のない字
    for i in range(11): q = 2*np.pi*i/11+.2*np.sin(i*2.3); d_ = A3((np.sin(q), 0, np.cos(q))); c = A3((0, 1.75+.16*np.sin(i*1.9), -.10))+d_*(1.95+.14*np.cos(i*2.7)); b.add(letter(i % 10, c, nz(np.cross((0, 1, 0), d_)), (0, 1, 0), .23+.05*np.sin(i*1.3), .0125), 70, 'glow' if i % 2 else 'leather', 'none', rigid='ring', em=.60 if i % 2 else 0, step=.0165, ao=0, power=7, gloss=.6)
    b.pt('head', 'head', hp((0, .12, .25))); b.pt('chest', 'chest', (0, 1.45, .5)); b.pt('center', 's1', (0, 1.4, 0)); b.pt('mouth', 'head', hp((0, -.14, 1.08))); b.pt('mouth2', 'Lhead', h2((0, -.14, 1.08))); b.pt('tip', 't6', (0, .82, -4.0)); return b
# ================= 蹄のもの =================
def mline(b, on, c, u, v, w, h, n=4, slot='leather', lw=.006, sd=0, lift=None, em=0.0, wav=.12):       # 手紙の行(読めない続け字)。c 左上 u 右 v 上
    g = np.random.default_rng(sd); u, v, c = nz(u), nz(v), A3(c)
    for j in range(n):
        L = w*(1 if j < n-1 else .55); m = max(int(L/(h*.55)), 3); x = np.linspace(0, L, m*2+1); y = (np.arange(m*2+1) % 2-.5)*h*wav*g.uniform(.6, 1.5, m*2+1); b.stroke(on, [c+u*a+v*(q-j*h) for a, q in zip(x, y)], [lw]*(m*2+1), slot, em=em, lift=lift, m=m*4)
@beast('unicorn')
def unicorn():
    """誓いの手紙だけを運んだ白い馬。角はガラスのつけペンで、嘘を書くと折れるという"""
    BS = '#e6e3ec'; b = Bst('unicorn', 1.0, dict(main=BS, sub='#8d86b8', trim='#d9b45a', hair='#b3aede', skin='#a99bb8', leather=INK, metal='#cfd6e6', glow='#a9dcff'), tex=.75); DK, LV, IK2 = to(BS, INK), to(BS, '#b7b0d4'), to('#b3aede', '#241c3c')
    b.bone('root', None, (0, 1.10, -.46), (0, 1.10, -.18), .17); b.bone('s1', 'root', (0, 1.09, -.18), (0, 1.09, .10), .165); b.bone('chest', 's1', (0, 1.09, .10), (0, 1.15, .36), .19); b.chain('n', 'chest', [(0, 1.21, .35), (0, 1.41, .51), (0, 1.60, .615), (0, 1.755, .680)], [.13, .10, .08]); b.bone('head', 'n3', (0, 1.755, .680), (0, 1.51, .985), .08); b.bone('jaw', 'head', (0, 1.660, .740), (0, 1.475, .950), .045); b.pair('eye', 'head', (.066, 1.690, .800)); b.pair('lid', 'head', (.066, 1.690, .800)); b.pair('ear', 'head', (.044, 1.800, .672), (.075, 1.945, .640), .03)
    b.chain('t', 'root', [(0, 1.185, -.64), (0, 1.235, -.78), (0, 1.10, -.95), (0, .84, -1.04), (0, .58, -1.05), (0, .34, -.99)], [.05, .06, .07, .07, .06]); b.bone('es', 'chest', (0, 1.115, .535), (0, .93, .555), .06); b.chain('fk', 'head', [(0, 1.822, .700), (0, 1.80, .80), (0, 1.70, .87)], .03)
    CR = [('ma', 'head', [(0, 1.805, .665), (0, 1.868, .540), (0, 1.785, .400), (0, 1.590, .325)]), ('mb', 'n3', [(0, 1.655, .540), (0, 1.705, .415), (0, 1.605, .285), (0, 1.415, .215)]), ('mc', 'n2', [(0, 1.490, .420), (0, 1.535, .285), (0, 1.435, .150), (0, 1.260, .085)]), ('md', 'n1', [(0, 1.335, .245), (0, 1.372, .110), (0, 1.300, -.020), (0, 1.185, -.095)])]
    for n, p, C in CR: b.chain(n, p, C, [.05, .05, .05])
    FL = [(.125, 1.06, .37), (.145, .775, .215), (.135, .460, .270), (.135, .150, .250), (.135, .03, .335)]; HL = [(.120, 1.09, -.47), (.160, .800, -.300), (.145, .525, -.640), (.145, .150, -.590), (.145, .03, -.500)]
    fl, hl = quadlegs(b, FL, HL, (.100, .056, .042, .036), (.130, .066, .048, .038), 0)
    tor = U(.075, ell((0, 1.060, .270), (.185, .235, .255)), ell((0, 1.050, -.080), (.160, .180, .320)), ell((0, 1.095, -.440), (.175, .190, .235)), pipe([(0, 1.13, .27), (0, 1.32, .45), (0, 1.50, .565), (0, 1.68, .650), (0, 1.745, .690)], [.190, .125, .092, .072, .062], .82, (1, 0, 0))); jo = U(0, *[ball(A3(p)*[s, 1, 1], r) for s in (1, -1) for p, r in ((FL[2], .046), (HL[2], .050), (FL[3], .042), (HL[3], .043))])
    leg = lambda v: ss(.62, .18, v[:, 1]+.20*(noise(v*[1, .22, 1], 14, 2)-.5)); body_t = lambda v, n: np.clip(mix(mix(1.06-.09*(noise(v, 6, 3, 2) > .56)*ss(.80, 1.0, v[:, 1])*ss(.3, .0, v[:, 2])-.08*noise(v, 11, 5), .75*ss(-.15, -.9, n[:, 1])*ss(.7, .9, v[:, 1]), LV), leg(v), DK), .05, 1.7)
    b.add(U(.026, tor, fl.mir(), hl.mir(), jo), 1750, 'main', 'fur', ['root', 's1', 'chest', 'n*', 'head', 'fa', 'fb', 'fc', 'fd', 'ha', 'hb', 'hc', 'hd'], step=.0190, name='body', tint=body_t, gloss=.34)
    # 頭: まぶたのある静かな目
    hd = U(.030, ell((0, 1.712, .742), (.066, .086, .088)), pipe([(0, 1.730, .735), (0, 1.650, .825), (0, 1.565, .915), (0, 1.512, .972)], [.067, .055, .042, .039], .90, (1, 0, 0)), ell((0, 1.500, .982), (.041, .039, .043))); hd = U(.010, D(.012, hd, ell((.074, 1.690, .806), (.022, .024, .030)).mir()), ell((.056, 1.716, .806), (.018, .009, .034), rotm((1, 0, 0), 38)).mir())
    mz = lambda v: ss(.905, .985, v[:, 2]-.5*(v[:, 1]-1.52)+.03*noise(v, 20, 3)); ht = lambda v, n: np.clip(mix(1.06-.07*noise(v, 12, 4), .85*mz(v), to(BS, '#8d7fa8')), .1, 1.6)
    b.add(hd, 620, 'main', 'fur', rigid='head', step=.0125, tint=ht, gloss=.34, name='head'); b.add(pipe([(0, 1.650, .752), (0, 1.560, .852), (0, 1.478, .945)], [.050, .036, .027], .85, (1, 0, 0)), 170, 'main', 'none', rigid='jaw', step=.0135, tint=ht, gloss=.34); b.add(pipe([(0, 1.600, .835), (0, 1.520, .925), (0, 1.490, .965)], [.026, .024, .014], .6, (0, .7, .7)), 40, None, 'none', rigid='jaw', col='#7d4a63', step=.0120, gloss=.7)
    b.dots('head', [(sx*.031, 1.510, 1.05) for sx in (1, -1)], .0085, 'leather', lift=.002, n=7); [b.stroke('head', [(sx*.046, 1.512, .985), (sx*.047, 1.535, .945), (sx*.046, 1.552, .912)], [.0022, .0030, .0014], 'leather', lift=.0016, m=8) for sx in (1, -1)]
    for sx, k in ((1, 'L'), (-1, 'R')): c, d, u = (sx*.0545, 1.688, .8050), nz((sx*.90, .06, .42)), nz((sx*-.10, 1, .42)); b.eye('eye'+k, c, .0300, d, u, ((1.0, INK, 0), (.93, '#4a3a86', .10), (.80, '#8c83dc', .22), (.58, INK, 0)), 14, .52, (1.10, .84), hi=2); b.lid('lid'+k, c, .0300, d, u, (1.16, 1.0), .54, 'main', tone=.50, edge=.05, e0=33, k=1.12)
    b.add(pipe([(.043, 1.795, .672), (.060, 1.868, .660), (.074, 1.950, .640)], [.022, .029, .003], .42, nz((.35, 0, 1))).mir(), 130, 'main', 'fur', ['ear'], step=.0100, tint=lambda v, n: np.clip(mix(mix(1.04+0*v[:, 0], .8*ss(.35, .75, n[:, 2]), to(BS, '#8a5f86')), ss(1.89, 1.94, v[:, 1]), DK), .05, 1.3))
    # 角: ねじれたガラスの軸、金のペン先、乾かない一しずく
    o = A3((0, 1.752, .800)); ax = nz((0, .66, .75)); up = nz(np.cross(ax, (1, 0, 0))); H = lambda t, x=0, y=0: o+ax*t+A3((1, 0, 0))*x+up*y
    def tw(p): q = p-o; t = q @ ax; x, y = q[:, 0], q @ up; r = np.hypot(x, y); a = np.arctan2(y, x); R0 = np.interp(t, (0, .05, .34, .38), (.0250, .0235, .0165, .0155)); return np.maximum((r-R0*(1+.16*np.cos(3*a+t*62)))*.62, np.maximum(-t-.01, t-.375))
    b.add(S(tw), 330, 'glow', 'none', rigid='head', step=.0072, bb=[(-.05, 1.72, .76), (.05, 2.04, 1.12)], tone=.52, gloss=1.0, em=.10, it=1, tint=lambda v, n: (.86+.30*np.cos(3*np.arctan2((v-o) @ up, v[:, 0])+((v-o) @ ax)*62)), name='horn'); b.add(U(0, *[torus(H(t), r, w, ax) for t, r, w in ((.012, .0270, .0080), (.362, .0165, .0055))]), 170, 'trim', 'metal', rigid='head', step=.0070, gloss=.9, it=0)
    b.add(pipe([H(.360), H(.400), H(.450), H(.520), H(.560)], [.0130, .0210, .0225, .0100, .0062], .42, up), 130, 'trim', 'metal', rigid='head', step=.0072, gloss=.95, name='nib', tint=lambda v, n: np.clip(mix(1.1+0*v[:, 0], ss(.475, .50, (v-o) @ ax+.012*np.sin(v[:, 0]*160)), to('#d9b45a', INK)), .05, 1.4)); [b.stroke('nib', [H(.545, 0, sg*.03), H(.455, 0, sg*.03)], [.0014, .0020], 'leather', lift=.0016, m=8) for sg in (1, -1)]; [b.dots('nib', [H(.448, 0, sg*.03)], .0052, 'leather', lift=.0018, n=7) for sg in (1, -1)]; b.add(U(.006, cap(H(.545), H(.575), .0062, .0108)), 40, 'leather', 'none', rigid='head', step=.0060, gloss=1.0, it=0)
    # たてがみ・前髪・尾: 先だけ墨をふくむ
    G = np.random.default_rng(4); st = []
    for i, (n, p, C) in enumerate(CR):
        C = A3(C); e = C[3]
        for q, (x0, x1, dy, l, w) in enumerate(((0, .03*(-1)**i, .016, 1.04, 1), (.022, .085, -.004, .96, .9), (-.022, -.085, .004, .90, .9), (.034, .165, -.030, .80, .85), (-.034, -.160, -.026, .84, .85))):
            e_ = C[3]*l+(1-l)*C[1]; P = [C[0]+A3((x0*.6, -.025, .020)), C[1]+A3((x0*1.5, dy, 0)), C[2]*l+(1-l)*C[1]+A3((x1*.72, dy*1.4, 0)), e_+A3((x1, 0, 0)), e_+A3((x1*1.10, -.10, .05*(-1)**q))]; st.append((spl(P, 11), np.interp(np.linspace(0, 1, 11), (0, .22, .5, .8, 1), (.030, .034*w, .031*w, .015, .0015)), .55, nz((1, .3*np.sign(x0), 0)), 11))
    hs = lambda v, e: np.clip(mix(1.14-.30*noise(v*[1, .5, 1], 17, 6, 2), e, IK2), .05, 1.6)
    for i, (n, p, C) in enumerate(CR): y0, y1 = C[2][1]-.02, C[3][1]+.02; b.add(pipes(st[i*5:i*5+5], .010), 330, 'hair', 'hair', [n+'1', n+'2', n+'3'], step=.0140, name='mane'+n, gloss=.5, tint=lambda v, n_, y0=y0, y1=y1: hs(v, ss(y0, y1, v[:, 1]+.10*(noise(v*[1, .3, 1], 24, 2)-.5))), bb=[(-.25, C[3][1]-.24, C[3][2]-.10), (.25, C[1][1]+.10, C[0][2]+.10)])
    b.add(pipe([(0, 1.830, .690), (0, 1.800, .628), (0, 1.660, .522), (0, 1.495, .398), (0, 1.335, .215), (0, 1.262, .080)], [.020, .034, .036, .038, .036, .010], .60, (1, 0, 0)), 150, 'hair', 'hair', ['n*', 'head', 'chest'], step=.0170, gloss=.5, tint=lambda v, n: hs(v, 0*v[:, 0])); b.add(pipes([(spl([(x*.3, 1.822, .690), (x*.8, 1.845, .770), (x*1.8, 1.780, .845-.02*abs(x)*30), (x*2.4, 1.690, .868-.9*abs(x))], 9), np.interp(np.linspace(0, 1, 9), (0, .3, 1), (.018, .024, .002)), .55, (0, .5, 1), 9) for x in (-.034, .030)], .008), 160, 'hair', 'hair', ['fk1', 'fk2'], step=.0110, gloss=.5, tint=lambda v, n: hs(v, ss(1.735, 1.68, v[:, 1])))
    T = np.vstack([[b.pos(f't{i}') for i in range(1, 6)], [(0, .34, -.99)]]); TS = [(spl(T*[1, 1, 1]+np.outer(np.array([0, .3, .8, 1, 1, .8]), (x, 0, z))+np.outer(np.array([0, 0, 0, .3, .7, 1]), (0, l, 0)), 13), np.interp(np.linspace(0, 1, 13), (0, .12, .4, .75, 1), (.030, .040, .058, .044, .002)), .66, (1, 0, .2), 13) for x, z, l in ((0, .035, 0), (.062, 0, .07), (-.062, .005, .10), (.030, -.055, .16), (-.034, -.050, .04))]
    b.add(pipes(TS, .014), 520, 'hair', 'hair', ['t*'], step=.0205, gloss=.5, name='tail', tint=lambda v, n: hs(v, ss(.78, .48, v[:, 1]+.16*(noise(v*[1, .25, 1], 20, 2)-.5))))
    for sx, n, C, L in ((1, 'mb', CR[1][2], .34), (-1, 'mc', CR[2][2], .30)):
        c0 = A3(C[1])+A3((sx*.050, -.020, 0)); P = np.array([[c0+A3((sx*(.055*np.sin(t*2.2)), -L*t, -.09*t+.02*np.sin(t*7)))+A3((0, .25, .97))*(u-.5)*.052 for u in np.linspace(0, 1, 3)] for t in np.linspace(0, 1, 7)]); b.sheet(P, [{n+'2': 1-ss(.2, .6, t), n+'3': float(ss(.2, .6, t))} for t in np.linspace(0, 1, 7) for u in range(3)], 'main', surf='paper', tone=.56, tone2=.52, th=.003, name='sh'+n, tint=lambda u, t, V: np.clip(mix(1.05-.1*noise(V, 20, 3), ss(.86, .98, t), DK), .05, 1.2))
        for z_ in ('', '+'): [b.stroke('sh'+n+z_, [c0+A3((sx*(.055*np.sin(t*2.2)), -L*t, -.09*t+.02*np.sin(t*7)))+A3((0, .25, .97))*q for q in (-.017, .000, .015*(1 if k_ % 3 else .3))], .0032, 'leather', lift=.002, m=3) for k_, t in enumerate(np.linspace(.10, .80, 8))]
    # 蹄と、足首の毛
    hv = lambda p: I(.004, pipe([A3(p)+A3((0, .105, .008)), A3(p)+A3((0, .045, .036)), A3(p)+A3((0, -.02, .058))], [.040, .050, .060], .94, (0, 0, 1)), slab(1, 0, .110)); F3 = [A3(q)*[1, 0, 1] for q in (FL[3], HL[3])]
    b.add(U(0, *[hv(p) for p in F3]).mir(), 300, 'leather', 'bone', ['fd', 'hd'], step=.0140, gloss=.9, it=1); b.add(U(0, *[torus(p+A3((0, .098, .012)), .0475, .0070, nz((0, 1, .22))) for p in F3]).mir(), 220, 'trim', 'metal', ['fd', 'hd'], step=.0088, gloss=.9, it=0)
    b.add(pipes([tuft(p+A3((np.sin(a)*.030, .185, np.cos(a)*.030-.004)), (np.sin(a)*.42, -1, np.cos(a)*.42-.25), (np.sin(a), 0, np.cos(a)), .150 if np.cos(a) < .2 else .105, .027, -.10, .55, .06) for p in F3 for a in np.arange(6)*np.pi/3+.4], .008).mir(), 480, 'hair', 'hair', ['fc', 'fd', 'hc', 'hd'], step=.0130, gloss=.4, tint=lambda v, n: hs(v, ss(.17, .09, v[:, 1]+.05*(noise(v, 30, 2)-.5))))
    # 首の細いひもと、割れた封蝋
    nd = nz((0, .77, .64)); bk = nz(np.cross((1, 0, 0), nd)); nk = [A3((0, 1.262, .388))+A3((1, 0, 0))*np.sin(a)*.158+bk*np.cos(a)*(.196 if np.cos(a) > 0 else .196) for a in np.linspace(0, 2*np.pi, 17)]; b.add(pipes([(nk, .0095, 1, None, 33)]), 230, None, 'cloth', ['chest', 'n1'], col='#8c2c46', step=.0110, tone=.5, it=0); w0 = A3((0, 1.060, .5640)); wx_ = nz((0, .12, 1))
    b.add(D(.003, U(.008, S(lambda p: rough(cyl(w0-wx_*.012, w0+wx_*.012, .058, .008), .006, 20, 3)(p)), torus(w0+wx_*.010, .046, .006, wx_)), S(lambda p: np.abs((p-w0) @ nz((1, -.45, 0))-.012*np.sin(p[:, 1]*90)-.018)-.0035)), 300, None, 'none', rigid='es', col='#b03448', step=.0082, gloss=.8, name='seal', it=0); b.add(pipes([([(0, 1.110, .550), (sx*.020, 1.03, .562), (sx*.036, .950, .572), (sx*.050, .880, .574)], [.016, .019, .019, .017], .16, (0, .1, 1), 9) for sx in (1, -1)]), 110, None, 'cloth', rigid='es', col='#8c2c46', step=.0085, it=0)
    # 腿の焼き印: 読めなくなった宛名
    for sx in (1, -1): b.glyph('body', (sx*.19, 1.085, -.440), (0, 0, -sx), (0, 1, 0), .135, 6 if sx > 0 else 3, 'sub', 0, w=.10, lift=.005); mline(b, 'body', (sx*.19, .985, -.440+sx*.070), (0, 0, -sx), (0, 1, .0), .15, .034, 2, 'sub', .0045, 3+sx, .005)
    b.pt('head', 'head', (0, 1.70, .76)); b.pt('chest', 'chest', (0, 1.12, .40)); b.pt('center', 's1', (0, 1.08, -.05)); b.pt('mouth', 'head', (0, 1.49, 1.03)); b.pt('tip', 'head', tuple(H(.575))); return b
def book(b, c, up, ax, w, h, t, col, W, i=None, name=None, gold='trim', bands=2, tone=.5, gl=.62, th=.020, page='sub', ptone=.54, ends=(1, 1)):       # 背表紙を上にして立つ本(板を折った面で作る)。c 背のまんなか up 背の向き ax 本の丈の向き
    up = nz(up); ax = nz(ax); up = nz(up-ax*(up @ ax)); zz = np.cross(ax, up); o = A3(c)-up*h/2; name = name or f'bk{i}'; rr = min(t*.34, h*.4); y1 = h/2-rr; Q_ = [(-h/2, -t/2), (y1-.030, -t/2), (y1-.012, -t/2+.016)]+[(y1+np.cos(a)*rr, np.sin(a)*(t/2-.004)) for a in np.radians((-84, -48, -16, 16, 48, 84))]+[(y1-.012, t/2-.016), (y1-.030, t/2), (-h/2, t/2)]; Q_ = np.array(Q_); In = np.array([(q[0]-(th if 2 < k < 9 else 0), q[1]-np.sign(q[1])*(th if not 4 < k < 7 else 0)) for k, q in enumerate(Q_)])
    g = lambda x, q: o+ax*x+up*q[0]+zz*q[1]; sg = Q_[1:]-Q_[:-1]; nn = np.stack([-sg[:, 1]*-1, -sg[:, 0]], 1); nn /= np.linalg.norm(nn, axis=1, keepdims=True); nn = np.where((nn*(Q_[1:]+Q_[:-1]-[h*.2, 0])).sum(1, keepdims=True) < 0, -nn, nn); V, N, F_ = [], [], []; m = len(sg)
    for k in range(m):
        for e, q in ((0, Q_[k]), (1, Q_[k+1])):
            nb = nn[k]+(nn[k-1] if e == 0 and k > 0 and nn[k] @ nn[k-1] > .6 else 0)+(nn[k+1] if e == 1 and k < m-1 and nn[k] @ nn[k+1] > .6 else 0); [(V.append(g(x, q)), N.append(nz(up*nb[0]+zz*nb[1]))) for x in (-w/2, w/2)]
        a = 4*k; F_ += [(a, a+1, a+3), (a, a+3, a+2)]
    F_ = np.array(F_); V = A3(V); N = A3(N); fl = (np.cross(V[F_[:, 1]]-V[F_[:, 0]], V[F_[:, 2]]-V[F_[:, 0]])*N[F_[:, 0]]).sum(1) < 0; F_[fl] = F_[fl][:, ::-1]; fx = isinstance(col, str) and col[0] == '#'; cc = np.array(hexc(col)) if fx else np.array([tone]*3); mt = lambda sf, gs, sl: [SF[sf], 0, gs*255, SL[sl] if sl else 0]; WW = b.wts([W]*len(V), len(V)); b.raw(V, F_, N, cc*(.80+.25*(np.arange(len(V)) % 2))[:, None], mt('leather', gl, None if fx else col), WW, 1.0); b.KP[name] = (V.astype(F), F_, N, WW)
    for x, on in ((-w/2, ends[0]), (w/2, ends[1])):
        if not on: continue
        sx = np.sign(x); E = np.array([g(x, q) for q in Q_]+[g(x, q) for q in In]); k = len(Q_); f = [t_ for a in range(k-1) for t_ in ((a, a+1, k+a+1), (a, k+a+1, k+a))]; f = np.array(f); f = f if np.cross(E[f[0, 1]]-E[f[0, 0]], E[f[0, 2]]-E[f[0, 0]]) @ ax*sx > 0 else f[:, ::-1]; b.raw(E, f, np.tile(ax*sx, (len(E), 1)), cc*.72, mt('leather', gl, None if fx else col), [W]*len(E), 1.0)
        z0 = t/2-th; pg = np.array([g(x-sx*.020, q) for q in ((-h/2, -z0), (h/2-th*1.4, -z0*.86), (h/2-th*1.4, z0*.86), (-h/2, z0))]); f = np.array([(0, 1, 2), (0, 2, 3)]); f = f if np.cross(pg[1]-pg[0], pg[2]-pg[0]) @ ax*sx > 0 else f[:, ::-1]; b.raw(pg, f, np.tile(ax*sx, (4, 1)), np.array([ptone]*3)*np.array([.62, 1.05, 1.05, .62])[:, None], mt('paper', .1, page), [W]*4, 1.0); b.KP[name+('>' if sx > 0 else '<')] = (pg.astype(F), f, np.tile(ax*sx, (4, 1)), b.wts([W]*4, 4))
        [b.stroke(name+('>' if sx > 0 else '<'), [g(x, (-h*.44, q)), g(x, (h/2-th*1.8, q*.9))], .0022*(1+t), 'leather', lift=.003, m=2, tone=.9) for q in np.linspace(-z0*.62, z0*.62, 3)]
    for s_ in ((), (0,), (-1, 1), (-1, -.45, 1))[bands]: b.stroke(name, [o+ax*w*.36*s_+up*q[0]+zz*q[1] for q in Q_[3:9]], .0095, gold, gloss=.9, lift=.004, m=6)
    if i is not None: b.glyph(name, o+up*h/2, ax, np.cross(up, ax), min(t*.78, w*.30), i % 10, gold, .04, w=.12, lift=.0045, gloss=.9)
@beast('behemoth')
def behemoth():
    """だれも最後まで読まなかった大全集。背に負った巻の重みで、体のほうが巻に合わせて育ってしまった"""
    BS = '#5b4853'; b = Bst('behemoth', 1.0, dict(main=BS, sub='#efe3c6', trim='#d8a94a', hair='#3b2f47', skin='#8a5668', leather=INK, metal='#b08c4e', glow='#ffe2a0'), tex=.6); DK, LV = to(BS, INK), to(BS, '#93798a')
    b.bone('root', None, (0, 1.26, -.98), (0, 1.36, -.40), .36); b.bone('s1', 'root', (0, 1.36, -.40), (0, 1.50, .20), .42); b.bone('chest', 's1', (0, 1.50, .20), (0, 1.58, .80), .50); b.chain('n', 'chest', [(0, 1.60, .82), (0, 1.54, 1.18)], [.34]); b.bone('head', 'n1', (0, 1.54, 1.18), (0, 1.38, 1.82), .26); b.bone('jaw', 'head', (0, 1.30, 1.34), (0, 1.13, 1.80), .12); b.pair('eye', 'head', (.265, 1.560, 1.500)); b.pair('ear', 'head', (.27, 1.66, 1.16), (.52, 1.55, 1.02), .05)
    b.chain('t', 'root', [(0, 1.30, -1.36), (0, 1.12, -1.74), (0, .92, -2.08), (0, .80, -2.44), (0, .80, -2.80)], [.16, .12, .10, .16])
    FL = [(.50, 1.42, .52), (.62, .92, .34), (.60, .42, .58), (.60, .125, .60), (.60, .05, .92)]; HL = [(.36, 1.20, -.96), (.47, .80, -.66), (.45, .42, -1.14), (.45, .115, -1.04), (.45, .04, -.78)]
    fl, hl = quadlegs(b, FL, HL, (.27, .19, .155, .150), (.25, .16, .125, .125), 0)
    tor = U(.20, ell((0, 1.46, .42), (.66, .66, .70)), ell((.40, 1.66, .34), (.30, .36, .42)).mir(), ell((0, 1.30, -.36), (.50, .50, .62)), ell((0, 1.22, -.96), (.44, .43, .46)), pipe([(0, 1.52, .60), (0, 1.53, 1.20)], [.52, .36])); tp = [(0, 1.24, -1.24), (0, 1.12, -1.74), (0, .92, -2.08), (0, .81, -2.40)]
    fp, fc = paw(FL[3], FL[4], .205, .135, 4, .10); hp, hc = paw(HL[3], HL[4], .165, .110, 4, .08)
    fold_ = lambda v: .014*np.abs(np.sin(v[:, 2]*7.5+np.sin(v[:, 1]*3)*1.4))**3*ss(1.0, 1.3, v[:, 1])*ss(.30, .5, np.abs(v[:, 0]))
    bd = U(.07, tor, fl.mir(), hl.mir(), fp.mir(), hp.mir(), pipe(tp, [.27, .155, .115, .100])); hide = lambda v, n: np.clip(mix(mix((1.12-.34*noise(v, 3.6, 4, 2)-.10*noise(v, 14, 5)), .8*ss(-.05, -.85, n[:, 1])+.35*ss(.55, .72, noise(v, 2.6, 9, 2)), LV), ss(.66, .16, v[:, 1]+.26*(noise(v*[1, .3, 1], 6, 2)-.5)), DK), .05, 1.7)
    b.add(S(lambda p: bd(p)+fold_(p)), 2100, 'main', 'leather', ['root', 's1', 'chest', 'n1', 'fa', 'fb', 'fc', 'fd', 'ha', 'hb', 'hc', 'hd', 't*'], step=.0440, name='body', tint=hide, gloss=.32); b.add(U(0, pipes(fc).mir(), pipes(hc).mir()), 330, 'sub', 'bone', ['fd', 'hd'], step=.0230, tone=.34, gloss=.6, it=0, tint=lambda v, n: np.clip(1.1-.7*ss(.10, .02, v[:, 1]), .2, 1.2))
    # 頭: 低くかまえた大きな額と、厚い口
    hd = U(.09, ell((0, 1.54, 1.30), (.31, .27, .30)), ell((0, 1.400, 1.66), (.265, .185, .27)), ell((0, 1.38, 1.86), (.235, .150, .110)), ell((.17, 1.66, 1.42), (.16, .060, .17), rotm((1, 0, 0), 20)).mir()); hd = D(.03, hd, ell((.285, 1.560, 1.510), (.050, .055, .080)).mir(), ell((.105, 1.440, 1.965), (.040, .030, .040)).mir()); cut = lambda p: p[:, 1]-(1.275-.10*ss(1.45, 1.95, p[:, 2]))
    ht = lambda v, n: np.clip(mix(mix(1.12-.30*noise(v, 6, 4, 2), .7*ss(1.78, 1.95, v[:, 2])+.6*ss(-.1, -.8, n[:, 1]), LV), ss(.10, .05, np.linalg.norm((np.abs(v)-A3((.27, 1.56, 1.50)))*[1, 1, .8], axis=1)), DK), .05, 1.7)
    b.add(I(.02, hd, S(lambda p: -cut(p))), 820, 'main', 'leather', rigid='head', step=.0290, name='head', tint=ht, gloss=.35); b.add(U(.05, ell((0, 1.150, 1.56), (.245, .105, .34)), ell((0, 1.125, 1.82), (.20, .090, .085))), 330, 'main', 'leather', rigid='jaw', step=.0300, tint=lambda v, n: ht(v, n)*.94, gloss=.35)
    b.add(cap((0, 1.232, 1.40), (0, 1.195, 1.78), .19, .15, .22, (0, 1, 0)), 50, 'skin', 'none', rigid='jaw', step=.0300, tone=.42, gloss=.7); b.add(pipes([([(.155, 1.17, 1.84), (.205, 1.32, 1.90), (.215, 1.47, 1.88)], [.050, .040, .004], None, None, 7), ([(.150, 1.20, 1.68), (.170, 1.265, 1.69)], [.032, .008], None, None, 3), ([(.155, 1.20, 1.55), (.172, 1.262, 1.555)], [.030, .008], None, None, 3), ([(.07, 1.17, 1.90), (.075, 1.245, 1.915)], [.030, .008], None, None, 3)]).mir(), 170, 'sub', 'bone', rigid='jaw', step=.0170, tone=.48, gloss=.6, it=0)
    for sx, k in ((1, 'L'), (-1, 'R')): b.eye('eye'+k, (sx*.262, 1.556, 1.505), .046, nz((sx*.80, .10, .60)), nz((sx*-.35, 1, 0)), ((1.0, INK, 0), (.82, 'glow', .95), (.26, INK, 0)), 11, .5, (1.05, .56), hi=False)
    HN = [(.22, 1.66, 1.22), (.50, 1.84, 1.12), (.80, 1.82, 1.30), (.90, 1.70, 1.66), (.78, 1.72, 1.98), (.60, 1.86, 2.14)]; hp_ = spl(HN, 15); hr = np.interp(np.linspace(0, 1, 15), (0, .3, .7, 1), (.150, .135, .085, .006)); hb_ = pipes([(hp_, hr, None, None, 27)]); ht_ = cKDTree(spl(HN, 120)); rg = lambda v: ht_.query(v)[1]/119
    b.add(S(lambda p: hb_(p)+.010*np.abs(np.sin(rg(p)*46))**4*(rg(p) < .62)).mir(), 620, 'sub', 'bone', rigid='head', step=.0270, tone=.50, gloss=.55, tint=lambda v, n: np.clip(mix(1.06-.30*noise(v, 10, 3, 2)-.20*ss(.25, .0, rg(np.abs(v)*[1, 1, 1])), ss(.62, .84, rg(A3(np.abs(v)))+.10*(noise(v, 9, 5)-.5)), to('#efe3c6', INK)), .05, 1.3))
    b.add(pipes([([(.25, 1.665, 1.16), (.40, 1.63, 1.07), (.56, 1.54, 1.00)], [.040, .066, .005], .36, (0, .35, 1), 7)]).mir(), 120, 'main', 'none', ['ear'], step=.0190, tint=lambda v, n: np.clip(mix(1.0+0*v[:, 0], ss(.46, .55, np.abs(v[:, 0])), DK), .05, 1.2))
    # 背の全集: 巻ごとに革の色と丈がちがう。一冊だけ抜けている
    G = np.random.default_rng(8); CV = ('#7a2f38', '#2f5560', '#6b5a2c', '#7a2f38', '#4a3a78', '#2f5560', '#7a2f38', '#6b5a2c', '#4a3a78', '#7a2f38'); Z = [(.900, 1.985, .60, .235), (.660, 2.130, .84, .245), (.410, 2.205, 1.00, .250), (.155, 2.200, 1.04, .255), (-.100, 2.120, .98, .245), (-.350, 2.010, .90, .240), (-.840, 1.800, .74, .235), (-1.075, 1.725, .62, .225), (-1.290, 1.625, .48, .195)]
    for i, (z, y, w, t) in enumerate(Z):
        dz = .30*(z-.18); up = nz((G.uniform(-.05, .05), 1, dz*.62-.10+G.uniform(-.05, .05))); book(b, (G.uniform(-.02, .02), y+G.uniform(-.02, .05), z), up, nz((1, G.uniform(-.05, .05), G.uniform(-.04, .04))), w, .40, t-.012, CV[i], 'chest' if z > .30 else 's1' if z > -.45 else 'root', i=(6, 0, 3, 8, 2, 5, 9, 4, 7)[i], bands=2 if i % 2 else 3)
    for i in range(3): b.card([(-.10+.12*i, 1.80, -.60), (-.13+.13*i, 1.95+.03*i, -.625-.02*i), (-.18+.15*i, 2.07-.03*i, -.67-.03*i)], [.050, .058, .036], (0, .1, 1), 's1', 'sub', 'paper', tone=.52, tint=lambda t, k: np.clip(1.05-.7*ss(.7, 1, t), .2, 1.2))
    for sx in (1, -1): book(b, (sx*.735, 1.86, .36), nz((sx*.86, .52, .05)), nz((0, .10, 1)), .62, .22, .30, '#3b4f3a', {'chest': .55, 'fa'+('L' if sx > 0 else 'R'): .45}, i=1 if sx < 0 else 9, name='sb'+('L' if sx > 0 else 'R'), bands=2)
    # 首まわりの紙のたてがみ
    for q, (z, y0, rx, ry, L, m, o) in enumerate(((1.10, 1.52, .40, .36, .34, 15, 0), (.90, 1.52, .52, .48, .40, 16, .5))):
        for i in range(m):
            a = np.radians(-128+256*(i+o)/(m-1+o)); d = A3((np.sin(a), -np.cos(a)*.9, 0)); p = A3((np.sin(a)*rx, y0-np.cos(a)*ry, z)); g = G.uniform(-1, 1, 3); l = L*(1+.22*g[0]); dn = nz(d*.55+A3((0, -.62, -.34))); C = [p-d*.05, p+dn*l*.40+d*.045, p+dn*l*.75+d*.050+A3((.02*g[1], 0, 0)), p+dn*l+d*.02+A3((.05*g[1], 0, .03*g[2]))]; b.card(C, [.062, .078, .066, .030+.02*(i % 2)], nz(d+A3((0, 0, .5))), ['chest' if q else {'chest': .35, 'n1': .65}, 'n1' if not q else {'chest': .7, 'n1': .3}, 'n1' if not q else {'chest': .7, 'n1': .3}, 'n1' if not q else {'chest': .7, 'n1': .3}], 'sub', 'paper', tone=.52-.05*(i % 2), tint=lambda t, k: np.clip((1.05-.12*np.abs(k))*(1-.90*ss(.62, .98, t+.12*np.sin(k*2+i))), .06, 1.1))
    # 尾: 巻末に押すはずだった大きな判子
    s0, s1 = A3((0, .80, -2.40)), A3((0, .80, -2.98)); ax = nz(s1-s0); P = lambda t: s0+(s1-s0)*t
    b.add(U(.02, pipe([P(-.10), P(.10), P(.34), P(.50)], [.090, .120, .085, .150]), cyl(P(.50), P(.66), .170, .02)), 300, 'metal', 'metal', ['t4'], step=.0230, tone=.44, gloss=.8, tint=lambda v, n: 1.08-.35*noise(v, 8, 3)); b.add(cyl(P(.66), P(.86), .215, .02), 170, 'skin', 'leather', rigid='t4', step=.0240, name='stamp', tone=.58, gloss=.5, tint=lambda v, n: np.clip(1.05-.75*ss(P(.78)[2], P(.84)[2], v[:, 2]), .10, 1.1)); b.glyph('stamp', P(.90), (-1, 0, 0), (0, 1, 0), .27, 6, 'leather', 0, w=.13, tone=.5, lift=.010); b.add(torus(P(.665), .200, .020, ax), 130, 'trim', 'metal', rigid='t4', step=.0170, gloss=.9, it=0)
    b.pt('head', 'head', (0, 1.60, 1.40)); b.pt('chest', 'chest', (0, 1.40, .70)); b.pt('center', 's1', (0, 1.40, -.10)); b.pt('mouth', 'head', (0, 1.28, 1.92)); b.pt('tip', 'head', (0, 1.80, 2.10)); b.pt('stamp', 't4', tuple(P(.9))); return b
# ================= 根・虫・箱 =================
def leafpage(b, p, d, nrm, L, w, W, slot='sub', tone=.54, ink=.62, droop=.18, sd=0, lines=0, name=None, tip=.12, mid=1.0):       # 葉のかわりの紙片。先は墨。lines: 読めない行の数
    d = nz(d); nrm = nz(nrm); p = A3(p); C = [p, p+d*L*.52+nrm*L*droop*.55, p+d*L+A3((0, -L*droop, 0))]; b.card(C, [w*.42, w*mid, w*tip], nrm, W, slot, 'paper', tone=tone, tone2=tone*.94, em=.07, ridge=.16, name=name if lines else None, tint=lambda t, k: np.clip((1.08-.14*np.abs(k))*(1-.92*ss(ink, 1.0, t+.10*np.sin(k*3+sd))), .06, 1.2))
    if lines: s_ = nz(np.cross(d, nrm)); [b.stroke(name+'+', [C[0]+(C[1]-C[0])*t+s_*w*q+nrm*.01 for q in (-.50, .0, .50 if j % 3 else .1)], .0065, 'leather', lift=.003, m=2) for j, t in enumerate(np.linspace(.38, 1.0, lines))]
@beast('treant')
def treant():
    """枝に手紙を結んでもらうのを待っていた木。結ばれた文を、だれも読みに来なかった"""
    BS = '#7a5b3e'; b = Bst('treant', 1.0, dict(main=BS, sub='#f2e8cf', trim='#c9643f', hair='#7f8a64', skin='#d2ad78', leather=INK, metal='#b98d4a', glow='#ffe08a'), tex=.62); DK, PW, MS = to(BS, INK), to(BS, '#c79f6c'), to(BS, '#6f8250'); G = np.random.default_rng(12)
    b.bone('root', None, (0, .82, 0), (0, 1.25, .01), .36); b.bone('s1', 'root', (0, 1.25, .01), (0, 1.70, .02), .34); b.bone('chest', 's1', (0, 1.70, .02), (0, 2.02, .02), .38); b.bone('head', 'chest', (0, 2.02, .02), (0, 2.70, 0), .34); b.bone('jaw', 'head', (0, 1.90, .16), (0, 1.70, .40), .10); b.pair('eye', 'head', (.150, 2.190, .315))
    BR = {'crL': [(.10, 2.60, .02), (.42, 2.93, -.02), (.80, 3.10, .08), (1.12, 3.40, .12)], 'crR': [(-.10, 2.60, 0), (-.36, 3.00, .06), (-.60, 3.36, .02), (-.94, 3.58, -.06)], 'crc': [(0, 2.62, -.05), (.07, 3.10, -.10), (-.03, 3.50, -.04), (.10, 3.88, .02)], 'crb': [(0, 2.45, -.16), (.10, 2.76, -.50), (.18, 3.06, -.78), (.12, 3.40, -.98)]}
    for k, P in BR.items(): b.bone(k, 'head', P[0], P[2], .10)
    AR = [(.32, 1.98, .02), (.92, 1.74, .00), (1.16, 1.14, .36), (1.17, 1.02, .44)]
    for k, p, par, t, r in (('ka', AR[0], 'chest', AR[1], .13), ('kb', AR[1], 'ka', AR[2], .10), ('kc', AR[2], 'kb', AR[3], .09), ('kd', AR[3], 'kc', (1.20, .70, .62), .08)): b.pair(k, par, p, t, r)
    LG = [((.20, .70, .20), (.52, .62, .54), (.74, .06, .84)), ((.27, .70, -.03), (.74, .64, -.06), (1.06, .06, -.10)), ((.20, .70, -.22), (.50, .62, -.60), (.70, .06, -.96))]
    for i, (h, k, f) in enumerate(LG): b.pair(f'p{i+1}a', 'root', h, k, .15); b.pair(f'p{i+1}b', f'p{i+1}a', k, f, .11)
    # 幹: 樹皮のうねと、うろの顔
    def bark(p): a = np.arctan2(p[:, 0], p[:, 2]); return .020*(np.abs(np.sin(a*6+2.6*noise(p*[1, .55, 1], 2.1, 3)))**.7-.6)+.016*(noise(p*[1, .45, 1], 7, 5)-.5)
    tk = pipe([(0, .50, 0), (0, .80, 0), (0, 1.30, .02), (0, 1.86, .03), (0, 2.32, .02), (0, 2.66, 0)], [.27, .385, .33, .385, .365, .25]); fc_ = U(.05, tk, pipe([(.03, 2.330, .335), (.17, 2.335, .345), (.32, 2.345, .235)], [.055, .085, .050]).mir(), pipe([(0, 2.36, .30), (.01, 2.16, .42), (0, 2.02, .47)], [.050, .062, .080]), ell((.21, 2.02, .27), (.10, .085, .10)).mir(), ell((0, 1.925, .335), (.21, .040, .09)))
    fc_ = D(.035, fc_, ell((.155, 2.185, .395), (.100, .076, .100)).mir(), ell((0, 1.800, .40), (.205, .105, .165)))
    rt = [([(h[0]*.4, h[1]+.12, h[2]*.4), h, k, A3(k)*.5+A3(f)*.5+A3((0, .10, 0)), A3(f)+A3((0, .035, 0))], [.20, .165, .125, .105, .075]) for h, k, f in LG]
    for h, k, f in LG:
        o = nz((A3(f)-A3(h))*[1, 0, 1]); s_ = np.cross((0, 1, 0), o); rt += [([A3(f)*.8+A3(k)*.2+A3((0, .0, 0)), A3(f)+o*.10+s_*q*.09+A3((0, .015, 0)), A3(f)+o*(.26-.05*abs(q))+s_*q*.20+A3((0, -.02, 0))], [.075, .055, .010]) for q in (-1, .1, 1.1)]
    rt += [([(x, .52, z), (x*1.5, .30, z*1.4), (x*1.7+.03, .10, z*1.7), (x*2.2, .02, z*2.3)], [.10, .062, .035, .006]) for x, z in ((.08, .10), (.10, -.10), (.0, -.02))]
    ik = lambda v: ss(.52, .10, v[:, 1]+.24*(noise(v*[1, .3, 1], 7, 2)-.5)); hol = lambda v: np.clip(ss(.105, .060, np.linalg.norm((np.abs(v*[1, 1, 1])*[1, 1, 1]-A3((.155, 2.185, .33)))*[.9, 1.2, .6], axis=1))+ss(.200, .13, np.linalg.norm((v-A3((0, 1.80, .30)))*[.72, 1.25, .6], axis=1)), 0, 1)
    btint = lambda v, n: np.clip(mix(mix(mix(1.10-.42*noise(v*[1, .35, 1], 9, 3, 2)-.10*noise(v, 3, 5), .55*ss(.52, .70, noise(v*[1, .6, 1], 3.2, 8, 2))*ss(-.5, .4, n[:, 1]), MS), .55*ss(.60, .75, noise(v*[1, .4, 1], 4.4, 12))*ss(1.0, 1.4, v[:, 1]), PW), np.clip(ik(v)+hol(v), 0, 1), DK), .05, 1.7)
    b.add(S(lambda p: U(.09, fc_, pipes(rt[:3], .05).mir(), pipes(rt[3:], .02).mir())(p)+bark(p)*ss(.10, .5, p[:, 1])), 2300, 'main', 'bark', ['root', 's1', 'chest', 'head', 'p1a', 'p1b', 'p2a', 'p2b', 'p3a', 'p3b'], step=.0330, name='body', tint=btint, gloss=.12, power=6)
    b.add(S(lambda p: U(.04, ell((0, 1.690, .315), (.215, .085, .125)), ell((0, 1.62, .27), (.16, .10, .12)))(p)+.010*(noise(p*[1, .4, 1], 12, 3)-.5)), 240, 'main', 'bark', rigid='jaw', step=.0260, tint=lambda v, n: btint(v+A3((0, .3, .2)), n)*(1-.75*ss(1.735, 1.77, v[:, 1])*ss(.30, .20, v[:, 2]))[:, None]); b.add(pipes([([(x, 1.745, .395-.5*x*x), (x*.98, 1.745+l, .400-.5*x*x)], [.022, .003], None, None, 2) for x, l in ((-.13, .06), (-.045, .085), (.05, .055), (.125, .08))]), 60, 'skin', 'wood', rigid='jaw', step=.0125, tone=.52, it=0)
    b.add(pipes([([(x, 1.880, .430-.6*x*x), (x*.96, 1.880-l, .425-.6*x*x)], [.024, .003], None, None, 2) for x, l in ((-.15, .05), (-.085, .085), (.00, .05), (.09, .080), (.155, .045))]), 70, 'skin', 'wood', rigid='head', step=.0125, tone=.52, it=0)
    for sx, k in ((1, 'L'), (-1, 'R')): b.eye('eye'+k, (sx*.150, 2.183, .322), .046, nz((sx*.12, .05, 1)), nz((sx*-.25, 1, 0)), ((1.0, 'glow', .95), (.42, '#fff6d8', 1.0)), 10, .5, (1.0, .80), hi=False)
    # 苔のひげと眉
    b.add(pipes([tuft((x, 1.66+.05*abs(x)*4, .400-.7*x*x), (x*.5, -1, .05), (0, 0, 1), l, .050, .06, .55, .05) for x, l in ((-.18, .30), (-.11, .42), (-.03, .54), (.05, .48), (.13, .40), (.19, .26))], .018), 300, 'hair', 'fur', rigid='jaw', step=.0210, tint=lambda v, n: np.clip(1.12-.35*noise(v*[1, .3, 1], 14, 3)-1.0*ss(1.38, 1.20, v[:, 1]), .10, 1.2)); b.add(pipes([tuft((sx*x, 2.395+x*.18, .345-x*.40), (sx*.55, .55+x, .35), (0, 0, 1), .17, .042, .1, .5, .06) for sx in (1, -1) for x in (.09, .17, .25)], .012), 130, 'hair', 'fur', rigid='head', step=.0190, tint=lambda v, n: 1.1-.3*noise(v, 14, 3))
    # 腕の枝
    hd = [AR[2], (1.175, 1.05, .43)]; arm = pipes([([(.16, 2.00, .0), AR[0], (.62, 1.93, -.02), AR[1], (1.05, 1.48, .16), AR[2], hd[1]], [.17, .135, .105, .125, .085, .080, .085], None, None, 21), ([AR[1], (1.10, 1.92, -.12), (1.22, 2.10, -.10)], [.060, .036, .010]), ([(.60, 1.94, -.02), (.64, 2.13, .06), (.76, 2.26, .08)], [.050, .030, .008])], .04)
    fg = pipes([([hd[1], A3(hd[1])+A3((dx*.5, -.13, .06+dz*.5)), A3(hd[1])+A3((dx, -.26, .13+dz)), A3(hd[1])+A3((dx*.9, -.42*l, .22+dz*.9))], [.062, .046, .036, .006]) for dx, dz, l in ((-.10, .05, .9), (-.02, .10, 1.06), (.07, .07, 1.0), (.14, -.04, .82), (-.12, -.12, .62))], .02)
    b.add(S(lambda p: arm(p)+.014*(np.abs(np.sin(p[:, 0]*11+p[:, 1]*8+3*noise(p, 4, 2)))**.7-.6)).mir(), 860, 'main', 'bark', ['chest', 'ka', 'kb', 'kc'], step=.0290, tint=lambda v, n: np.clip(mix(mix(1.08-.36*noise(v, 8, 3, 2), .5*ss(.52, .7, noise(v, 3.2, 8, 2))*ss(0, .6, n[:, 1]), MS), ss(1.35, 1.0, v[:, 1]+.2*(noise(v, 7, 2)-.5)), DK), .05, 1.6), gloss=.12, name='arm'); b.add(fg.mir(), 420, 'leather', 'bark', ['kc', 'kd'], step=.0215, gloss=.6)
    # 枝ぶり
    tw = []; TP = []
    for k, P in BR.items():
        P = A3(P); Q = spl(P, 13); r = np.interp(np.linspace(0, 1, 13), (0, .3, 1), (.135, .090, .020)); L_ = [(Q, r, None, None, 13)]; 
        for q, (i, a) in enumerate(((6, 1), (8, -1), (10, .8))): d = nz(Q[i+1]-Q[i]); s_ = nz(np.cross(d, (0, .2, 1))+A3((0, .25, .45*(-1)**q))); e = [Q[i], Q[i]+d*.13+s_*a*.13, Q[i]+d*.24+s_*a*.32+A3((0, .05, 0))]; L_.append((e, [r[i]*.72, .030, .009])); TP.append((k, A3(e[1]), A3(e[2])))
        TP += [(k, Q[j], Q[j+1]) for j in (5, 7, 9, 11)]; b.add(pipes(L_, .02), 330, 'main', 'bark', [k], step=.0235, name=k, bb=[np.min([np.min(q[0], 0) for q in L_], 0)-.15, np.max([np.max(q[0], 0) for q in L_], 0)+.15], tint=lambda v, n: np.clip(mix(1.06-.34*noise(v, 9, 3, 2), .5*ss(.5, .7, noise(v, 4, 8))*ss(0, .6, n[:, 1]), MS), .1, 1.5), gloss=.12)
    n = 0
    for k, p, q in TP:
        for j in range(4 if k != 'crb' else 3):
            t = G.uniform(.2, 1.05); o = p+(q-p)*t; c = A3((0, 2.95, -.05)); d = nz((o-c)*[1, .55, 1]*1.2+G.normal(size=3)*[.55, .42, .55]+A3((0, .02, 0))); nm = nz(np.cross(d, G.normal(size=3))+A3((0, .9, 0))); L = G.uniform(.21, .34); n += 1; leafpage(b, o, d, nm, L, L*G.uniform(.24, .34), k, 'sub', .60-.06*(n % 3), .60+.2*(n % 2), G.uniform(.05, .30), n, lines=4 if n % 6 == 0 else 0, name=f'lf{n}', tip=.12 if n % 3 else .7)
    # 結び文と、宛名のかわりの札
    for i, (k, p, q) in enumerate([TP[j] for j in (0, 1, 7, 9, 14, 15, 21)]):
        c = p*.6+q*.4; s_ = nz(np.cross(q-p, (0, 1, 0)))
        b.add(U(.006, box(c, (.034, .026, .034), .010)), 24, 'sub', 'paper', rigid=k, step=.0170, tone=.60, it=0, bb=[c-.07, c+.07]); [b.card([c, c+s_*sg*.075+A3((0, .035, 0)), c+s_*sg*.150+A3((0, -.050-.02*sg, .02))], [.018, .026, .024], (0, .4, 1), k, 'sub', 'paper', tone=.58, tint=lambda t, k_: 1-.35*(t > .8)) for sg in (1, -1)]
    for i, (k, o, l) in enumerate((('crL', BR['crL'][2], .30), ('crR', BR['crR'][1], .38), ('crb', BR['crb'][1], .34))):
        o = A3(o)-A3((0, .05, 0)); e = o-A3((0, l, 0)); tn = f'tg{"abc"[i]}'; b.bone(tn, k, o, e-A3((0, .2, 0)), .05); b.add(pipe([o+A3((0, .06, 0)), e], [.007, .007], n=3), 20, 'trim', 'cloth', rigid=tn, step=.0100, it=0, bb=[e-.03, o+.09]); R_ = rotm((0, 1, 0), (20, -25, 160)[i]); c = e-A3((0, .115, 0)); sh = S(lambda p, c=c, R_=R_: (lambda q: np.maximum(np.maximum(np.abs(q[:, 0])-.088, np.abs(q[:, 2])-.011), np.maximum(-q[:, 1]-.125, q[:, 1]+np.abs(q[:, 0])*.55-.120)))((p-c) @ R_)); b.add(sh, 60, 'skin', 'wood', rigid=tn, step=.0100, tone=.55, name=tn, it=0, gloss=.3, bb=[c-.15, c+.15]); [b.glyph(tn, c+R_ @ A3((0, -.015, .02*s_)), R_ @ A3((s_, 0, 0)), (0, 1, 0), .13, (6, 3, 8)[i], 'leather', w=.11, lift=.003) for s_ in (1, -1)]
    b.pt('head', 'head', (0, 2.25, .2)); b.pt('chest', 'chest', (0, 1.7, .3)); b.pt('center', 's1', (0, 1.5, 0)); b.pt('mouth', 'head', (0, 1.80, .5)); b.pt('tip', 'kdR', (-1.18, .75, .6)); return b
@beast('scorpion')
def scorpion():
    """砂にうもれた木簡を背に着た蠍。尾は竹の筆軸で、針は朱をふくんだ穂。まちがった字を見つけては朱を入れてきたが、正しい字のほうを忘れてしまった"""
    BS = '#8c4f30'; b = Bst('scorpion', 1.0, dict(main=BS, sub='#dcbd8c', trim='#d63d28', hair='#efe3c8', skin='#b9a45c', leather=INK, metal='#7a5a34', glow='#ffd889'), tex=.8); DK, SD = to(BS, INK), to(BS, '#c08a52'); BD = to('#b9a45c', INK); VR = to('#efe3c8', '#d42c1a'); gl = dict(gloss=.74)
    b.bone('root', None, (0, .38, -.12), (0, .38, .10), .30); b.bone('chest', 'root', (0, .38, .10), (0, .39, .30), .24); b.bone('head', 'chest', (0, .39, .28), (0, .38, .56), .16); b.bone('jaw', 'head', (0, .345, .44), (0, .30, .60), .06); b.pair('eye', 'head', (.085, .455, .470))
    TP = [(0, .40, -.54), (0, .55, -.81), (0, .82, -.98), (0, 1.11, -1.00), (0, 1.37, -.87), (0, 1.52, -.62), (0, 1.50, -.38), (0, 1.27, -.06)]; b.chain('t', 'root', TP, .07)
    AR = [(.20, .37, .38), (.60, .52, .50), (.62, .40, .86), (.70, .40, 1.05)]
    for k, p, par, t, r in (('ka', AR[0], 'chest', AR[1], .08), ('kb', AR[1], 'ka', AR[2], .07), ('kc', AR[2], 'kb', (.55, .40, 1.20), .12), ('kd', AR[3], 'kc', (.62, .40, 1.44), .06)): b.pair(k, par, p, t, r)
    LG = [((.22, .32, .20), (.56, .58, .42), (.78, .02, .70)), ((.26, .32, .04), (.68, .60, .10), (.98, .02, .22)), ((.26, .32, -.13), (.68, .60, -.22), (.99, .02, -.32)), ((.22, .32, -.30), (.58, .58, -.58), (.82, .02, -.88))]
    for i, (h, k, f) in enumerate(LG): b.pair(f'p{i+1}a', 'root', h, k, .06); b.pair(f'p{i+1}b', f'p{i+1}a', k, f, .045)
    sh = lambda v, a=.30, sd=2: 1.10-a*noise(v, 9, sd, 2)
    # 胴
    ab = S(lambda p: ell((0, .380, -.24), (.330, .145, .42))(p)+.012*np.abs(np.sin((p[:, 2]+.03)*24))); b.add(U(.04, ab, ell((0, .375, .16), (.300, .132, .27)), cap((0, .40, -.50), (0, .43, -.60), .125, .100)), 460, 'main', 'none', ['root', 'chest', 't1'], step=.022, tint=lambda v, n: mix(sh(v), .75*ss(.0, -.7, n[:, 1]), SD), **gl)
    # 背の木簡(六まい。朱のひもで編んである)
    for i, (z, w, y, tl) in enumerate(((.160, .285, .505, 8), (.036, .310, .526, 2), (-.088, .325, .534, -2), (-.212, .320, .532, -6), (-.336, .292, .518, -11), (-.456, .240, .494, -17))):
        R_ = rotm((1, 0, 0), tl); c = A3((0, y, z)); q_ = S(lambda p, c=c, R_=R_, w=w, i=i: (lambda q: np.maximum(np.maximum(np.abs(q[:, 0])-w-.012*np.sin(q[:, 2]*60+i*2), np.abs(q[:, 2])-.056), np.abs(q[:, 1]+1.05*q[:, 0]**2+.6*np.abs(q[:, 0])**3)-.0135)*.8)((p-c) @ R_)); ch = i < 2
        b.add(q_, 84, 'sub', 'wood', rigid='chest' if ch else 'root', step=.0112, tint=lambda v, n, i=i: np.clip((1.06-.24*noise(v*[.4, 1, 1], 14, 3+i, 2)-.10*(i % 2))*(1-.80*ss(.80, 1.0, np.abs(v[:, 0])/.320+.16*noise(v, 16, i))), .08, 1.3), name=f'sl{i}', it=0, bb=[c-A3((w+.05, .16, .09)), c+A3((w+.05, .06, .09))]); [b.glyph(f'sl{i}', c+A3((x, .03, 0)), (0, 0, -1), (1, 0, 0), .086, (i*3+j*7+1) % 10 if (i*3+j*7+1) % 10 != 1 else 6, 'leather', w=.12, lift=.003) for j, x in enumerate((-.115, .0, .115) if i % 2 == 0 else (-.055, .065))]
    for x in (-.185, .185): b.add(pipe([(x, .476, .22), (x, .494, .10), (x, .505, -.03), (x*.98, .511, -.15), (x*.95, .510, -.27), (x*.88, .499, -.39), (x*.75, .480, -.50)], [.0105]*7, n=15), 64, 'trim', 'cloth', ['root', 'chest'], step=.0100, it=0, tone=.46)
    # 頭
    hd = U(.03, ell((0, .400, .38), (.205, .088, .165)), pipe([(.030, .455, .500), (.10, .488, .455), (.175, .470, .385)], [.026, .034, .020]).mir()); b.add(hd, 330, 'main', 'none', ['head', 'chest'], step=.0165, name='head', tint=lambda v, n: mix(sh(v), .8*ss(.39, .345, v[:, 1]), SD), **gl); b.stroke('head', [(np.sin(a)*.17, .52, .30+np.cos(a)*.14) for a in np.linspace(-1.9, 1.9, 7)], .012, 'leather', gloss=.6, up=(0, 1, 0), m=16)
    for sx in (1, -1):
        k = 'L' if sx > 0 else 'R'; b.eye('eye'+k, (sx*.088, .443, .492), .040, nz((sx*.45, .42, .8)), nz((sx*-.35, 1, 0)), ((1.0, INK, 0), (.84, 'glow', .85), (.30, '#fff6d8', 1.0)), 10, .55, (1.05, .85), hi=False)
        for x, y, z, r in ((.155, .425, .462, .017), (.183, .412, .425, .013)): b.eye('head', (sx*x, y, z), r, nz((sx*.8, .3, .6)), (0, 1, 0), ((1.0, 'glow', .7),), 6, .6, hi=False)
    b.add(pipes([q for sx in (1, -1) for q in (([(sx*.050, .350, .46), (sx*.066, .335, .545), (sx*.045, .305, .610)], [.042, .034, .010]), ([(sx*.030, .335, .50), (sx*.022, .300, .555)], [.018, .006]))], .012), 150, 'leather', 'none', rigid='jaw', step=.0130, gloss=.7)
    # はさみ(先は墨。甲に朱の丸)
    A, B, C_, D_ = map(A3, AR); arm = pipes([([A-(B-A)*.10, A+(B-A)*.5+A3((0, .03, 0)), B], [.062, .070, .054], .85), ([B, B+(C_-B)*.5+A3((.02, .0, 0)), C_+A3((0, 0, .03))], [.056, .064, .048])], .014)
    pm = U(.022, ell((.615, .400, 1.000), (.158, .104, .195)), pipe([(.550, .400, 1.10), (.478, .400, 1.27), (.505, .400, 1.43), (.565, .400, 1.515)], [.084, .055, .036, .004], .85)); pm = U(.004, pm, pipes([([(.500+.02*t, .400, 1.24+.15*t), (.552+.02*t, .400, 1.255+.15*t)], [.021, .003], None, None, 2) for t in (0, .45, .9)]))
    tb = lambda v, n: np.clip(mix(sh(v), np.clip(ss(1.30, 1.46, v[:, 2]+.05*(noise(v*[1, 1, .3], 22, 5)-.5))+0, 0, 1), DK), .06, 1.6)
    b.add(arm.mir(), 380, 'main', 'none', ['chest', 'ka', 'kb', 'kc'], step=.0180, tint=lambda v, n: sh(v), **gl); b.add(pm.mir(), 640, 'main', 'none', rigid=None, bones=['kc'], step=.0165, tint=tb, name='palm', **gl); b.add(pipe([(.705, .400, 1.04), (.755, .402, 1.21), (.712, .400, 1.40), (.605, .400, 1.530)], [.072, .054, .036, .004], .85).mir(), 260, 'main', 'none', ['kd'], step=.0150, tint=tb, **gl)
    for sx in (1, -1): b.stroke('palm', [(sx*(.618+np.cos(a)*r_), .53, .985+np.sin(a)*r_*1.05) for a, r_ in zip(np.linspace(.6, 7.4, 12), np.linspace(.056, .088, 12))], .0165, 'trim', gloss=.5, up=(0, 1, 0), m=26, lift=.006)
    # 脚
    for i, (h, k, f) in enumerate(LG):
        h, k, f = A3(h), A3(k), A3(f); o = nz((f-k)*[1, 0, 1]); L = [([h-(k-h)*.10, h+(k-h)*.5, k], [.052, .050, .036], .8, nz(np.cross(k-h, (0, 1, 0)))), ([k, k+(f-k)*.55+o*.02, f], [.038, .027, .005])] + [([k+(f-k)*t, k+(f-k)*(t+.10)+o*.055+A3((0, .015, 0))], [.015, .002], None, None, 2) for t in (.42, .66)]
        b.add(pipes(L, .010).mir(), 216, 'main', 'none', [f'p{i+1}a', f'p{i+1}b'], step=.0160, tint=lambda v, n: np.clip(mix(sh(v), ss(.30, .12, v[:, 1]+.10*(noise(v*[1, .3, 1], 14, 2)-.5)), DK), .07, 1.5), **gl)
    # 尾: 竹の節
    for i in range(5):
        p, q = A3(TP[i]), A3(TP[i+1]); d = nz(q-p); l = np.linalg.norm(q-p); r = .090-.0062*i; hs = (-.03, .06, .16, .50, .84, .93, .945, 1.0, 1.02); b.tube([p+d*l*t for t in hs], [r*k for k in (.80, .98, .88, .85, .88, 1.0, 1.17, 1.17, .92)], f't{i+1}', n=10, slot='skin', surf='wood', up=nz(np.cross(d, (1, 0, 0))), name=f'bm{i}', gloss=.5, tint=lambda v, n, i=i, p=p, d=d, l=l: np.clip(mix(1.12-.22*noise(v, 9, i, 2)-.10*i/5, np.clip(.45*ss(.40, .65, noise(v, 7, 20+i, 2))+.75*ss(.17, .05, np.abs((v-p) @ d/l))+.6*ss(.90, .95, (v-p) @ d/l), 0, 1), to('#b9a45c', '#7d5a2c')), .1, 1.4))
        if i in (1, 3): m_ = p*.5+q*.5; [b.glyph(f'bm{i}', m_+A3((sx*.09, 0, 0)), nz(np.cross(d, (sx, 0, 0))), d, .115, (6, 9, 4, 0)[i-1+(sx < 0)], 'leather', w=.12, lift=.003) for sx in (1, -1)]
    # 針: 朱をふくんだ筆
    p, q, e = map(A3, TP[5:8]); d = nz(q-p); b.add(U(.005, pipe([p-d*.01, p+d*.10, q-d*.05], [.062, .066, .074]), pipe([q-d*.06, q-d*.02], [.088, .092], n=2), pipe([p+d*.045, p+d*.065], [.076, .076], n=2)), 150, 'metal', 'metal', rigid='t6', step=.0150, gloss=.6)
    BP = [q-d*.05, q+d*.05+A3((0, -.01, 0)), q+(e-q)*.45+A3((0, .012, 0)), q+(e-q)*.78, e]; b.add(brush(BP, [.072, .104, .092, .046, .004], k=9, amp=.09, sd=3), 420, 'hair', 'hair', rigid='t7', step=.0140, gloss=.45, name='fude', tint=lambda v, n: np.clip(mix(1.08-.20*noise(v*[1, 1, 1], 18, 3), ss(.22, .46, np.clip((v-q) @ nz(e-q)/np.linalg.norm(e-q), -1, 2)+.24*(noise(v, 13, 4)-.5)), VR*(1.0)), .05, 1.6))
    b.pt('head', 'head', (0, .45, .42)); b.pt('chest', 'chest', (0, .42, .15)); b.pt('center', 'root', (0, .44, -.1)); b.pt('mouth', 'head', (0, .33, .62)); b.pt('tip', 't7', e); b.pt('base', 't6', p); return b
@beast('sandworm')
def sandworm():
    """砂に書いた字を食べて育った、本の虫。口の両わきの角は大きな丸かっこで、くくったものは残らず飲みこむ。腹には食べた行が透けている"""
    BS = '#b9824a'; b = Bst('sandworm', 1.6, dict(main=BS, sub='#f0e4c6', trim='#c9452e', hair='#3f7f86', skin='#d3b077', leather=INK, metal='#d9a441', glow='#fff0a8'), tex=.6); DK, BL, RD = to(BS, INK), to(BS, '#efe0bd'), to(BS, '#8a5530'); MU, RU = to('#f0e4c6', BS), to('#f0e4c6', '#86522c')
    NP = [(0, -.62, -.12), (0, -.12, -.20), (0, .36, -.30), (0, .82, -.36), (0, 1.26, -.30), (0, 1.62, -.10), (0, 1.84, .20)]; b.bone('root', None, (0, 0, 0), (0, .1, 0), .3); b.chain('n', 'root', NP, .30); b.bone('head', 'n6', NP[-1], (0, 1.80, .72), .30); b.bone('jaw', 'head', (0, 1.68, .30), (0, 1.55, .74), .12); b.pair('eye', 'head', (.185, 1.985, .555)); b.pair('md', 'head', (.27, 1.74, .46), (.20, 1.66, 1.10), .08)
    b.chain('t', 'root', [(0, -.20, -1.20), (0, .16, -1.36), (0, .46, -1.58), (0, .60, -1.88), (0, .56, -2.16)], .10); b.chain('st', 'jaw', [(.05, 1.58, .66), (.06, 1.34, .76), (.05, 1.08, .78), (.06, .82, .76)], .05); b.bone('mo', 'root', (0, 0, -.15), (0, .1, -.15), .3)
    # 胴: くびれのある輪。前(腹)は紙の色で、食べた行がならぶ
    n = 9; Q = spl(NP, n*4+1); T = np.gradient(Q, axis=0); T /= np.linalg.norm(T, axis=1, keepdims=True); FN = np.cross((1, 0, 0), T); f = np.arange(n*4+1)/4; R = np.interp(f, (0, 3, 6, 8, 9), (.42, .40, .345, .315, .30)); R = R*np.array([(.86, .99, 1.03, .99)[i % 4] for i in range(n*4+1)]); ks = np.linspace(0, 6, n*4+1)
    W = [{f'n{int(np.clip(np.floor(k-.5), 0, 5))+1}': 1-(np.clip(k-.5, 0, 5) % 1), **({f'n{int(np.clip(np.floor(k-.5), 0, 4))+2}': np.clip(k-.5, 0, 5) % 1} if np.clip(k-.5, 0, 5) < 5 else {})} for k in ks]; tq = cKDTree(Q)
    def btint(v, nn):
        _, i = tq.query(v); fr = (nn*FN[i]).sum(1); g_ = np.array([0, .4, .15, .4])[i % 4]; bl = ss(-.02, .42, fr+.18*(noise(v, 6, 4)-.5)); d = 1.10-.26*noise(v, 7, 2, 2); return np.clip(mix(mix(mix(d[:, None]*MU, ss(-.2, -.8, fr)*.7, RU), bl, A3((1.02, 1.0, .97))*1.0), (i % 4 == 0)*.42, RU*.9), .05, 1.7)
    b.tube(Q, R, W, n=14, slot='sub', surf='leather', up=(0, 0, 1), name='body', gloss=.3, tint=btint, cap=(False, False)); G = np.random.default_rng(5)
    for s_ in range(2, 9):
        for l in range(2):
            i = s_*4+1+l; c = Q[i]+(Q[i+1]-Q[i])*.2; x = -.215+G.uniform(-.01, .02)
            while x < .19:
                w = G.uniform(.045, .13); w = min(w, .215-x); x1 = x+w; b.stroke('body', [c+A3((q, 0, 0))+FN[i]*(np.sqrt(max(R[i]**2-q*q, 0))+.02)+T[i]*G.uniform(-.006, .006) for q in (x, (x+x1)/2, x1)], [.012, .015, .010], 'leather', gloss=.2, m=4, lift=.005); x = x1+G.uniform(.028, .05)
                if l == 1 and s_ % 3 == 2 and x > -.02: break
    # 付箋(読みかけのしるし)
    for i, (k, sx, sl, w, h) in enumerate(((3, 1, 'trim', .066, .22), (4, -1, 'hair', .060, .25), (5, 1, 'metal', .060, .20), (5, -1, 'trim', .056, .19), (6, 1, 'hair', .056, .22), (7, -1, 'metal', .052, .20), (7, 1, 'trim', .050, .17), (8, -1, 'hair', .046, .17), (3, -1, 'metal', .062, .20))):
        j = k*4+1; c = Q[j]; o = nz(A3((sx, 0, 0))*1.0-FN[j]*.35); p = c+o*R[j]*.94; e = {q: v for q, v in W[j].items()}; b.card([p, p+o*h*.6+T[j]*.02, p+o*h+T[j]*.05], [w, w, w*.96], T[j]*.3+FN[j], [e]*3, sl, 'paper', tone=.52, ridge=.06, em=.04, tint=lambda t, k_: 1.12-.18*t-.5*(t > .9), name=f'fs{i}'); [b.stroke(f'fs{i}'+q, [p+o*h*.55+T[j]*w*x_ for x_ in (-.5, .1, .55)], .010, 'leather', lift=.004, m=3) for q in ('+', '')]
    # 頭: かさのようにかぶさる額と、下あご
    H = A3((0, 1.84, .34)); up_ = U(.07, ell((0, 1.880, .36), (.305, .235, .34)), ell((0, 1.86, .62), (.215, .150, .175)), pipe([(.05, 1.985, .72), (.17, 2.075, .60), (.27, 2.030, .44)], [.040, .066, .040]).mir(), ell((0, 1.80, .10), (.305, .27, .20))); up_ = D(.03, up_, ell((0, 1.655, .60), (.235, .150, .36)), ell((.215, 1.968, .600), (.082, .056, .070)).mir())
    cv = lambda v: ss(.20, -.05, up_(v+A3((0, .05, 0)))+0) ; ht = lambda v, nn: np.clip(mix(mix(1.10-.26*noise(v, 7, 2, 2), .55*ss(.55, .72, noise(v, 6, 9)), RD), np.maximum(ss(-.30, -.70, nn[:, 1])*ss(.36, .50, v[:, 2])*(v[:, 1] < 1.86), 0), DK), .05, 1.7)
    b.add(up_, 760, 'main', 'leather', ['head', 'n6'], step=.0250, tint=ht, name='head', gloss=.3); jw = D(.03, U(.05, ell((0, 1.600, .46), (.215, .085, .30)), cap((.10, 1.66, .26), (.16, 1.64, .40), .08, .06).mir()), ell((0, 1.690, .54), (.150, .085, .26))); b.add(jw, 330, 'main', 'leather', ['jaw', 'jaw', 'head'] if False else ['jaw'], step=.0220, name='jaw', gloss=.3, tint=lambda v, nn: np.clip(mix(mix(1.1-.2*noise(v, 7, 2), ss(.0, -.6, nn[:, 1]), BL), ss(.1, .6, nn[:, 1])*ss(1.60, 1.63, v[:, 1]), DK), .05, 1.7))
    b.add(pipes([([(np.sin(a)*.165, 1.735, .565+np.cos(a)*.215), (np.sin(a)*.150, 1.735-l, .565+np.cos(a)*.200)], [.030, .004], None, None, 3) for a, l in zip(np.linspace(-1.75, 1.75, 9), (.07, .10, .07, .11, .08, .11, .07, .10, .07))]), 150, 'skin', 'bone', rigid='head', step=.0150, tone=.60, it=0); b.add(pipes([([(np.sin(a)*.168, 1.640, .50+np.cos(a)*.225), (np.sin(a)*.160, 1.640+l, .50+np.cos(a)*.215)], [.026, .004], None, None, 3) for a, l in zip(np.linspace(-1.5, 1.5, 7), (.06, .08, .06, .08, .06, .09, .06))]), 110, 'skin', 'bone', rigid='jaw', step=.0150, tone=.60, it=0)
    for sx, k in ((1, 'L'), (-1, 'R')): b.eye('eye'+k, (sx*.196, 1.972, .565), .060, nz((sx*.60, .22, .8)), nz((sx*-.3, 1, 0)), ((1.0, INK, 0), (.86, 'glow', .62), (.36, '#fffbe6', .9)), 12, .55, (1.1, .72), hi=False)
    # かっこの角
    MP = [(.250, 1.74, .42), (.415, 1.72, .60), (.470, 1.69, .84), (.405, 1.66, 1.07), (.215, 1.64, 1.26)]; b.add(pipe(MP, [.074, .082, .070, .048, .004], .82, (0, 1, 0)).mir(), 460, 'skin', 'bone', ['md'], step=.0210, tone=.60, gloss=.5, name='md', tint=lambda v, nn: np.clip(mix(1.06-.16*noise(v*[1, 1, .4], 9, 3, 2), ss(.86, 1.02, v[:, 2]+.10*(noise(v, 12, 5)-.5)), to('#d3b077', INK)), .05, 1.5))
    # 食べかけの一行(口から垂れた紙の帯)
    SP = [(.05, 1.62, .56), (.05, 1.60, .66), (.065, 1.50, .725), (.06, 1.34, .76), (.05, 1.21, .78), (.05, 1.08, .78), (.06, .95, .77), (.06, .80, .75)]; b.card(SP, [.060]*7+[.050], (0, .15, 1), [{'jaw': 1}, {'jaw': .5, 'st1': .5}, 'st1', {'st1': .5, 'st2': .5}, 'st2', {'st2': .5, 'st3': .5}, 'st3', 'st3'], 'sub', 'paper', tone=.56, ridge=.05, name='strip', em=.05, tint=lambda t, k_: 1.06-.6*(t > .96)); [b.glyph('strip'+q, (.055, y, .80 if q else .74), (1 if q else -1, 0, 0), (0, 1, 0), .088, g_, 'leather', w=.12, lift=.004) for q in ('+', '') for y, g_ in ((1.44, 3), (1.32, 6), (1.20, 9), (1.08, 0), (.95, 4))]
    # 尾の先
    TP = spl([(0, -.20, -1.20), (0, .16, -1.36), (0, .46, -1.58), (0, .60, -1.88), (0, .56, -2.16)], 13); b.tube(TP, np.interp(np.arange(13), (0, 6, 10, 12), (.215, .165, .095, .015))*np.array([(.88, 1.04, 1.0)[i % 3] for i in range(13)]), [{f't{min(int(k), 3)+1}': 1-(k % 1 if k < 3 else 0), **({f't{int(k)+2}': k % 1} if k < 3 else {})} for k in np.linspace(0, 4, 13)], n=10, slot='sub', surf='leather', gloss=.3, cap=(False, True), tint=lambda v, nn: np.clip(mix(mix((1.1-.26*noise(v, 7, 2, 2))[:, None]*MU, ss(.1, -.5, nn[:, 1]), A3((1, .98, .95))), ss(-1.86, -2.02, v[:, 2]), to('#f0e4c6', INK)), .05, 1.7))
    # 砂の盛りあがり
    def mound(c, r, h, sd): c = A3(c); return S(lambda p: (lambda q, a: (p[:, 1]-h*np.exp(-(((q-.44*r)/(.36*r))**2))*(1+.30*(noise(p, 5, sd)-.5)+.12*np.sin(a*5+sd))+.012+.09*ss(.62*r, 1.0*r, q+.16*r*(noise(p*[1, 0, 1], 4, sd+3)-.5))+.05*h*(noise(p, 14, sd+1)-.5))*.62)(np.hypot(p[:, 0]-c[0], p[:, 2]-c[2]), np.arctan2(p[:, 0]-c[0], p[:, 2]-c[2])))
    sandt = lambda v, nn: 1.02-.30*noise(v, 5, 3, 2)+.10*(v[:, 1] > .14)
    b.add(I(.01, mound((0, 0, -.15), 1.12, .27, 2), cyl((0, .1, -.15), (0, 1, 0), 1.10, .32) if False else S(lambda p: np.hypot(p[:, 0], p[:, 2]+.15)-1.08), S(lambda p: -.10-p[:, 1])), 420, 'skin', 'soil', rigid='mo', step=.0340, tint=sandt, tone=.46, gloss=.05, bb=[(-1.2, -.12, -1.35), (1.2, .42, 1.05)]); b.add(I(.01, mound((0, 0, -1.28), .52, .13, 7), S(lambda p: np.hypot(p[:, 0], p[:, 2]+1.28)-.50), S(lambda p: -.08-p[:, 1])), 130, 'skin', 'soil', rigid='root', step=.0270, tint=sandt, tone=.46, gloss=.05, bb=[(-.6, -.10, -1.9), (.6, .25, -.7)])
    b.pt('head', 'head', (0, 1.95, .5)); b.pt('chest', 'n4', (0, 1.2, -.1)); b.pt('center', 'n3', (0, .9, -.2)); b.pt('mouth', 'head', (0, 1.70, .85)); b.pt('tip', 'mdR', (-.215, 1.64, 1.26)); return b
def cbox(b, lo, hi, ch, W, slot='leather', surf='wood', tone=.5, tint=None, gloss=.3, em=0.0, name=None):       # 角を落とした箱(44 枚)
    lo, hi = A3(lo), A3(hi); V, N, ix = [], [], {}
    for q in range(8):
        s_ = np.array([(q >> k & 1)*2-1 for k in range(3)]); p = np.where(s_ > 0, hi, lo)
        for a in range(3): m = ch*s_; m[a] = 0; n = np.zeros(3); n[a] = s_[a]; ix[(q, a)] = len(V); V.append(p-m); N.append(n)
    T = [];
    for a in range(3):
        u, v = 1 << (a+1) % 3, 1 << (a+2) % 3
        for sd in (0, 1): o = sd << a; T += [(ix[(o, a)], ix[(o+u, a)], ix[(o+u+v, a)]), (ix[(o, a)], ix[(o+u+v, a)], ix[(o+v, a)])]
        for o in (0, 1 << (a+1) % 3): 
            for e in (0, 1 << (a+2) % 3): q0 = o+e; q1 = q0+(1 << a); f, g = (a+1) % 3, (a+2) % 3; T += [(ix[(q0, f)], ix[(q1, f)], ix[(q1, g)]), (ix[(q0, f)], ix[(q1, g)], ix[(q0, g)])]
    T += [(ix[(q, 0)], ix[(q, 1)], ix[(q, 2)]) for q in range(8)]; V, N, T = np.array(V, F), np.array(N, F), np.array(T); k = np.cross(V[T[:, 1]]-V[T[:, 0]], V[T[:, 2]]-V[T[:, 0]]); fl = (k*N[T].sum(1)).sum(1) < 0; T[fl] = T[fl][:, ::-1]; c = np.full((len(V), 3), tone, F)
    if tint is not None: q = tint(V, N); c = c*(q if np.ndim(q) == 2 else q[:, None])
    Wv = b.wts(W, len(V)); b.raw(V, T, N, c, [SF[surf], em*255, gloss*255, SL[slot]], Wv);
    if name: b.KP[name] = (V, T, N, Wv)
def carc(b, c, x0, x1, r0, r1, a0, a1, n, ch, W, slot='leather', surf='wood', tone=.5, tint=None, gloss=.3, sy=1.0, name=None, inner=True, ends=True):       # 角を落とした半円の板(かまぼこのふた・帯)
    c = A3(c); V, N, T = [], [], []; A = np.radians(np.linspace(a0, a1, n+1)); L = [(x0+ch, r1, 'r'), (x1-ch, r1, 'r'), (x1, r1-ch, 'x'), (x1, r0, 'x')]+([(x1, r0, 'i'), (x0, r0, 'i')] if inner else [])+[(x0, r0, '-x'), (x0, r1-ch, '-x')]
    for a in A:
        d = np.array([0, np.sin(a)*sy, np.cos(a)]); dn = nz(np.array([0, np.sin(a)/sy, np.cos(a)]))
        for x, r, k in L: V.append(c+A3((x, 0, 0))+d*r); N.append({'r': dn, 'i': -dn, 'x': (1, 0, 0), '-x': (-1, 0, 0)}[k])
    m = len(L)
    for i in range(n):
        for j in range(m):
            k = (j+1) % m
            if not inner and {L[j][2], L[k][2]} == {'x', '-x'}: continue
            if {L[j][2], L[k][2]} in ({'x', 'i'}, {'-x', 'i'}): continue
            T += [(i*m+j, i*m+k, i*m+m+k), (i*m+j, i*m+m+k, i*m+m+j)]
    if ends:
        for i, a in ((0, A[0]), (n, A[-1])):
            t = np.array([0, np.cos(a), -np.sin(a)])*(1 if i else -1); q = len(V); d = np.array([0, np.sin(a)*sy, np.cos(a)]); V += [c+A3((x, 0, 0))+d*r for x, r in ((x0, r1), (x1, r1), (x1, r0), (x0, r0))]; N += [t]*4; T += [(q, q+1, q+2), (q, q+2, q+3)]
    V, N, T = np.array(V, F), np.array([nz(q) for q in N], F), np.array(T); k = np.cross(V[T[:, 1]]-V[T[:, 0]], V[T[:, 2]]-V[T[:, 0]]); fl = (k*N[T].sum(1)).sum(1) < 0; T[fl] = T[fl][:, ::-1]; co = np.full((len(V), 3), tone, F)
    if tint is not None: q = tint(V, N); co = co*(q if np.ndim(q) == 2 else q[:, None])
    Wv = b.wts(W, len(V)); b.raw(V, T, N, co, [SF[surf], 0, gloss*255, SL[slot]], Wv)
    if name: b.KP[name] = (V, T, N, Wv)
@beast('mimic')
def mimic():
    """宝箱にすみついた墨。中身は、出せなかった手紙の束。牙は封筒のふた、舌はしおりのひも。閉じているときも、ひもの先だけがはみ出している"""
    WD = '#7a5236'; b = Bst('mimic', 1.0, dict(main='#c8402f', sub='#f1e7cf', trim='#c9a45a', hair='#3a2c26', skin='#e9d9b4', leather=WD, metal='#c9a45a', glow='#ffe2a0'), tex=.8); DK = to(WD, INK); y0 = .28; HY = y0+.46; G = np.random.default_rng(3)
    b.bone('root', None, (0, y0, 0), (0, HY, 0), .4); b.bone('lid', 'root', (0, HY, -.30), (0, HY+.1, .30), .3); b.bone('head', 'root', (0, y0+.26, -.03), (0, HY+.10, -.03), .2); b.pair('eye', 'head', (.125, HY+.035, .125)); b.bone('tg0', 'root', (.10, HY+.012, .14), (.10, HY+.012, .40), .05); b.chain('tg', 'tg0', [(.10, HY+.012, .40+.26*i) for i in range(5)], .05)
    LG = [((.30, y0+.04, .17), (.52, .44, .30), (.60, .02, .46)), ((.30, y0+.04, -.17), (.52, .44, -.30), (.60, .02, -.46))]
    for i, (h, k, f) in enumerate(LG): b.pair(f'p{i+1}a', 'root', h, k, .06); b.pair(f'p{i+1}b', f'p{i+1}a', k, f, .05)
    wood = lambda v, n: 1.06-.24*noise(v*[.35, 1.6, 1.6], 9, 3, 2)-.30*(np.abs((v[:, 1]*7.5) % 1-.5) > .455)
    # 箱
    pk = lambda sd: (lambda v, n: mix((1.04-.26*noise(v*[.35, 1.6, 1.6], 9, sd, 2)), .75*ss(y0+.05, y0, v[:, 1]), DK)); ik = lambda v, n: np.tile(DK, (len(v), 1))*1.0
    for j in range(3): y = y0+.006+j*.150; [cbox(b, (-.452, y, z0), (.452, y+.150, z0+.048), .006, 'root', tint=lambda v, n, j=j, z0=z0: pk(3+j)(v, n)*np.where((n[:, 2]*np.sign(z0) < -.5)[:, None], DK*.9, 1), tone=.5+.02*(j % 2)) for z0 in (.250, -.298)]; [cbox(b, (x0, y, -.262), (x0+.048, y+.150, .262), .006, 'root', tint=lambda v, n, j=j, x0=x0: pk(6+j)(v*[1.6, 1.6, .35][::-1] if False else v[:, ::-1], n)*np.where((n[:, 0]*np.sign(x0) < -.5)[:, None], DK*.9, 1), tone=.52-.02*(j % 2)) for x0 in (.410, -.458)]
    cbox(b, (-.44, y0+.01, -.28), (.44, y0+.05, .28), .006, 'root', tint=ik); mt = lambda v, n: 1.08-.28*noise(v, 12, 4)
    for sx in (-1, 1):
        x0, x1 = sorted((sx*.306, sx*.384)); [cbox(b, (x0, y0-.004, z0), (x1, HY-.035, z0+.016), .006, 'root', 'metal', 'metal', tint=mt, gloss=.7) for z0 in (.296, -.312)]; cbox(b, (x0, y0-.008, -.305), (x1, y0+.010, .305), .005, 'root', 'metal', 'metal', tint=mt, gloss=.7); [b.dots('box', [(sx*.345, y, .3)], .013, 'metal', tone=.62, gloss=.8, lift=.004) for y in ()]
    for z0 in (.288, -.314): cbox(b, (-.472, HY-.040, z0), (.472, HY+.002, z0+.026), .007, 'root', 'metal', 'metal', tint=mt, gloss=.7)
    for x0 in (.448, -.474): cbox(b, (x0, HY-.040, -.300), (x0+.026, HY+.002, .300), .007, 'root', 'metal', 'metal', tint=mt, gloss=.7)
    # ふた(うわあご)
    LC = (0, HY+.004, 0)
    for j in range(5): a0 = 180/5*j; carc(b, LC, -.456, .456, .262, .308, a0, a0+180/5, 2, .007, 'lid', sy=.87, tone=.5+.025*(j % 2), tint=lambda v, n, j=j: mix(1.06-.26*noise(v*[.35, 1.6, 1.6], 9, 11+j, 2), (n[:, 1]*(v[:, 1]-HY)+n[:, 2]*v[:, 2] < -.05)*1.0, DK), name=f'lp{j}')
    for sx in (-1, 1):
        n_ = 10; A_ = np.linspace(0, np.pi, n_+1); q = np.array([(sx*.440, HY+.004, 0)]+[(sx*.440, HY+.004+np.sin(a)*.266*.87, np.cos(a)*.266) for a in A_], F); T_ = np.array([(0, i+1, i+2) for i in range(n_)]); T_ = T_ if sx > 0 else T_[:, ::-1]; kk = np.cross(q[T_[0, 1]]-q[T_[0, 0]], q[T_[0, 2]]-q[T_[0, 0]])[0]; T_ = T_[:, ::-1] if kk*sx < 0 else T_
        b.raw(q, T_, np.tile([sx, 0, 0], (len(q), 1)), .5*(1.0-.26*noise(q[:, ::-1]*[1.6, 1.6, .5], 9, 21))[:, None]*np.ones(3), [SF['wood'], 0, 60, SL['leather']], 'lid'); b.raw(q-A3((sx*.03, 0, 0)), T_[:, ::-1], np.tile([-sx, 0, 0], (len(q), 1)), .5*np.tile(DK, (len(q), 1)), [SF['wood'], 0, 40, SL['leather']], 'lid')
        x0, x1 = sorted((sx*.306, sx*.384)); carc(b, LC, x0, x1, .300, .322, 0, 180, 9, .007, 'lid', 'metal', 'metal', sy=.87, tint=mt, gloss=.7, inner=False); x0, x1 = sorted((sx*.436, sx*.472)); carc(b, LC, x0, x1, .250, .320, 0, 180, 9, .007, 'lid', 'metal', 'metal', sy=.87, tint=mt, gloss=.7)
    cbox(b, (-.440, HY+.001, .297), (.440, HY+.034, .318), .006, 'lid', 'metal', 'metal', tint=mt, gloss=.7)
    b.add(U(.004, box((0, HY+.024, .318), (.060, .064, .014), .006), ball((0, HY+.018, .335), .019)), 90, 'glow', 'metal', rigid='lid', step=.0100, em=.25, it=0, gloss=.6, bb=[(-.1, HY-.06, .28), (.1, HY+.11, .37)])
    # 牙(封筒のふた)
    def fang(p, d, l, w, W, nrm, i): p, d = A3(p), nz(d); b.card([p, p+d*l*.55+A3(nrm)*.006, p+d*l], [w, w*.50, .003], nrm, W, 'sub', 'paper', tone=.57, ridge=.14, em=.05, tint=lambda t, k: np.clip((1.06-.10*np.abs(k))*(1-.85*ss(.80, 1.0, t)), .08, 1.2))
    for i, x in enumerate(np.linspace(-.335, .335, 7)): fang((x, HY+.012, .275), (0, -1, -.10), (.155, .115, .135, .105, .135, .115, .155)[i], .054, 'lid', (0, 0, 1), i)
    for i, x in enumerate(np.linspace(-.28, .28, 6)): fang((x, HY-.010, .252), (0, 1, .12), (.13, .10, .12, .12, .10, .13)[i], .052, 'root', (0, 0, 1), i)
    for sx in (1, -1):
        for i, z in enumerate((.17, .05, -.07)): fang((sx*.402, HY+.012, z), (-sx*.05, -1, 0), .115-.02*i, .050, 'lid', (sx, 0, 0), i); fang((sx*.398, HY-.010, z-.06), (-sx*.04, 1, 0), .105-.02*i, .048, 'root', (sx, 0, 0), i)
    # 中の墨と目
    hd = U(.07, ell((0, y0+.30, -.03), (.36, .16, .20)), ell((0, HY-.02, -.02), (.27, .155, .155))); b.add(S(lambda p: hd(p)+.010*(noise(p, 9, 3)-.5)), 260, 'leather', 'none', rigid='head', step=.0240, gloss=.8, tone=.5, tint=lambda v, n: np.tile(DK, (len(v), 1)), it=0)
    for sx, k in ((1, 'L'), (-1, 'R')): b.eye('eye'+k, (sx*.128, HY+.035, .128), .070, nz((sx*.18, .12, 1)), nz((sx*-.22, 1, 0)), ((1.0, 'glow', .75), (.40, INK, 0)), 14, .5, (1.0, .92), hi=True)
    # 手紙の束
    for i, (x, z, a, t) in enumerate(((.30, -.14, 14, .10), (-.29, -.13, -20, .11), (-.315, .04, -8, .02), (.315, .07, 16, .01))):
        c = A3((x, HY-.06+t, z)); u = rotm((0, 0, 1), a) @ A3((1, 0, 0)); v_ = rotm((0, 0, 1), a) @ A3((0, 1, 0)); P = np.array([[c+u*q*.105+v_*s_*.075 for q in (-1, 1)] for s_ in (1, -1)]); b.sheet(P, 'root', ('sub', 'skin')[i % 2], surf='paper', tone=.56, th=.004, name=f'en{i}', em=.04); [b.stroke(f'en{i}'+q, [c+u*.10+v_*.072, c-v_*.004, c-u*.10+v_*.072], .009, 'hair', lift=.003, m=6) for q in ('+', '')]; b.dots(f'en{i}+', [c-v_*.006], .021, 'main', lift=.006, n=8)
    # しおりのひも(舌)
    zs = np.array([.14, .27, .40, .53, .66, .79, .92, 1.05, 1.18, 1.31, 1.44]); Wt = [{'tg0': 1}, {'tg0': 1}, {'tg0': .5, 'tg1': .5}, {'tg1': 1}] + [{f'tg{int(k)}': 1-(k % 1), **({f'tg{int(k)+1}': k % 1} if k % 1 else {})} for k in (1.5, 2, 2.5, 3, 3.5, 4, 4)]
    b.card([(.10, HY+.012, z) for z in zs], [.070]*9+[.078, .082], (0, 1, 0), Wt, 'main', 'cloth', tone=.54, tone2=.46, ridge=.05, gloss=.35, name='rib', tint=lambda t, k: 1.06-.12*np.abs(k)-.35*ss(.94, 1.0, t)); [b.stroke('rib'+q, [(.10+sx*.050, HY+(.06 if q else -.04), z) for z in np.linspace(.42, 1.41, 8)], .008, 'metal', gloss=.7, m=20, lift=.004) for q in ('+', '') for sx in (1, -1)]; [b.glyph('rib'+q, (.10, HY+(.06 if q else -.04), .57+.155*j), (1 if q else -1, 0, 0), (0, 0, -1), .080, g_, 'metal', gloss=.7, w=.12, lift=.004) for q in ('+', '') for j, g_ in enumerate((3, 0, 6, 9, 5))]
    b.add(pipes([([(.10+x, HY+.012, 1.43), (.10+x*1.5, HY+.012, 1.52), (.10+x*2.1, HY+.006, 1.61)], [.013, .015, .004]) for x in (-.045, -.015, .015, .045)], .003), 90, 'metal', 'cloth', rigid='tg4', step=.0120, tone=.50, it=0)
    # 墨の脚と、すき間からの垂れ
    for i, (h, k, f_) in enumerate(LG):
        h, k, f_ = A3(h), A3(k), A3(f_); o = nz((f_-h)*[1, 0, 1]); b.add(pipes([([h-(k-h)*.2, h+(k-h)*.5, k, k+(f_-k)*.5+o*.03, f_+A3((0, .03, 0))], [.085, .066, .062, .042, .034]), ([f_+A3((0, .03, 0))-o*.02, f_+o*.10+A3((0, .010, 0))], [.045, .020], .6, (0, 1, 0), 3), ([k, k+A3((0, -.07, 0))+o*.01, k+A3((0, -.13, 0))+o*.015], [.030, .015, .012])], .02).mir(), 260, 'leather', 'none', [f'p{i+1}a', f'p{i+1}b'], step=.0185, gloss=.8, tone=.5, tint=lambda v, n: np.tile(DK, (len(v), 1)), it=0)
    b.add(pipes([([(x, HY-.02, z), (x*1.002, HY-.02-l*.6, z*1.004), (x*1.002, HY-.02-l, z*1.004)], [w, w*.6, w*.9], .6, (0, 0, 1) if abs(z) > .29 else (1, 0, 0)) for x, z, l, w in ((-.20, .312, .20, .022), (-.16, .312, .11, .016), (.24, .312, .15, .020), (.472, .10, .17, .020), (-.472, -.04, .21, .021), (-.472, .02, .12, .015))], .008), 190, 'leather', 'none', rigid='root', step=.0125, gloss=.8, tint=lambda v, n: np.tile(DK, (len(v), 1)), it=0)
    b.pt('head', 'head', (0, HY+.05, .1)); b.pt('chest', 'root', (0, y0+.3, .2)); b.pt('center', 'root', (0, y0+.25, 0)); b.pt('mouth', 'root', (0, HY+.05, .25)); b.pt('tip', 'tg4', (.10, HY, 1.4)); return b
@beast('ghost')
def ghost():
    """届かなかった手紙。宛名だけがにじんで読めない。うしろに浮かぶ輪は、押されたまま行き場をなくした消印"""
    PP = '#f3ecd9'; b = Bst('ghost', 1.0, dict(main=PP, sub='#e4dcc4', trim='#4f8f8a', hair='#7a6bb0', skin='#c8503c', leather=INK, metal='#c9a45a', glow='#cfe6ff'), tex=.8); L = 1.12; DK = to(PP, INK)
    PF = A3([(0, 0, 1.50), (.10, .097, 1.478), (.20, .172, 1.410), (.30, .212, 1.315), (.40, .216, 1.210), (.48, .200, 1.125), (.60, .240, 1.015), (.80, .300, .835), (1.00, .335, .645), (1.12, .360, .530), (1.30, .405, .360), (1.60, .470, .080)])
    def dr(s, t, d=0.0):      # 手紙(正方形 -1..1)を頭にかぶせた形
        s, t = np.asarray(s, float), np.asarray(t, float); q = L*np.hypot(s, t); a = np.arctan2(s, t); h, y = np.interp(q, PF[:, 0], PF[:, 1]), np.interp(q, PF[:, 0], PF[:, 2]); h = h+(.020*ss(.50, .7, q)+.085*ss(.7, 1.45, q))*np.cos(8*a+.5*np.sin(a*3+1))+d; return np.stack([np.sin(a)*h, y-.02*np.abs(np.cos(4*a))*ss(.9, 1.4, q), np.cos(a)*h+.018*ss(.45, .15, q)*np.cos(a)], -1)
    at = lambda th, q, d=0.: dr(np.sin(th)*q/L, np.cos(th)*q/L, d); R4 = np.pi/4
    b.bone('root', None, (0, 1.02, 0), (0, 1.14, 0), .2); b.bone('chest', 'root', (0, 1.05, 0), (0, 1.17, 0), .2); b.bone('head', 'chest', (0, 1.17, 0), (0, 1.5, 0), .2); b.pair('eye', 'head', (.082, 1.335, .20)); b.bone('jaw', 'head', (0, 1.205, .215), (0, 1.17, .23), .03); b.bone('halo', 'head', (0, 1.40, -.24), (0, 1.5, -.24), .1)
    for k, q in (('ka', .56), ('kb', .82), ('kc', 1.10)): b.pair(k, {'ka': 'chest', 'kb': 'ka', 'kc': 'kb'}[k], at(R4, q), at(R4, {'ka': .82, 'kb': 1.10, 'kc': 1.30}[k]), .08)
    b.pair('ct1', 'kc', at(R4, 1.32), at(R4, 1.58), .05); CH = {}
    for n, th, Q in (('cf', 0, (.70, .94, 1.12)), ('cs', 2*R4, (.70, .94, 1.12)), ('cb', 3*R4, (.70, 1.00, 1.30, 1.58)), ('ck', 4*R4, (.70, .94, 1.12))): b.chain(n, 'chest', [at(th, q) for q in Q], .08, pair=n in ('cs', 'cb')); CH[n] = Q
    # 重み: 向き(8方向)と、頂からの長さ
    def col(n, sfx):
        if n == 'arm': return [('chest', .55), ('ka'+sfx, .70), ('kb'+sfx, .96), ('kc'+sfx, 1.21), ('ct1'+sfx, 1.44)]
        Q = CH[n]; return [('chest', .58)]+[(f'{n}{i+1}{sfx}', (Q[i]+Q[i+1])/2) for i in range(len(Q)-1)]
    DIR = [col('cf', ''), col('arm', 'L'), col('cs', 'L'), col('cb', 'L'), col('ck', ''), col('cb', 'R'), col('cs', 'R'), col('arm', 'R')]
    def wt(q, a):
        o = {}; hd = float(ss(.52, .40, q)); f = (a/R4) % 8; i = int(f) % 8; u = f-int(f); u = float(np.clip((u-.5)*1.5+.5, 0, 1))
        for k, w in ((i, 1-u), ((i+1) % 8, u)):
            C = DIR[k]; x = np.array([c[1] for c in C]); j = int(np.clip(np.searchsorted(x, q)-1, 0, len(C)-2)); z = float(np.clip((q-x[j])/(x[j+1]-x[j]), 0, 1))
            for n, e in ((C[j][0], 1-z), (C[j+1][0], z)):
                if e*w*(1-hd) > 1e-4: o[n] = o.get(n, 0)+e*w*(1-hd)
        if hd > 0: o['head'] = hd
        s_ = sum(o.values()); return {k: v/s_ for k, v in o.items()}
    n = 18; g = np.linspace(-1, 1, n+1); g = np.sign(g)*(.30*np.abs(g)**2+.70*np.abs(g)); S_, T_ = np.meshgrid(g, g); G = np.random.default_rng(8); ed = np.maximum(np.abs(S_), np.abs(T_)) > .999; j_ = 1-ed*G.uniform(.0, .085, S_.shape); S_, T_ = S_*j_, T_*j_; P = dr(S_, T_); W = [wt(L*np.hypot(s_, t_), np.arctan2(s_, t_)) for s_, t_ in zip(S_.ravel(), T_.ravel())]
    def ti(u, v, V):
        s_, t_ = u*2-1, v*2-1; m = np.maximum(np.abs(s_), np.abs(t_)); r = np.hypot(s_, t_)/1.414; q = np.stack([s_*2, t_*2, 0*s_], 1); ik = np.clip(ss(.74, .98, .55*m+.45*r*1.2+.22*(noise(q, 3.1, 3, 2)-.5)), 0, 1); cr = 1-.16*np.maximum(np.abs(np.abs(t_)-.375) < .02, np.abs(s_) < .02)*(r > .3); return np.clip(mix((1.10-.12*noise(V, 5, 2)-.06*ss(.5, .9, noise(q, 2, 9)))*cr, ik, DK), .05, 1.4)
    b.sheet(P, W, 'main', 'sub', surf='paper', tone=.56, tone2=.40, th=.004, tint=ti, tint2=lambda u, v, V: ti(u, v, V)*.8, gloss=.12, em=.03, name='cl')
    # 顔: にじんだ目と口
    for sx, k in ((1, 'L'), (-1, 'R')):
        c = dr(sx*.235*.36, .232); d = nz(c-A3((0, 1.30, 0))); b.eye('eye'+k, c+d*.004, .050, d, nz((sx*.22, 1, 0)), ((1.0, INK, 0), (.34, 'glow', .95)), 12, .25, (.86, 1.25), hi=False)
    # 左の目だけ、インクが流れた
    for X0, L_, w_ in ((.100, .30, (.024, .011, .008, .013)), (.122, .15, (.016, .009, .009, .011)), (.080, .10, (.012, .008, .007, .009))): b.stroke('cl+', [dr(X0+x, .245+y*L_, .02) for x, y in ((0, 0), (.006, .33), (-.004, .66), (.003, 1))], list(w_), 'leather', gloss=.5, m=10, lift=.004)
    b.dots('cl+', [dr(-.150, .205, .02), dr(-.140, .30, .02), dr(-.047, .295, .02)], .008, 'leather', gloss=.5, lift=.004, n=6)
    mo = dr(0, .335)+A3((0, 0, .008)); A_ = np.arange(12)*np.pi/6; mv = np.array([mo]+[mo+A3((np.cos(a)*.040, np.sin(a)*.040-.010*np.cos(a)**2, -.010*np.cos(a)**2)) for a in A_], F); b.raw(mv, [(0, i+1, (i+1) % 12+1) for i in range(12)], np.tile([0, .05, 1], (13, 1)), np.tile(hexc(INK), (13, 1)), [0, 0, 40, 0], 'jaw', 1.0)
    A_ = np.arange(14)*2*np.pi/14; wr = .042*(1+.10*np.sin(A_*3+.6)+.06*np.sin(A_*5)); wo = dr(0, .455)+A3((0, 0, .018)); fw = nz(np.cross(dr(.05, .455)-dr(-.05, .455), dr(0, .43)-dr(0, .48))); up_ = nz(np.cross(fw, (1, 0, 0))); wv = []
    for k_, (rk, zk) in enumerate(((1.0, .000), (.96, .013), (.74, .016), (.66, .010), (0, .010))): wv += [wo+fw*zk] if rk == 0 else [wo+fw*zk+A3((1, 0, 0))*np.cos(a)*r_*rk+up_*np.sin(a)*r_*rk for a, r_ in zip(A_, wr)]
    wv = np.array(wv, F); wf = [q_ for k_ in range(3) for i_ in range(14) for q_ in ((k_*14+i_, k_*14+(i_+1) % 14, (k_+1)*14+(i_+1) % 14), (k_*14+i_, (k_+1)*14+(i_+1) % 14, (k_+1)*14+i_))]+[(42+i_, 42+(i_+1) % 14, 56) for i_ in range(14)]
    fv_ = wv[np.array(wf)]; fn_ = np.cross(fv_[:, 1]-fv_[:, 0], fv_[:, 2]-fv_[:, 0]); wn = np.zeros_like(wv); [np.add.at(wn, np.array(wf)[:, q_], fn_) for q_ in range(3)]
    b.raw(wv, wf, nz(wn), np.full((len(wv), 3), .5), [0, 0, 150, 5], 'chest', 1.0)
    for P_ in ([(-.016, .012), (-.004, -.012), (.014, .010)], [(-.012, -.002), (.013, -.004)]): b.card([wo+fw*.0125+A3((x_, 0, 0))+up_*y_ for x_, y_ in P_], [.0028]*len(P_), fw, 'chest', 'skin', 'none', tone=.30, tone2=.30, gloss=.4, ridge=0)
    for sx in (1, -1): b.stroke('cl+', [dr(sx*(.03+.50*u), .47-.42*u, .02) for u in np.linspace(0, 1, 7)], [.0045]*7, 'leather', gloss=.1, m=12, lift=.004, tone=.72)   # 封筒のふたの折り目
    # にじんだ行・宛名・切手・消印
    for j, t_ in enumerate((-.86, -.74, -.62, -.50, .50, .62, .74, .86)):
        x = -.70+.05*(j % 3)
        while x < .62:
            w = G.uniform(.10, .26); x1 = min(x+w, .74)
            if not (t_ > 0 and (abs((x+x1)/2) < .17 or (t_ < .6 and .1 < (x+x1)/2 < .46))): X_ = np.linspace(x, x1, 5); b.stroke('cl+', [dr(q, t_+.007*(-1)**i, .02) for i, q in enumerate(X_)], [.0052]*5, 'leather', gloss=.1, m=max(3, int(w*24)), lift=.004, tone=.78)
            x = x1+G.uniform(.05, .09)
    for i, t_ in enumerate((.55, .64, .73, .82)): b.glyph('cl+', dr(0, t_, .02), nz(dr(.05, t_)-dr(-.05, t_)), nz(dr(0, t_-.05)-dr(0, t_+.05)), .086-.003*i, (3, 6, 0, 9)[i], 'leather', w=.13, lift=.004)
    for k_, sl, lf in ((1.0, 'sub', .010), (.78, 'trim', .017)): n5 = 5; S5, T5 = np.meshgrid(.27+.115*k_*np.linspace(-1, 1, n5), .48+.13*k_*np.linspace(-1, 1, n5)); b.sheet(dr(S5, T5, lf), [wt(L*np.hypot(s_, t_), np.arctan2(s_, t_)) for s_, t_ in zip(S5.ravel(), T5.ravel())], sl, surf='paper', tone=.54, th=.003, one=True, rim=False, em=.03, name='st')
    fc = dr(.27, .48, .03); fu, fv = nz(dr(.30, .48)-dr(.24, .48)), nz(dr(.27, .45)-dr(.27, .51)); b.dots('st+', [fc+fu*np.cos(a)*.026+fv*np.sin(a)*.026 for a in np.arange(5)*1.2566+.3], .0155, 'main', lift=.004, n=6); b.dots('st+', [fc], .010, 'metal', lift=.006, n=6)
    # 消印の輪
    hc = A3((0, 1.40, -.245))
    for r0, r1 in ((.300, .322), (.246, .256)): A_ = np.linspace(0, 2*np.pi, 29); b.sheet(np.array([[hc+A3((np.sin(a)*r*(1+.012*np.sin(a*7)), np.cos(a)*r, 0)) for a in A_] for r in (r0, r1)]), 'halo', 'hair', surf='none', tone=.56, tone2=.56, th=.003, em=.34, rim=False, name=f'ring{r0}')
    for y in (-.075, 0, .075): X_ = np.linspace(.19, .56, 13); [b.card([hc+A3((sx*x, y+.018*np.sin(x*42), 0)) for x in X_], [.004]+[.0095]*11+[.002], (0, 0, 1), 'halo', 'hair', 'none', tone=.56, tone2=.56, em=.34, ridge=0) for sx in (1,)]
    [b.glyph('ring0.3', hc+A3((np.sin(a)*.278, np.cos(a)*.278, .01)), (np.cos(a), -np.sin(a), 0), (np.sin(a), np.cos(a), 0), .036, int(i*3 % 10), 'hair', .55, w=.15, lift=.0) for i, a in enumerate(np.arange(8)*np.pi/4+.2)] if False else None
    b.pt('head', 'head', (0, 1.33, .1)); b.pt('chest', 'chest', (0, 1.0, .2)); b.pt('center', 'root', (0, .95, 0)); b.pt('mouth', 'head', (0, 1.23, .26)); b.pt('tip', 'ct1R', at(-R4, 1.5)); return b
# ================= 野と里の生きもの(戦わない) =================
def curl(c, n, up, r, turns=1.5, k=13, sg=1):       # のの字。c 中心 n 面の向き
    n = nz(n); u = nz(np.cross(up, n)); v = np.cross(n, u); t = np.linspace(0, 1, k); return [A3(c)+u*np.cos(a)*r*q*sg+v*np.sin(a)*r*q for a, q in zip(t*turns*2*np.pi+.4, 1-t*.80)]

@beast('sheep')
def sheep():
    """羊。毛の巻きは、だれかが書きかけてやめた「のの字」。顔と脚は墨つぼに落ちたように黒い"""
    BS = '#efe8d8'; b = Bst('sheep', 1.0, dict(main=BS, sub='#3b3543', trim='#b8433f', hair='#b9ac97', skin='#c98f8a', leather=INK, metal='#d0a548', glow='#ffedb0'), tex=.8); DK = to(BS, '#2b2636')
    b.bone('root', None, (0, .60, -.28), (0, .61, -.08), .16); b.bone('s1', 'root', (0, .61, -.08), (0, .62, .12), .16); b.bone('chest', 's1', (0, .62, .12), (0, .66, .30), .16); b.bone('n1', 'chest', (0, .70, .29), (0, .90, .45), .10); b.bone('head', 'n1', (0, .90, .45), (0, .82, .70), .08); b.bone('jaw', 'head', (0, .850, .505), (0, .785, .665), .03)
    b.pair('eye', 'head', (.0590, .905, .5550)); b.pair('ear', 'head', (.066, .935, .478), (.215, .885, .452), .03); b.bone('t1', 'root', (0, .67, -.475), (0, .53, -.560), .05); b.bone('es', 'chest', (0, .735, .455), (0, .640, .485), .04)
    FL = [(.112, .54, .20), (.118, .345, .145), (.116, .165, .185), (.116, .050, .180), (.116, .015, .235)]; HL = [(.112, .56, -.27), (.128, .370, -.185), (.120, .205, -.325), (.118, .050, -.290), (.118, .015, -.235)]; fl, hl = quadlegs(b, FL, HL, (.058, .040, .031, .029), (.074, .046, .034, .030), 0)
    F3 = [A3(q)*[1, 0, 1] for q in (FL[3], HL[3])]; hoof = lambda p: U(0, *[pipe([p+A3((o, .058, .004)), p+A3((o*1.05, .026, .026)), p+A3((o*1.1, .014, .040))], [.021, .023, .017], .95, (1, 0, 0)) for o in (-.0145, .0145)])
    b.add(U(.012, fl.mir(), hl.mir()), 430, 'sub', 'fur', ['root', 'chest', 'fa', 'fb', 'fc', 'fd', 'ha', 'hb', 'hc', 'hd'], step=.0135, name='legs', tint=lambda v, n: 1.10-.25*noise(v, 16, 3)-.25*ss(.16, .06, v[:, 1])); b.add(U(0, *[hoof(p) for p in F3]).mir(), 190, 'leather', 'bone', ['fd', 'hd'], step=.0095, gloss=.8, it=1)
    # 毛: もくもくした玉の集まり。すそだけ墨を吸っている
    g = np.random.default_rng(3); L = [ell((0, .625, -.07), (.205, .185, .37))]; m = 54
    for i in range(m): y = 1-2*(i+.5)/m; r = np.sqrt(1-y*y); a = i*2.39996; d = A3((np.cos(a)*r, y, np.sin(a)*r)); L.append(ball(A3((0, .625, -.075))+d*A3((.205, .180, .375)), .088*g.uniform(.84, 1.14)))
    L += [ball(p, r) for p, r in (((0, .80, .345), .125), ((.075, .79, .355), .085), ((-.075, .79, .355), .085), ((.05, .70, .400), .080), ((-.05, .70, .400), .080), ((0, .640, .385), .080), ((.055, .875, .385), .066), ((-.055, .875, .385), .066), ((0, .910, .375), .068))]; hem = lambda v: ss(.505, .405, v[:, 1]+.10*(noise(v*[1, .3, 1], 15, 2)-.5))
    b.add(U(.020, *L), 980, 'main', 'fur', ['root', 's1', 'chest', 'n1'], step=.0175, name='wool', tint=lambda v, n: np.clip(mix(1.13-.17*noise(v, 9, 4)-.10*ss(.1, -.7, n[:, 1]), .80*hem(v), DK), .1, 1.5)); b.add(U(.014, *[ball(p, r) for p, r in (((0, .990, .470), .052), ((.042, .978, .462), .043), ((-.042, .978, .462), .043), ((.022, .972, .510), .036), ((-.024, .974, .508), .036), ((0, .970, .420), .055))]), 210, 'main', 'fur', rigid='head', step=.0120, name='cap', tint=lambda v, n: 1.10-.15*noise(v, 14, 4)); b.add(U(.012, ball((0, .655, -.490), .058), ball((.014, .605, -.532), .052), ball((-.008, .555, -.556), .042)), 120, 'main', 'fur', ['root', 't1'], step=.0140, tint=lambda v, n: np.clip(mix(1.08+0*v[:, 0], .7*ss(.58, .52, v[:, 1]), DK), .1, 1.4))
    for sx in (-1, 1):
        for i, (y, z, r) in enumerate(((.70, .16, .062), (.74, -.05, .070), (.69, -.27, .064), (.58, .06, .056), (.575, -.16, .060), (.79, .335, .046))): b.stroke('wool', curl((sx*.29, y, z), (sx, .25, 0), (0, 1, 0), r, 1.5, 17, sx*(-1)**i), .0060, 'hair', lift=.0050, m=16, gloss=.2)
    [b.stroke('wool', curl((x, .90, z), (0, 1, 0), (0, 0, 1), r, 1.5, 17, s_), .0060, 'hair', lift=.0050, m=16, gloss=.2) for x, z, r, s_ in ((.06, .06, .060, 1), (-.055, -.10, .064, -1), (.05, -.27, .058, 1))]; [b.stroke('cap', curl((sx*.030, 1.02, .500), (sx*.4, .8, .5), (0, 0, 1), .028, 1.3, 9, sx), .0042, 'hair', lift=.003, m=8, gloss=.2) for sx in (-1, 1)]
    # 顔
    hd = U(.016, pipe([(0, .925, .455), (0, .900, .545), (0, .858, .640), (0, .838, .690)], [.078, .071, .053, .042], .84, (1, 0, 0)), ell((.040, .930, .540), (.026, .016, .036)).mir()); ft = lambda v, n: np.clip(mix(1.06-.22*noise(v, 20, 4), .32*ss(.640, .705, v[:, 2]), to('#3b3543', '#8d7f86')), .1, 2.2)
    b.add(hd, 330, 'sub', 'fur', rigid='head', step=.0110, name='head', tint=ft); b.add(pipe([(0, .860, .520), (0, .822, .610), (0, .803, .665)], [.046, .034, .025], .84, (1, 0, 0)), 90, 'sub', 'fur', rigid='jaw', step=.0120, tint=ft, tone=.44)
    b.add(pipe([(.058, .940, .478), (.115, .945, .468), (.170, .920, .460), (.222, .878, .450)], [.016, .031, .027, .004], .34, nz((-.10, .72, .69))).mir(), 150, 'sub', 'fur', ['ear'], step=.0092, tint=lambda v, n: np.clip(mix(1.05+0*v[:, 0], .75*ss(.35, .8, n[:, 2])*ss(.080, .100, np.abs(v[:, 0]))*ss(.205, .180, np.abs(v[:, 0])), to('#3b3543', '#a8747a')), .1, 2.4))
    for sx, k in ((1, 'L'), (-1, 'R')): d = nz((sx*.84, .16, .50)); b.eye('eye'+k, (sx*.0545, .9050, .5560), .0225, d, nz((sx*-.2, 1, .1)), ((1.0, '#f2e6cc', .05), (.80, '#d9a03e', .10), (.50, INK, 0)), 11, .55, (1.05, .92), hi=True)
    [b.stroke('head', [(sx*.010, .868, .735), (sx*.017, .860, .728), (sx*.019, .850, .722)], [.0034, .0040, .0018], 'leather', lift=.0020, m=3) for sx in (-1, 1)]; b.stroke('head', [(0, .850, .738), (0, .828, .730)], .0024, 'leather', lift=.0018, m=2)
    # 赤いひもと鈴、耳の札
    nd = nz((0, .62, .78)); u = A3((1, 0, 0)); w = nz(np.cross(nd, u)); nk = [A3((0, .800, .352))+u*np.sin(a)*.150+w*np.cos(a)*.143 for a in np.linspace(0, 2*np.pi, 17)]; b.add(pipes([(nk, .0135, 1, None, 29)]), 200, 'trim', 'cloth', ['chest', 'n1'], step=.0125, it=0); b.add(U(0, D(.002, ball((0, .664, .490), .034), box((0, .650, .520), (.024, .0035, .03))), torus((0, .668, .490), .0335, .0045, (0, 1, 0)), cap((0, .690, .487), (0, .724, .470), .008)), 170, 'metal', 'metal', rigid='es', step=.0072, gloss=.9, it=1)
    q = [(.150, .925, .486), (.204, .902, .476), (.140, .868, .496), (.194, .846, .486)]; b.sheet(np.array([[q[0], q[1]], [q[2], q[3]]]), ['earL']*4, 'main', surf='paper', tone=.62, tone2=.56, th=.002, name='tag', ao=1.0); [b.glyph('tag'+z_, (.172, .885, .486), (.92, -.39, 0), (.16, .98, 0), .040, 7, 'leather', 0, w=.13, lift=.0024) for z_ in ('+', '')]
    b.pt('head', 'head', (0, .91, .53)); b.pt('chest', 'chest', (0, .66, .22)); b.pt('center', 's1', (0, .62, 0)); b.pt('mouth', 'head', (0, .82, .71)); b.pt('tip', 'head', (0, .84, .74)); return b

@beast('hen')
def hen():
    """めんどり。尾だけインクつぼにひたったように黒い。歩くたび、砂の上に読めない字を書いていく"""
    BS = '#c2794a'; b = Bst('hen', .42, dict(main=BS, sub='#ecd9b6', trim='#e0a43a', hair='#8a4c32', skin='#cf4a40', leather=INK, metal='#c2a869', glow='#fff2bf'), tex=1.0); CR, DK = to(BS, '#ecd2a4'), to(BS, '#2a2030')
    b.bone('root', None, (0, .195, -.045), (0, .200, .025), .06); b.bone('chest', 'root', (0, .200, .025), (0, .230, .095), .065); b.chain('n', 'chest', [(0, .238, .078), (0, .300, .112), (0, .352, .122)], [.045, .034]); b.bone('head', 'n2', (0, .352, .122), (0, .362, .180), .034); b.bone('jaw', 'head', (0, .350, .146), (0, .343, .196), .012); b.pair('eye', 'head', (.0285, .3735, .1400)); b.bone('t1', 'root', (0, .240, -.115), (0, .325, -.190), .04); b.pair('wt1', 'head', (.010, .345, .156), (.011, .305, .160), .01); b.bone('cb1', 'head', (0, .390, .132), (0, .420, .125), .015); b.pair('wa', 'chest', (.066, .246, .040), (.080, .200, -.095), .03)
    ln = lambda v, n: np.clip(mix(1.12-.36*noise(v*[1, 1, .6], 44, 3, 2), .85*np.clip(ss(.1, -.7, n[:, 1])+ss(.3, .9, n[:, 2])*ss(.29, .24, v[:, 1]), 0, 1), CR)*(1-.72*ss(-.115, -.165, v[:, 2]))[:, None]*(1-.22*ss(.27, .32, v[:, 1]))[:, None], .1, 1.9)
    hk = [tuft((np.sin(a)*rx, y+np.cos(a)*rx*.8, z-np.cos(a)*rx*.35), (np.sin(a)*.55, -.75, -.35*np.cos(a)-.10), (np.sin(a), .2, np.cos(a)*-.5), l, .016, .02, .5, .05) for y, z, rx, l, m, o in ((.312, .112, .032, .062, 7, 0), (.272, .092, .046, .070, 8, .4)) for a in np.arange(m)*2*np.pi/m+o if np.cos(a) > -.55]
    b.add(U(.008, U(.030, ell((0, .190, .020), (.078, .078, .108)), ell((0, .212, -.055), (.062, .060, .092)), pipe([(0, .215, .055), (0, .290, .108), (0, .352, .126)], [.066, .044, .032]), pipe([(0, .225, -.085), (0, .290, -.152)], [.050, .018], .7, (1, 0, 0))), ell((0, .366, .130), (.0325, .0320, .0360)), pipes(hk, .003)), 780, 'main', 'fur', ['root', 'chest', 'n*', 'head'], step=.0078, name='body', tint=ln, gloss=.3)
    birdleg(b, (.036, .165, -.012), (.043, .118, .014), (.045, .072, -.022), (.045, .015, -.004), (.045, .005, .030), .0064, L=.040, tone=.5, tris=190); b.add(pipe([(.036, .175, -.010), (.042, .130, .008), (.045, .098, -.004)], [.034, .024, .011]).mir(), 110, 'main', 'fur', ['root', 'ha', 'hb'], step=.0085, tint=ln)
    b.add(pipe([(0, .368, .150), (0, .364, .176), (0, .352, .201)], [.0155, .0112, .0020], .85, (1, 0, 0)), 70, 'trim', 'bone', rigid='head', step=.0045, gloss=.5, it=1); b.add(pipe([(0, .3545, .148), (0, .3490, .174), (0, .3440, .190)], [.0110, .0070, .0016], .7, (0, 1, 0)), 40, 'trim', 'bone', rigid='jaw', step=.0045, tone=.42, gloss=.5, it=1)
    b.add(pipes([([(0, .386, z), (0, .386+h, z-.004), (0, .386+h*1.45, z-.010)], [.0095, .0085, .0025], .42, (1, 0, 0), 4) for z, h in ((.152, .012), (.137, .020), (.121, .021), (.106, .014))], .006), 110, 'skin', 'none', ['cb1', 'head'], step=.0048, gloss=.45); b.add(ell((.0105, .331, .1575), (.0062, .0185, .0105)).mir(), 70, 'skin', 'none', ['wt1'], step=.0048, gloss=.45)
    for sx, k in ((1, 'L'), (-1, 'R')): b.eye('eye'+k, (sx*.0292, .3740, .1395), .0088, nz((sx*.93, .08, .32)), (0, 1, 0), ((1.0, '#f0b552', .05), (.62, INK, 0)), 9, .5, (1, 1), hi=True)
    for i, a in enumerate((-62, -40, -20, 0, 20, 40, 62)): s_ = np.sin(np.radians(a)); l = .150*(1-.16*abs(a)/62); P = [A3((s_*.022, .262-.018*abs(s_), -.108))+A3((s_*.55*l*t, l*(1.08*t-.30*t*t)*(1-.35*abs(s_)), -l*(.46*t+.52*t*t))) for t in np.linspace(0, 1, 5)]; b.card(P, np.array([.012, .021, .024, .020, .003]), (s_*.9, .35, .9) if a else (.35, .2, .9), [{'root': 1}]+[{'t1': 1}]*4, 'hair', 'paper', tone=.5, tone2=.44, ridge=.22, gloss=.4, tint=lambda t, k, i=i: np.clip((1.1-.15*np.abs(k))*(1-.86*ss(.10, .42, t+.08*np.sin(k*2+i))), .08, 1.3))
    b.add(ell((.0735, .222, -.020), (.0145, .043, .074), rotm((1, 0, 0), 16) @ rotm((0, 1, 0), -4)).mir(), 170, 'hair', 'fur', ['wa'], step=.0082, name='wing', gloss=.3, tint=lambda v, n: 1.35-.40*noise(v*[1, 1, .5], 40, 5, 2))
    for sx, k in ((1, 'L'), (-1, 'R')):
        for i in range(4): p = A3((sx*(.0860-.0015*i), .236-.017*i, -.035+.006*i)); b.card([p+A3((sx*.004*np.sin(t*3), -.022*t, -.088*t*(1-.10*i)+0)) for t in np.linspace(0, 1, 4)], np.array([.010, .0135, .0125, .002]), (sx, .18, 0), ['wa'+k]*4, 'hair', 'paper', tone=.56, tone2=.42, ridge=.2, gloss=.35, tint=lambda t, kk, i=i: np.clip((1.16-.14*(i % 2)-.15*np.abs(kk))*(1-.80*ss(.62, .90, t)), .08, 1.4))
    b.pt('head', 'head', (0, .368, .130)); b.pt('chest', 'chest', (0, .21, .06)); b.pt('center', 'chest', (0, .20, 0)); b.pt('mouth', 'head', (0, .352, .200)); b.pt('tip', 'head', (0, .352, .200)); return b

@beast('cat')
def cat():
    """ねこ。白い毛に、こぼしたインクがそのまま模様になった。尾の先は筆"""
    BS = '#f1ebe0'; b = Bst('cat', .45, dict(main=BS, sub='#2c2836', trim='#b8403f', hair='#d8cdbd', skin='#d99a94', leather=INK, metal='#d0a548', glow='#d9e26a'), tex=1.0); DK, PK = to(BS, '#262130'), to(BS, '#e3aca4')
    b.bone('root', None, (0, .238, -.125), (0, .243, -.045), .055); b.bone('s1', 'root', (0, .243, -.045), (0, .243, .045), .055); b.bone('chest', 's1', (0, .243, .045), (0, .256, .125), .058); b.bone('n1', 'chest', (0, .262, .115), (0, .315, .175), .045); b.bone('head', 'n1', (0, .315, .175), (0, .322, .260), .055); b.bone('jaw', 'head', (0, .296, .206), (0, .284, .252), .016)
    b.pair('eye', 'head', (.0288, .3335, .2405)); b.pair('lid', 'head', (.0288, .3335, .2405)); b.pair('ear', 'head', (.0365, .372, .186), (.0530, .438, .176), .02); b.chain('t', 'root', [(0, .256, -.168), (0, .272, -.226), (0, .284, -.286), (0, .296, -.346), (0, .312, -.404), (0, .336, -.456)], [.02, .02, .02, .02, .02])
    FL = [(.040, .215, .105), (.044, .145, .070), (.043, .062, .088), (.043, .017, .096), (.043, .006, .124)]; HL = [(.040, .226, -.128), (.050, .150, -.080), (.046, .082, -.158), (.046, .017, -.142), (.046, .006, -.112)]; fl, hl = quadlegs(b, FL, HL, (.028, .0195, .0150, .0160), (.038, .0230, .0155, .0165), 0); pw = lambda x, z: U(.004, ell((x, .0165, z+.010), (.0205, .0150, .0255)), *[ell((x+o, .0105, z+.030+k), (.0080, .0098, .0120)) for o, k in ((-.0125, -.003), (0, .002), (.0125, -.003))])
    blot = lambda v: np.clip(ss(.012, -.012, np.linalg.norm((v-A3((.030, .300, -.045)))*[1, .8, .72], axis=1)-.085+.05*(noise(v, 22, 5)-.5))+ss(.010, -.010, np.linalg.norm((v-A3((-.045, .270, .085)))*[1, .9, 1], axis=1)-.050+.04*(noise(v, 26, 8)-.5))+ss(.010, -.010, np.linalg.norm((v-A3((-.040, .230, -.150)))*[1, .8, 1], axis=1)-.052+.04*(noise(v, 26, 2)-.5)), 0, 1); drip = lambda v: ss(.045, .020, v[:, 1]+.05*(noise(v*[1, .3, 1], 30, 1)-.5))*(v[:, 0] > 0)*(v[:, 2] > 0)
    bt = lambda v, n: np.clip(mix(1.08-.12*noise(v, 24, 4)-.08*ss(.0, -.8, n[:, 1]), .93*np.clip(blot(v)+drip(v), 0, 1), DK), .08, 1.4)
    b.add(U(.014, U(.030, pipe([(0, .250, .115), (0, .242, .045), (0, .249, -.045), (0, .250, -.115), (0, .238, -.165)], [.055, .058, .056, .058, .034], .86, (1, 0, 0)), pipe([(0, .252, .110), (0, .292, .160), (0, .318, .190)], [.050, .043, .042])), fl.mir(), hl.mir(), pw(.043, .096).mir(), pw(.046, -.142).mir()), 1080, 'main', 'fur', ['root', 's1', 'chest', 'n1', 'fa', 'fb', 'fc', 'fd', 'ha', 'hb', 'hc', 'hd'], step=.0080, name='body', tint=bt)
    b.add(pipe([(0, .250, -.150), (0, .262, -.195), (0, .276, -.250), (0, .288, -.306), (0, .301, -.360), (0, .318, -.412), (0, .345, -.468)], [.022, .0160, .0148, .0152, .0190, .0205, .0020]), 260, 'main', 'fur', ['root', 't*'], step=.0085, name='tail', tint=lambda v, n: np.clip(mix(1.05-.12*noise(v, 24, 4), .95*np.clip(ss(-.325, -.360, v[:, 2]+.05*(noise(v*[1, 1, .3], 40, 3)-.5))+.95*((np.sin(v[:, 2]*95) > .55) & (v[:, 2] > -.33)), 0, 1), DK), .08, 1.3))
    # 顔: 大きめの頭、細めた目
    hd = U(.010, ell((0, .3280, .1980), (.0610, .0520, .0530)), ell((.030, .3080, .2180), (.0290, .0240, .0250)).mir(), ell((.0105, .3090, .2430), (.0165, .0135, .0150)).mir(), ell((0, .3190, .2400), (.0140, .0140, .0180))); hd = D(.004, hd, ell((.0300, .3335, .2440), (.0165, .0125, .0130)).mir()); mk = lambda v: np.clip(ss(.008, -.012, np.linalg.norm((v-A3((.038, .352, .212)))*[1, 1, .8], axis=1)-.043+.022*(noise(v, 34, 2)-.5))+ss(.006, -.008, np.linalg.norm((v-A3((-.028, .378, .170)))*[1, 1, .7], axis=1)-.032+.02*(noise(v, 34, 6)-.5)), 0, 1)
    ht = lambda v, n: np.clip(mix(1.09-.10*noise(v, 30, 4), .93*mk(v), DK), .08, 1.3); b.add(hd, 560, 'main', 'fur', rigid='head', step=.0066, name='head', tint=ht); b.add(ell((0, .2925, .2370), (.0140, .0085, .0165)), 60, 'main', 'fur', rigid='jaw', step=.0060, tone=.52)
    e = lambda k: pipe([(.0345, .368, .190), (.0420, .398, .188), (.0555, .440, .176)], [.0270*k, .0200*k, .0016], .34, nz((.28, -.05, 1))); b.add(D(.003, e(1), e(.70).mv((.002, -.004, .0078))).mir(), 150, 'main', 'fur', ['ear'], step=.0056, tint=lambda v, n: np.clip(mix(np.where(n[:, 2] > .3, .95, 1.06), np.where(n[:, 2] > .3, .8, 0)+.0*v[:, 0], PK)*(1-.86*((v[:, 0] > 0)*(n[:, 2] <= .3)))[:, None], .08, 1.4))
    for sx, k in ((1, 'L'), (-1, 'R')): c, d, u = (sx*.0288, .3335, .2405), nz((sx*.44, .06, .90)), nz((sx*-.10, 1, 0)); b.eye('eye'+k, c, .0168, d, u, ((1.0, INK, 0), (.90, '#c9d45a', .22), (.40, INK, 0)), 12, .50, (1.0, .92), slit=(.36, .74, INK), hi=2); b.lid('lid'+k, c, .0168, d, u, (1.12, 1.0), .50, 'main', tone=.5, edge=.06, e0=40, e1=236, n=7, m=5, k=1.14, tint=(lambda V: DK*np.ones((len(V), 1))) if sx > 0 else None)
    b.add(ell((0, .3205, .2590), (.0066, .0044, .0044)), 40, 'skin', 'none', rigid='head', step=.0032, gloss=.7, it=0); [b.stroke('head', [(0, .3130, .262), (sx*.0060, .3060, .262), (sx*.0140, .3062, .256)], [.0011, .0014, .0007], 'leather', lift=.0008, m=4) for sx in (-1, 1)]
    for sx in (-1, 1):
        for i, (dy, dz) in enumerate(((.16, .30), (-.04, .22), (-.26, .16))): p = A3((sx*.0225, .3110-.0035*i, .2460)); b.card([p, p+A3((sx*.030, dy*.026, dz*.024)), p+A3((sx*.060, dy*.060-.004, dz*.020))], [.0009, .0008, .0002], (0, .2, 1), ['head']*3, 'hair', 'none', tone=.62, ridge=0)
    # 赤い首輪と小さな名札(名は読めない)
    nd = nz((0, .62, .78)); u_ = A3((1, 0, 0)); w = nz(np.cross(nd, u_)); nk = [A3((0, .2900, .1570))+u_*np.sin(a)*.0465+w*np.cos(a)*.0470 for a in np.linspace(0, 2*np.pi, 15)]; b.add(pipes([(nk, .0046, .7, None, 25)]), 150, 'trim', 'leather', ['n1'], step=.0052, it=0); b.add(cyl((0, .2480, .1985), (0, .2505, .2035), .0125, .001), 60, 'metal', 'metal', rigid='n1', step=.0045, gloss=.9, it=0, name='tag'); b.glyph('tag', (0, .2492, .2040), (1, 0, 0), (0, .90, -.42), .0160, 2, 'leather', 0, w=.14, lift=.0008)
    b.pt('head', 'head', (0, .33, .21)); b.pt('chest', 'chest', (0, .245, .10)); b.pt('center', 's1', (0, .243, 0)); b.pt('mouth', 'head', (0, .30, .262)); b.pt('tip', 't5', (0, .345, -.468)); return b

@beast('gull')
def gull():
    """かもめ。翼の先だけ墨。足の輪に、海の向こうへ届かなかった便りを巻いている"""
    BS = '#f3efe6'; b = Bst('gull', .5, dict(main=BS, sub='#aeb6c4', trim='#e8b23c', hair='#c3cad6', skin='#c9463c', leather=INK, metal='#c2a869', glow='#fff2bf'), tex=1.0); GR, DK = to(BS, '#a9b2c2'), to('#c3cad6', '#1d1a28')
    b.bone('root', None, (0, .160, -.070), (0, .165, .005), .05); b.bone('chest', 'root', (0, .168, .005), (0, .190, .075), .05); b.chain('n', 'chest', [(0, .196, .066), (0, .232, .098), (0, .262, .112)], [.036, .028]); b.bone('head', 'n2', (0, .262, .112), (0, .270, .165), .032); b.bone('jaw', 'head', (0, .254, .142), (0, .245, .200), .012); b.pair('eye', 'head', (.0320, .2785, .1330)); b.bone('t1', 'root', (0, .168, -.150), (0, .150, -.262), .03)
    b.add(U(.026, ell((0, .164, .015), (.057, .054, .098)), ell((0, .160, -.080), (.040, .036, .100)), pipe([(0, .184, .050), (0, .232, .096), (0, .264, .114)], [.047, .036, .029]), ell((0, .2705, .1270), (.0325, .0310, .0400)), cap((.034, .188, .040), (.062, .186, .035), .026, .020).mir()), 640, 'main', 'fur', ['root', 'chest', 'n*', 'head'], step=.0074, name='body', tint=lambda v, n: np.clip(mix(1.08-.10*noise(v, 30, 4), .85*ss(.25, .75, n[:, 1])*ss(.232, .205, v[:, 1])*ss(-.150, -.120, v[:, 2]), GR), .1, 1.5))
    birdleg(b, (.026, .135, -.026), (.031, .098, .002), (.032, .062, -.024), (.032, .014, -.006), (.032, .004, .028), .0052, L=.034, tone=.5, tris=170, claw=None); b.add(pipe([(.026, .146, -.024), (.030, .112, -.004), (.032, .086, -.012)], [.024, .017, .008]).mir(), 80, 'main', 'fur', ['root', 'ha', 'hb'], step=.0075)
    for sx, k in ((1, 'L'), (-1, 'R')): b.card([(sx*.032, .0085, -.004), (sx*.032, .0070, .014), (sx*.032, .0055, .0290)], [.0030, .0110, .0200], (0, 1, 0), ['hd'+k]*3, 'trim', 'leather', tone=.44, ridge=0)
    b.add(pipe([(0, .2660, .154), (0, .2650, .186), (0, .2600, .208), (0, .2480, .219)], [.0150, .0112, .0085, .0016], .80, (1, 0, 0)), 80, 'trim', 'bone', rigid='head', step=.0044, gloss=.6, it=1); b.add(pipe([(0, .2555, .152), (0, .2525, .182), (0, .2470, .206)], [.0110, .0078, .0016], .75, (0, 1, 0)), 50, 'trim', 'bone', rigid='jaw', step=.0044, tone=.46, gloss=.6, it=1, name='bill'); b.dots('bill', [(sx*.008, .2510, .1940) for sx in (1, -1)], .0036, 'skin', lift=.0008, n=6)
    for sx, k in ((1, 'L'), (-1, 'R')): b.eye('eye'+k, (sx*.0325, .2785, .1330), .0082, nz((sx*.92, .10, .38)), (0, 1, 0), ((1.0, '#f0d27a', .05), (.70, INK, 0)), 9, .5, (1, .92), hi=True)
    # 尾と翼: 先だけ墨(風切り羽の外の四枚)
    for i, a in enumerate((-24, -12, 0, 12, 24)): s_, c_ = np.sin(np.radians(a)), np.cos(np.radians(a)); C = np.stack([A3((s_*.012, .166-.0012*(i % 2), -.135))+A3((s_, -.13, -c_))*.135*(1-.10*abs(a)/24)*t for t in np.linspace(0, 1, 4)]); b.card(C, [.010, .0165, .0190, .0100], (0, 1, 0), [{'root': 1}]+[{'t1': 1}]*3, 'main', 'paper', tone=.55, tone2=.50, ridge=.14, tint=lambda t, k: np.clip(1.06-.12*np.abs(k)-.10*ss(.0, .3, .3-t), .1, 1.3))
    fwing(b, 'chest', (.044, .192, .042), (.165, .212, .010), (.345, .226, .068), (.490, .216, .034), (.225, .185, .135, .100), .0300, n=(6, 5, 3), ang=(16, 76, 92, 104), slot='hair', cslot='sub', cov=(.46, .95), r=.0125, ink=1.5, camber=.07, tone=.52, atone=.5, tris=110, tint=lambda t, k, i: mix(np.atleast_1d(1.12-.14*(i % 2)-.10*np.abs(k))*np.ones_like(np.atleast_1d(t)), np.atleast_1d(ss(.46+.09*i, .56+.09*i, t+.05*np.sin(k*2+i)))*np.ones_like(np.atleast_1d(k))*(i < 5), DK), inkv=(1, 1, 1))
    b.add(rough(cyl((.032, .036, -.0145), (.032, .052, -.0195), .0098, .001), .0006, 90, 2), 70, 'main', 'paper', ['hcL'], step=.0042, tone=.60, it=0, name='note'); b.add(torus((.032, .044, -.017), .0102, .0016, nz((0, 1, -.3))), 60, 'skin', 'cloth', ['hcL'], step=.0030, it=0)
    b.pt('head', 'head', (0, .272, .13)); b.pt('chest', 'chest', (0, .175, .05)); b.pt('center', 'chest', (0, .165, 0)); b.pt('mouth', 'head', (0, .255, .215)); b.pt('tip', 'head', (0, .250, .217)); return b

@beast('deer')
def deer():
    """鹿。角は枝分かれしたペン軸で、先は乾かない。里の人が、出せなかった手紙を枝に結んでゆく"""
    BS = '#c0956a'; b = Bst('deer', 1.0, dict(main=BS, sub='#f0e4cc', trim='#d8c49c', hair='#8a6242', skin='#b98476', leather=INK, metal='#c2a869', glow='#fff2bf'), tex=.8); CR, DK, BR = to(BS, '#dcc6a6'), to(BS, '#241c26'), to(BS, '#80583a')
    b.bone('root', None, (0, .93, -.36), (0, .94, -.12), .14); b.bone('s1', 'root', (0, .94, -.12), (0, .94, .10), .135); b.bone('chest', 's1', (0, .94, .10), (0, .99, .30), .15); b.chain('n', 'chest', [(0, 1.04, .28), (0, 1.21, .42), (0, 1.36, .495)], [.09, .065]); b.bone('head', 'n2', (0, 1.36, .495), (0, 1.29, .76), .06); b.bone('jaw', 'head', (0, 1.330, .555), (0, 1.245, .730), .025)
    b.pair('eye', 'head', (.0465, 1.3840, .5880)); b.pair('lid', 'head', (.0465, 1.3840, .5880)); b.pair('ear', 'head', (.042, 1.430, .485), (.170, 1.500, .440), .03); b.bone('t1', 'root', (0, 1.00, -.505), (0, .855, -.580), .05)
    FL = [(.092, .88, .26), (.102, .640, .170), (.098, .385, .210), (.098, .125, .195), (.098, .02, .250)]; HL = [(.088, .92, -.38), (.118, .690, -.255), (.106, .465, -.500), (.106, .125, -.455), (.106, .02, -.395)]; fl, hl = quadlegs(b, FL, HL, (.070, .042, .0290, .0240), (.098, .054, .0330, .0260), 0); jo = U(0, *[ball(A3(p)*[s, 1, 1], r) for s in (1, -1) for p, r in ((FL[2], .0320), (HL[2], .0350), (FL[3], .0280), (HL[3], .0290))])
    bel = lambda v, n: np.clip(ss(-.05, -.75, n[:, 1])*ss(.66, .80, v[:, 1])+ss(.35, .85, n[:, 2])*ss(.92, 1.02, v[:, 1])*ss(1.30, 1.18, v[:, 1])*.9+ss(-.44, -.49, v[:, 2])*ss(.76, .84, v[:, 1])*ss(.115, .080, np.abs(v[:, 0])), 0, 1); lg = lambda v: ss(.34, .10, v[:, 1]+.10*(noise(v*[1, .22, 1], 16, 2)-.5))
    bt = lambda v, n: np.clip(mix(mix(mix(1.08-.20*noise(v, 9, 4, 2), .8*ss(.55, .95, n[:, 1])*ss(.94, 1.0, v[:, 1]), BR), .92*bel(v, n), CR), .93*lg(v), DK), .05, 1.9)
    b.add(U(.020, U(.060, ell((0, .925, .190), (.128, .160, .190)), ell((0, .930, -.070), (.116, .130, .240)), ell((0, .940, -.330), (.128, .145, .180)), pipe([(0, .97, .20), (0, 1.12, .345), (0, 1.26, .445), (0, 1.375, .505)], [.128, .088, .066, .056], .84, (1, 0, 0))), fl.mir(), hl.mir(), jo), 1180, 'main', 'fur', ['root', 's1', 'chest', 'n*', 'head', 'fa', 'fb', 'fc', 'fd', 'ha', 'hb', 'hc', 'hd'], step=.0160, name='body', tint=bt)
    b.add(U(0, *[pipe([p+A3((o, .118, .006)), p+A3((o*1.05, .055, .034)), p+A3((o*1.1, .020, .056))], [.0215, .0230, .0150], .95, (1, 0, 0)) for p in (A3(FL[3])*[1, 0, 1], A3(HL[3])*[1, 0, 1]) for o in (-.0145, .0145)]).mir(), 170, 'leather', 'bone', ['fd', 'hd'], step=.0105, gloss=.8, it=1)
    # 背の白い点(読み終えた手紙の句点)
    g = np.random.default_rng(6); SP = [(sx*(.10+.025*(j % 2)), 1.045-.052*j-.012*np.sin(i*1.9), -.46+.095*i+.030*(j % 2)) for sx in (-1, 1) for j in range(3) for i in range(8-j)]; b.dots('body', SP, [.0125*g.uniform(.75, 1.2) for _ in SP], 'sub', tone=.56, lift=.0030, n=6)
    # 頭
    hd = U(.018, ell((0, 1.385, .535), (.0600, .0620, .0760)), pipe([(0, 1.392, .545), (0, 1.350, .640), (0, 1.302, .725), (0, 1.290, .752)], [.056, .044, .0325, .0290], .90, (1, 0, 0))); ht = lambda v, n: np.clip(mix(mix(1.10-.14*noise(v, 16, 4), .75*ss(1.405, 1.445, v[:, 1])+.0*v[:, 2], BR), .9*np.clip(ss(-.1, -.7, n[:, 1])+ss(.030, .015, np.linalg.norm((v-A3((0, 1.300, .735)))*[1, 1.2, .8], axis=1)-.018), 0, 1), CR), .08, 1.8)
    b.add(hd, 420, 'main', 'fur', rigid='head', step=.0115, name='head', tint=ht); b.add(pipe([(0, 1.336, .575), (0, 1.285, .665), (0, 1.262, .722)], [.036, .0255, .0190], .84, (1, 0, 0)), 80, 'main', 'fur', rigid='jaw', step=.0115, tint=ht); b.add(ell((0, 1.300, .7720), (.0200, .0150, .0120)), 50, 'leather', 'none', rigid='head', step=.0068, gloss=.9, it=0)
    b.add(pipe([(.038, 1.432, .488), (.085, 1.470, .470), (.130, 1.492, .454), (.178, 1.512, .432)], [.0170, .0330, .0320, .0030], .32, nz((-.20, -.25, .95))).mir(), 170, 'main', 'fur', ['ear'], step=.0098, tint=lambda v, n: np.clip(mix(mix(1.02+0*v[:, 0], .85*ss(.30, .7, n[:, 2])*ss(.170, .150, np.abs(v[:, 0])), CR), ss(.148, .172, np.abs(v[:, 0])), DK), .08, 1.8))
    for sx, k in ((1, 'L'), (-1, 'R')): c, d, u = (sx*.0465, 1.3840, .5880), nz((sx*.88, .08, .48)), nz((sx*-.12, 1, .25)); b.eye('eye'+k, c, .0225, d, u, ((1.0, INK, 0), (.88, '#4a2f22', .08), (.62, INK, 0)), 12, .55, (1.12, .92), hi=2); b.lid('lid'+k, c, .0225, d, u, (1.20, 1.0), .56, 'main', tone=.5, edge=.05, e0=44, e1=228, n=7, m=5, k=1.12)
    b.add(U(.014, ell((0, .985, -.505), (.050, .042, .045)), pipe([(0, .985, -.510), (0, .925, -.560), (0, .845, -.582)], [.045, .042, .004], .55, nz((0, .5, -.9)))), 130, 'main', 'fur', ['root', 't1'], step=.0125, tint=lambda v, n: np.clip(mix(mix(1.0+0*v[:, 0], .95*ss(.1, .5, np.abs(v[:, 0])*14+.2*n[:, 1]), CR), .9*ss(.885, .855, v[:, 1]), DK), .08, 1.8))
    # 角: 枝先は墨。結び文つき
    b.g = 'horn'; A = [([(.026, 1.436, .505), (.075, 1.545, .440), (.165, 1.665, .405), (.215, 1.795, .445), (.205, 1.925, .505)], .0185), ([(.052, 1.500, .466), (.085, 1.565, .540), (.082, 1.640, .605)], .0125), ([(.150, 1.645, .408), (.225, 1.700, .350), (.290, 1.785, .325)], .0125), ([(.212, 1.780, .438), (.270, 1.850, .455), (.300, 1.935, .490)], .0105)]
    b.add(U(.006, pipes([horn(P, r_, .0020) for P, r_ in A], .008)).mir(), 560, 'trim', 'bone', rigid='head', step=.0088, name='horn', gloss=.5, tint=lambda v, n: np.clip(mix(1.06-.22*noise(v*[1, .4, 1], 26, 3), np.clip(ss(1.86, 1.91, v[:, 1])+ss(.560, .592, v[:, 2])*ss(1.58, 1.61, v[:, 1])+ss(.262, .284, np.abs(v[:, 0]))*ss(1.74, 1.77, v[:, 1]), 0, 1), to('#d8c49c', INK)), .06, 1.4))
    for i, (p, d, l, wd) in enumerate((((.193, 1.715, .418), (.10, -1, .06), .130, .0155), ((-.262, 1.745, .332), (-.15, -1, .05), .150, .0165), ((-.110, 1.592, .420), (.08, -1, .12), .115, .0150), ((.258, 1.832, .450), (.05, -1, .02), .110, .0145))):
        p, d = A3(p), nz(d); fw = nz((np.sign(p[0])*.25, 0, 1)); C = np.array([p+d*l*t+fw*(.014+.012*np.sin(t*4+i)) for t in np.linspace(0, 1, 4)]); b.card(C, [wd*.55, wd, wd, wd*.96], fw, ['head']*4, 'sub', 'paper', tone=.60, tone2=.55, ridge=0, name=f'st{i}', tint=lambda t, k: 1.06-.5*ss(.90, 1.0, t)); b.add(U(.002, torus(p+fw*.002, .0150, .0060, nz(np.cross(d, fw))), ball(p+fw*.016, .0085)), 40, 'sub', 'paper', rigid='head', step=.0072, tone=.60, it=0)
        [b.stroke(f'st{i}'+z_, [p+d*l*t+fw*.02+nz(np.cross(d, fw))*q*wd for q in (-.62, .0, .55*(1 if j % 2 else .3))], .0020, 'leather', lift=.0022, m=2) for z_ in ('+', '') for j, t in enumerate((.30, .46, .62, .78))]
    b.g = 'body'; b.pt('head', 'head', (0, 1.38, .55)); b.pt('chest', 'chest', (0, .95, .24)); b.pt('center', 's1', (0, .93, 0)); b.pt('mouth', 'head', (0, 1.27, .78)); b.pt('tip', 'head', (0, 1.90, .50)); return b
# ================= 書き出し =================
HERE = os.path.dirname(os.path.abspath(__file__)); CACHE = os.path.join(HERE, '__pycache__', 'beasts'); ROOT = os.path.join(HERE, '../../assets/models/beasts')
def far(L):                              # 遠目の形の表(lods.py)を、焼いたものに足す
    import subprocess; q = os.path.join(HERE, 'lods.py'); L and os.path.exists(q) and subprocess.run([sys.executable, q, *L], stdout=subprocess.DEVNULL, check=True)
def make(n): r = OUT[n]().build(); os.makedirs(CACHE, exist_ok=True); pickle.dump(r, open(os.path.join(CACHE, n+'.pkl'), 'wb')); return n
if __name__ == '__main__':
    from multiprocessing import Pool
    sel = [a for a in sys.argv[1:] if a != 'pack']; todo = [n for n in OUT if n in sel] if sel else ([] if 'pack' in sys.argv else list(OUT))
    if len(todo) > 1:
        with Pool(2) as p: list(p.imap_unordered(make, todo, chunksize=1))
    else: [make(n) for n in todo]
    # 作った体だけを書き出す。下ごしらえ(pkl)が無くても、書き出しずみの .bin はそのまま使う
    os.makedirs(ROOT, exist_ok=True); info = {}; tot = 0; J_ = os.path.join(ROOT, 'beasts.json'); old = json.load(open(J_)) if os.path.exists(J_) else {}; new = []
    for n in OUT:
        f, o = os.path.join(CACHE, n+'.pkl'), os.path.join(ROOT, n+'.bin')
        if n not in todo and n in old and os.path.exists(o) and 'pack' not in sys.argv: info[n] = old[n]; tot += os.path.getsize(o); continue
        if not os.path.exists(f): print('まだない:', n); continue
        m, sk = pickle.load(open(f, 'rb')); z = write_bin(o, m, {n: sk}); tot += z; new.append(f'beasts/{n}.bin'); v = np.concatenate([q['v'] for q in m.values()]); info[n] = dict(kb=round(z/1024, 1), tris={k: int(len(q['f'])) for k, q in m.items()}, bones=len(sk), min=[round(float(x), 3) for x in v.min(0)], max=[round(float(x), 3) for x in v.max(0)])
    json.dump(info, open(J_, 'w'), ensure_ascii=False, separators=(',', ':')); print(tot//1024, 'KB', len(info), '体'); far(new)
