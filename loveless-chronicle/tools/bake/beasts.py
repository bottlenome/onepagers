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
    def f(p): q = p - c; q = (q if R is None else q @ R)/r; e = q @ d.T - h; return (e.max(1) if not k else np.log(np.exp(e/k).sum(1))*k)*m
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
GLY = [[[(-.42, .30), (.40, .36)], [(.02, .50), (-.02, -.10), (-.34, -.48)], [(.06, -.06), (.44, -.46)]], [[(-.38, .44), (-.20, .28)], [(-.44, .06), (.42, .12)], [(.14, .46), (.10, -.42), (-.10, -.34)], [(-.30, -.16), (-.38, -.46)]], [[(-.34, .46), (-.38, -.44)], [(-.36, .42), (.36, .44), (.34, -.40), (.18, -.34)], [(-.18, .20), (.06, .06)], [(.16, .16), (-.18, -.26)], [(.02, -.10), (.18, -.22)]],
    [[(-.10, .50), (-.42, .10)], [(-.14, .26), (.34, .30), (.10, .0)], [(-.40, -.10), (.40, -.04)], [(.06, -.06), (-.30, -.46)], [(.16, -.18), (.40, -.46), (.42, -.24)]], [[(-.44, .20), (.44, .24)], [(-.18, .46), (-.22, -.02)], [(.20, .48), (.16, .0)], [(-.36, -.10), (.34, -.08), (-.30, -.46), (.44, -.42)]], [[(0, .50), (.02, .24)], [(-.42, .20), (-.40, .04)], [(-.40, .20), (.42, .22), (.30, .02)], [(-.20, -.04), (.22, -.02), (-.06, -.26), (-.02, -.48), (-.20, -.42)], [(-.40, -.22), (.42, -.20)]],
    [[(-.36, .40), (.30, .46)], [(-.04, .42), (-.06, -.06)], [(-.44, -.06), (.44, .0)], [(-.24, -.10), (-.42, -.48)], [(.16, -.06), (.22, -.40), (.44, -.34)]], [[(-.30, .48), (-.42, .12)], [(-.36, .22), (-.34, -.46)], [(-.12, .34), (.42, .38)], [(.18, .48), (.16, -.40), (-.02, -.34)], [(-.06, .06), (.06, -.10)]], [[(-.40, .36), (-.24, .20)], [(-.44, .02), (-.28, -.10)], [(-.42, -.46), (-.20, -.14)], [(-.10, .36), (.40, .44)], [(.30, .42), (-.08, -.08)], [(-.04, .10), (.42, -.44)], [(.12, .04), (.02, -.44)], [(.30, .10), (.44, .0)]],
    [[(-.02, .50), (-.44, .10)], [(.0, .46), (.44, .12)], [(-.26, .02), (.28, .06)], [(-.08, .04), (-.28, -.44)], [(.10, .06), (.14, -.30), (.42, -.42), (.42, -.20)], [(-.02, -.20), (.02, -.34)]]]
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
    def card(s, C, w, nrm, W, slot='hair', surf='paper', tone=.5, tone2=None, slot2=None, gloss=.1, em=0.0, ridge=.12, tint=None, ao=1.0, edge=.85, col=None):
        """細長い葉・羽根・紙片(両面)。C: 中心線, w: 半幅, nrm: 面の向き(点ごとも可)"""
        C = A3(C); n = len(C); w = np.full(n, w, F) if np.isscalar(w) else A3(w); N = np.tile(A3(nrm), (n, 1)) if np.ndim(nrm) == 1 else A3(nrm); T = np.gradient(C, axis=0); T /= np.maximum(np.linalg.norm(T, axis=1, keepdims=True), 1e-9); Sd = np.cross(N, T); Sd /= np.maximum(np.linalg.norm(Sd, axis=1, keepdims=True), 1e-9); N = np.cross(T, Sd); w1 = w[:, None]; V = np.stack([C-Sd*w1, C+N*ridge*w1, C+Sd*w1], 1).reshape(-1, 3); W = np.repeat(s.wts(W, n), 3, 0); F_ = []
        for i in range(n-1):
            for j in range(2):
                a, b, c, d = 3*i+j, 3*i+j+1, 3*i+3+j, 3*i+4+j
                if w[i] > 1e-5: F_.append((a, b, c) if w[i+1] > 1e-5 or j == 0 else (a, b, d))
                if w[i+1] > 1e-5: F_.append((b, d, c))
        F_ = np.array(F_); t0 = V[F_[0]];
        if np.dot(np.cross(t0[1]-t0[0], t0[2]-t0[0]), N[0]) < 0: F_ = F_[:, ::-1]
        nm = lambda sg: (np.stack([N*sg*(1-edge*.6)-Sd*edge, N*sg, N*sg*(1-edge*.6)+Sd*edge], 1)).reshape(-1, 3); nn = lambda a: a/np.maximum(np.linalg.norm(a, axis=1, keepdims=True), 1e-9); base = lambda t: np.array(hexc(col)) if col else np.array([t]*3); tt = (lambda t, m: np.tile(base(t), (len(V), 1))*(1 if tint is None else tint(np.repeat(np.linspace(0, 1, n), 3), np.tile([-1, 0, 1], n))[:, None])); aa = np.full(len(V), ao, F)
        s.raw(V, F_, nn(nm(1)), tt(tone, 0), [SF[surf], em*255, gloss*255, SL[slot] if slot else 0], W, ao); s.raw(V, F_[:, ::-1], nn(nm(-1)), tt(tone2 or tone*.9, 1), [SF[surf], em*255, gloss*255, SL[slot2 or slot] if slot else 0], W, ao)
    def sheet(s, P, W, slot='skin', slot2=None, surf='leather', tone=.5, tone2=.42, th=.004, tint=None, tint2=None, gloss=.2, rim=True, ao=None, hole=None, em=0.0, em2=None, name=None):
        """格子の膜(両面)。P: (nv+1, nu+1, 3), W: 同じ並びの重み, hole(j,i)=True の升を抜く"""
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
        s.raw(V+Nn*th, F_, Nn, T(tone, tint), m(slot), W, ao); s.raw(V-Nn*th, F_[:, ::-1], -Nn, T(tone2, tint2 or tint), m(slot2 or slot, em if em2 is None else em2), W, ao)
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
    def eye(s, bone, c, r, d, up=(0, 1, 0), rings=((1.0, '#f4efe2'),), n=14, flat=.6, wide=(1, 1), slit=None, hi=True, em=0.0):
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
        for i, q in enumerate(rings): nx = rings[i+1][0] if i+1 < len(rings) else None; disc(0, 0, q[0], q[0], q[1], q[2] if len(q) > 2 else em, 0, inner=None if nx is None else nx/q[0])
        if slit: disc(0, 0, slit[0], slit[1], slit[2], 0, r*.03, 10)
        if hi: disc(.28, .36, .19, .20, '#ffffff', .5, r*.05, 7); hi == 2 and disc(-.34, -.36, .09, .09, '#ffffff', .25, r*.05, 5)
    def lid(s, bone, c, r, d, up=(0, 1, 0), wide=(1, 1), flat=.6, slot='main', surf='none', tone=.5, edge=.12, e0=42, e1=165, n=8, m=4, gloss=.3, k=1.10, tint=None):
        """上まぶた: 目の横の軸で回すと閉じる。骨は目の中心に置く。edge: ふちの明るさ(まつげの線)"""
        c, d = A3(c), nz(d); u = nz(np.cross(up, d)); v = np.cross(d, u); P = np.zeros((m+1, n+1, 3)); s.meta.setdefault('axis', {})[bone] = [round(float(x), 4) for x in u]
        for j in range(m+1):
            e = np.radians(e0+(e1-e0)*(j/m)**1.2)
            for i in range(n+1): a = np.pi*(.03+.94*i/n); q = np.sin(a)**.8; P[j, i] = c + r*k*(u*np.cos(a)*wide[0] + q*(v*np.sin(e)*wide[1] + d*np.cos(e)*max(flat, .75)))
        s.sheet(P, [bone]*((m+1)*(n+1)), slot, surf=surf, tone=tone, tone2=.10, th=r*.030, gloss=gloss, rim=True, ao=1.0, tint=lambda a_, b_, V: np.where(b_ < .2, edge/tone, 1.0)*(1 if tint is None else tint(V)))
    def clone(s, src, names, R, c, d=(0, 0, 0)): s.CL.append((src, s.g, names, A3(R), A3(c), A3(d)))
    def glyph(s, on, c, u, v, size, i=0, slot='glow', em=.35, w=.085, col=None, tone=.5, lift=None, gloss=.2): s.GL.append(dict(on=on, c=A3(c), u=nz(u), v=nz(v), size=size, i=i, slot=slot, em=em, w=w, col=col, tone=tone, lift=lift or .0025*s.size, g=s.g, gloss=gloss, st=None))
    def stroke(s, on, P, w, slot='leather', em=0.0, col=None, tone=.5, lift=None, gloss=.3, up=None, m=None): s.GL.append(dict(on=on, m=m, st=A3(P), w=w, slot=slot, em=em, col=col, tone=tone, lift=lift or .0025*s.size, g=s.g, gloss=gloss, up=up))    # 面に沿う一筆
    def dots(s, on, C, r, slot='sub', col=None, tone=.5, em=0.0, gloss=.2, lift=None, n=6): s.GL.append(dict(on=on, dots=A3(C), r=np.broadcast_to(r, len(C)), n=n, slot=slot, em=em, col=col, tone=tone, lift=lift or .0025*s.size, g=s.g, gloss=gloss, st=None))    # 面の上の斑点
    def column(s, on, c, u, v, size, ids, gap=1.18, **k): [s.glyph(on, A3(c)-nz(v)*size*gap*i, u, v, size, q, **k) for i, q in enumerate(ids)]
    # ---- 仕上げ ----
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
            v, f, n = mesh(q['sdf'], *q['_bb'], q['step'], q['tris'], smooth_n=q['sn']); fn = sc.setdefault(q['g'], scene(q['g'])); a = 1-(1-sao(fn, v, n, .16*sz))*q['ao']; k = len(v)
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
        b.add(up, 760, 'main', 'fur', N, tint=tt, name='head', step=.012); b.add(X(U(.012, pipe([(0, 1.045, .66), (0, 1.030, .78), (0, 1.028, .872)], [.050, .038, .029], .66, (0, 1, 0)), ell((0, 1.028, .66), (.050, .030, .05)))), 190, 'sub', 'fur', rigid='jaw', tone=.52, step=.010); b.add(X(U(.004, ell((0, 1.098, .912), (.034, .025, .021)))), 80, 'leather', 'none', rigid='head', gloss=.9, step=.008); b.add(X(pipe([(0, 1.046, .70), (0, 1.052, .79), (0, 1.048, .855)], [.028, .031, .018], .28, (0, 1, 0))), 70, 'skin', 'none', rigid='jaw', step=.009, gloss=.6)
        th = [((sx*.028, 1.070, .872), (sx*.031, 1.012, .880), .0125) for sx in (-1, 1)] + [((sx*.042, 1.066, z), (sx*.045, 1.036, z), .0095) for sx in (-1, 1) for z in (.815, .765)]; b.add(X(pipes([([p, q], [r, .0012], None, None, 2) for p, q, r in th])), 110, None, 'bone', rigid='head', col=TOOTH, step=.006, gloss=.5); b.add(X(pipes([([(sx*.021, 1.040, .858), (sx*.025, 1.088, .864)], [.0105, .0012], None, None, 2) for sx in (-1, 1)] + [([(sx*.034, 1.034, .79), (sx*.036, 1.056, .79)], [.0080, .0012], None, None, 2) for sx in (-1, 1)])), 70, None, 'bone', rigid='jaw', col=TOOTH, step=.006, gloss=.5)
        e = lambda k: pipe([(.060, 1.190, .565), (.082, 1.280, .552), (.108, 1.395, .515)], [.050*k, .044*k, .004], .36, nz((.35, -.10, 1))); b.add(X(D(.010, e(1), e(.70).mv((.006, -.014, .022)))).mir(), 220, 'hair', 'fur', ['ear'], tone=.42, step=.011, tint=lambda v, n: np.where((n[:, 2] > .3)[:, None], A3([[1.7, 1.5, 1.4]]), .8))
        for sx in (-1, 1): d = nz((sx*.66, .10, .76)); b.eye('eyeL' if sx > 0 else 'eyeR', hp((sx*.0650, 1.1480, .7220)), .032, d, nz((sx*-.52, 1, 0)), ((1.0, INK, 0), (.80, 'glow', .85)), 9, .42, (1.0, .52), hi=False)
        g = np.random.default_rng(1); L = []
        for r, (y, z, ry, rz, ln, wd, m) in enumerate(((.925, .275, .205, .20, .22, .046, 12), (.985, .36, .180, .175, .20, .042, 11), (1.05, .445, .150, .150, .18, .037, 10), (1.115, .525, .125, .125, .15, .030, 8))):
            for i in range(m): a = 2*np.pi*(i+.5*(r % 2))/m; ca, sa = np.cos(a), np.sin(a); nr = nz((sa, ca*.75+.05, -ca*.55+.1)); p = A3((sa*ry*.84, y+ca*rz*.90, z-ca*rz*.62)); d = nz(nr*.30 + A3((sa*.06, -.45-.30*max(0, -ca), -.80+.62*max(0, -ca)))); L.append(tuft(p-nr*.015, d, nr, ln*(1+.18*g.normal())*(1.35 if ca < -.3 else 1), wd, -.06, .50))
        tip = lambda v: ss(.0, .16, .285+.52*(v[:, 1]-.93)-v[:, 2]+.10*noise(v, 9, 7)); b.add(pipes(L, .010), 1050, 'hair', 'fur', ['chest', 'n1', 'n2'], tone=.52, tint=lambda v, n: np.clip((1.12 - .55*tip(v) - .30*noise(v*[1, .4, .4], 26, 2))[:, None]*(1+ss(.98, .82, v[:, 1])[:, None]*ss(.16, .02, np.abs(v[:, 0]))[:, None]*A3([.55, .48, .32])), .2, 1.8), step=.013, power=3)
        b.stroke('head', [hp(q) for q in ((0, 1.236, .60), (0, 1.215, .68), (0, 1.178, .735))], .015, 'leather', 0, gloss=.7); [b.stroke('head', [hp((sx*.020, 1.214, .700)), hp((sx*.050, 1.208, .655))], .010, 'leather', 0, gloss=.7) for sx in (-1, 1)]
    torso = U(.09, pipe([(0, .84, .30), (0, .82, .10), (0, .838, -.14), (0, .838, -.36), (0, .82, -.52)], [.220, .228, .165, .160, .115], .80, (1, 0, 0)), ell((.085, .74, .20), (.080, .165, .125), rotm((1, 0, 0), 18)).mir(), ell((.090, .74, -.42), (.075, .165, .135), rotm((1, 0, 0), -14)).mir())
    fl = pipe([(.135, .72, .235), (.146, .60, .18), (.146, .48, .135), (.146, .33, .165), (.146, .175, .200), (.150, .055, .240)], [.088, .074, .057, .048, .043, .046]); hl = pipe([(.110, .74, -.43), (.140, .60, -.33), (.146, .50, -.285), (.143, .38, -.42), (.140, .265, -.545), (.142, .15, -.515), (.145, .05, -.470)], [.118, .100, .073, .054, .042, .040, .046])
    paw = lambda x, z: U(.012, ell((x, .045, z+.02), (.060, .042, .068)), *[ell((x+o, .029, z+.072+k), (.0235, .027, .038)) for o, k in ((-.041, -.008), (-.014, .011), (.014, .011), (.041, -.008))]); body = U(.05, torso, U(.015, fl, paw(.150, .245)).mir(), U(.015, hl, paw(.145, -.475)).mir())
    def tint(v, n): m = np.clip(ss(.0, -.7, n[:, 1])*ss(.50, .66, v[:, 1]) + ss(.5, 1, n[:, 2])*ss(.60, .72, v[:, 1])*ss(.1, .3, v[:, 2]), 0, 1)[:, None]*.9; d = 1.02 - .40*ss(.30, .95, n[:, 1])*ss(.70, .85, v[:, 1]) - .14*noise(v, 9, 4); k = ss(.34, .13, v[:, 1]+.09*noise(v*[1, .35, 1], 13, 1)); return np.clip((d[:, None]*(1-m) + m*WH)*(1-.86*k[:, None]), .09, 2)
    b.add(body, 1900, 'main', 'fur', ['root', 's1', 'chest', 'fa', 'fb', 'fc', 'fd', 'ha', 'hb', 'hc', 'hd'], tint=tint, name='body', step=.014)
    b.add(pipes([([(sx*(x+o), .024, z+.098+k), (sx*(x+o*1.1), .011, z+.138+k)], [.0110, .0015], None, None, 2) for sx in (-1, 1) for x, z in ((.150, .245), (.145, -.475)) for o, k in ((-.041, -.008), (-.014, .011), (.014, .011), (.041, -.008))]), 200, 'trim', 'none', ['fd', 'hd'], gloss=.8, step=.007, it=0)
    back = [tuft((.022*(-1)**i, .985-.012*i, .14-.075*i), (.12*(-1)**i, .40, -1), (0, 1, .2), .19, .040, .10) for i in range(8)] + [tuft((sx*.150, .48-.06*i, -.335-.065*i), (sx*.18, -.35, -1), (sx, 0, 0), .15, .030, .05) for sx in (-1, 1) for i in range(2)] + [tuft((sx*.150, .45-.06*i, .10+.01*i), (sx*.10, -.5, -1), (sx, 0, 0), .11, .024, .05) for sx in (-1, 1) for i in range(2)] + [tuft((sx*.05, .645, .02-.11*i), (sx*.1, -1, -.55), (0, -1, .3), .12, .032, .1) for sx in (-1, 1) for i in range(3)]
    b.add(pipes(back, .010), 640, 'hair', 'fur', ['root', 's1', 'chest', 'fa', 'fb', 'ha', 'hb', 'hc'], tone=.40, step=.013)
    TP = [(0, .86, -.50), (0, .855, -.64), (0, .80, -.82), (0, .735, -1.00), (0, .690, -1.16), (0, .665, -1.32), (0, .672, -1.46)]; g = np.random.default_rng(5); tf = [tuft((np.sin(a)*w, y+np.cos(a)*w, z), A3((np.sin(a)*.34, np.cos(a)*.34-.28, -1)), (np.sin(a), np.cos(a), 0), .23, .040, -.10) for z, y, w, m, o in ((-.70, .838, .070, 5, 0), (-.90, .765, .085, 6, .5), (-1.06, .715, .078, 5, .2)) for a in (np.arange(m)+o)*2*np.pi/m]
    b.add(U(.02, brush(TP, [.050, .080, .112, .114, .090, .046, .004], k=9, amp=.10), pipes(tf, .008)), 1150, 'main', 'fur', ['t*'], tone=.50, step=.013, gloss=.35, tint=lambda v, n: np.clip((1.14-.30*noise(v*[1, 1, .25], 24, 3)-.34*ss(.2, 1, n[:, 1]))*(1-.93*ss(-1.02, -1.13, v[:, 2]+.17*(noise(v*[1, 1, .22], 17, 3)-.5))), .07, 1.4))
    b.g = 'head1'; head(); b.pt('head', 'head', (0, 1.14, .62)); b.pt('chest', 'chest', (0, .84, .20)); b.pt('center', 's1', (0, .80, 0)); b.pt('mouth', 'head', (0, 1.05, .98)); b.pt('tip', 't4', (0, .67, -1.46))
    def side(pre, yw, ox): R = rotm((0, 1, 0), yw) @ rotm((1, 0, 0), 9); b.clone('head1', {'n1': pre+'n1', 'n2': pre+'n2', 'head': pre+'head', 'jaw': pre+'jaw', 'earL': pre+'earL', 'earR': pre+'earR', 'eyeL': pre+'eyeL', 'eyeR': pre+'eyeR'}, R, NK, (ox, 0, 0))
    b.g = 'heads'; side('L', 40, .055); side('R', -40, -.055)
    b.g = 'collar'; ring = lambda k: torus((0, 1.02, .425), .175*k, .030, nz((0, .42, .9)))    # 番犬の首輪と名札(名は読めない)
    b.add(ring(1).scl((.92, 1, 1), (0, 1.02, .42)), 260, 'leather', 'leather', ['n1'], tone=1.3, gloss=.4, step=.013, name='ring'); b.add(U(.004, box((0, .800, .53), (.050, .060, .010), .008, rotm((1, 0, 0), -24))), 60, 'metal', 'metal', rigid='n1', gloss=.7, step=.011, name='tag'); b.add(pipes([([A3((np.sin(a)*.182*.92, 1.02, .425)) + (A3((0, np.cos(a)*.9, -np.cos(a)*.42)))*.182, A3((np.sin(a)*.25*.92, 1.02, .425)) + (A3((0, np.cos(a)*.9, -np.cos(a)*.42)))*.25], [.020, .002], None, None, 2) for a in np.linspace(0, 6.28, 9)[:-1]]), 160, 'metal', 'metal', rigid='n1', gloss=.7, step=.010); b.glyph('tag', (0, .800, .55), (1, 0, 0), (0, 1, .4), .07, 4, 'leather', 0, w=.10)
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
    T = np.linspace(0, 1, 150); z = -.46-2.75*T; w = .066*ss(0, .06, T)*(1-.55*ss(.55, 1, T)); ph = T*2*np.pi*13; q = np.stack([np.sin(ph)*w*(1+.35*np.sin(T*37)), np.full(len(T), .42), z+.075*np.cos(ph)*(1-.4*T)], 1); [b.stroke('body', q[i*50:i*50+51], .0150, 'leather', gloss=.8, m=50, lift=.010) for i in range(3)]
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

# ================= 書き出し =================
HERE = os.path.dirname(os.path.abspath(__file__)); CACHE = os.path.join(HERE, '__pycache__', 'beasts'); ROOT = os.path.join(HERE, '../../assets/models/beasts')
def make(n): r = OUT[n]().build(); os.makedirs(CACHE, exist_ok=True); pickle.dump(r, open(os.path.join(CACHE, n+'.pkl'), 'wb')); return n
if __name__ == '__main__':
    from multiprocessing import Pool
    sel = [a for a in sys.argv[1:] if a != 'pack']; todo = [n for n in OUT if n in sel] if sel else ([] if 'pack' in sys.argv else list(OUT))
    if len(todo) > 1:
        with Pool(2) as p: list(p.imap_unordered(make, todo, chunksize=1))
    else: [make(n) for n in todo]
    os.makedirs(ROOT, exist_ok=True); info = {}; tot = 0
    for n in OUT:
        f = os.path.join(CACHE, n+'.pkl')
        if not os.path.exists(f): print('まだない:', n); continue
        m, sk = pickle.load(open(f, 'rb')); z = write_bin(os.path.join(ROOT, n+'.bin'), m, {n: sk}); tot += z; v = np.concatenate([q['v'] for q in m.values()]); info[n] = dict(kb=round(z/1024, 1), tris={k: int(len(q['f'])) for k, q in m.items()}, bones=len(sk), min=[round(float(x), 3) for x in v.min(0)], max=[round(float(x), 3) for x in v.max(0)])
    json.dump(info, open(os.path.join(ROOT, 'beasts.json'), 'w'), ensure_ascii=False, separators=(',', ':')); print(tot//1024, 'KB', len(info), '体')
