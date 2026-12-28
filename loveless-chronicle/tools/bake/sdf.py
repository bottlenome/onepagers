"""距離関数による造形。部品ごとに式を組み、面へ変換し、骨の重みと遮蔽をつけて .bin に書き出す"""
import numpy as np, json, gzip, os
from skimage.measure import marching_cubes
import fast_simplification as fs
F = np.float32
A3 = lambda v: np.asarray(v, F)

class S:
    """距離関数。p は (N,3)"""
    def __init__(s, f): s.f = f
    def __call__(s, p): return s.f(p)
    def off(s, t): return S(lambda p: s(p) - t)
    def mir(s):                       # 左右対称(x の絶対値)
        def f(p): q = p.copy(); q[:, 0] = np.abs(q[:, 0]); return s(q)
        return S(f)
    def sh(s, t): return S(lambda p: np.abs(s(p)) - t)     # 殻
    def inv(s): return S(lambda p: -s(p))
    def mv(s, d): d = A3(d); return S(lambda p: s(p - d))
    def rot(s, R, c=(0, 0, 0)): R = A3(R); c = A3(c); return S(lambda p: s((p - c) @ R + c))   # R は列が新しい軸
    def scl(s, k, c=(0, 0, 0)): k = A3(k); c = A3(c); m = float(np.min(k)); return S(lambda p: s((p - c)/k + c)*m)
    def warp(s, g): return S(lambda p: s(g(p)))

def _smin(a, b, k):
    if k <= 0: return np.minimum(a, b)
    h = np.maximum(k - np.abs(a - b), 0)/k; return np.minimum(a, b) - h*h*k*0.25
def U(k, *s):
    s = [x for x in s if x is not None]
    def f(p):
        d = s[0](p)
        for x in s[1:]: d = _smin(d, x(p), k)
        return d
    return S(f)
def I(k, *s):
    def f(p):
        d = -s[0](p)
        for x in s[1:]: d = _smin(d, -x(p), k)
        return -d
    return S(f)
def D(k, a, *b):                      # a から b をくり抜く
    def f(p):
        d = -a(p)
        for x in b: d = _smin(d, x(p), k)
        return -d
    return S(f)

def rotm(axis, deg):
    a = A3(axis)/np.linalg.norm(axis); t = np.radians(deg); c, s = np.cos(t), np.sin(t); x, y, z = a
    return A3([[c+x*x*(1-c), x*y*(1-c)-z*s, x*z*(1-c)+y*s], [y*x*(1-c)+z*s, c+y*y*(1-c), y*z*(1-c)-x*s], [z*x*(1-c)-y*s, z*y*(1-c)+x*s, c+z*z*(1-c)]])

# --- 基本の形 ---
def ball(c, r): c = A3(c); return S(lambda p: np.sqrt(((p-c)**2).sum(1)) - r)
def ell(c, r, R=None):
    c, r = A3(c), A3(r); R = None if R is None else A3(R)
    def f(p):
        q = p - c; q = q if R is None else q @ R
        k0 = np.sqrt(((q/r)**2).sum(1)); k1 = np.sqrt(((q/(r*r))**2).sum(1)); return k0*(k0-1)/np.maximum(k1, 1e-6)
    return S(f)
def cap(a, b, r1, r2=None, sq=None, n=None):
    """太さの変わる棒。sq,n を渡すと n 方向に sq 倍だけ薄い楕円断面"""
    a, b = A3(a), A3(b); r2 = r1 if r2 is None else r2; ba = b - a; l2 = float(ba @ ba) or 1e-9
    n_ = None if n is None else A3(n)/np.linalg.norm(n)
    def f(p):
        pa = p - a; h = np.clip((pa @ ba)/l2, 0, 1); v = pa - h[:, None]*ba
        if n_ is not None: k = v @ n_; v = v + np.outer(k*(1/sq - 1), n_)
        d = np.sqrt((v*v).sum(1)) - (r1 + (r2-r1)*h); return d if n_ is None else d*max(sq, .55)
    return S(f)
def tube(pts, rad, sq=None, nrm=None):
    """折れ線の管。rad は数か列。nrm(点ごとの向き)を渡すと平たい断面"""
    P = A3(pts); m = len(P); R = np.full(m, rad, F) if np.isscalar(rad) else A3(rad); N = None if nrm is None else (np.tile(A3(nrm), (m, 1)) if np.ndim(nrm) == 1 else A3(nrm))
    if N is not None: N = N/np.linalg.norm(N, axis=1, keepdims=True)
    Q = np.full(m, 1.0 if sq is None else sq, F) if sq is None or np.isscalar(sq) else A3(sq)
    lo, hi = P.min(0) - R.max() - .03, P.max(0) + R.max() + .03
    def f(p):
        far = np.maximum(np.maximum(lo - p, p - hi).max(1), 0); near = far <= 0; out = far + .03
        if near.any():
            q = p[near]; best = np.full(len(q), 1e9, F)
            for i in range(m-1):
                ba = P[i+1]-P[i]; l2 = float(ba @ ba) or 1e-9; pa = q - P[i]; h = np.clip((pa @ ba)/l2, 0, 1); v = pa - h[:, None]*ba
                if N is not None:
                    n = N[i] + (N[i+1]-N[i])*h[:, None]; s = Q[i] + (Q[i+1]-Q[i])*h; k = (v*n).sum(1); v = v + (k*(1/s-1))[:, None]*n
                    d = (np.sqrt((v*v).sum(1)) - (R[i] + (R[i+1]-R[i])*h))*np.maximum(s, .5)
                else: d = np.sqrt((v*v).sum(1)) - (R[i] + (R[i+1]-R[i])*h)
                best = np.minimum(best, d)
            out[near] = best
        return out
    return S(f)
def box(c, h, r=0.0, R=None):
    c, h = A3(c), A3(h) - r; R = None if R is None else A3(R)
    def f(p):
        q = p - c; q = q if R is None else q @ R; q = np.abs(q) - h; return np.sqrt((np.maximum(q, 0)**2).sum(1)) + np.minimum(q.max(1), 0) - r
    return S(f)
def cyl(a, b, r, e=0.0):
    a, b = A3(a), A3(b); ba = b - a; L = float(np.linalg.norm(ba)); u = ba/L; m = (a+b)/2
    def f(p):
        q = p - m; y = q @ u; x = np.sqrt(np.maximum(((q - y[:, None]*u)**2).sum(1), 0)); dx, dy = x-(r-e), np.abs(y)-(L/2-e); return np.minimum(np.maximum(dx, dy), 0) + np.sqrt(np.maximum(dx, 0)**2 + np.maximum(dy, 0)**2) - e
    return S(f)
def torus(c, R, r, ax=(0, 1, 0), sx=1.0):
    c = A3(c); ax = A3(ax)/np.linalg.norm(ax)
    def f(p): q = p - c; q = q/A3([sx, 1, 1]) if sx != 1 else q; y = q @ ax; x = np.sqrt(np.maximum(((q - y[:, None]*ax)**2).sum(1), 0)) - R; return np.sqrt(x*x + y*y) - r
    return S(f)
def slab(ax, lo, hi):                  # 軸 ax が lo〜hi の領域
    return S(lambda p: np.maximum(lo - p[:, ax], p[:, ax] - hi))
def plane(n, d): n = A3(n)/np.linalg.norm(n); return S(lambda p: p @ n - d)
def flare(y0, y1, r0, r1, th=.008, wave=0, amp=0.0, c0=(0, 0), c1=(0, 0), pw=1.0, ph=0.0):
    """すその広がった筒。r0/r1 は (x半径, z半径)。y0 が上"""
    def f(p):
        t = np.clip((y0 - p[:, 1])/(y0 - y1), 0, 1); e = t**pw; rx = r0[0]+(r1[0]-r0[0])*e; rz = r0[1]+(r1[1]-r0[1])*e; x = p[:, 0]-(c0[0]+(c1[0]-c0[0])*e); z = p[:, 2]-(c0[1]+(c1[1]-c0[1])*e)
        if wave: a = np.arctan2(z/rz, x/rx); w = 1 + amp*t*np.cos(a*wave + ph); rx = rx*w; rz = rz*w
        k = np.sqrt((x/rx)**2 + (z/rz)**2); d = (k-1)*np.minimum(rx, rz)*.92; d = np.abs(d) - th
        return np.maximum(d, np.maximum(p[:, 1]-y0, y1-p[:, 1]))
    return S(f)

# --- 面にする ---
def mesh(s, lo, hi, step, tris, proj=2, smooth_n=.0025):
    lo, hi = np.asarray(lo, float), np.asarray(hi, float); n = np.maximum(((hi-lo)/step).astype(int)+1, 4); B = 8
    nb = (n + B - 1)//B; g = [np.arange(k) for k in nb]; C = np.stack(np.meshgrid(*g, indexing='ij'), -1).reshape(-1, 3); cen = (lo + (C*B + B/2)*step).astype(F)
    dc = s(cen); act = np.abs(dc) < step*B*.87*1.35 + step*2
    V = np.repeat(np.repeat(np.repeat(np.where(dc < 0, -1., 1.).reshape(nb).astype(F), B, 0), B, 1), B, 2)
    o = np.stack(np.meshgrid(*[np.arange(B)]*3, indexing='ij'), -1).reshape(-1, 3); ca = C[act]*B
    for i in range(0, len(ca), 600):
        ii = (ca[i:i+600, None, :] + o[None]).reshape(-1, 3); V[ii[:, 0], ii[:, 1], ii[:, 2]] = s((lo + ii*step).astype(F))
    if V.min() >= 0 or V.max() <= 0: raise ValueError('空の形')
    v, f, _, _ = marching_cubes(np.pad(V, 1, constant_values=1.0), 0.0); v = (v - 1)*step + lo; f = f[:, ::-1]
    if tris and len(f) > tris: v, f = fs.simplify(v.astype(F), f.astype(np.int32), target_count=int(tris), agg=4)
    v = v.astype(F); h = step*.6
    for _ in range(proj):
        d = s(v); g = grad(s, v, h); q = (g*g).sum(1); v = v - np.clip(d/np.maximum(q, .25), -step*1.5, step*1.5)[:, None]*g
    n_ = grad(s, v, max(smooth_n, step*.45)); n_ /= np.maximum(np.linalg.norm(n_, axis=1, keepdims=True), 1e-6)
    a, b, c = v[f[:, 0]], v[f[:, 1]], v[f[:, 2]]; fn = np.cross(b-a, c-a); ok = np.linalg.norm(fn, axis=1) > 1e-10; f = f[ok]; fn = fn[ok]
    if (fn*n_[f[:, 0]]).sum() < 0: f = f[:, ::-1]
    return v, f.astype(np.int32), n_
def grad(s, p, h):
    g = np.empty_like(p)
    for i in range(3): e = np.zeros(3, F); e[i] = h; g[:, i] = (s(p+e) - s(p-e))/(2*h)
    return g
def sao(s, v, n, dist=.16, k=1.0):     # 距離関数から求める遮蔽
    o = np.zeros(len(v), F); w = 1.0; tot = 0
    for i in range(1, 6): h = dist*(i/5)**1.6 + .004; o += w*np.clip(1 - s(v + n*h)/h, 0, 1); tot += w; w *= .8
    return np.clip(1 - o/tot*k, 0, 1)

# --- 骨の重み ---
def seg_d(p, a, b):
    ba = b - a; l2 = max(float(ba @ ba), 1e-9); h = np.clip(((p-a) @ ba)/l2, 0, 1); return np.linalg.norm(p - a - h[:, None]*ba, axis=1)
def skin(v, f, segs, power=5, it=5):
    """segs: [(骨番号, a, b, 太さ)] → (番号4, 重み4)"""
    nb = max(s[0] for s in segs)+1; W = np.zeros((len(v), nb))
    for b, a, c, r in segs: W[:, b] = np.maximum(W[:, b], 1/np.maximum(seg_d(v, A3(a), A3(c))/r, .15)**power)
    W /= W.sum(1, keepdims=True)
    if it:
        from scipy.sparse import coo_matrix, diags
        e = np.concatenate([f[:, [0, 1]], f[:, [1, 2]], f[:, [2, 0]]]); e = np.concatenate([e, e[:, ::-1]]); M = coo_matrix((np.ones(len(e)), (e[:, 0], e[:, 1])), shape=(len(v),)*2).tocsr(); M.data[:] = 1; dg = np.maximum(np.asarray(M.sum(1)).ravel(), 1); M = diags(1/dg) @ M
        for _ in range(it): W = W*.45 + (M @ W)*.55
    return top4(W)
def top4(W):
    k = min(4, W.shape[1]); ix = np.argsort(-W, 1)[:, :k]; w = np.take_along_axis(W, ix, 1)
    if k < 4: ix = np.pad(ix, ((0, 0), (0, 4-k))); w = np.pad(w, ((0, 0), (0, 4-k)))
    w = w/w.sum(1, keepdims=True); q = np.round(w*255).astype(int); q[:, 0] += 255 - q.sum(1); ix[q == 0] = 0; return ix.astype(np.uint8), q.astype(np.uint8)

# --- まとめ ---
def hexc(h): h = h.lstrip('#'); return [int(h[i:i+2], 16)/255 for i in (0, 2, 4)]
class Model:
    """部品を集めて一つの面にする"""
    def __init__(s): s.v = []; s.f = []; s.n = []; s.c = []; s.m = []; s.b = []; s.w = []; s.base = 0; s.parts = []
    def raw(s, v, f, n, col, mat, bi, bw, ao=None):
        k = len(v); col = np.asarray(col, F); col = np.tile(col, (k, 1)) if col.ndim == 1 else col; mat = np.asarray(mat, F); mat = np.tile(mat, (k, 1)) if mat.ndim == 1 else mat
        ao = np.ones(k, F) if ao is None else ao; s.v.append(v); s.f.append(f + s.base); s.n.append(n); s.c.append(np.concatenate([col, ao[:, None]], 1)); s.m.append(mat); s.b.append(bi); s.w.append(bw); s.base += k
    def pack(s):
        return dict(v=np.concatenate(s.v), f=np.concatenate(s.f), n=np.concatenate(s.n), c=np.clip(np.concatenate(s.c), 0, 1), m=np.concatenate(s.m), b=np.concatenate(s.b) if s.b[0] is not None else None, w=np.concatenate(s.w) if s.b[0] is not None else None)

def write_bin(path, meshes, skels, extra=None):
    head = {'meshes': {}, 'skels': skels, **(extra or {})}; body = bytearray()
    def put(a): off = len(body); body.extend(a.tobytes()); body.extend(b'\0'*(-len(body) % 4)); return off
    for k, m in meshes.items():
        v = m['v']; lo, hi = v.min(0), v.max(0); sp = np.maximum(hi-lo, 1e-6); q = np.round(((v-lo)/sp*2-1)*32767).astype(np.int16); q = np.concatenate([q, np.zeros((len(q), 1), np.int16)], 1)
        n = np.concatenate([np.round(np.clip(m['n'], -1, 1)*127).astype(np.int8), np.zeros((len(v), 1), np.int8)], 1); at = {'pos': put(q), 'nrm': put(n), 'col': put(np.round(m['c']*255).astype(np.uint8)), 'mat': put(np.round(m['m']).astype(np.uint8))}
        if m.get('uv') is not None: at['uv'] = put(np.round(np.clip(m['uv']/4, -1, 1)*32767).astype(np.int16)); at['tan'] = put(np.round(np.clip(m['tan'], -1, 1)*127).astype(np.int8)); at['out'] = put(np.round(np.clip(m['out'], -1, 1)*127).astype(np.int8))
        if m.get('fold') is not None: at['uvb'] = put(np.round(np.clip(m['uv2'], 0, 1)*65535).astype(np.uint16)); b_, w_, h_, k_ = m['fold']; m.setdefault('meta', {})['fold'] = [w_, h_, put(np.frombuffer(b_, np.uint8)), len(b_), round(k_, 6)]
        if m.get('tex') is not None: h_, w_ = m['tex'].shape[:2]; m.setdefault('meta', {})['tex'] = [w_, h_, put(m['tex'])]
        if m.get('b') is not None: at['ski'] = put(m['b']); at['skw'] = put(m['w'])
        big = len(v) > 65535; head['meshes'][k] = {'v': len(v), 'i': int(m['f'].size), 'min': [round(float(x), 5) for x in lo], 'max': [round(float(x), 5) for x in hi], 'skel': m.get('skel'), 'attr': at, 'idx': put(m['f'].astype(np.uint32 if big else np.uint16)), 'i32': big, 'meta': m.get('meta', {})}
    h = json.dumps(head, ensure_ascii=False, separators=(',', ':')).encode(); h += b' '*(-len(h) % 4); os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'wb') as fp: fp.write(gzip.compress(len(h).to_bytes(4, 'little') + h + bytes(body), 9, mtime=0))
    return os.path.getsize(path)
