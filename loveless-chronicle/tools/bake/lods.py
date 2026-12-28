"""遠目の形。人と魔物の部品に「どの頂点をどこへ寄せるか」の表を二段ぶん足す。頂点そのものは増やさない。
使い方: python3 lods.py [ファイル名の一部…]   (people/ と beasts/ と weapons.bin。何度かけても同じ結果になる。
部品を作りなおすと表は消えるので、造形のあとに必ずかける。忘れると test/names.mjs が知らせる)"""
import glob, gzip, heapq, json, os, sys
import numpy as np
from numba import njit

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'assets', 'models')
ERR = (.0056, .0155)                  # 半径1mの物での、ずれの上限(m)。一段めは7mから、二段めは20mから使う
FINE = (.0034, .0078)                 # 人物: 着ている布どうしのすきまより小さく(大きいと、下の服が突きぬける)
HAIR = (.0032, .0078)                 # 髪: 房の厚みは 6〜10mm。それより粗いと、房が消えて頭の地や裏がわがのぞく
FACE = (.0008, .0020)                 # 顔: まつ毛の線も唇も 2〜3mm しかない。細いところが残らないと、のっぺらぼうに見える

@njit(cache=True)
def q_eval(q, p): x = p[0]; y = p[1]; z = p[2]; return max(0., q[0]*x*x + q[4]*y*y + q[7]*z*z + 2*(q[1]*x*y + q[2]*x*z + q[5]*y*z + q[3]*x + q[6]*y + q[8]*z) + q[9])
@njit(cache=True)
def q_add(q, n, d, w):
    a = n[0]; b = n[1]; c = n[2]; q[0] += w*a*a; q[1] += w*a*b; q[2] += w*a*c; q[3] += w*a*d; q[4] += w*b*b; q[5] += w*b*c; q[6] += w*b*d; q[7] += w*c*c; q[8] += w*c*d; q[9] += w*d*d
@njit(cache=True)
def cross(a, b): return np.array((a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]))
@njit(cache=True)
def dskin(bi, bw, u, v):
    s = 0.
    for i in range(4):
        w = bw[u, i]
        for j in range(4):
            if bi[v, j] == bi[u, i] and bw[v, j] > 0: w -= min(w, bw[v, j])
        s += max(0., w)
    return s

@njit(cache=True)
def best(w, V, head, nxt, F, alive, mat, N, C, T):
    """角の頂点 w の、寄せ先の位置 V での相手。同じ材質のうち、向きと色と、絵の上の場所がいちばん近いもの"""
    b = -1; bd = 1e9; c = head[V]
    while c >= 0:
        if alive[c//3]:
            x = F[c//3, c % 3]
            if mat[x] == mat[w]:
                d = 0.
                for k in range(3): d += (N[x, k]-N[w, k])**2 + (C[x, k]-C[w, k])**2
                d += 40.*((T[x, 0]-T[w, 0])**2 + (T[x, 1]-T[w, 1])**2)
                if d < bd: bd = d; b = x
        c = nxt[c]
    return b, bd

@njit(cache=True)
def cost(U, V, X, Q, W, head, nxt, F, alive, mat, N, C, T, bi, bw, r, kn):
    """U を V へ寄せたときの、ずれ。X は姿勢ごとの位置(顔は、目を閉じたとき・口を開いたときなども数え、いちばん悪いものをとる)"""
    d2 = 0.; e = 0.
    for k in range(3): d2 += (X[0, U, k]-X[0, V, k])**2
    for o in range(len(X)): e = max(e, q_eval(Q[o, U], X[o, V])/max(W[o, U], 1e-12), (q_eval(Q[o, U], X[o, V]) + q_eval(Q[o, V], X[o, V]))/max(W[o, U]+W[o, V], 1e-12))
    at = 0.; c = head[U]
    while c >= 0:
        if alive[c//3]:
            w = F[c//3, c % 3]; x, _ = best(w, V, head, nxt, F, alive, mat, N, C, T)
            if x < 0:                                   # V の側に同じ材質が無い: U と V の両方を含む面だけなら、消えるのでかまわない
                f = c//3; has = False
                for k in range(3): has |= CL(F, f, k) == V
                if not has: return 1e9
            elif (T[x, 0]-T[w, 0])**2 + (T[x, 1]-T[w, 1])**2 > 9.*d2 + 1e-4: return 1e9      # しわの絵の切れ目をまたぐ。寄せると、絵の端から端までが一枚の面に縮んで、縞になる
            else:
                a = 0.
                for k in range(3): a += kn*(N[x, k]-N[w, k])**2
                for k in range(4): a += .07*(C[x, k]-C[w, k])**2
                a += .10*dskin(bi, bw, w, x)**2; at = max(at, a)
        c = nxt[c]
    return e + at*d2

@njit(cache=True)
def CL(F, f, k): return F[f, k+3]     # 面の角の、位置の番号

@njit(cache=True)
def has3(F, f, o): return F[f, 3] == o or F[f, 4] == o or F[f, 5] == o
@njit(cache=True)
def run(X, N, C, T, mat, bi, bw, cls, F0, errs, kn):
    P = X[0]; nk = len(X); nv = len(N); np_ = len(P); nf = len(F0); F = np.zeros((nf, 6), np.int64); alive = np.ones(nf, np.bool_); head = np.full(np_, -1, np.int64); nxt = np.full(nf*3, -1, np.int64); Q = np.zeros((nk, np_, 10)); W = np.zeros((nk, np_)); par = np.arange(nv); gone = np.zeros(np_, np.bool_); ver = np.zeros(np_, np.int64)
    E = {(0, 0): (0, 0, 0)}; del E[(0, 0)]
    for f in range(nf):
        for k in range(3): F[f, k] = F0[f, k]; F[f, k+3] = cls[F0[f, k]]
        a, b, c = F[f, 3], F[f, 4], F[f, 5]
        if a == b or b == c or a == c: alive[f] = False; continue
        for k in range(3): i = f*3+k; nxt[i] = head[F[f, k+3]]; head[F[f, k+3]] = i
        flat = False
        for o in range(nk):
            n = cross(X[o, b]-X[o, a], X[o, c]-X[o, a]); l = np.sqrt((n*n).sum())
            if l < 1e-14: flat |= o == 0; continue
            n = n/l; ar = l/2; d = -(n*X[o, a]).sum()
            for k in range(3): q = F[f, k+3]; q_add(Q[o, q], n, d, ar/3); W[o, q] += ar/3
        if flat: continue
        for k in range(3):
            i = F[f, k+3]; j = F[f, (k+1) % 3+3]; key = (min(i, j), max(i, j)); o0, o1, o2 = E[key] if key in E else (0, 0, 0)
            if (o0 > 0 and has3(F, o1, F[f, (k+2) % 3+3])) or (o0 > 1 and has3(F, o2, F[f, (k+2) % 3+3])): continue          # 裏おもてが同じ点の板: 裏の面は数えない
            E[key] = (o0+1, f if o0 == 0 else o1, f if o0 == 1 else o2)
    for key in E:                                          # 端と、材質の境目。線の形を守る
        i, j = key; n_, f1, f2 = E[key]
        if n_ == 2 and mat[F[f1, 0]] == mat[F[f2, 0]]: continue
        for side in range(1 if n_ == 1 else 2):
            f = f1 if side == 0 else f2
            for o in range(nk):
                S = X[o]; t = S[j]-S[i]; L = np.sqrt((t*t).sum())
                if L < 1e-9: continue
                fn = cross(S[F[f, 4]]-S[F[f, 3]], S[F[f, 5]]-S[F[f, 3]]); m = cross(t, fn); l = np.sqrt((m*m).sum())
                if l < 1e-16: continue
                m = m/l; d = -(m*S[i]).sum(); w = L*L*(3. if n_ == 1 else .8)
                q_add(Q[o, i], m, d, w); q_add(Q[o, j], m, d, w)
    h = [(0., 0, 0, 0, 0)]; h.pop()
    for key in E:
        i, j = key
        for side in range(2):
            u = i if side == 0 else j; v = j if side == 0 else i; e = cost(u, v, X, Q, W, head, nxt, F, alive, mat, N, C, T, bi, bw, 1., kn)
            if e < 1e8: heapq.heappush(h, (e, u, v, 0, 0))
    out = np.zeros((len(errs), nv), np.int64); left = np.zeros(len(errs), np.int64); mark = np.zeros(np_, np.int64); opp = np.zeros(32, np.int64); stamp = 0
    for li in range(len(errs)):
        lim = errs[li]**2
        while len(h):
            if h[0][0] > lim: break
            e, u, v, a, b = heapq.heappop(h)
            if gone[u] or gone[v] or ver[u] != a or ver[v] != b: continue
            # つながりが壊れないか(共通の隣は、共有する面の数と同じでなければならない)
            stamp += 1; c = head[u]; shared = 0
            while c >= 0:
                f = c//3
                if alive[f]:
                    hv = False; o = -1
                    for k in range(3):
                        q = F[f, k+3]; hv |= q == v
                        if q != u and q != v: mark[q] = stamp; o = q
                    if hv and o >= 0:                          # 表と裏が同じ点を使う薄い物もあるので、面ではなく、向かいの頂点を数える
                        new = True
                        for k in range(shared): new &= opp[k] != o
                        if new and shared < 32: opp[shared] = o; shared += 1
                c = nxt[c]
            common = 0; c = head[v]; s2 = stamp + 1; stamp += 1
            while c >= 0:
                f = c//3
                if alive[f]:
                    for k in range(3):
                        q = F[f, k+3]
                        if mark[q] == s2 - 1: mark[q] = s2 + 1; common += 1
                c = nxt[c]
            stamp += 1
            if common != shared or shared == 0: continue
            # 面が裏がえらないか
            ok = True; c = head[u]
            while c >= 0 and ok:
                f = c//3
                if alive[f]:
                    x, y, z = F[f, 3], F[f, 4], F[f, 5]
                    if x != v and y != v and z != v:
                        x1, y1, z1 = (v if x == u else x), (v if y == u else y), (v if z == u else z)
                        for o in range(nk):
                            S = X[o]; n0 = cross(S[y]-S[x], S[z]-S[x]); n1 = cross(S[y1]-S[x1], S[z1]-S[x1]); l0 = np.sqrt((n0*n0).sum()); l1 = np.sqrt((n1*n1).sum())
                            if (n0*n1).sum() < (.35 if o == 0 else 0.)*l0*l1 or (l1 < 1e-12 and o == 0): ok = False
                            elif o == 0:
                                m = max(((S[x1]-S[y1])**2).sum(), ((S[y1]-S[z1])**2).sum(), ((S[z1]-S[x1])**2).sum())
                                if l1 < .06*m and l1 < l0*.7: ok = False          # 針のような面を作らない
                c = nxt[c]
            if not ok: continue
            # 寄せる
            c = head[u]; last = -1; tg = {0: 0}; del tg[0]
            while c >= 0:
                if alive[c//3]:
                    w = F[c//3, c % 3]
                    if w not in tg: tg[w] = best(w, v, head, nxt, F, alive, mat, N, C, T)[0]
                c = nxt[c]
            c = head[u]
            while c >= 0:
                f = c//3
                if alive[f]:
                    if F[f, 3] == v or F[f, 4] == v or F[f, 5] == v: alive[f] = False
                    else: k = c % 3; F[f, k] = tg[F[f, k]]; F[f, k+3] = v
                last = c; c = nxt[c]
            for w, t in tg.items(): par[w] = t if t >= 0 else -2
            nxt[last] = head[v]; head[v] = head[u]; head[u] = -1; gone[u] = True; Q[:, v] += Q[:, u]; W[:, v] += W[:, u]; ver[v] += 1
            stamp += 1; c = head[v]
            while c >= 0:
                f = c//3
                if alive[f]:
                    for k in range(3):
                        q = F[f, k+3]
                        if q != v and mark[q] != stamp:
                            mark[q] = stamp
                            for side in range(2):
                                x = q if side == 0 else v; y = v if side == 0 else q; e = cost(x, y, X, Q, W, head, nxt, F, alive, mat, N, C, T, bi, bw, 1., kn)
                                if e < 1e8: heapq.heappush(h, (max(e, 0.), x, y, ver[x], ver[y]))
                c = nxt[c]
        for w in range(nv):
            r = w
            while par[r] >= 0 and par[r] != r: r = par[r]
            out[li, w] = r
        left[li] = alive.sum()
    return out, left

def reduce(v, n, c, m, bi, bw, f, r, err=ERR, more=(), pic=None):
    """more: 動いたあとの位置(顔の表情)。元の位置が同じでも、別々に動く点は分けて数える"""
    _, cls = np.unique(np.round(np.concatenate([v, *more], 1), 6), axis=0, return_inverse=True); cls = cls.ravel(); X = np.zeros((1+len(more), cls.max()+1, 3))
    for k, p in enumerate((v, *more)): X[k, cls] = p/r
    _, mat = np.unique(m[:, [0, 1, 3]], axis=0, return_inverse=True)
    if bi is None: bi = np.zeros((len(v), 4), np.int64); bw = np.tile(np.array([1., 0, 0, 0]), (len(v), 1))
    return run(X, n.astype(float), c.astype(float), (np.zeros((len(v), 2)) if pic is None else pic/r), mat.ravel().astype(np.int64), bi.astype(np.int64), bw.astype(float), cls.astype(np.int64), f.astype(np.int64), np.array(err), .055)

def tufts(v, f, out):
    """毛皮の毛束(十の点と、表裏で二十の面。tailor.py の fur() の形を変えたら、ここの数も合わせる)。離れたら四つに一つ、遠くでは二つに一つを省く(下に敷いた毛の面が、かさを守る)。残す房は、中の段を根もとへ寄せて、長さを変えずに二段にする"""
    from scipy.sparse import coo_matrix
    from scipy.sparse.csgraph import connected_components
    _, c = np.unique(np.round(v, 6), axis=0, return_inverse=True); c = c.ravel(); n = c.max()+1; g = c[f]; i, j = np.r_[g[:, 0], g[:, 1]], np.r_[g[:, 1], g[:, 2]]; k, q = connected_components(coo_matrix((np.ones(len(i), np.int8), (i, j)), (n, n)), False); T = np.flatnonzero((np.bincount(q, minlength=k) == 10) & (np.bincount(q[g[:, 0]], minlength=k) == 20))
    if len(T) < 40: return out
    r = np.full(k, -1); r[T] = np.arange(len(T)) % 4; w = r[q[c]]; first = np.full(k, len(v)); np.minimum.at(first, q[c], np.arange(len(v)))
    o = np.flatnonzero(w >= 0); o = o[np.argsort(q[c][o], kind='stable')]          # 房ごとに、表の十点・裏の十点の順(根もと三・中三・先の手前三・先)
    if len(o) == 20*len(T): o = o.reshape(-1, 20); out[:, o] = o; out[:, o[:, 3:6]] = o[:, 0:3]; out[:, o[:, 13:16]] = o[:, 10:13]
    for li, m in ((0, w == 1), (1, (w == 1) | (w == 3))): out[li][m] = first[q[c][m]]
    return out

def charts(f, v, uvb):
    """しわの絵の、どの一枚を貼っているか(別の絵どうしは寄せない。絵のつなぎ目で、柄がのびる)と、絵の上の場所(面の上の長さに直したもの)。絵を持たない部品は 0"""
    n = len(v)
    if uvb is None: return np.zeros(n, np.int64), None
    from scipy.sparse import coo_matrix
    from scipy.sparse.csgraph import connected_components
    i, j = np.r_[f[:, 0], f[:, 1]], np.r_[f[:, 1], f[:, 2]]; k, c = connected_components(coo_matrix((np.ones(len(i), np.int8), (i, j)), (n, n)), False); lo, hi = np.full((k, 2), 1 << 20), np.full((k, 2), -1); np.minimum.at(lo, c, uvb); np.maximum.at(hi, c, uvb); on = (hi-lo).max(1)[c] > 40
    a = np.linalg.norm(v[i]-v[j], axis=1); b = np.linalg.norm((uvb[i]-uvb[j]).astype(float), axis=1); ok = a > 1e-5; s = np.zeros(k)
    for q in np.unique(c[on]): w = ok & (c[i] == q); s[q] = np.median(b[w]/a[w]) if w.any() else 0.
    return np.where(on, c+1, 0), np.where((on & (s[c] > 0))[:, None], (uvb-lo[c])/np.maximum(s[c], 1e-9)[:, None], 0.)

def heal(v, f, n):
    """面の向きの長さがゼロの点を、面からなおす(ゼロのままだと計算がこわれ、GPU によって黒い点になる)"""
    n = n.copy(); z = ~n[:, :3].any(1)
    if z.any(): q = np.cross(v[f[:, 1]]-v[f[:, 0]], v[f[:, 2]]-v[f[:, 0]]); s = np.zeros((len(v), 3)); [np.add.at(s, f[:, k], q) for k in range(3)]; l = np.linalg.norm(s, axis=1); s[l < 1e-14] = (0, 1, 0); n[z, :3] = np.round(s[z]/np.maximum(np.linalg.norm(s[z], axis=1), 1e-14)[:, None]*127)
    return dict(nrm=n)

def load(path):
    b = open(path, 'rb').read(); b = gzip.decompress(b) if b[:2] == b'\x1f\x8b' else b; hl = int.from_bytes(b[:4], 'little'); return json.loads(b[4:4+hl]), b[4+hl:]

def add(path, size):
    head, d = load(path); body = bytearray(); tot = [0, 0, 0]; R = None; stat = []
    def put(a): off = len(body); body.extend(np.ascontiguousarray(a).tobytes()); body.extend(b'\0'*(-len(body) % 4)); return off
    def get(m, k, t): return np.frombuffer(d, t, m['v']*4, m['attr'][k]).reshape(-1, 4)
    r = size or max(.5*np.linalg.norm(np.subtract(m['max'], m['min'])) for m in head['meshes'].values())   # 魔物は、体の大きさなりに
    for k, m in head['meshes'].items():
        m['attr'] = {q: o for q, o in m['attr'].items() if q not in ('l1', 'l2')}; lo, hi = np.array(m['min']), np.array(m['max']); q = get(m, 'pos', '<i2'); v = q[:, :3]*((hi-lo)/65534) + (hi+lo)/2; n = get(m, 'nrm', 'i1')[:, :3]/127; c = get(m, 'col', 'u1')/255; mt = get(m, 'mat', 'u1'); f = np.frombuffer(d, '<u4' if m['i32'] else '<u2', m['i'], m['idx']).reshape(-1, 3)
        bi = get(m, 'ski', 'u1') if 'ski' in m['attr'] else None; bw = get(m, 'skw', 'u1')/255 if bi is not None else None
        tag = np.zeros((len(v), 4), np.int64); tag[:, 0] = mt[:, 0].astype(np.int64)*256+mt[:, 3]; tn = get(m, 'tan', 'i1') if 'tan' in m['attr'] else None; tag[:, 1] = 0 if tn is None else ((tn[:, 2] < -82) & (tn[:, 3] > -32) & (mt[:, 0] < 5)) | ~get(m, 'out', 'i1')[:, :3].any(1)          # 輪郭線を描かない所(裏地と毛皮)の印。その点は画面の外へ逃がすので、線を描く点と一枚の面になると、黒いとげが出る
        tag[:, 3], pic = charts(f, v, np.frombuffer(d, '<u2', m['v']*2, m['attr']['uvb']).reshape(-1, 2).astype(np.int64) if 'uvb' in m['attr'] else None); (m1, m2), left = reduce(v, n, c, tag, bi, bw, f, r, (HAIR if k.startswith(('hair_', 'beard_')) else FINE) if 'uv' in m['attr'] else ERR, (), pic); m1, m2 = tufts(v, f, np.stack([m1, m2])); left = [int(((x[f[:, 0]] != x[f[:, 1]]) & (x[f[:, 1]] != x[f[:, 2]]) & (x[f[:, 0]] != x[f[:, 2]])).sum()) for x in (m1, m2)]; t = np.uint32 if m['i32'] else np.uint16; i = np.arange(len(v)); at = {}
        fix = heal(v, f, get(m, 'nrm', 'i1'))
        for a in m['attr']: at[a] = put(fix.get(a) if fix.get(a) is not None else get(m, a, '<i2' if a == 'pos' else 'u1'))
        at['l1'] = put((i - m1).astype(np.int64).astype(t)); at['l2'] = put(np.where(m1 == i, i - m2, 0).astype(np.int64).astype(t)); m['attr'] = at; m['idx'] = put(f.astype(t)); e = m.get('meta') or {}
        if 'fold' in e: w_, h_, o_, l_, k_ = e['fold']; e['fold'] = [w_, h_, put(np.frombuffer(d, np.uint8, l_, o_)), l_, k_]          # しわの絵と、髪の影の表
        if isinstance(e.get('tex'), list): w_, h_, o_ = e['tex'][:3]; e['tex'] = [w_, h_, put(np.frombuffer(d, np.uint8, w_*h_, o_))]
        tot[0] += len(f); tot[1] += int(left[0]); tot[2] += int(left[1])
    h = json.dumps(head, ensure_ascii=False, separators=(',', ':')).encode(); h += b' '*(-len(h) % 4); old = os.path.getsize(path)
    with open(path, 'wb') as fp: fp.write(gzip.compress(len(h).to_bytes(4, 'little') + h + bytes(body), 9, mtime=0))
    return tot, old, os.path.getsize(path)

def add_face(path):
    """顔: 並びがちがう(表情の素と、目鼻の絵を持つ)。いまの中身のうしろに、寄せ先の表だけを足す"""
    h, d = load(path); a = h['at']; end = a.get('l1', len(d)); body = bytearray(d[:end]); n = h['v']; g = lambda k, t, w: np.frombuffer(d, t, n*w, a[k]).reshape(-1, w); f = np.frombuffer(d, '<u2', h['i'], a['idx']).reshape(-1, 3); tag = np.zeros((n, 4), np.int64); tag[:, 0] = g('lay', np.uint8, 1)[:, 0]; v = g('pos', '<f4', 3).astype(float); M = {k: (ix, m, o, s) for k, m, ix, o, s in h['mor']}
    def pose(**w):                        # 表情をつけたときの位置
        p = v.copy()
        for k, x in w.items():
            for q in ([k] if k in M else [k+'L', k+'R']): ix, m, o, s = M[q]; p[np.frombuffer(d, '<u2', m, ix)] += np.frombuffer(d, '<i2', m*3, o).reshape(-1, 3)*(s/32767*x)
        return p
    (m1, m2), left = reduce(v, g('nrm', 'i1', 4)[:, :3]/127, g('col', 'u1', 4)/255, tag, None, None, f, 1., FACE, [pose(blink=1.), pose(happy=1., cl=.5, ck=.4), pose(oU=1.1, oL=.95, jaw=.75), pose(blink=.5, ba=.5, bh=.6)]); i = np.arange(n)
    def put(x): off = len(body); body.extend(x.astype(np.uint16).tobytes()); body.extend(b'\0'*(-len(body) % 4)); return off
    a['l1'] = put(i-m1); a['l2'] = put(np.where(m1 == i, i-m2, 0)); t = json.dumps(h, separators=(',', ':')).encode(); t += b' '*(-len(t) % 4); old = os.path.getsize(path)
    with open(path, 'wb') as fp: fp.write(gzip.compress(len(t).to_bytes(4, 'little')+t+bytes(body), 9, mtime=0))
    return [len(f), int(left[0]), int(left[1])], old, os.path.getsize(path)

if __name__ == '__main__':
    import time
    pick = [a for a in sys.argv[1:] if not a.startswith('-')]; S = np.zeros(5, np.int64); t0 = time.time()
    for d in ('people', 'beasts', 'weapons.bin'):
        for p in sorted(glob.glob(os.path.join(ROOT, d, '*.bin') if '.' not in d else os.path.join(ROOT, d))):
            if pick and not any(q in p for q in pick): continue
            t, o, n = add_face(p) if os.path.basename(p).startswith('face_') else add(p, {'people': 1., 'beasts': 0., 'weapons.bin': .5}[d]); S += np.array([*t, o, n])
            if pick or '-v' in sys.argv: print(f'{os.path.basename(p):28} 面 {t[0]:6} → {t[1]:6} → {t[2]:6}  {o//1024}KB → {n//1024}KB')
    print(f'面 合計 {S[0]} → {S[1]} → {S[2]}  {S[3]/1e6:.2f}MB → {S[4]/1e6:.2f}MB  {time.time()-t0:.0f}秒')
