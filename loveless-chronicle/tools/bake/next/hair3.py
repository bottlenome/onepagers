# 髪の作り直し(2): 道すじを何本か並べ、その間を一枚の面でつなぐ。根元はひと続きのかたまりで、先だけが大小の山に割れる
import sys; sys.path.insert(0, '/home/user/onepagers/loveless-chronicle/tools/bake')
import hairs as H; from hairs import *
from scipy.interpolate import CubicSpline as CS
def rows(p, n, L0, m):          # 根元の m 行は、どの道すじも同じ長さで刻む(となりとずれない)。残りは先まで等分
    s = np.r_[0, np.cumsum(np.linalg.norm(np.diff(p, axis=0), axis=1))]; q = np.r_[np.linspace(0, L0, m), np.linspace(L0, s[-1], n-m+1)[1:]]; return np.stack([np.interp(q, s, p[:, k]) for k in range(3)], 1), q/s[-1], s[-1]
def sheet(h, G, n=15, m=7, L0=.100, split=.52, th=.007, groove=.55, over=.0035, tone=1., per=6, under=.80, sharp=1.0, bal=None, back=.0045, gl=.5, edge=1., wave=0., wn=1.4, wmin=0., seam=(), only=None, span=.5):
    """G: 左から右へ並べた道すじ。split: 割れはじめる所(根元0〜先1。道すじごとの並びでもよい) th: 房のふくらみ over: となりとの重なり"""
    if len(G) == 2: G = [G[0], [(('d',)+tuple((np.array(a[1:])+np.array(b[1:]))/2) if a[0] == 'd' else tuple((np.array(a)+np.array(b))/2)) for a, b in zip(*G)], G[1]]; bal = [0, 0, 0]
    N = len(G); P_ = [path(h.curve(g, 40), 160) for g in G]; R = [rows(p, n, min(L0, .5*np.linalg.norm(np.diff(p, axis=0), axis=1).sum()), m) for p in P_]; C = np.stack([r[0] for r in R]); T = np.stack([r[1] for r in R]); sp = np.broadcast_to(A(split), (N,)); s_ = np.arange(N, dtype=float); cs = CS(s_, C, axis=0, bc_type='natural') if N > 2 else None; ct = lambda x: np.stack([np.interp(x, s_, T[:, j]) for j in range(n)], -1)
    if wave:
        for i in range(N): b = unit(np.cross(unit(np.gradient(C[i], axis=0)), outward(C[i]))); C[i] = C[i]+b*(np.sin(T[i]*wn*2*np.pi+i*1.1)*wave*ss(.25, .7, T[i]))[:, None]
        cs = CS(s_, C, axis=0, bc_type='natural')
    sb = np.array([min(sp[j], sp[j+1])-.10 for j in range(N-1)]) if N > 1 else np.array([]); sb[list(seam)] = .16; sb = np.r_[.12, sb, .12]
    for i in (range(N) if only is None else only):
        b_ = (bal[i] if bal is not None else h.r(.22)); x = np.linspace(-1, 1, per+1); xs = np.clip(i+x*span, -.5*edge, N-1+.5*edge); X = cs(xs); t = T[i]; c = ss(sp[i], 1., t)**sharp*(1-wmin); tip = C[i][None]+(cs(np.clip(i+b_, 0, N-1))-C[i])[None]*ss(.4, 1, t)[None, :, None]*.6
        D = X-C[i][None]; wd = np.linalg.norm(D, axis=-1); js = int(np.argmin(np.abs(t-sp[i]*.8))); cap_ = np.maximum(wd[:, js:js+1], 1e-6); wl = np.where(np.arange(n)[None] > js, np.minimum(wd, cap_), wd); X = C[i][None]+D*(wl/np.maximum(wd, 1e-9))[..., None]          # 割れた先では、となりがどこへ流れても、房の幅をそれ以上広げない
        V = X*(1-c)[None, :, None]+tip*c[None, :, None]; o = outward(V.reshape(-1, 3)).reshape(V.shape); s0 = np.where(x < 0, sb[i], sb[i+1])[:, None]; on = np.clip((t[None]-s0)/.22, 0, 1); on = on*on*(3-2*on); lay = over*(1 if i % 2 else -1)*on; dome = th*.55*(ss(.10, .62, t)*(1-ss(.82, 1., t)*.75))[None]+th*(.45-np.abs(x)[:, None]**2.4)*on*((1-ss(.82, 1., t)*.75))[None]-groove*th*(np.abs(x)[:, None]**6)*on*(1-ss(.75, 1., t))[None]; V = V+o*(dome+lay)[..., None]
        W = np.linalg.norm(V[-1]-V[0], axis=-1); nr = n; F = V.reshape(-1, 3); f = quads(nr-1, per); nf = norms(F, f); oo = outward(F)
        if (nf*oo).sum() < 0: f = f[:, ::-1]; nf = -nf
        xb = np.array([0, per//2, per]); K = V[xb]-o[xb]*(back*np.interp(t, [0, .15, .85, 1], [.2, 1, 1, .1])*np.array([.2, 1.4, .2])[:, None])[..., None]; B = K.reshape(-1, 3); fb = quads(nr-1, 2)[:, ::-1] if (fnorm(F, quads(nr-1, per))*oo[quads(nr-1, per)[:, 0]]).sum() > 0 else quads(nr-1, 2)
        nn = np.concatenate([unit(nf*.60+oo*.40), unit(-outward(B)*.6+nfb(B, fb)*.4)]); v = np.concatenate([F, B]); ff = np.concatenate([f, fb+len(F)]); tg = np.gradient(V, axis=1); tg = unit(tg.reshape(-1, 3)); tb = tg.reshape(per+1, nr, 3)[xb].reshape(-1, 3); id = h.r(-1, 1)
        tt = np.tile(t, per+1); ax = np.repeat(np.abs(x), nr); onf = on.ravel(); q = 1-.22*ax**5*onf*(1-ss(.85, 1, tt)*.6); tn = np.concatenate([q*tone, np.full(len(B), tone*.70)]); u = np.concatenate([np.repeat(x, nr)*np.tile(W, per+1)/.036, np.repeat(x[xb], nr)*np.tile(W, 3)/.036]); fr = onf*.75; wid = np.concatenate([np.where(ax > .9, fr, 1.)*np.interp(tt, [0, .12, .7, 1], [.25, .8, .8, .35]), np.zeros(len(B))]); 
        first, last = (i == 0, i == N-1) if only is None else (True, True); k = np.repeat(x, nr); wid[:len(F)] = np.where((first & (k < -.9)) | (last & (k > .9)), .8*np.interp(tt, [0, .22, .45, .7, 1], [.0, .05, .8, .8, .35]), wid[:len(F)])
        v, ff, nn, u, tt2, tgg, wid, tn = clean(v, ff, nn, u, np.concatenate([tt, np.tile(t, 3)]), np.concatenate([tg, tb]), wid, tn)
        h.P.add(v, ff, nn, uv=np.stack([u, tt2], 1), tan=np.c_[tgg, np.full(len(v), id)], tone=np.repeat(tn[:, None]*.5, 3, 1), layer='hair', slot='hair', gloss=gl, wid=wid)
    if under:          # すぐ下に、暗い一枚をしく。割れ目からは、肌でなく奥の髪が見える
        k = under; G2 = []
        for i in range(N-1): a, b = P_[i], P_[i+1]; q = (a+b)/2; q = q-outward(q)*np.interp(np.linspace(0, 1, len(q)), [0, .2, .7, 1], [.001, .007, .011, .006])[:, None]; G2.append(q[:int(len(q)*k)])
        for q in G2: h.lock(path(q, max(n-5, 7)), 1.25*float(np.median(np.linalg.norm(C[1:, n//2]-C[:-1, n//2], axis=1))), .004, tone=tone*.92, tip=1.2, mid=.62, root=.8, q=1, r0=.3, nv=.7, gl=.2)
def nfb(v, f): return norms(v, f)
def fr(a0, am, a1, f1, l=11, d=0, f0=6): return [(a0*.6, f0, 12.5), (a0*.6+am*.15, 17, 20+d*.5), (a0*.62+am*.38, 32, 24+d), (a0*.18+am*.82, 58, 22+d), (am*.7+a1*.3, 58+(f1-58)*.55, 17.5+d), (a1, f1, l)]          # 前髪の一本: 根元の角度・中ほど・先の角度・先の f
def sd(a0, a, y, l=12, dx=-6, d=0, f0=6, k=0): return [(a0*.7, f0, 12.5), (a0*.6+a*.25, 17, 20), (a0*.45+a*.55, 34, 25+d*.7), (a, 60, 24+d), (a, 88, 19+d), ('d', a, -.038, 15+k), ('d', a+dx*.35, (y-.038)*.55, 14+k), ('d', a+dx, y, l)]          # ほほの横へ落ちる一本
def bk(a, y, l=12, da=0, d=0, f0=5, mid=None): return [(a, f0, 12.5), (a, 18, 20), (a, 36, 25+d*.7), (a, 66, 28+d), (a, 94, 24+d), ('d', a, -.045, 21+d), ('d', a+da*.3, (y-.045)*.55, (mid if mid is not None else 18)), ('d', a+da, y, l)]          # うしろの一本
def sh_(g, w): return [(('d', q[1]+w, *q[2:]) if q[0] == 'd' else (q[0]+w*min(1., q[1]/55.), *q[1:])) for q in g]
def one(h, g, w, split=.62, th=.009, **k): sheet(h, [sh_(g, -w), g, sh_(g, w)], only=[1], split=split, th=th, edge=2., under=0, **k)          # 一房だけの、幅の広い房。w: 半幅(度)
STY2 = {}
def sty(fn): STY2[fn.__name__] = fn; return fn
@sty
def swept(h):          # 主人公(男): 分け目から、大きな一房を左へ流す
    h.cap(LINE, lift=14, tone=.98, top=2)
    sheet(h, [bk(92, -.086, 20, -8), bk(118, -.104, 14, -6), bk(150, -.090, 19, -5), bk(182, -.108, 13, 3), bk(214, -.092, 19, 5), bk(242, -.104, 14, 6), bk(268, -.086, 20, 8)], split=[.74, .66, .76, .66, .76, .66, .74], th=.009)
    for a, f, l in ((150, 78, 44), (206, 92, 42), (-118, 74, 40)): one(h, [(a*.96, 30, 20), (a, 52, 27), (a+3, f, 33), (a+8, f+17, l)], 13, split=.45, th=.008)
    one(h, [(44, 7, 12), (56, 20, 21), (69, 46, 26), (75, 74, 25), ('d', 73, -.016, 19), ('d', 66, -.052, 14), ('d', 57, -.082, 10)], 15, split=.66)
    one(h, [(-36, 7, 12), (-50, 20, 21), (-64, 46, 27), (-71, 74, 26), ('d', -70, -.016, 20), ('d', -65, -.058, 14), ('d', -56, -.096, 10)], 17, split=.66)
    sheet(h, [fr(44, 64, 66, 118, 11), fr(38, 52, 50, 109, 12), fr(33, 37, 27, 114, 14, 1), fr(28, 0, -20, 113, 16, 4), fr(24, -36, -50, 118, 14, 3), fr(4, -58, -66, 122, 12, 2)], split=[.80, .88, .82, .80, .86, .80], th=.008, bal=[.1, .3, .35, .40, .3, 0])
    one(h, [(30, 8, 13), (31, 24, 24), (26, 46, 27), (13, 66, 25.5), (-3, 88, 20.5), (-12, 110, 14)], 8.5, split=.50, th=.007, bal=[0, .35, 0])
@sty
def long(h):          # 主人公(女): 大きく流した前髪に、ほほの太い房。うしろは腰まで
    h.fk = 1.1; h.cap(LINE, lift=14, tone=.98, top=2); B = []
    for i, a in enumerate((84, 108, 136, 165, 195, 224, 252, 276)): k = (a-180)/98; a2 = 180+k*66; e = (0, .035, -.02, .03, -.01, .035, -.015, 0)[i]; B.append([(a, 5, 12.5), (a, 18, 20), (a, 36, 24), (a, 66, 27), (a, 92, 23), ('d', a, -.050, 21), ('d', 180+k*88, -.115, 27), ('d', a2, -.205, 50), ('d', a2+2, -.330, 60), ('d', a2+7-(i % 3)*5, -.455+e, 60+(i % 2)*10)])
    sheet(h, B, n=18, split=[.74, .66, .76, .66, .76, .66, .76, .74], th=.011, wave=.006, wn=1.2)
    for sg in (1, -1):
        one(h, [(sg*40, 7, 12.5), (sg*52, 20, 21), (sg*62, 46, 26), (sg*68, 78, 24), ('d', sg*68, -.022, 20), ('d', sg*62, -.075, 18), ('d', sg*52, -.135, 25), ('d', sg*49, -.200, 52), ('d', sg*56, -.262, 60)], 13, split=.66, th=.010, n=17, wave=.004, wn=1.1)
        one(h, [(sg*46, 20, 18), (sg*52, 62, 21), (sg*55, 90, 16), ('d', sg*54, -.030, 12), ('d', sg*49, -.072, 12), ('d', sg*43, -.108, 12)], 5.5, split=.55, th=.005)
    sheet(h, [fr(40, 57, 60, 120, 11), fr(33, 43, 41, 110, 13, 1), fr(24, 18, 6, 114, 15, 3), fr(12, -15, -24, 109, 14, 3), fr(-4, -38, -45, 115, 13, 2), fr(-22, -56, -60, 121, 10)], split=[.82, .88, .80, .90, .84, .82], th=.007, bal=[0, .25, .42, .35, .3, 0])
    one(h, [(20, 8, 13), (17, 24, 24), (8, 46, 26.5), (-6, 68, 24), (-17, 90, 19), (-19, 111, 13.5)], 6.5, split=.5, th=.006, bal=[0, .3, 0])
@sty
def pony(h):
    c = (0, .076, -.126); h.cap(LINE, lift=12, tone=.98); tie(h, 11, c, l=18); h.knot(A(c)+A((0, .004, -.004)), .021, ax=(0, .45, -1)); C_ = A(c)
    pt = lambda x, k: [('p', *(C_+A((0, .004, -.008)))), ('p', x*.55, .108, -.178-k*.4), ('p', x, .058, -.236-k), ('p', x*1.15, -.070, -.240-k), ('p', x*.9, -.190, -.212-k), ('p', x*.5-.014, -.315+abs(x)*1.2, -.222-k*.5)]
    sheet(h, [pt(x, k) for x, k in ((.040, -.030), (.024, .002), (-.012, .012), (-.040, -.030))], n=14, m=4, L0=.05, split=[.62, .74, .66, .62], th=.012, under=0, wave=.005)
    sheet(h, [pt(x*.8, k-.034) for x, k in ((-.040, 0), (-.012, -.016), (.012, -.016), (.040, 0))], n=12, m=4, L0=.05, split=.6, th=.006, under=0, tone=.86)
    for sg, y in ((1, -.122), (-1, -.134)): one(h, [(sg*40, 8, 13), (sg*52, 26, 22), (sg*62, 52, 24), (sg*68, 80, 20), ('d', sg*67, -.024, 14), ('d', sg*60, -.066, 11), ('d', sg*57, y*.86, 13), ('d', sg*61, y, 17)], 9.5, split=.60, th=.008)
    sheet(h, [fr(-38, -58, -61, 120, 10), fr(-30, -43, -42, 110, 13, 1), fr(-22, -17, -4, 114, 15, 3), fr(-11, 14, 24, 109, 14, 3), fr(4, 38, 46, 115, 13, 2), fr(22, 56, 60, 121, 10)][::-1], split=[.82, .84, .90, .80, .88, .82], th=.007, bal=[0, -.3, -.35, -.42, -.25, 0])
    one(h, [(-19, 8, 13), (-16, 24, 24), (-7, 46, 26.5), (7, 68, 24), (18, 90, 19), (20, 111, 13.5)], 6.5, split=.5, th=.006, bal=[0, -.3, 0]); ahoge(h, 10, .8)
@sty
def wolf(h):          # 段のある、えり足の長い髪。先は外へはねる
    h.cap(LINE, lift=14, tone=.98, top=2)
    sheet(h, [[(a, 12, 9), (a, 58, 18), (a, 92, 13), ('d', a, -.060, 11), ('d', a+q*.5, -.118, 13), ('d', a+q, y, l)] for a, y, q, l in ((108, -.172, 8, 34), (140, -.200, 6, 24), (180, -.186, 3, 34), (220, -.202, -6, 24), (252, -.172, -8, 34))], n=15, split=[.66, .58, .68, .58, .66], th=.010, under=0)
    sheet(h, [bk(88, -.066, 32, 9), bk(116, -.080, 34, 7, 3), bk(150, -.060, 26, 5, 5), bk(186, -.084, 36, 4, 4), bk(220, -.062, 26, -6, 5), bk(248, -.080, 34, -7, 3), bk(272, -.064, 32, -9)], split=[.62, .56, .68, .56, .68, .56, .62], th=.011)
    one(h, [(44, 7, 12), (54, 20, 21), (66, 46, 27), (74, 76, 27), ('d', 74, -.018, 21), ('d', 68, -.060, 14), ('d', 60, -.098, 13), ('d', 64, -.122, 20)], 15, split=.62)
    one(h, [(-44, 7, 12), (-54, 20, 21), (-66, 46, 27), (-74, 76, 27), ('d', -74, -.018, 21), ('d', -68, -.054, 14), ('d', -61, -.086, 14), ('d', -66, -.108, 21)], 15, split=.62)
    sheet(h, [fr(40, 57, 60, 121, 11), fr(32, 42, 38, 109, 14, 2), fr(20, 15, 4, 117, 17, 4), fr(8, -20, -33, 111, 15, 3), fr(-10, -44, -52, 117, 13, 2), fr(-30, -60, -63, 122, 11)], split=[.80, .88, .80, .87, .82, .80], th=.009, bal=[0, .3, .42, .35, .3, 0])
    one(h, [(24, 8, 13), (25, 24, 25), (22, 46, 28), (15, 68, 27), (12, 90, 22), (18, 112, 16)], 6.5, split=.46, th=.007, bal=[0, -.2, 0])
    for a, f, l in ((128, 66, 46), (-140, 72, 47)): one(h, [(a*.96, 26, 22), (a, 46, 29), (a+3, f, 36), (a+7, f+16, l)], 13, split=.42, th=.008)
@sty
def mane(h):          # シオン: 腰までの荒れた銀髪。前は左右へ大きく分けて流す
    h.fk = 1.0; h.cap(LINE, lift=14, tone=.98, top=2); B = []
    for i, a in enumerate((86, 112, 144, 180, 216, 248, 274)): k = (a-180)/96; a2 = 180+k*66; e = (0, .05, -.02, .05, -.02, .04, 0)[i]; w = (6, -4, 7, -5, 6, -6, 4)[i]; B.append([(a, 5, 12.5), (a, 18, 21), (a, 40, 28), (a, 80, 30), ('d', a, -.045, 25), ('d', 180+k*86, -.110, 29), ('d', a2, -.210, 52), ('d', a2+w, -.335+e*.4, 64), ('d', a2+w*2, -.455+e, 84+(i % 2)*10)])
    sheet(h, B, n=18, split=[.68, .60, .74, .60, .74, .60, .68], th=.013, wave=.008, wn=1.4)
    for sg in (1, -1): one(h, [(sg*42, 7, 12.5), (sg*52, 20, 22), (sg*60, 46, 27), (sg*66, 80, 23), ('d', sg*65, -.026, 16), ('d', sg*59, -.074, 11), ('d', sg*54, -.118, 9), ('d', sg*50, -.152, 8)], 12, split=.60, th=.009, n=16)          # 立ちえりの内側に収める
    sheet(h, [fr(40, 57, 62, 122, 11), fr(33, 41, 44, 110, 14, 2), fr(26, 19, 13, 115, 16, 4), fr(17, -9, -22, 112, 16, 4), fr(4, -36, -46, 116, 14, 3), fr(-20, -56, -62, 123, 11)], split=[.80, .87, .84, .80, .86, .80], th=.009, bal=[0, -.2, -.25, .42, .3, 0])
    one(h, [(22, 8, 13), (19, 24, 25), (10, 46, 28), (-2, 68, 27), (-9, 90, 21.5), (-8, 113, 14.5)], 6.5, split=.46, th=.007, bal=[0, .25, 0])
if __name__ == '__main__':
    import time; H.OUT = '/tmp/claude-0/s/007426715279/scratchpad/fc/m/people'; H.STY.update(STY2)
    for n in sys.argv[1:]: t = time.time(); m = bake(n); print(n, '面', len(m['f']), f'{save(n, m)//1024}KB', f'{time.time()-t:.1f}s', flush=True)
