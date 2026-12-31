# 髪の面(3): 道すじの間を一枚の曲面にして、それを「束(大)」と「毛先(小)」の二段で切り分ける。束はまるくふくらみ、毛先は長さと向きがばらばら
import sys; sys.path.insert(0, '/home/user/onepagers/loveless-chronicle/tools/bake')
import hairs as H; from hairs import *
from scipy.interpolate import CubicSpline as CS
ORIG = H.Hair
def mid2(G): return [G[0], [(('d',)+tuple((np.array(a[1:])+np.array(b[1:]))/2) if a[0] == 'd' else ('p',)+tuple((np.array(a[1:])+np.array(b[1:]))/2) if a[0] == 'p' else tuple((np.array(a)+np.array(b))/2)) for a, b in zip(*G)], G[1]] if len(G) == 2 else G
class Surf:          # s: 横(0〜N-1) t: 根元0〜先1
    def __init__(q, h, G, m=60, wave=0., wn=1.3):
        G = mid2(G); q.N = len(G); q.m = m; P = []
        for g in G: p = path(h.curve(g, 48), 200); P.append(p)
        L = np.array([np.linalg.norm(np.diff(p, axis=0), axis=1).sum() for p in P]); q.L = L; q.t = np.linspace(0, 1, m); C = []
        for p in P:          # 根元は同じ長さで刻む(となりとずれない)
            s = np.r_[0, np.cumsum(np.linalg.norm(np.diff(p, axis=0), axis=1))]; l = s[-1]; L0 = min(.085, .5*L.min()); w = np.where(q.t < .5, q.t/.5*L0, L0+(q.t-.5)/.5*(l-L0)); e = ss(.25, .75, q.t); w = w*(1-0*e); C.append(np.stack([np.interp(w, s, p[:, k]) for k in range(3)], 1))
        C = np.stack(C)
        if wave:
            for i in range(q.N): b = unit(np.cross(unit(np.gradient(C[i], axis=0)), outward(C[i]))); C[i] = C[i]+b*(np.sin(q.t*wn*2*np.pi+i*.9)*wave*ss(.35, .8, q.t))[:, None]
        q.C = C; q.cs = CS(np.arange(q.N), C, axis=0, bc_type='natural') if q.N > 2 else None; q.wd = np.median(np.linalg.norm(np.diff(C, axis=0), axis=-1)[:, m//4:m*3//4], axis=1); q.U = np.r_[0, np.cumsum(q.wd)]
    def at(q, s, t):          # s, t は同じ形の表
        s, t = np.broadcast_arrays(A(s), A(t)); shp = s.shape; s1 = s.ravel(); t1 = np.clip(t.ravel(), 0, 1)*(q.m-1); i = np.clip(t1.astype(int), 0, q.m-2); f = (t1-i)[:, None]; us, inv = np.unique(np.round(s1, 5), return_inverse=True); X = q.cs(np.clip(us, -.75, q.N-.25)); return (X[inv, i]*(1-f)+X[inv, i+1]*f).reshape(shp+(3,))
    def u(q, s): return np.interp(np.clip(s, 0, q.N-1), np.arange(q.N), q.U)+(np.minimum(s, 0)*q.wd[0]+np.maximum(s-q.N+1, 0)*q.wd[-1])
def cut(h, S, clumps, n=14, per=4, th=.008, lay=.0030, tone=1., in_=0., split=.55, sub=.72, gl=.5, line=1., sharp=1.25, back=.0042, valley=.30, curl=0., out=0., edge=True, root=.02, tw=.7, on0=.10):
    """clumps: [(左s, 右s, 毛先の並び or 数, {上書き})…] 毛先: (幅の割合, 先の向き(束の中 -1〜1), 長さ)。split: 束どうしが離れだす所 sub: 毛先どうしが離れだす所 in_: 内側へ沈める(m)"""
    K = len(clumps); sp_ = [float(c[3].get('split', split)) if len(c) > 3 else split for c in clumps]
    for k, c in enumerate(clumps):
        a, b, T_ = c[:3]; o_ = c[3] if len(c) > 3 else {}; id = h.r(-1, 1); wv = (b-a); cx = (a+b)/2; lk = lay*(o_.get('z', 1 if k % 2 else -1)); th_ = th*o_.get('th', 1.); tn_ = tone*o_.get('tone', 1.+h.r(.03)); sb_ = o_.get('sub', sub); cu = o_.get('curl', curl*(1 if h.r() > 0 else -1)); ou = o_.get('out', out)
        if isinstance(T_, int): T_ = rnd(h, T_)
        W = np.cumsum([0]+[q[0] for q in T_]); W = W/W[-1]
        for j, (w_, dir_, ln) in enumerate(T_):
            s0, s1 = a+wv*W[j], a+wv*W[j+1]; sc = (s0+s1)/2; x = np.linspace(-1, 1, per+1); tau = np.linspace(root, 1, n); t = tau*ln
            tl = 1. if j == 0 else 0.; tr = 1. if j == len(T_)-1 else 0.          # 束のふちか
            sL = (sp_[k] if tl else sb_)*ln; sR = (sp_[k] if tr else sb_)*ln
            if tl and a <= .001-.5 and edge: sL = .30
            if tr and b >= S.N-1+.5-.001 and edge: sR = .30
            def tp(s): q = np.clip((t-s)/(ln-s), 0, 1); return q**sharp*(1-.0*q)          # 片側ずつ、離れだす所から先へ細る
            cL, cR = tp(sL), tp(sR); tip = cx+wv*.5*dir_*tw+(sc-cx)*(1-tw*.35); bend = ss(min(sL, sR)/max(ln, 1e-6), 1., tau)
            mid = sc+(tip-sc)*bend**1.35; hw = (s1-s0)/2; S_ = np.where(x[:, None] < 0, mid[None]+x[:, None]*hw*(1-cL)[None], mid[None]+x[:, None]*hw*(1-cR)[None])          # 中心線と、左右の幅
            V = S.at(S_, np.broadcast_to(t, S_.shape)); o = outward(V.reshape(-1, 3)).reshape(V.shape)
            # 先が広がりすぎない: 幅を、離れだす所の幅でおさえる
            cen = S.at(mid, t); D = V-cen[None]; wd = np.linalg.norm(D, axis=-1); js = int(np.argmin(np.abs(t-min(sL, sR)))); cap_ = wd[:, js:js+1]*1.02+1e-6; lim = np.where(np.arange(n)[None] > js, np.minimum(wd, cap_), wd); V = cen[None]+D*(lim/np.maximum(wd, 1e-9))[..., None]
            xc = np.clip((sc+(x[:, None]*hw)-cx)/(wv/2), -1, 1); on = ss(on0, on0+.28, tau)[None]; end = (1-ss(.70, 1., tau))[None]; onk = ss(max(sL if tl else sR, .2)*.35, max(sp_[k], .2)*ln, t)[None]
            dome = th_*(1-np.abs(xc)**2.2)*on*end+th_*.35*(1-np.abs(x[:, None])**2.2)*ss(sb_*ln-.12, sb_*ln+.12, t)[None]*end-.55*th_*(np.abs(xc)**8)*on*end+lk*on*end-in_*ss(0, .2, tau)[None]+(h.r(.0012)+(.0012 if dir_ > 0 else -.0002))*ss(sb_*ln-.1, sb_*ln+.1, t)[None]*end+ou*ss(.55, 1., tau)[None]**1.6
            tgv = np.gradient(V, axis=1); bi = unit(np.cross(unit(tgv.reshape(-1, 3)), o.reshape(-1, 3))).reshape(V.shape); V = V+o*dome[..., None]+bi*(cu*np.sin(ss(.45, 1., tau)*np.pi)*.6-0*tau)[None, :, None]; Vm = V.copy(); Vm[:, 1:-1] = V[:, 1:-1]*.5+(V[:, :-2]+V[:, 2:])*.25; V = Vm
            nr = n; F = V.reshape(-1, 3); f = quads(nr-1, per); nf = norms(F, f); oo = outward(F)
            if (nf*oo).sum() < 0: f = f[:, ::-1]; nf = -nf
            xb = np.array([0, per//2, per]); Kb = V[xb]-o[xb]*(back*np.interp(tau, [0, .15, .8, 1], [.2, 1, 1, .1])*np.array([.15, 1.3, .15])[:, None])[..., None]; B = Kb.reshape(-1, 3); fb = quads(nr-1, 2); nb = norms(B, fb)
            if (nb*outward(B)).sum() > 0: fb = fb[:, ::-1]; nb = -nb
            nn = np.concatenate([unit(nf*.62+oo*.38), unit(-outward(B)*.6+nb*.4)]); v = np.concatenate([F, B]); ff = np.concatenate([f, fb+len(F)]); tg = unit(np.gradient(V, axis=1).reshape(-1, 3)); tb = tg.reshape(per+1, nr, 3)[xb].reshape(-1, 3)
            tt = np.tile(tau, per+1); q = 1-valley*(np.abs(xc)**4*np.broadcast_to(on, V.shape[:2])*(1-ss(.80, 1., tau)[None]*.7)).ravel()-.10*(np.abs(x[:, None])**4*ss(sb_*ln-.05, sb_*ln+.15, t)[None]).ravel(); tn = np.concatenate([q*tn_, np.full(len(B), tn_*.62)])
            uu = S.u((sc+x*hw))/.018; u = np.concatenate([np.repeat(uu, nr), np.repeat(uu[xb], nr)])*1.
            wL = np.interp(t, [0, max(sL-.14, .001), sL+.02, ln*.93, ln], [0, .0 if not tl else .12, .7, .5, .0]) if True else 0; wR = np.interp(t, [0, max(sR-.14, .001), sR+.02, ln*.93, ln], [0, .0 if not tr else .12, .7, .5, .0]); wm = np.interp(tau, [0, .5, .8, 1], [.3, .8, .7, .0])
            wid = np.concatenate([np.where(x[:, None] < -.9, wL[None], np.where(x[:, None] > .9, wR[None], wm[None])).ravel()*line, np.zeros(len(B))])
            v, ff, nn, u, tt2, tgg, wid, tn = clean(v, ff, nn, u, np.concatenate([tt, np.tile(tau, 3)]), np.concatenate([tg, tb]), wid, tn)
            h.P.add(v, ff, nn, uv=np.stack([u, tt2], 1), tan=np.c_[tgg, np.full(len(v), id)], tone=np.repeat(tn[:, None]*.5, 3, 1), layer='hair', slot='hair', gloss=gl, wid=wid)
def rnd(h, m):          # 毛先の並び: 一本だけ太く長く、ほかは細く短い
    b = int(h.g.integers(0, m)); return [((1.5+h.r(.2)) if j == b else (.62+h.r(.22)), (2*(j+.5)/m-1)*.75+h.r(.22), (1. if j == b else .86+h.r(.07))) for j in range(m)]
def even(N, k, h=None, j=.25, m=(2, 3), e=.5):          # 束を k 個、幅をばらして並べる
    w = np.array([1+(h.r(j) if h else 0) for _ in range(k)]); c = -e+np.r_[0, np.cumsum(w)/w.sum()]*(N-1+2*e); return [(c[i], c[i+1], int(h.g.integers(m[0], m[1]+1)) if h else m[0]) for i in range(k)]
