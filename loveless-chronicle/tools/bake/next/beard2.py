# 髭の作り直し: 毛束を並べず、大きなひとかたまりで作る。下のふちだけを大小の山に割る
import sys; import hair2; import hairs as H; from hairs import *; import faces, proto
hf0 = H.headof; H.headof = lambda k: faces.headof(k) if k in faces.TYPES else hf0(k)
KT = ([0, 9, 13, 17, 25, 36, 50, 62, 72, 80], [.83, .815, .74, .63, .585, .545, .44, .27, .08, -.06])          # 髭の上のふち(k: 目0〜あご先1)。口のまわりは空ける
def yk(k): P = H.headof(HD[-1]).P; return P['ey']-np.asarray(k, float)*P['U']
def lockset(edges, seed):          # 山の境目(角度)と、山ごとの長さの差
    g = np.random.default_rng(seed); e = A(edges); return e, g.uniform(-1, 1, len(e)-1), g.uniform(.35, .65, len(e)-1)
def mass(h, edges, low, thick, amp=.012, top=None, tipin=.0, am=None, seed=5, nr=11, per=6, hang=1., groove=.45, tone=1.):
    e, dl, mid = lockset(edges, seed); a = np.concatenate([np.linspace(e[i], e[i+1], per, endpoint=False) for i in range(len(e)-1)]+[[e[-1]]]); i = np.clip(np.searchsorted(e, a, 'right')-1, 0, len(e)-2); u = (a-e[i])/(e[i+1]-e[i]); m = mid[i]; q = np.where(u < m, 1-u/m, (u-m)/(1-m))          # q: 山の先で 0、境目で 1
    kt = np.interp(np.abs(a), *KT) if top is None else top(np.abs(a)); P = H.headof(HD[-1]).P; ye = yk(1.); wd = (e[i+1]-e[i])/14.; y0 = yk(kt); lo = low(np.abs(a)); y1 = lo+dl[i]*amp*.45+amp*wd*q**1.25; y1 = np.minimum(y1, y0-.004); t = np.linspace(0, 1, nr)**.9
    y = y0[:, None]*(1-t)+y1[:, None]*t; aa = np.repeat(a[:, None], nr, 1); th = thick(np.abs(a))[:, None]; pr = np.interp(t, [0, .10, .35, .62, .85, 1.], [-.12, .42, .86, 1., .72, .0]); g = 1-groove*(q[:, None]**3)*np.clip((t-.12)/.4, 0, 1); yj = yk(np.interp(np.abs(a), [0, 20, 40, 60, 80], [.985, .93, .80, .60, .3]))[:, None]
    def pos(l):          # あごより下は、あごのふちの丸みのまま下ろし、先へ向かってまん中へ寄せる
        yy = np.maximum(y, yj); p = sf(aa, yy, l); d = np.maximum(yj-y, 0); s_ = d/np.maximum((yj-y1[:, None]), 1e-4)*(d > 0); c = A((0, 0, AXZ+.052)); hz = p-c*A((1, 0, 1)); p = p.copy(); p[..., 0] = p[..., 0]*(1-tipin*s_**1.2); p[..., 2] = AXZ+(p[..., 2]-AXZ)*(1-.10*s_*hang)+.010*np.sin(s_*np.pi*.8)*hang*(np.cos(np.radians(aa))); p[..., 1] = y; return p
    F = pos(th*pr*g*1000); B = pos(np.maximum(th*pr*g*1000-np.interp(t, [0, .3, .6, 1], [.5, 4, 9, 0.])*np.clip(th*1000/10, .5, 2.2), -3.)); n = len(a)
    vf = F.reshape(-1, 3); f = quads(nr-1, n-1); nf = norms(vf, f); 
    if (nf*(vf*A((1, .3, 1))-A((0, -.03, AXZ)))).sum() < 0: f = f[:, ::-1]; nf = -nf
    v = np.concatenate([vf, B.reshape(-1, 3)]); fb = f[:, ::-1]+len(vf); k = np.arange(n-1); rim = []
    for j0 in (0, n-1): j = np.arange(nr-1); x, y_ = j0*nr+j, j0*nr+j+1; rim += [np.stack([x, y_, x+n*nr], 1), np.stack([y_, y_+n*nr, x+n*nr], 1)]
    f = np.concatenate([f, fb]+[np.concatenate([r, r[:, ::-1]]) for r in rim]); o = outward(v)*A((1, .2, 1)); nn = np.concatenate([unit(nf*.72+unit(o[:len(vf)])*.28), -unit(nf*.4+A((0, 1., 0))*.6)])
    s_ = np.gradient(F, axis=1).reshape(-1, 3); tn = np.repeat((1-.16*q**4*1.)[:, None], nr, 1)*np.interp(t, [0, .25, 1], [.88, 1, 1])[None]*tone; tn = np.concatenate([tn.ravel(), tn.ravel()*.62]); wid = np.interp(t, [0, .12, .4, 1], [.0, .15, .55, .75])
    h.P.add(v, f, nn, uv=np.tile(np.stack([aa/9., np.broadcast_to(t*.8+.1, aa.shape)], -1).reshape(-1, 2), (2, 1)), tan=np.tile(np.c_[unit(s_), np.zeros(len(vf))], (2, 1)), tone=np.repeat(tn[:, None]*.5, 3, 1), layer='hair', slot='hair', gloss=.1, wid=np.tile(wid, 2*n))
def stache(h, w=.020, a1=21, k1=.80, th=.0075, sub=1, tip=1.05, curl=0.):          # 口髭: 左右一つずつの、先の細い大きな形
    km = H.headof(HD[-1]).P['mouth']; km = (H.headof(HD[-1]).P['ey']-km['y'])/H.headof(HD[-1]).P['U']; Y = lambda k: float(yk(k))
    for sg in (1, -1):
        h.lock([('s', sg*.6, Y(km-.135), 2.0), ('s', sg*5, Y(km-.115), 6.5), ('s', sg*11, Y(km-.055), 7), ('s', sg*(a1-5), Y((km+k1)/2-.02), 6), ('s', sg*a1, Y(k1)+curl, 4.5)], w, th, n=14, root=.52, mid=.36, tip=tip, nv=.75, bend=.25, r0=.7, gl=.1)
        if sub: h.lock([('s', sg*1.2, Y(km-.10), 1.5), ('s', sg*6, Y(km-.075), 4.5), ('s', sg*11, Y(km-.005), 5), ('s', sg*(a1-7), Y((km+k1)/2+.02), 3.5)], w*.72, th*.7, n=10, root=.5, mid=.4, tip=1.05, nv=.75, bend=.25, r0=.7, gl=.1)
B2 = {}
def b2(fn): B2[fn.__name__] = fn; return fn
ip = lambda xs, ys: (lambda a: np.interp(a, xs, ys))
sym = lambda *p: sorted({-x for x in p} | set(p))
@b2
def full(h):          # あごをおおう、短くととのえた髭
    mass(h, sym(6, 19, 30, 44, 56, 69, 80), lambda a: yk(np.interp(a, [0, 12, 25, 40, 55, 68, 80], [1.36, 1.33, 1.24, 1.09, .86, .56, .20])), ip([0, 30, 55, 70, 80], [.015, .013, .010, .007, .004]), amp=.015, seed=8, tipin=.16); stache(h, .019, 21, .80)
@b2
def lng(h):          # 胸までの長い髭。左右から先へ集まる大きな形
    mass(h, sym(5, 17, 29, 43, 57, 70, 80), lambda a: yk(np.interp(a, [0, 8, 18, 30, 42, 55, 68, 80], [2.95, 2.80, 2.45, 2.02, 1.62, 1.16, .66, .22])), ip([0, 30, 55, 70, 80], [.024, .019, .013, .008, .004]), amp=.040, seed=4, tipin=.42, nr=16, hang=1.4); stache(h, .021, 22, 1.02, .009)
@b2
def goat(h):          # 口髭と、あごの先だけの髭
    KT0 = ip([0, 7, 12, 17, 20], [.845, .84, .86, .92, .96]); mass(h, [-19, -11.5, -3.5, 5.5, 12.5, 19], lambda a: yk(np.interp(a, [0, 8, 14, 19], [1.46, 1.36, 1.19, 1.05])), ip([0, 12, 19], [.012, .010, .005]), amp=.014, top=KT0, seed=3, tipin=.52, per=7); stache(h, .015, 19, .775, .006, sub=0, curl=.0015)
@b2
def must(h): stache(h, .024, 24, .80, .010)          # 太い口髭だけ
if __name__ == '__main__':
    import time; OUT = '/tmp/claude-0/s/007426715279/scratchpad/fc/m/people'
    for s in sys.argv[1:]: k, face = s.split(':'); t = time.time(); h = Hair(seed=9, soft=True); HD.append(face); B2[k](h); m = h.bake('A'); HD.pop(); m['v'] = m['v']-body('A').H.astype(np.float32); m['meta']['local'] = 1; n = f'beard_{k}_{face}'; print(n, '面', len(m['f']), f"{write_bin(os.path.join(OUT, n+'.bin'), {n: m}, {})//1024}KB", f'{time.time()-t:.1f}s', flush=True)
