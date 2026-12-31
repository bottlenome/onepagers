"""小道具: 宝箱・鉱石・道標の石・卵・灯・人形・瓶・郵便袋・18種の花。地面が y=0、上が +y"""
import os, sys
from weapons import *
WP.clear(); LEAF, CRY, STN, CLO = 2, 14, 0, 14
R = np.random.default_rng(7)
def unit(v): v = A3(v); return v/max(np.linalg.norm(v), 1e-9)
def petal(w, c, d, up, L, wd, slot='main', lift=.3, curl=0., tip=.35, tone=.5, em=0., n=5, base=.25, notch=0., cup=.0, col=None, fold=.12):
    """c から d の向きへのびる花びら。lift=立ち上がり curl=先の反り tip=先の細さ cup=両端の持ち上がり"""
    c = A3(c); d = unit(d); up = unit(up); s = unit(np.cross(up, d)); up = unit(np.cross(d, s)); P = []
    for i in range(n+1):
        t = i/n; a = lift - curl*t; w0 = wd*(base+(1-base)*np.sin(np.pi*min(1, t*.62+.12)))*(1 if t < .72 else np.sqrt(max(0, 1-((t-.72)/.28)**2*(1-tip)))); y = L*(np.sin(lift)*t - curl*.5*t*t); x = L*t*np.cos(lift*.8)
        m = c+d*x+up*y; P.append([m-s*w0+up*(cup*w0), m+up*(-fold*w0), m+s*w0+up*(cup*w0)])
    if notch: P[-1][1] = P[-1][1]-d*L*notch
    V = []
    for A, B in zip(P[:-1], P[1:]):
        for i in (0, 1): V += [A[i], B[i], B[i+1], A[i], B[i+1], A[i+1]]
    V = A3(V); o = up*.0008; T = V.reshape(-1, 3, 3); w.tri(V+o, slot, PAP, tone, .15, em, col); w.tri(T[:, ::-1].reshape(-1, 3)-o, slot, PAP, tone*.86, .15, em*.7, col)
def stem(w, pts, r=.006, slot='sub', tone=.42, seg=5):
    pts = A3(pts); V = []
    for a, b, ra, rb in zip(pts[:-1], pts[1:], np.linspace(r, r*.7, len(pts))[:-1], np.linspace(r, r*.7, len(pts))[1:]):
        t = unit(b-a); x = unit(np.cross(t, [.3, .1, .9])); y = np.cross(t, x)
        for i in range(seg):
            p, q = 2*np.pi*i/seg, 2*np.pi*(i+1)/seg; f = lambda c, k, g: c+(x*np.cos(g)+y*np.sin(g))*k; A, B, C, D_ = f(a, ra, p), f(a, ra, q), f(b, rb, p), f(b, rb, q); V += [A, B, C, B, D_, C]
    w.tri(V, slot, NON, tone, .1)
def disc(w, c, up, r, h, slot='trim', tone=.5, em=0., seg=9, col=None):
    c = A3(c); up = unit(up); x = unit(np.cross(up, [.31, .2, .93])); y = np.cross(up, x); V = []; q = [(1, 0), (.82, .55), (.4, .92), (0, 1)]
    for (ra, ha), (rb, hb) in zip(q[:-1], q[1:]):
        for i in range(seg):
            p, g = 2*np.pi*i/seg, 2*np.pi*(i+1)/seg; f = lambda k, z, a: c+(x*np.cos(a)+y*np.sin(a))*r*k+up*h*z; A, B, C, D_ = f(ra, ha, p), f(ra, ha, g), f(rb, hb, p), f(rb, hb, g); V += [A, B, D_] + ([A, D_, C] if rb > 0 else [])
    w.tri(V, slot, NON, tone, .1, em, col)
def leaves(w, n, L, wd, y=0., lift=.7, curl=.9, r0=0., tone=.45, tip=.05, slot='sub', a0=0.):
    for i in range(n): a = a0+2*np.pi*i/n+R.uniform(-.25, .25); d = A3((np.sin(a), 0, np.cos(a))); petal(w, d*r0+A3((0, y, 0)), d, (0, 1, 0), L*R.uniform(.8, 1.1), wd, slot, lift, curl, tip, tone, n=4, fold=.35)
def bloom(w, c, up, cnt, L, wd, a0=0., slot='main', **k):
    up = unit(up); x = unit(np.cross(up, [.31, .2, .93])); y = np.cross(up, x)
    for i in range(cnt): a = a0+2*np.pi*i/cnt; petal(w, c, x*np.cos(a)+y*np.sin(a), up, L*R.uniform(.95, 1.05), wd, slot, **k)
def ring(n, r, y, jit=0.): return [A3((np.sin(a)*r, y, np.cos(a)*r))+R.uniform(-1, 1, 3)*jit for a in 2*np.pi*(np.arange(n)+R.uniform(-.2, .2, n))/n]
FL = lambda name, main, trim='#f0c84a', sub='#6f9a58', **k: wp('fl_'+name, dict(main=main, trim=trim, sub=sub, **k), kind='flower')

@FL('lilac', '#b996e4', '#e6d6fa')
def _(w):
    stem(w, [(0, 0, 0), (.01, .16, 0), (0, .34, .01), (0, .52, 0)], .009); leaves(w, 5, .15, .045, .12, .5, 1.1)
    for i in range(46): t = i/46; y = .20+.34*t; r = .115*np.sqrt(1-t)*(.75+.25*np.sin(i*2.4)); a = i*2.399; d = A3((np.cos(a), .45, np.sin(a))); bloom(w, A3((np.cos(a)*r, y, np.sin(a)*r)), d, 4, .024, .009, i, lift=.15, curl=.3, n=2, tone=.42+.16*R.random(), base=.5)
@FL('clover', '#f6f3ea', '#e9b7c4')
def _(w):
    for q, (x, z, h) in enumerate([(0, 0, .30), (.09, .05, .22), (-.07, .06, .25)]):
        stem(w, [(x*.3, 0, z*.3), (x*.8, h*.5, z*.8), (x, h, z)], .0045); c = A3((x, h+.015, z))
        for i in range(34): t = (i+.5)/34; y = 1-2*t*.86; r = np.sqrt(max(0, 1-y*y)); a = i*2.399; d = A3((np.cos(a)*r, y, np.sin(a)*r)); petal(w, c+d*.012, d, (0, 1, 0) if abs(y) < .9 else (1, 0, 0), .030, .0075, lift=.2, curl=-.3, n=2, tone=.48+.1*(y > 0), col=None if y > -.3 else '#efc6cf')
    for c in ring(7, .10, .09, .02): stem(w, [(0, 0, 0), c*A3((.7, .8, .7)), c], .003); bloom(w, c, (c[0]*2, 1, c[2]*2), 3, .040, .021, slot='sub', lift=.12, curl=.1, tip=.9, notch=.12, n=3, tone=.5)
@FL('dandelion', '#f5cd38', '#e8a828')
def _(w):
    leaves(w, 9, .17, .020, .01, .35, .6, tip=.02)
    for x, z, h in [(0, 0, .28), (.08, -.04, .20)]:
        stem(w, [(x*.2, 0, z*.2), (x*.7, h*.5, z*.7), (x, h, z)], .006, tone=.5); c = A3((x, h, z)); up = unit((x*2, 1, z*2))
        for k, (n, L, l) in enumerate([(20, .062, .05), (18, .052, .45), (14, .040, .85), (9, .026, 1.2)]): bloom(w, c+up*.004*k, up, n, L, .0075, k*.3, lift=l, curl=.2, tip=.5, n=2, tone=.5+.05*k)
@FL('poppy', '#e85a40', '#2f2a2a', '#7f9a6a')
def _(w):
    leaves(w, 7, .16, .018, .01, .8, 1.1)
    for x, z, h in [(0, 0, .40), (.10, .06, .29), (-.09, .02, .24)]: stem(w, [(x*.1, 0, z*.1), (x*.5, h*.55, z*.6), (x, h, z)], .0042); up = unit((x*1.4, 1, z*1.4+.25)); c = A3((x, h, z)); bloom(w, c, up, 2, .068, .058, .2, lift=.75, curl=-.25, tip=.95, cup=.25, tone=.46); bloom(w, c, up, 2, .062, .052, 1.77, lift=.95, curl=-.2, tip=.95, cup=.3, tone=.56); disc(w, c+up*.006, up, .014, .018, 'trim')
@FL('forget', '#79b2f0', '#f6d85a', '#7aa362')
def _(w):
    leaves(w, 8, .13, .017, .02, .7, 1.)
    for x, z, h in [(0, 0, .30), (.09, .03, .25), (-.07, .06, .27), (.0, -.09, .23)]:
        stem(w, [(x*.1, 0, z*.1), (x*.6, h*.6, z*.6), (x, h, z)], .0035)
        for q in ring(5, .034, h, .012): c = q+A3((x, 0, z)); up = unit((q[0]*9+x, 1, q[2]*9+z)); bloom(w, c, up, 5, .021, .0125, R.random()*6, lift=.12, curl=.0, tip=.9, base=.5, n=3, tone=.5); disc(w, c, up, .0055, .004, 'trim', em=.15, seg=6)
@FL('bellflower', '#6f66d6', '#e9e4ff')
def _(w):
    leaves(w, 6, .11, .018, .08, .8, .8)
    for x, z, h in [(0, 0, .42), (.10, .03, .32), (-.08, .05, .28)]: stem(w, [(x*.1, 0, z*.1), (x*.5, h*.6, z*.5), (x, h, z)], .005); up = unit((x*2, 1, z*2+.35)); c = A3((x, h, z)); bloom(w, c, up, 5, .082, .036, lift=.55, curl=.45, tip=.02, base=.7, tone=.5, cup=.1); bloom(w, c+up*.004, up, 5, .022, .003, .6, 'trim', lift=1.1, curl=0, n=2)
@FL('hamayu', '#faf6f0', '#e8c65a', '#5f9468')
def _(w):
    leaves(w, 9, .30, .032, .0, .85, 1.3); stem(w, [(0, 0, 0), (.01, .22, 0), (0, .46, 0)], .013, tone=.5)
    for i in range(9): a = i*2.399; d = A3((np.cos(a)*.8, .75-.06*i, np.sin(a)*.8)); c = A3((0, .46, 0))+unit(d)*.055; stem(w, [(0, .455, 0), c], .004); bloom(w, c, d, 6, .105, .0075, i, lift=.5, curl=1.5, tip=.1, n=5, tone=.52); bloom(w, c, d, 4, .052, .002, i+.4, 'trim', lift=.9, curl=.2, n=2)
@FL('sunflower', '#f7b92e', '#6a4326', '#6a9650')
def _(w):
    stem(w, [(0, 0, 0), (.02, .30, 0), (.0, .60, .01), (0, .74, .04)], .013); c = A3((0, .75, .055)); up = unit((0, .35, 1))
    for i, y in enumerate([.16, .28, .40, .50]): a = i*2.1; petal(w, (0, y, 0), (np.cos(a), .2, np.sin(a)), (0, 1, 0), .19, .062, 'sub', .45, 1., .05, .45, n=5, fold=.3)
    bloom(w, c, up, 15, .125, .021, lift=.1, curl=.25, tip=.05, tone=.48); bloom(w, c+up*.004, up, 14, .108, .019, .2, lift=.35, curl=.25, tip=.05, tone=.56); disc(w, c, up, .066, .022, 'trim', .45, seg=16); disc(w, c+up*.012, up, .036, .014, 'trim', .72, seg=12)
@FL('gentian', '#4d64d8', '#dfe6ff', '#5d8a60')
def _(w):
    for x, z, h in [(0, 0, .36), (.08, .02, .29), (-.07, .04, .26)]:
        stem(w, [(x*.2, 0, z*.2), (x*.8, h*.6, z*.8), (x, h, z)], .0055)
        for k in range(4): y = h*(.2+.2*k); [petal(w, (x*y/h, y, z*y/h), (np.cos(k*1.57+s), .2, np.sin(k*1.57+s)), (0, 1, 0), .075, .015, 'sub', .7, .7, .05, .45, n=3, fold=.3) for s in (0, np.pi)]
        for q in range(3): a = q*2.1+x*9; up = unit((np.cos(a)*.45+x, 1, np.sin(a)*.45+z)); c = A3((x, h, z)); bloom(w, c, up, 5, .078, .017, q, lift=1.15, curl=-.05, tip=.25, base=.55, tone=.48, n=5); bloom(w, c+up*.062, up, 5, .030, .013, q, lift=.45, curl=.3, tip=.1, tone=.6, n=2)
@FL('pink', '#f2a0c0', '#fff0f6', '#7fa078')
def _(w):
    leaves(w, 9, .16, .009, .02, .9, .8)
    for x, z, h in [(0, 0, .34), (.10, .02, .27), (-.08, .05, .24)]:
        stem(w, [(x*.1, 0, z*.1), (x*.5, h*.6, z*.5), (x, h, z)], .0035); up = unit((x*2, 1, z*2+.4)); c = A3((x, h, z)); bloom(w, c, up, 5, .032, .010, lift=.4, curl=.3, tip=.9, n=2, tone=.42); X = unit(np.cross(up, [.31, .2, .93])); Y = np.cross(up, X)
        for i in range(5):
            for j in range(-3, 4): a = 2*np.pi*i/5+j*.115; d = X*np.cos(a)+Y*np.sin(a); petal(w, c+d*.026+up*.009, d, up, .036*(1-.05*abs(j)), .0032, lift=.15, curl=.5, tip=.05, n=3, tone=.52)
        disc(w, c+up*.004, up, .006, .005, 'trim', seg=6)
@FL('nerine', '#f2718f', '#ffd9e2', '#6f9a68')
def _(w):
    leaves(w, 6, .24, .013, .0, .9, 1.2); stem(w, [(0, 0, 0), (.01, .20, 0), (0, .42, 0)], .0075)
    for i in range(10): a = i*2.399; d = unit((np.cos(a), .55-.03*i, np.sin(a))); c = A3((0, .42, 0))+d*.072; stem(w, [(0, .418, 0), c], .0032); bloom(w, c, d, 6, .066, .0072, i, lift=.55, curl=1.9, tip=.1, n=5, tone=.5, cup=.4); bloom(w, c, d, 5, .055, .0014, i+.5, 'trim', lift=1.05, curl=-.3, n=2)
@FL('laurel', '#f3e59a', '#3d5a34', '#5f8a4a')
def _(w):
    stem(w, [(0, 0, 0), (.02, .16, .01), (-.01, .32, 0), (0, .50, .01)], .009, 'leather', .5)
    for i in range(17): t = i/17; y = .08+.42*t; a = i*2.399; d = A3((np.cos(a), .55, np.sin(a))); petal(w, (0, y, 0), d, (0, 1, 0), .125*(1-.35*t), .021, 'sub', .5, .55, .05, .42+.12*R.random(), n=4, fold=.35)
    for i in range(8): a = i*2.399+1; y = .20+.035*i; c = A3((np.cos(a)*.035, y, np.sin(a)*.035)); bloom(w, c, (np.cos(a), .6, np.sin(a)), 4, .016, .008, i, lift=.4, curl=.1, tip=.8, n=2, tone=.55)
@FL('myrtle', '#fdf8ee', '#f3dc8a', '#4f7f56')
def _(w):
    stem(w, [(0, 0, 0), (.02, .14, 0), (0, .28, .01), (.01, .40, 0)], .007, 'leather', .5)
    for i in range(18): y = .05+.35*i/18; a = i*2.399; petal(w, (0, y, 0), (np.cos(a), .6, np.sin(a)), (0, 1, 0), .075, .015, 'sub', .5, .3, .05, .45, n=3, fold=.3)
    for i in range(6): a = i*2.399+.6; y = .20+.045*i; d = unit((np.cos(a), .8, np.sin(a))); c = A3((0, y, 0))+d*.055; stem(w, [(0, y-.01, 0), c], .0028); bloom(w, c, d, 5, .034, .018, i, lift=.25, curl=.3, tip=.95, tone=.52, n=3); bloom(w, c, d, 14, .030, .0011, i, 'trim', lift=1., curl=-.1, n=2, em=.1)
@FL('cactus', '#f0689e', '#ffe08a', '#7fae7c')
def _(w):
    for x, z, h, r in [(0, 0, .22, .085), (.12, .03, .13, .055), (-.10, .05, .10, .045)]:
        d = S(lambda p, x=x, z=z, h=h, r=r: cap((x, r*.7, z), (x, h, z), r, r*.86)(p) + .006*np.cos(np.arctan2(p[:, 2]-z, p[:, 0]-x)*9)); w.sdf(d, 520, 'sub', NON, (x-r*1.4, -.04, z-r*1.4), (x+r*1.4, h+r*1.4, z+r*1.4), step=.0085, tone=.48, gloss=.2)
        for i in range(9):
            for k in range(3): a = 2*np.pi*i/9+.35; y = r*.8+(h-r*.5)*k/2.4; b = A3((x+np.cos(a)*r*.98, y, z+np.sin(a)*r*.98)); petal(w, b, (np.cos(a), .4, np.sin(a)), (0, 1, 0), .022, .0012, 'trim', .1, 0, .05, .7, n=1)
        up = A3((.15*np.sign(x), 1, .2)); c = A3((x, h+r*.84, z)); bloom(w, c, up, 9, r*.72, r*.18, lift=.75, curl=.25, tip=.1, tone=.5); bloom(w, c, up, 7, r*.55, r*.15, .3, lift=1.05, curl=.1, tip=.1, tone=.6); disc(w, c+unit(up)*.004, up, r*.16, r*.14, 'trim')
@FL('heather', '#cf8fcb', '#f0c9ea', '#5f7f5a')
def _(w):
    for q, b in enumerate(ring(7, .10, .36, .04)):
        b = b*A3((1, 1-.05*q, 1)); stem(w, [(b[0]*.15, 0, b[2]*.15), (b[0]*.6, b[1]*.5, b[2]*.6), b], .0042, 'leather', .5)
        for i in range(17): t = i/17; p = b*A3((.3+.7*t, .38+.62*t, .3+.7*t)); a = i*2.399; d = unit((np.cos(a), -.35, np.sin(a))); bloom(w, p+d*.007, d, 4, .017, .0062, i, 'main', lift=1.05, curl=-.1, tip=.4, n=2, tone=.42+.18*t); 
        for i in range(8): t = i/9; p = b*A3((.1+.5*t, .08+.4*t, .1+.5*t)); a = i*2.4; petal(w, p, (np.cos(a), .7, np.sin(a)), (0, 1, 0), .024, .0024, 'sub', .4, 0, .05, .45, n=1)
@FL('snowdrop', '#ffffff', '#8fc07a', '#6f9a70')
def _(w):
    leaves(w, 7, .20, .011, .0, 1.05, .7)
    for x, z, h in [(0, .02, .28), (.08, .05, .23), (-.07, .03, .21), (.02, -.07, .19)]: e = A3((x*1.5, h-.035, z*1.5+.05)); stem(w, [(x*.2, 0, z*.2), (x*.8, h*.7, z*.8), (x, h, z), (x*1.3, h-.004, z*1.3+.03), e], .0034); bloom(w, e, (.1*np.sign(x), -1, .15), 3, .050, .017, lift=.95, curl=.3, tip=.25, tone=.55, cup=.25); bloom(w, e, (0, -1, .1), 3, .026, .010, 1.05, 'trim', lift=1.25, curl=0, tip=.8, n=2, tone=.6); disc(w, e+A3((0, .012, 0)), (0, -1, 0), .007, .012, 'sub', seg=6)
@FL('aster', '#a58be0', '#f4c94a', '#6d9066')
def _(w):
    for x, z, h in [(0, 0, .46), (.11, .03, .39), (-.10, .05, .36), (.03, -.10, .33), (-.04, .11, .30)]: stem(w, [(x*.15, 0, z*.15), (x*.5, h*.5, z*.5), (x, h, z)], .0045); [petal(w, (x*t, h*t, z*t), (np.cos(t*19), .6, np.sin(t*19)), (0, 1, 0), .08*(1-t*.4), .011, 'sub', .5, .4, .05, .45, n=2, fold=.3) for t in (.2, .35, .5, .65, .8)]; up = unit((x*2, 1, z*2+.3)); c = A3((x, h, z)); bloom(w, c, up, 14, .052, .0068, lift=.18, curl=.2, tip=.4, n=3, tone=.52); disc(w, c, up, .015, .011, 'trim', em=.08)
@FL('zinnia', '#e2526a', '#f7cf5a', '#6a9458')
def _(w):
    for x, z, h in [(0, 0, .42), (.12, .03, .32), (-.10, .05, .28)]:
        stem(w, [(x*.15, 0, z*.15), (x*.5, h*.5, z*.5), (x, h, z)], .006); [petal(w, (x*t, h*t, z*t), (np.cos(t*7+s), .4, np.sin(t*7+s)), (0, 1, 0), .085, .024, 'sub', .5, .6, .1, .45, n=3, fold=.3) for t in (.35, .62) for s in (0, np.pi)]; up = unit((x*1.6, 1, z*1.6+.35)); c = A3((x, h, z))
        for k, (n, L, l) in enumerate([(13, .062, .02), (12, .055, .22), (10, .044, .45), (8, .031, .75)]): bloom(w, c+up*.005*k, up, n, L, .0125-.001*k, k*.35, lift=l, curl=.05, tip=.6, n=2, tone=.44+.05*k)
        disc(w, c+up*.022, up, .012, .010, 'trim', em=.08)

# ---- 宝箱(底は y=0、ふたは後ろの縁が原点) ----
@wp('chest', dict(leather='#7a5236', metal='#c9a45a', trim='#3a2c26'), kind='prop')
def _(w):
    b = D(.004, box((0, .20, 0), (.40, .20, .26), .02), box((0, .24, 0), (.355, .19, .215), .01)); w.sdf(b, 700, 'leather', WOOD, (-.45, -.02, -.31), (.45, .43, .31), step=.011, tone=.5, gloss=.3); w.sdf(U(.003, *[box((sx*.30, .20, 0), (.034, .207, .268), .006) for sx in (-1, 1)], box((0, .385, 0), (.41, .020, .27), .006)) - .001 if 0 else D(.002, U(.003, *[box((sx*.30, .20, 0), (.034, .207, .268), .006) for sx in (-1, 1)], box((0, .385, 0), (.41, .020, .27), .006)), box((0, .26, 0), (.352, .20, .212), .008)), 900, 'metal', MET, (-.45, -.02, -.31), (.45, .43, .31), step=.010, gloss=.7)
@wp('chest_lid', dict(leather='#7a5236', metal='#c9a45a', trim='#3a2c26', glow='#ffe2a0'), kind='prop')
def _(w):
    f = lambda o: S(lambda p: np.maximum(np.maximum(np.sqrt((p[:, 1]*1.15)**2+(p[:, 2]-.26)**2)-.27-o, np.abs(p[:, 0])-.40-o), -p[:, 1]-.004)); w.sdf(D(.003, f(0), S(lambda p: np.maximum(np.maximum(np.sqrt((p[:, 1]*1.15)**2+(p[:, 2]-.26)**2)-.232, np.abs(p[:, 0])-.36), -p[:, 1]-.03))), 640, 'leather', WOOD, (-.45, -.03, -.05), (.45, .28, .57), step=.011, gloss=.3)
    w.sdf(I(.002, f(.010), S(lambda p: np.minimum(np.abs(np.abs(p[:, 0])-.30)-.034, .026-p[:, 1])), D(.0, f(.010), f(-.012))), 700, 'metal', MET, (-.45, -.03, -.05), (.45, .28, .57), step=.0095, gloss=.7); w.sdf(U(.004, box((0, .02, .535), (.05, .055, .012), .006), ball((0, .015, .55), .016)), 160, 'glow', MET, (-.09, -.06, .50), (.09, .10, .59), step=.006, em=.25)
# ---- 鉱石 ----
@wp('ore', dict(main='#6e6a72', glow='#ffb05a', metal='#c9a07a'), kind='prop')
def _(w):
    w.sdf(U(.05, ell((0, .10, 0), (.34, .20, .28)), ell((.20, .16, .08), (.18, .20, .16)), ell((-.16, .20, -.05), (.19, .23, .17))), 420, 'main', STN, (-.5, -.1, -.42), (.5, .55, .42), step=.018, gloss=.1, tone=.5)
    for i, (x, y, z, L, r) in enumerate([(-.16, .36, -.02, .30, .055), (-.05, .28, .12, .22, .042), (.10, .30, .10, .26, .048), (.24, .28, .04, .20, .040), (-.28, .24, .08, .17, .036), (.03, .36, -.08, .19, .038)]): d = unit((x*1.6, 1, z*1.6)); a = unit(np.cross(d, [.2, .1, .97])); b = np.cross(d, a); c = A3((x, y-.06, z)); ringp = lambda k, rr: [c+d*k+(a*np.cos(t)+b*np.sin(t))*rr for t in 2*np.pi*np.arange(6)/6]; A, B = ringp(0, r*.8), ringp(L*.72, r); T = c+d*L; V = []; [V.extend([A[j], A[(j+1) % 6], B[j], A[(j+1) % 6], B[(j+1) % 6], B[j], B[j], B[(j+1) % 6], T]) for j in range(6)]; w.tri(V, 'glow', MET, .5, .95, .16)
# ---- 道標の石(転移の目印)。リラの花の輪が浮き彫り ----
@wp('stone', dict(main='#b9b4ab', trim='#8f8a84', glow='#c3a3f5'), kind='prop')
def _(w):
    f = lambda o: S(lambda p: np.maximum(np.maximum(np.abs(p[:, 0])-(.42-.10*np.clip(p[:, 1]/2.3, 0, 1)+.03*np.sin(p[:, 1]*5))-o, np.abs(p[:, 2])-.15-o+.03*np.clip(p[:, 1]/2.3, 0, 1)), np.sqrt(p[:, 0]**2+np.maximum(p[:, 1]-1.85, 0)**2)-.36-o if 0 else p[:, 1]-2.28-o+1.1*p[:, 0]**2)); w.sdf(f(-.02).off(.02) if hasattr(f(0), 'off') else f(0), 760, 'main', STN, (-.55, -.12, -.30), (.55, 2.45, .30), step=.026, gloss=.1); w.sdf(U(.05, box((0, .06, 0), (.62, .10, .36), .04), box((0, .17, 0), (.52, .08, .27), .03)), 260, 'trim', STN, (-.75, -.1, -.5), (.75, .33, .5), step=.024, gloss=.1)
    for s in (-1, 1): w.sdf(torus((0, 1.62, s*.145), .195, .016, (0, 0, 1)), 420, 'glow', MET, (-.25, 1.38, s*.145-.05), (.25, 1.86, s*.145+.05), step=.009, em=.7); [petal(w, (0, 1.62, s*.158), (np.cos(a), np.sin(a), 0), (0, 0, s), .15, .038, 'glow', .06, .0, .05, .5, .7, n=4) for a in np.pi*.25+np.pi*.5*np.arange(4)]
@wp('egg', dict(main='#8f9ac8', trim='#c9d2f5', glow='#ffd9a0'), kind='prop')
def _(w): e = S(lambda p: np.sqrt((p[:, 0]/(.27-.055*(p[:, 1]-.36)))**2+((p[:, 1]-.36)/.37)**2+(p[:, 2]/(.27-.055*(p[:, 1]-.36)))**2)*.27-.27+.010*np.sin(p[:, 1]*28+np.sin(np.arctan2(p[:, 2], p[:, 0])*5)*1.6)); w.sdf(e, 800, 'main', MET, (-.34, -.04, -.34), (.34, .80, .34), step=.016, gloss=.4)
@wp('nest', dict(leather='#6a4e3a', trim='#c9b48a'), kind='prop')
def _(w): [w.sdf(cap((np.cos(a)*r, y, np.sin(a)*r), (np.cos(a+s)*r*1.05, y+t, np.sin(a+s)*r*1.05), .045, .03), 60, 'leather' if i % 3 else 'trim', WOOD, (-1.3, -.1, -1.3), (1.3, .6, 1.3), step=.045) for i, (a, r, y, s, t) in enumerate([(i*2.399, .78+.12*np.sin(i*3), .06+.10*(i % 3), .8, .05*np.cos(i)) for i in range(14)])]
# ---- 流し灯 ----
@wp('float', dict(main='#f7e6c4', trim='#8a5a3a', glow='#ffcf7a'), kind='prop')
def _(w): w.sdf(U(.01, box((0, .02, 0), (.16, .018, .16), .01), box((0, .045, 0), (.12, .012, .12), .006)), 160, 'trim', WOOD, (-.2, -.02, -.2), (.2, .08, .2), step=.01); V = []; q = [A3((x*.10, .055, z*.10)) for x, z in [(-1, -1), (1, -1), (1, 1), (-1, 1)]]; t = [p*A3((1.18, 1, 1.18))+A3((0, .20, 0)) for p in q]; [V.extend([q[i], t[i], q[(i+1) % 4], q[(i+1) % 4], t[i], t[(i+1) % 4]]) for i in range(4)]; w.tri(V, 'glow', PAP, .5, .1, .85); w.tri(A3(V).reshape(-1, 3, 3)[:, ::-1].reshape(-1, 3), 'glow', PAP, .5, .1, .85); [w.sdf(cap(q[i], t[i]+A3((0, .01, 0)), .006, .006), 24, 'trim', WOOD, (-.2, .03, -.2), (.2, .3, .2), step=.008) for i in range(4)]
@wp('doll', dict(leather='#b98a5a', main='#8a6a4a', trim='#5a4030'), kind='prop')
def _(w): w.sdf(U(.012, ell((0, .20, 0), (.045, .05, .042)), cap((0, .05, 0), (0, .13, 0), .040, .032), cap((-.035, .12, 0), (-.065, .06, .01), .013, .011), cap((.035, .12, 0), (.065, .06, .01), .013, .011), box((0, .012, 0), (.045, .012, .035), .008)), 620, 'leather', WOOD, (-.1, -.02, -.07), (.1, .27, .07), step=.006); w.sdf(I(.002, ell((0, .213, -.004), (.050, .050, .046)), S(lambda p: .205-p[:, 1]+p[:, 2]*.6)), 180, 'trim', WOOD, (-.08, .15, -.07), (.08, .29, .07), step=.006)
@wp('bottle', dict(glow='#bfe6e2', main='#f2ead6', leather='#a07850'), kind='prop')
def _(w): w.sdf(U(.02, cap((-.10, .055, 0), (.07, .055, 0), .052, .052), cap((.10, .06, 0), (.18, .065, 0), .022, .018)), 420, 'glow', MET, (-.2, -.02, -.09), (.25, .14, .09), step=.008, em=.1); w.sdf(cap((.18, .065, 0), (.215, .066, 0), .019, .020), 60, 'leather', WOOD, (.14, .02, -.04), (.25, .11, .04), step=.006)
@wp('mailbag', dict(leather='#8a6a4a', main='#f2ead6', metal='#b98e4a'), kind='prop')
def _(w): w.sdf(U(.03, ell((0, .18, 0), (.27, .20, .15)), box((0, .10, 0), (.24, .10, .13), .05)), 520, 'leather', LEA, (-.36, -.04, -.24), (.36, .44, .24), step=.014); w.sdf(U(.01, box((0, .24, .10), (.20, .10, .035), .02, rotm((1, 0, 0), -24))), 160, 'leather', LEA, (-.28, .08, -.02), (.28, .40, .24), step=.011, tone=.6); [w.sdf(box((x, .36+.02*i, -.01+.02*i), (.075, .05, .004), .002, rotm((0, 0, 1), 12-9*i)), 40, 'main', PAP, (-.3, .22, -.1), (.3, .50, .12), step=.008) for i, x in enumerate([-.12, .02, .13])]
@wp('teacup', dict(main='#e9e4da', trim='#7fa3c7', leather='#8a6a4a'), kind='prop')
def _(w): [w.sdf(D(.003, S(lambda p, x=x: np.maximum(np.sqrt((p[:, 0]-x)**2+p[:, 2]**2)-(.030+.018*np.sqrt(np.clip(p[:, 1]/.07, 0, 1))), np.abs(p[:, 1]-.035)-.035)), S(lambda p, x=x: np.maximum(np.sqrt((p[:, 0]-x)**2+p[:, 2]**2)-(.024+.018*np.sqrt(np.clip(p[:, 1]/.07, 0, 1))), .010-p[:, 1]))), 220, 'main', NON, (x-.06, -.01, -.06), (x+.06, .09, .06), step=.006, gloss=.6) for x in (-.11, .11)]

# ---- 始まりの5分(src/story/opening.js)だけで使う物。props.bin には入れず、opening.bin に分ける ----
OP = ('cart', 'cart_wheel', 'broken_sword')
@wp('cart', dict(main='#a98058', trim='#7a5638', metal='#6d7078'), kind='prop')
def _(w):
    """二輪の荷車。引き手は +z、車軸は原点の真上 .52"""
    bx = lambda c, h, sl='main', R=None, tn=.5, n=60, r=.010, st=.022: w.sdf(box(c, h, r, R), n, sl, WOOD, tuple(A3(c)-max(h)-.05) if R is not None else tuple(A3(c)-A3(h)-.04), tuple(A3(c)+max(h)+.05) if R is not None else tuple(A3(c)+A3(h)+.04), step=st, tone=tn, gloss=.12)
    for i in range(6): bx(((i-2.5)*.205, .690+.004*(i % 2), -.12), (.098, .024, 1.02), tn=.50+.05*((i*7) % 3-1), n=44, st=.030)
    for x in (-1, 1):
        w.sdf(tube([(x*.50, .635, -1.10), (x*.48, .650, .2), (x*.41, .720, 1.35), (x*.39, .800, 2.20)], [.046, .046, .040, .034]), 160, 'trim', WOOD, (min(x*.38, x*.52)-.08, .55, -1.2), (max(x*.38, x*.52)+.08, .88, 2.3), step=.022, tone=.5, gloss=.12)
        for k, y in enumerate((.795, .985)): bx((x*.625, y, -.12), (.018, .082, 1.00), tn=.53-.05*k, n=50, st=.026)
        for z in (-1.04, -.42, .22, .82): bx((x*.655, .850, z), (.024, .240, .036), 'trim', n=40, st=.018)
        bx((x*.46, .330, .92), (.030, .330, .030), 'trim', n=40, st=.018)
    for k, y in enumerate((.795, .985)): bx((0, y, -1.120), (.625, .082, .018), tn=.50+.05*k, n=50, st=.024)
    bx((0, .795, .880), (.625, .082, .018), n=50, st=.024); bx((0, .620, -.12), (.640, .040, .055), 'trim', n=40); w.sdf(cap((-.74, .52, -.12), (.74, .52, -.12), .036, .036), 80, 'metal', MET, (-.82, .44, -.2), (.82, .60, -.04), step=.018, gloss=.5)
    w.sdf(cap((-.44, .805, 2.16), (.44, .805, 2.16), .026, .026), 90, 'trim', WOOD, (-.52, .74, 2.08), (.52, .87, 2.24), step=.016, tone=.6, gloss=.3)
    for x in (-1, 1): w.sdf(box((x*.665, .985, .82), (.022, .030, .052), .006), 24, 'metal', MET, (x*.665-.05, .92, .74), (x*.665+.05, 1.05, .90), step=.014, gloss=.6)
@wp('cart_wheel', dict(trim='#7a5638', metal='#6d7078', main='#a98058'), kind='prop')
def _(w):
    """車輪。軸は x"""
    R = .50; ring = lambda r0, r1, h, c=.006: S(lambda p: np.maximum(np.maximum(np.hypot(p[:, 1], p[:, 2])-r1, r0-np.hypot(p[:, 1], p[:, 2])), np.abs(p[:, 0])-h)-c); lo, hi = (-.12, -.58, -.58), (.12, .58, .58)
    w.sdf(ring(R-.070, R-.012, .030), 420, 'trim', WOOD, lo, hi, step=.019, tone=.52, gloss=.12); w.sdf(ring(R-.012, R+.008, .034, .003), 380, 'metal', MET, lo, hi, step=.014, gloss=.5, tone=.5); w.sdf(cap((-.085, 0, 0), (.085, 0, 0), .070, .070), 110, 'trim', WOOD, (-.18, -.1, -.1), (.18, .1, .1), step=.016, tone=.5)
    w.sdf(U(0, *[cap((0, np.sin(a)*.06, np.cos(a)*.06), (0, np.sin(a)*(R-.05), np.cos(a)*(R-.05)), .026, .021) for a in np.arange(8)*np.pi/4+.2]), 300, 'main', WOOD, lo, hi, step=.016, tone=.5, gloss=.12)
@wp('broken_sword', dict(metal='#b4b8c0', trim='#8a7040', leather='#4e3829'), kind='prop')
def _(w):
    """折れた剣。刃は +z"""
    w.sdf(cap((0, 0, -.16), (0, 0, .02), .014, .013), 90, 'leather', LEA, (-.04, -.04, -.2), (.04, .04, .06), step=.007); w.sdf(cap((-.095, 0, .035), (.095, 0, .035), .012, .012), 70, 'trim', MET, (-.13, -.04, 0), (.13, .04, .07), step=.007, gloss=.8); w.sdf(ball((0, 0, -.175), .022), 50, 'trim', MET, (-.04, -.04, -.21), (.04, .04, -.14), step=.007, gloss=.8)
    a = [(-.031, 0, .045), (.031, 0, .045), (.029, 0, .40), (.010, 0, .345), (-.006, 0, .425), (-.029, 0, .37)]; T = .0065; V = []
    for sy in (1, -1):
        c = (0, sy*T, .22)
        for i in range(6): q = [a[i], a[(i+1) % 6], c]; V += q if sy < 0 else q[::-1]
    w.tri(V, 'metal', MET, .5, .95); w.tri(A3(V).reshape(-1, 3, 3)[:, ::-1].reshape(-1, 3), 'metal', MET, .5, .95)

if __name__ == '__main__':
    from multiprocessing import Pool
    op = 'opening' in sys.argv; names = [k for k in WP if (k in OP) == op and (op or len(sys.argv) < 2 or k in sys.argv[1:])]          # python props.py opening → opening.bin
    def one(k): fn, p, meta = WP[k]; w = W(); fn(w); return k, w.done(pal=p, **meta)
    with Pool(2) as pool: r = dict(pool.map(one, names))
    for k, m in r.items(): print(k, len(m['f']), end='  ')
    print(); print(write_bin(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../assets/models/', 'opening.bin' if op else 'props.bin'), r, {})//1024, 'KB')
