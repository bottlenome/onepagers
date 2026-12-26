"""終頁の塔のまわり: 地に立つ頁、墨の水たまり、切り紙の木、紙の灯。白く消えかけた土地"""
from arch_site import *
from arch_mark import PAGE, PAGE2, INKP, COVER, sheet, tome, quill, tw_lantern
from arch_ink import *
from arch_house import *

@mesh('pp_page', seed=21, rays=34, aod=4.)
def _(b):
    """参道に立つ大きな頁。面は ±z。墨の行と、角のめくれ"""
    r = b.r; W, H = 5.2, 9.6; m, n = (9, 8) if not b.lo else (5, 4) if not b.far else (3, 3); bend = lambda u, v: .75*(4*(u-.5)**2-.3)*(1-.35*v)+.55*max(0, v-.72)**1.4*4*max(0, u-.35); X = np.linspace(0, 1, m); Y = np.linspace(0, 1, n)
    for th, P_, d in ((0, PAGE, 0), (-.13, PAGE2, .10), (-.26, PAGE, .22)) if not b.lo else ((0, PAGE, 0),): b.grid([[(W*(u-.5)+d*.6, -.9+(H-d)*v, bend(u, v)+th) for u in X] for v in Y], P_, both=True)
    if b.lo and not b.far:
        y = .90; b.tiny = 0
        for k in range(15):
            if k in (5, 11): y -= .03; continue
            L = np.array([.125, .25, .5, .75, .875])[:5 if k not in (4, 10, 14) else 3]; [b.grid([[(W*(u-.5), -.9+H*(y+s*.007), bend(u, y)+q*.10) for u in L] for s in (1, -1)], INKP.dim(1.5), flip=q > 0) for q in (1, -1)]; y -= .052
    if not b.lo:
        y = .90
        for k in range(15):
            if k in (5, 11): y -= .03; continue
            u1 = .88 if k not in (4, 10, 14) else r.uniform(.35, .65); L = np.arange(.125, u1+.001, .0625); [b.grid([[(W*(u-.5), -.9+H*(y+s*.006), bend(u, y)+q*.045-(.26 if q < 0 else 0)) for u in L] for s in (1, -1)], INKP.dim(1.5), flip=q > 0) for q in (1, -1)]; y -= .052
        b.on((-W*.36, H*.90-.55, bend(.14, .85)+.03), 'icon', 'leaf', .95, GOLD, .02)
        for i in range(7): a = r.uniform(-2.6, 2.6); b.on((a, .0, r.uniform(-.8, .8), r.uniform(0, 6), r.uniform(-.2, .2), r.uniform(-.2, .2)), 'box', (0, .02, 0), (r.uniform(.5, 1.1), .05, r.uniform(.5, .9)), PAGE2, r=0)
    b.wall(0, .05, 2.6, .35, 0, -1, 8)
@mesh('pp_lamp', seed=5, rays=30, lo=False)
def _(b): tw_lantern(b, 2.9)
@mesh('pp_quill', seed=6, rays=30)
def _(b): quill(b, 7.5, .16)
@mesh('pp_ink', seed=8, rays=0, flat=1)
def _(b):
    """墨の水たまり"""
    r = b.r; W = Paint(NON, '#17131f', slot=WATER, gloss=.95, var=0); n = 30; a = np.arange(n)/n*TAU; R = 3.4+.9*np.sin(a*2+1)+.55*np.sin(a*3+2)+.35*np.sin(a*5); P = [[(R[i]*k*np.cos(a[i]), .07-.05*(k > .97), R[i]*k*.8*np.sin(a[i])) for i in range(n)] for k in (0, .5, 1)]; b.grid(P, W, closed=True, N=np.tile([0, 1., 0], (3, n, 1)))
    for i in range(9): q = r.uniform(0, TAU); d = 4.6+r.uniform(0, 1.6); s_ = r.uniform(.12, .42); t = np.arange(9)/9*TAU; b.grid([[(d*np.cos(q)+s_*k*np.cos(x), .05, d*.8*np.sin(q)+s_*k*np.sin(x)) for x in t] for k in (0, 1)], W, closed=True, N=np.tile([0, 1., 0], (2, 9, 1)))
@mesh('pp_tree_a', seed=9, rays=34, pal={2: '#e9e2d6'})
def _(b): cuttree(b, 6.4, 1)
@mesh('pp_tree_b', seed=10, rays=34, pal={2: '#d9cdea'})
def _(b): cuttree(b, 8.2, 2)
def cuttree(b, H, seed):
    """組み合わせた切り紙の木。二枚の型紙が十字に立つ"""
    g = np.random.default_rng(seed); x = np.linspace(0, TAU, 33)[:-1] if not b.lo else np.linspace(0, TAU, 8)[:-1]; T = Paint(PAP, '#fffdf8', var=.02, us=.35); L = Paint(PAP, '#808080', slot=2, var=.03, us=.35)
    for k in range(2):
        with b.at(0, 0, 0, k*np.pi/2+.3):
            b.prism([(-.26, -.5), (.26, -.5), (.15, H*.36), (.10, H*.6), (-.10, H*.6), (-.15, H*.36)], -.05, .05, T, r=0, back=True)
            for i, (cy, w, h) in enumerate(((.46, .34, .17), (.66, .28, .17), (.85, .18, .14))): P = np.stack([H*w*np.cos(x)*(1+.07*np.abs(np.sin(x*3.5+i+k))), H*(cy+h*np.sin(x)*(1+.09*np.abs(np.cos(x*3+i))))], 1); b.prism(P, -.04-.012*i, .04+.012*i, L, r=0, back=True, side=T); [b.grid([np.c_[(P-[0, H*cy])*q+[0, H*cy], np.full(len(P), z)] for q in (.86, .885)], INKP.dim(1.6), closed=True, flip=(z > 0), N=np.tile([0, 0, np.sign(z)], (2, len(P), 1))) for z in (.05+.012*i, -.05-.012*i)] if not b.lo else None
            if not b.lo:
                for s in (-1, 1): b.tube([(0, H*.34, 0), (s*H*.10, H*.50, 0), (s*H*.20, H*.56, 0)], .035, INKP, seg=4)
    b.lathe([(H*.17, -.3), (H*.16, .05), (0, .07)], T, seg=12); b.post(0, 0, .35, -1, H*.4)
@mesh('pp_books', seed=12, rays=34)
def _(b):
    """道ばたに積まれた本。いちばん上はひらいたまま"""
    r = b.r; y = -.15
    for i in range(4): w, d, h = r.uniform(1.6, 2.5), r.uniform(1.2, 1.7), r.uniform(.26, .5); b.on((r.uniform(-.15, .15), y, r.uniform(-.15, .15), r.uniform(-.6, .6)), tome, w, d, h, COVER[(i*2+1) % 5]); y += h
    with b.at(0, y+.02, 0, .4, -.05):
        for q in (-1, 1): b.grid([[(q*(1.0*u), .16*np.sin(u*np.pi)*(1-.3*u)+.03, z) for u in np.linspace(0, 1, 5)] for z in (-.62, .62)], PAGE, flip=q < 0); [b.grid([[(q*u, .16*np.sin(u*np.pi)*(1-.3*u)+.042, z+s) for u in (.18, .5, .85)] for s in (-.02, .02)], INKP.dim(1.5), flip=q < 0) for z in np.linspace(-.45, .45, 6)] if not b.lo else None
    b.on((1.7, -.1, .8, .8, 0, -.7), tome, 1.7, 1.2, .3, COVER[0]); b.wall(0, 0, 1.2, .85, 0, -1, y+.2)
@mesh('pp_heap', seed=14, rays=34)
def _(b):
    """吹き寄せられた頁の山"""
    r = b.r; m, n = (16, 5) if not b.lo else (8, 3); a = np.arange(m)/m*TAU; b.grid([[(3.2*k*np.cos(t)*(1+.12*np.sin(3*t)), .95*(1-k**1.7)-.25*(k > .98), 2.3*k*np.sin(t)*(1+.1*np.cos(2*t))) for t in a] for k in np.linspace(0, 1, n)], PAGE2, closed=True)
    for i in range(46 if not b.lo else 10): t = r.uniform(0, TAU); k = np.sqrt(r.uniform())*1.12; s_ = r.uniform(.5, .95)*(1 if not b.lo else 1.9); b.on((3.2*k*np.cos(t), .95*max(0, 1-k**1.7)+r.uniform(.02, .16), 2.3*k*np.sin(t), r.uniform(0, 6), -np.pi/2+r.uniform(-.5, .5), r.uniform(-.4, .4)), sheet, s_, s_*1.35, r.uniform(-.14, .14), PAGE, 3, r.uniform() < .5)
