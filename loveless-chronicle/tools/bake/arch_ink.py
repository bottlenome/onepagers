"""紙に書かれた古い字と、墨の線。床や頁の上に置く"""
from arch import *

INKD = Paint(NON, '#231f33', var=0)
up = A([0, 1., 0])
def glyphs(n, seed=1):
    """読めない古い字。1 字は (0..1)² の中の四角い筆画 [(4,2)…]"""
    g = np.random.default_rng(seed); o = []
    for _ in range(n):
        S = []; w = .085
        def bar(x0, y0, x1, y1, w=w): d = A([x1-x0, y1-y0]); d = d/np.linalg.norm(d); m = A([-d[1], d[0]])*w/2; S.append(A([(x0, y0)-m, (x1, y1)-m*.6, (x1, y1)+m*.6, (x0, y0)+m]))
        for y in g.choice([.12, .34, .56, .78, .95], g.integers(1, 4), replace=False): bar(.08+g.uniform(0, .2), y, .92-g.uniform(0, .2), y+.03)
        for x in g.choice([.2, .5, .8], g.integers(1, 3), replace=False): bar(x, .04+g.uniform(0, .3), x+g.uniform(-.05, .05), .96-g.uniform(0, .3))
        g.random() < .6 and bar(.5, .5, .08, .02); g.random() < .6 and bar(.5, .5, .94, .04); o.append(S)
    return o
GLY = glyphs(14)
def put_strokes(b, Q, y, paint=INKD):
    """Q: (n,4,2) の (x,z) 四角を床に置く"""
    Q = A(Q)
    if not len(Q): return
    n = len(Q); P = np.concatenate([Q[..., :1], np.full((n, 4, 1), y), Q[..., 1:]], 2); cr = np.cross(P[:, 1]-P[:, 0], P[:, 2]-P[:, 0])[:, 1] < 0; P[cr] = P[cr][:, ::-1]; F = (np.arange(n)[:, None, None]*4+A([(0, 1, 2), (0, 2, 3)]).astype(int)[None]).reshape(-1, 3); b.emit(P.reshape(-1, 3), np.tile(up, (n*4, 1)), Q.reshape(-1, 2), F, paint, var=0)
def ringtext(b, r, h, y, seed=0, a0=0., a1=TAU, gap=1.12, skip=.12, paint=INKD):
    """円に沿って並ぶ字"""
    g = np.random.default_rng(seed); n = int((a1-a0)*r/(h*gap)); Q = []
    for i in range(n):
        if g.random() < skip: continue
        a = a0+(i+.5)/n*(a1-a0); e = A([np.cos(a), np.sin(a)]); t = A([-e[1], e[0]]); c = e*r; Q += [[c+t*(q[0]-.5)*h+e*(q[1]-.5)*h for q in s] for s in GLY[g.integers(len(GLY))]]
    put_strokes(b, Q, y, paint)
def linetext(b, x0, x1, z0, z1, rows, h, y, seed=0, paint=INKD, keep=None):
    """横書きの行"""
    g = np.random.default_rng(seed); Q = []
    for j in range(rows):
        z = z0+(z1-z0)*(j+.5)/rows; x = x0; e = x1-(g.uniform(.1, .5)*(x1-x0) if g.random() < .25 else 0)
        while x < e-h:
            if g.random() > .12 and (keep is None or keep(x+h/2, z)): Q += [[A([x+q[0]*h, z+(.5-q[1])*h]) for q in s] for s in GLY[g.integers(len(GLY))]]
            x += h*1.12
    put_strokes(b, Q, y, paint)
def circle(b, r, w, y, paint=INKD, a0=0., a1=TAU, c=(0, 0), seg=None): n = seg or max(36, int(abs(a1-a0)*r/.7)); a = np.linspace(a0, a1, n+1); E = np.stack([np.cos(a), np.sin(a)], 1); Q = np.stack([E[:-1]*(r-w/2), E[1:]*(r-w/2), E[1:]*(r+w/2), E[:-1]*(r+w/2)], 1)+A(c); put_strokes(b, Q, y, paint)
