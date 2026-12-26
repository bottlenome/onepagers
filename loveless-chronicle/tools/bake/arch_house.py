"""家の文法: 木組みの壁面・切妻の壁・階を重ねた箱・屋根窓・下屋。arch.K の上に組む"""
from arch import *

def win(x, w=.85, h=1.1, y=.95, **k): return dict(kind='win', x=x, w=w, h=h, y=y, **k)
def door(x, w=1.15, h=2.2, **k): return dict(kind='door', x=x, w=w, h=h, y=0., **k)
def gap(x, w, h=2.4, y=0., **k): return dict(kind='gap', x=x, w=w, h=h, y=y, **k)     # 穴だけ(売り台など)

def facade(b, W, y0, y1, opens=(), wall=WALL, frame=TIMB, style='brace', bw=.18, seed=None, plain=False, ends=True, mid=None, foot=0.):
    """1階ぶんの壁面(局所 x: 横, y: 上, z: 外)。opens の寸法に合わせて柱と筋交いを割りつける。foot: 土台の石の陰まで壁をのばす長さ"""
    H = y1-y0; holes = []; r = b.r
    for o in opens:
        x, w, h, y = o['x'], o['w'], o['h'], y0+o['y']; k = {a: v for a, v in o.items() if a not in ('kind', 'x', 'w', 'h', 'y')}
        if o['kind'] == 'win': holes.append(b.window(x, y, w, h, paint=k.pop('paint', frame), **k))
        elif o['kind'] == 'door': holes.append(b.door(x, w, h, y=y0 if y0 > .8 else o.get('y', 0)+y0, **k))
        else: holes.append((x-w/2, y, x+w/2, y+h))
    b.panel(W, y1, holes, wall, y0=y0-foot)
    if plain: return
    t = b.timber
    if style == 'none': return
    # 土台と桁
    seg = []; ds = sorted([(o[0], o[2]) for o in holes if o[1] <= y0+.05]); x = -W/2
    for a, c in ds: seg.append((x, a-.1)); x = c+.1
    seg.append((x, W/2))
    for a, c in seg:
        if c-a > .15: t((a, y0+bw*.5), (c, y0+bw*.5), bw, frame, z=.06)
    e = .16 if b.lo else .08; t((-W/2, y1-bw*.5-e), (W/2, y1-bw*.5-e), bw*1.1, frame, z=.07)          # 少し下げないと、急な屋根では瓦を突き抜ける(遠目用は瓦の厚みがないぶん、もう少し)
    # 柱
    xs = {-W/2+bw*.5, W/2-bw*.5} if ends else set()
    for o in holes: xs |= {o[0]-bw*.62, o[2]+bw*.62}
    xs = sorted(xs); out = [xs[0]] if xs else []
    for q in xs[1:]:
        if q-out[-1] < bw*1.3: continue
        g = q-out[-1]; inside = any(o[0]-.01 <= (q+out[-1])/2 <= o[2]+.01 for o in holes)
        if not inside and g > 1.9: m = int(np.ceil(g/1.45)); out += [out[-1]+g*i/m for i in range(1, m)]
        out.append(q)
    for q in out:
        if any(o[0]+.02 < q < o[2]-.02 for o in holes): continue
        t((q, y0+bw), (q, y1-bw), bw*(.95 if abs(abs(q)-W/2) > bw else 1.2), frame, z=.055)
    for i, (a, c) in enumerate(zip(out[:-1], out[1:])):
        g = c-a; ho = [o for o in holes if o[0]-.01 <= (a+c)/2 <= o[2]+.01]
        if ho:
            o = ho[0]
            if o[1] > y0+.3:
                if o[1]-y0 > .55:
                    if style in ('cross', 'fancy') and g > .6: t((a+.05, y0+bw), (c-.05, o[1]-.12), bw*.6, frame, z=.035); t((c-.05, y0+bw), (a+.05, o[1]-.12), bw*.6, frame, z=.032)
                    elif g > 1.3: t(((a+c)/2, y0+bw), ((a+c)/2, o[1]-.1), bw*.7, frame, z=.04)
            if y1-o[3] > .5: t(((a+c)/2, o[3]+.12), ((a+c)/2, y1-bw), bw*.7, frame, z=.04)
            continue
        if g < .5: continue
        e = 1 if (a+c)/2 < 0 else -1; k = style
        if k == 'brace':
            if g > .75: t((a+.04 if e > 0 else c-.04, y0+bw), (c-.04 if e > 0 else a+.04, y1-bw), bw*.8, frame, z=.038, bend=r.uniform(-.10, .10))
            if g > 1.0: t((a, y0+H*.52), (c, y0+H*.52), bw*.7, frame, z=.036)
        elif k == 'cross': t((a+.04, y0+bw), (c-.04, y1-bw), bw*.75, frame, z=.036); t((c-.04, y0+bw), (a+.04, y1-bw), bw*.75, frame, z=.034)
        elif k == 'rail': t((a, y0+H*.5), (c, y0+H*.5), bw*.75, frame, z=.036)
        elif k == 'fancy':
            m = y0+H*.45; t((a, m), (c, m), bw*.75, frame, z=.036); t((a+.04, y0+bw), (c-.04, m), bw*.65, frame, z=.034, bend=.10); t((c-.04, y0+bw), (a+.04, m), bw*.65, frame, z=.032, bend=-.10); t((a+.03, y1-bw*2.6), (a+min(.55, g*.45), y1-bw), bw*.7, frame, z=.036); t((c-.03, y1-bw*2.6), (c-min(.55, g*.45), y1-bw), bw*.7, frame, z=.036)
        elif k == 'arch': t((a, y1-H*.42), (a+min(.75, g*.5), y1-bw*.9), bw*.8, frame, z=.036, bend=.08); t((c, y1-H*.42), (c-min(.75, g*.5), y1-bw*.9), bw*.8, frame, z=.036, bend=-.08)

def gablewall(b, W, y0, h, wall=WALL, frame=TIMB, w=None, style='king', bw=.17, over=0.):
    """切妻の三角の壁。w: 窓(dict)"""
    top = lambda x: y0+max(.02, h*(1-abs(x)/(W/2))); b.panel(W, y0+h, [], wall, y0=y0, top=top, step=.9); t = b.timber
    if style != 'none':
        t((-W/2+.2, y0+bw*.5), (W/2-.2, y0+bw*.5), bw*1.1, frame, z=.07); L = W/2
        cy = y0+h*.50; t((-L*.5, cy), (L*.5, cy), bw*.85, frame, z=.045)
        if style == 'king': t((0, y0+bw), (0, cy-.08) if not w else (0, y0+bw+.02), bw*.85, frame, z=.045); t((0, cy+.08), (0, y0+h-.12), bw*.85, frame, z=.045); t((-L*.55, y0+bw), (-L*.18, cy-.06), bw*.75, frame, z=.038, bend=.06); t((L*.55, y0+bw), (L*.18, cy-.06), bw*.75, frame, z=.038, bend=-.06)
        elif style == 'posts':
            for q in (-.52, -.26, 0, .26, .52): t((q*L*1.0, y0+bw), (q*L, top(q*L)-.12), bw*.75, frame, z=.04)
        elif style == 'cross': t((-L*.62, y0+bw), (-L*.02, cy-.05), bw*.75, frame, z=.036); t((L*.62, y0+bw), (L*.02, cy-.05), bw*.75, frame, z=.036); t((0, cy+.08), (0, y0+h-.12), bw*.85, frame, z=.045)
    if w: k = {a: v for a, v in w.items() if a not in ('kind', 'x', 'w', 'h', 'y')}; b.window(w['x'], y0+w['y'], w['w'], w['h'], paint=k.pop('paint', frame), depth=k.pop('depth', -.03), **k)

SIDES = {'f': 0., 'b': np.pi, 'r': np.pi/2, 'l': -np.pi/2}
def block(b, w, d, hs, walls=None, base=.42, jet=0., wall=WALL, low=None, frame=TIMB, style='brace', styles=None, stone=False, corners=True, solid=True, plinth=True, y=None):
    """階を重ねた箱。walls[(階, 'f'|'b'|'l'|'r')] = 開口の一覧。上の階は jet だけ張り出す。軒桁の高さと上階の寸法を返す"""
    walls = walls or {}; y = base if y is None else y
    if plinth: b.base(w, d, base)
    for i, h in enumerate(hs):
        W, D = w+2*jet*i, d+2*jet*i; wl = (low or wall) if i == 0 else wall; st = (styles or {}).get(i, style)
        for s, a in SIDES.items():
            L, off = (W, D/2) if s in 'fb' else (D, W/2)
            with b.at(yaw=a):
                with b.at(0, 0, off): facade(b, L, y, y+h, walls.get((i, s), ()), wall=wl, frame=frame, style=('none' if stone and i == 0 else st), foot=.12 if i == 0 and plinth else 0.)
        if stone and i == 0: b.quoins(W, D, y, y+h)
        elif corners: b.corner(W, D, y, y+h, paint=frame)
        if i > 0 and jet > 0:
            for q in (1, -1): b.box((0, y-.09, q*(D/2-.07)), (W+.06, .22, .22), frame, r=.025, jit=.01)
            for q in (1, -1): b.box((q*(W/2-.07), y-.09, 0), (.22, .22, D+.02), frame, r=.025, jit=.01)
            b.quad((-W/2, y-.05, -D/2), (W/2, y-.05, -D/2), (W/2, y-.05, D/2), (-W/2, y-.05, D/2), frame.dim(.6), n=(2, 2))
            if not b.lo:
                m = int(W/.62)
                for q in (1, -1):
                    for j in range(m+1): X = lerp(-w/2+.1, w/2-.1, j/m); b.box((X, y-.16, q*(D/2-.18)), (.15, .20, jet+.55), frame, r=.022, jit=.008, skip='y+')
        y += h
    if solid:
        b.wall(0, 0, w/2, d/2, 0, -1.2, base+hs[0]);
        if len(hs) > 1: b.wall(0, 0, W/2, D/2, 0, base+hs[0]-.2, y)
    return y, W, D

def gabled(b, W, D, y, h, ridge='x', gw=None, wall=WALL, frame=TIMB, gstyle='king', kind='tile', paint=None, ox=.45, oz=.55, solid=True, hip=0., **k):
    """切妻屋根と妻壁。ridge='z' なら正面が妻。gw: (正面/右の窓, 背面/左の窓)"""
    a = 0 if ridge == 'x' else np.pi/2; L, S = (W, D) if ridge == 'x' else (D, W); gw = gw or (None, None)
    with b.at(yaw=a):
        if hip <= 0:
            for q, g in ((1, gw[0]), (-1, gw[1])):
                with b.at(q*L/2, 0, 0, q*np.pi/2): gablewall(b, S, y, h, wall=wall, frame=frame, w=g, style=gstyle)
        if kind == 'thatch': b.under = b.thatch(L, S, y, h, ox=ox, oz=oz, paint=paint or THATCH, **k)
        else: b.gable(L, S, y, h, ox=ox, oz=oz, kind=kind, paint=paint, trim=frame, hip=hip, **k)
        if solid: b.wall(0, 0, L/2+ox*.5, S*.30, 0, y, y+h*.7)
    return y+h

def browwin(b, x, zf, y, w=1.0, h=.72):
    """茅の眉の下の小窓。直前の thatch の軒裏に合わせて壁を切る"""
    f = b.under; W = w+.9
    with b.at(x, 0, zf): b.panel(W, y+1.6, [], WALL, y0=y-.25, step=.3, top=lambda u: float(f(x+u, zf))-.02+.10); b.window(0, y+.05, w, min(h, float(f(x, zf))-y-.16), depth=-.02)
def dormer(b, x, z, y, w=1.3, h=1.15, dep=1.9, rh=.6, side=1, wall=WALL, frame=TIMB, paint=None, kind='tile', tw=.34, te=.32, win_k=None):
    """屋根窓。(x,y,z) は前面の下の中央。奥(屋根の中)へ dep"""
    with b.at(x, y, z, 0 if side > 0 else np.pi):
        b.panel(w, h, [], wall, y0=-.35, step=2); b.window(0, .14, w*.58, h*.70, paint=frame, depth=-.02, frame=.08, sill=True, **(win_k or {}))
        for q in (-1, 1): b.quad((q*w/2, -.5, -dep if q < 0 else 0), (q*w/2, -.5, 0 if q < 0 else -dep), (q*w/2, h, 0 if q < 0 else -dep), (q*w/2, h, -dep if q < 0 else 0), wall); b.timber((q*(w/2-.06), -.35), (q*(w/2-.06), h), .13, frame, z=.04)
        with b.at(0, 0, -dep/2, np.pi/2):
            with b.at(dep/2, 0, 0, np.pi/2): gablewall(b, w, h, rh, wall=wall, frame=frame, style='none')
            b.gable(dep, w, h, rh, ox=.22, oz=.22, kind=kind, paint=paint, trim=frame, rafters=False, tw=tw, te=te, th=.04, barge=.15)

def porch(b, w, d, y0, y1, posts=3, paint=None, kind='tile', frame=TIMB, floor=None, rail=False, ends=(1, 1), brace=True, pw=.15, tw=.38, te=.36, solid=True):
    """下屋(壁 z=0 から前へ d)。y0=前の高さ y1=壁側の高さ。floor: 縁側の高さ"""
    P = paint or ROOF; o = .32; k = (y1-y0)/d; a = [(-w/2-.25, y0-o*k+.10, d+o), (w/2+.25, y0-o*k+.10, d+o), (w/2+.25, y1+.10, 0), (-w/2-.25, y1+.10, 0)]; b.tiles(*a, P, tw=tw, te=te, shape='round' if kind == 'tile' else 'rect', moss=.15) if kind != 'thatch' else b.quad(*a, THATCH, n=(6, 3))
    lo = [(p[0], p[1]-.14, p[2]) for p in a]; b.quad(lo[1], lo[0], lo[3], lo[2], frame.dim(.7), var=0); b.quad(lo[0], lo[1], a[1], a[0], frame.dim(.85), var=0); b.quad(lo[1], lo[2], a[2], a[1], frame.dim(.85), var=0); b.quad(lo[3], lo[0], a[0], a[3], frame.dim(.85), var=0)
    b.beam((-w/2-.1, y0-.13, d), (w/2+.1, y0-.13, d), .15, .19, frame, r=.022, bend=-.03); fy = floor or 0.
    for i in range(posts):
        x = lerp(-w/2+.05, w/2-.05, i/max(1, posts-1)); b.box((x, (y0-.2+fy)/2, d), (pw, y0-.2-fy+ (0 if floor else .5), pw), frame, r=.028, jit=.012, skip='y-'); b.box((x, fy+.09, d), (pw*1.7, .18, pw*1.7), STONE, r=.03)
        if solid: b.post(x, d, pw*.75, -.5, y0)
        if brace and not b.lo:
            for q in (-1, 1):
                if (i == 0 and q < 0) or (i == posts-1 and q > 0): continue
                b.beam((x+q*.04, y0-.75, d), (x+q*.48, y0-.20, d), .09, .10, frame, r=.015, bend=.05)
    if not b.lo:
        for i in range(max(2, int(w/.8))+1): x = lerp(-w/2, w/2, i/max(2, int(w/.8))); b.beam((x, y1-.02, .02), (x, y0-o*k*.8-.02, d+o*.8), .08, .10, frame, r=.012, skip='y+')
    if floor:
        n = max(3, int(d/.24));
        for i in range(n): b.box((0, floor-.04, (i+.5)*d/n), (w+.16, .075, d/n-.012), frame.but(col=frame.col*1.15), r=.012, grain='x', jit=.004)
        b.box((0, floor/2-.45, d/2), (w+.1, floor+.8, d-.05), STONE.dim(.7), r=.02, skip='y- y+'); b.floor(0, d/2, w/2+.08, d/2, floor)
        for i in range(posts): x = lerp(-w/2+.05, w/2-.05, i/max(1, posts-1)); b.box((x, floor/2-.4, d-.02), (.34, floor+.7, .30), STONE, r=.05, jit=.02)

def outstair(b, w, h, run, paint=STONE, n=None, rail=False, solid=True):
    """石段。原点は下の手前(+z)側の中央、奥(-z)へ上る"""
    n = n or max(2, int(round(h/.18))); dz = run/n
    for i in range(n): b.box((0, h*(i+1)/n-(h*(i+1)/n+.4)/2, -dz*(i+.5)), (w+b.u(-.03, .03), h*(i+1)/n+.4, dz+.05), paint, r=.03, jit=.012, skip='y- z-')
    b.floor(0, -run/2, w/2, run/2, h, 0.)
