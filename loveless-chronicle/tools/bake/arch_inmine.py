"""鉱山の内部: 入口の広間 → 曲がった坑道 → 光る水晶の地底湖 → 採掘場 → 昇降機の広間 → 竜の巣"""
from arch_in import *
from arch_shop import *
from arch_rock import *
from arch_mine import cart_ore, orebox, pick, RUB, RUBQ, ORE
ROCKC = Paint(ROC, '#a4968c', var=.05, hue=.03, us=.42); DIRT = Paint(GRS, '#8d7862', var=.04, us=.32); LOG = Paint(BAR, '#a87b5a', var=.08, us=.6)
CRY = ['#b79adf', '#8fc4f0', '#a58af0', '#7fe0e0']
def tset(b, w=2.9, h=3.9, lantern=0, planks=True):
    """坑木の枠。原点は通路の中央、±x が壁"""
    for q in (-1, 1): b.beam((q*w, -.4, 0), (q*(w-.35), h, 0), .34, .34, LOG, r=.05); b.beam((q*(w-.3), h-1.1, 0), (q*(w-1.25), h, 0), .20, .22, LOG, r=.03); b.box((q*w, .05, 0), (.6, .4, .55), RUBQ.dim(.8), r=.07); b.post(q*(w-.02), 0, .28, -1, 6)
    b.beam((-w-.35, h+.14, 0), (w+.35, h+.10, 0), .40, .38, LOG, r=.05)
    if lantern: b.on((lantern*(w-.85), h-.72, 0), 'lantern', 0, 0, 0, arm=0, post=True, size=1.15, k=2.3, rng=13); b.tube([(lantern*(w-.85), h-.6, 0), (lantern*(w-.85), h, 0)], .012, IRON, seg=3)
def along(P, step, off=0.):
    """折れ線の上に等間隔の点と向き"""
    from arch_pave import curve
    Q = curve([p[:2] for p in P], .25); s = np.concatenate([[0], np.cumsum(np.linalg.norm(np.diff(Q, axis=0), axis=1))]); o = []
    for t in np.arange(off, s[-1], step): x, z = np.interp(t, s, Q[:, 0]), np.interp(t, s, Q[:, 1]); x2, z2 = np.interp(t+.3, s, Q[:, 0]), np.interp(t+.3, s, Q[:, 1]); x1, z1 = np.interp(t-.3, s, Q[:, 0]), np.interp(t-.3, s, Q[:, 1]); o.append((x, z, np.degrees(np.arctan2(x2-x1, z2-z1))))
    return o
def rails(I, P, gauge=.84, step=.8):
    from arch_pave import curve
    b = I.b; Q = curve(P, step); H = I.fl(Q[:, 0], Q[:, 1])
    for i in range(len(Q)-1):
        a, c = Q[i], Q[i+1]; d = unit(c-a); n = A([d[1], -d[0]]); m = (a+c)/2; w = gauge/2; ya, yc = H[i], H[i+1]; ym = (ya+yc)/2; b.beam((m[0]-n[0]*.72, ym+.03, m[1]-n[1]*.72), (m[0]+n[0]*.72, ym+.03, m[1]+n[1]*.72), .20, .12, DARKWOOD.dim(b.u(.8, 1.05)), r=0, skip='y-')
        for q in (-1, 1): b.beam((a[0]+n[0]*w*q, ya+.13, a[1]+n[1]*w*q), (c[0]+n[0]*w*q, yc+.13, c[1]+n[1]*w*q), .06, .10, IRON, r=0, skip='y-')
def crystal(b, n=8, s=1., cols=CRY, em=.55, light=True, k=1.6, rng=13, spread=.75, bake=False):
    """六角の水晶の群れ"""
    c0 = b.pick(cols)
    for i in range(n):
        a = b.u(0, TAU); t = b.u(.1, spread)*(0 if i == 0 else 1); L = s*(b.u(1.7, 2.3) if i == 0 else b.u(.6, 1.5)); r = L*b.u(.10, .15); d = A([np.cos(a)*np.sin(t), np.cos(t), np.sin(a)*np.sin(t)]); q = s*(.0 if i == 0 else b.u(.15, .5)); o = A([np.cos(a)*q, -.25*s, np.sin(a)*q]); x = unit(np.cross(d, [.3, .1, 1.])); y = np.cross(d, x); pt = Paint(NON, c0 if i % 3 else b.pick(cols), slot=GLOW, em=em*b.u(.7, 1.1), gloss=.9, var=.12); m = 6; th = np.arange(m)/m*TAU+b.u(); e = b.u(.72, .82)
        R0 = [o+(x*np.cos(t_)+y*np.sin(t_))*r*.8 for t_ in th]; R1 = [o+d*L*e+(x*np.cos(t_)+y*np.sin(t_))*r for t_ in th]; tip = o+d*L+x*r*b.u(-.3, .3)
        for j in range(m): j2 = (j+1) % m; f = b.u(.72, 1.12); nn = unit(x*np.cos((th[j]+th[j]+TAU/m)/2)+y*np.sin((th[j]+th[j]+TAU/m)/2)); b.emit([R0[j], R0[j2], R1[j2], R1[j]], [nn]*4, [(0, 0), (1, 0), (1, 1), (0, 1)], [(0, 1, 2), (0, 2, 3)], pt, shade=[f*.45, f*.45, f, f], var=0, raw=True); b.emit([R1[j], R1[j2], tip], [unit(nn+d*.6)]*3, [(0, 0), (1, 0), (.5, 1)], [(0, 1, 2)], pt, shade=[f*1.15]*3, var=0, raw=True)
    if light: b.light(0, s*1.0, 0, c0, k, rng, 0, 2 if bake else 0)
def stal(b, h, r, up=False, paint=ROCKC):
    """鍾乳石(up=石筍)"""
    n = 6; p = [(r*(1-t)**.75*(1+.12*np.sin(t*9+r*7)), t*h) for t in np.linspace(0, 1, n)]
    if up: b.lathe([(r*1.25, -.3)]+p, paint, seg=8, sharp=70)
    else: b.lathe([(q, -y) for q, y in p][::-1]+[(r*1.4, .6)], paint, seg=8, sharp=70)
def bone(b, a, c, r, col='#e6dcc4'): b.tube([a, tuple((A(a)*2+A(c))/3), tuple((A(a)+A(c)*2)/3), c], [r*1.5, r, r, r*1.5], Paint(BON, col, var=.05, us=1.5), seg=6)
def ribs(b, n=7, s=1.):
    """大きな獣の肋骨"""
    B = Paint(BON, '#ddd2ba', var=.06, us=1.); b.tube([(0, .25*s+.12*np.sin(i*.6), (i-n/2)*.62*s) for i in range(n+2)], .16*s, B, seg=6)
    for i in range(n):
        z = (i-n/2+.5)*.62*s; k = (1-abs(i/(n-1)-.45)*1.1)*s
        for q in (-1, 1):
            if b.u() < .12: continue
            b.tube([(0, .3*s, z), (q*.8*k, .75*k+.3*s, z+.05), (q*1.25*k, 1.5*k+.2*s, z+.12), (q*.95*k, 2.25*k+.1*s, z+.2), (q*.4*k, 2.55*k, z+.24)], [.09*s, .085*s, .07*s, .055*s, .03*s], B, seg=5)
def skull(b, s=1.):
    B = Paint(BON, '#e2d8c0', var=.05, us=1.); b.ball((0, .42*s, -.1*s), (.42*s, .40*s, .50*s), B, sub=2); b.box((0, .26*s, .52*s), (.46*s, .30*s, .80*s), B, r=.09*s, top=(.7, .9)); [b.ball((q*.24*s, .50*s, .26*s), (.13*s, .12*s, .10*s), INK, sub=1) for q in (-1, 1)]; [b.tube([(q*.3*s, .7*s, -.2*s), (q*.62*s, 1.0*s, -.45*s), (q*.66*s, 1.35*s, -.5*s)], [.10*s, .07*s, .02*s], B.dim(.8), seg=6) for q in (-1, 1)]; [b.prism([(x*s-.03*s, 0), (x*s+.03*s, 0), (x*s, -.14*s)], .84*s, .90*s, B) and None for x in (-.15, -.05, .05, .15)] if False else None
def gold(b, r=1.6, h=.7, seed=1):
    """金貨の山"""
    f = lambda P: np.hypot(np.hypot(P[:, 0], P[:, 2])/r, np.maximum(P[:, 1], 0)/h)*h-h+fbm(P, 1.1, 2, seed=seed)*.16*h; f2 = lambda P: np.maximum(f(P), -P[:, 1]-.25); V, F, N = iso(f2, (-r*1.2, -.3, -r*1.2), (r*1.2, h*1.3, r*1.2), .17 if r < 1.8 else .24, int(420*r)); P, F, N, U, _ = tri_uv(V, F, N, 2.2); b.emit(P, N, U, F, Paint(SCA, '#e6b64e', gloss=.95, var=0, us=2.2), shade=.85+.3*fbm(P, 2.3, 2, seed=3)[:, None], raw=True, var=0)
    for i in range(int(16*r)): a = b.u(0, TAU); q = r*np.sqrt(b.u(.02, 1.15)); y = max(0, h*(1-(q/r)**2)**.5 if q < r else 0); b.on((q*np.cos(a), y*.92+.03, q*np.sin(a), b.u(0, 6), b.u(-.6, .6), b.u(-.6, .6)), 'prism', circ(.085, 8), -.012, .012, GOLD, 0, True)
    if r > 1.2: b.on((.2, h*.8, .1, .4, .3), goblet); b.on((-.5, h*.7, .3, 1.4, 0, 1.2), goblet); b.on((r*.6, .10, -.2, .7), crown)
def goblet(b): b.lathe([(.09, 0), (.03, .03), (.025, .13), (.10, .20), (.115, .32), (.10, .32), (0, .22)], GOLD, seg=9)
def crown(b): b.lathe([(.17, 0), (.18, .10), (.165, .10), (.155, 0)], GOLD, seg=12); [b.on((.172*np.cos(t), .10, .172*np.sin(t), np.pi/2-t), 'prism', [(-.045, 0), (.045, 0), (0, .10)], -.008, .008, GOLD, 0, True) for t in np.arange(8)/8*TAU]
def coffer(b, open=.9): b.box((0, .28, 0), (.95, .56, .60), OAK, r=.03); [b.box((x, .28, 0), (.07, .58, .63), BRASS, r=.01) for x in (-.36, .36)]; b.on((0, .56, -.30, 0, -open), lambda b: (b.box((0, .12, .30), (.95, .24, .60), OAK, r=.08), [b.box((x, .12, .30), (.07, .27, .63), BRASS, r=.01) for x in (-.36, .36)])); [b.ball((b.u(-.35, .35), .58, b.u(-.2, .2)), .07, GOLD, sub=0) for _ in range(9)]

def rtint(P, n, cav):
    """岩の色: くぼみは青く沈み、張り出した角は明るい。湖のまわりは青みの石"""
    m = 1+.20*fbm(P, .12, 3, seed=31); st = np.sin((P[:, 1]+fbm(P*[1, .3, 1], .08, 2, seed=12)*2.4)*2.1); lake = 1-sstep(.8, 1.25, np.hypot((P[:, 0]-24)/31, (P[:, 2]+62)/25)); c = A([1.05, .98, .91])*(1-lake[:, None])+A([.86, .92, 1.16])*lake[:, None]; k = np.clip(cav, -1, 1)
    return (c*(m*(1+.10*st*sstep(.7, .1, np.abs(n[:, 1]))))[:, None])*(1-.42*np.clip(k, 0, 1)[:, None]*A([1.05, 1, .82])+.55*np.clip(-k, 0, 1)[:, None])*(1-.18*sstep(.2, -.8, n[:, 1:2]))
def mine():
    P = Plan(2.4); P.room(0, -6, 10.5, 0, 7.6).room(-11, -35, 8.2, -.9, 7).room(-28, -30, 6.4, -.5, 5.6).room(24, -62, 28.5, -2, 19, rz=21.5).room(58, -106, 17, -3.6, 13).room(83, -99, 6.8, -2.6, 6).room(16, -114, 11, -4, 16).room(16, -136, 9.4, -12, 19).room(12, -186, 29.5, -13, 31).room(-3, -62, 5.5, -1.6, 7)
    P.hall([(0, -14, 0), (-6, -23, -.4), (-11, -33, -.9)], 3.1, 5.4).hall([(-14, -33, -.9), (-24, -30, -.5)], 2.8, 5.).hall([(-10, -38, -.9), (-8, -50, -1.4), (-3, -60, -1.7), (3, -62, -2)], 3.2, 5.6).hall([(47, -71, -2), (55, -80, -2.4), (58, -92, -3.4)], 3.2, 5.6).hall([(72, -103, -3.4), (80, -100, -2.6)], 2.7, 5.).hall([(44, -110, -3.6), (34, -113, -3.9), (24, -114, -4)], 3.2, 5.6)
    P.hall([(8, -114, -4), (-2, -118, -5.6), (-7, -127, -8.4), (-3, -135, -10.8), (6, -137, -12)], 3.1, 5.4).hall([(15, -143, -12), (13, -156, -13)], 4.2, 7.5).hall([(16, -117, -4), (16, -134, -8)], 7.4, 17)
    I = Inner('mine', P, seed=11, margin=.35, wall_noise=.9); b = I.b; I.bump = .10; W = -2.62                                       # 湖の水面
    isl = lambda x, z: np.hypot(x-24.5, z+66.)-4.7; lake = lambda x, z: np.minimum((1-np.hypot((x-25)/17.5, (z+64)/12.2))*13.5+.9*np.sin(x*.7+1)*np.sin(z*.9), isl(x, z))
    pit = lambda x, z: sstep(-126.2, -124.9, z)                                                                   # 昇降機の縦穴のふち
    I.tops = [lambda x, z, y: y-1.7*sstep(-.6, 1.6, lake(x, z)), lambda x, z, y: np.where((np.abs(x-16) < 11.5) & (z > -134) & (z < -118), np.where(z > -125.5, -4., -12.), y), lambda x, z, y: y+np.where(np.hypot(x-58, z+106) < 19, 1.3*sstep(-115.5, -116.3, z)+1.2*sstep(-119, -119.8, z), 0)*0]
    I.block = [lambda x, z: lake(x, z) > .15, lambda x, z: (np.abs(x-16) < 11.5) & (np.abs(z+125.5) < .7)]
    hole = lambda P_: 5.6-np.hypot(P_[:, 0]-13, P_[:, 2]+197)+.8*fbm(P_, .35, 2, seed=4)-.05*np.abs(P_[:, 1]-20)
    crack = lambda P_: 1.1-np.hypot((P_[:, 0]-33)*.45, P_[:, 2]+55)+.4*fbm(P_, .6, 2, seed=6)
    I.cave((-40, -220, 94, 8), ROCKC, DIRT, step=.72, tris=41000, amp=1.25, fgrid=1.25, extra=lambda P_, a: np.maximum(np.maximum(np.maximum(a, np.minimum(np.minimum(3.7-np.abs(P_[:, 0]-16), 3.9-np.abs(P_[:, 2]+128.6)), np.minimum(P_[:, 1]+12.6, 8.6-P_[:, 1]))), np.where(P_[:, 1] > 8, hole(P_), -9)), np.where(P_[:, 1] > 9, crack(P_), -9)), skipfloor=lambda x, z: (lake(x, z) > 1.5) | ((np.abs(x-16) < 12) & (z < -118.2) & (z > -126.6)), yhi=7,
        tint=rtint,
        ftint=lambda P_, n, w: (1+.20*fbm(P_, .30, 3, seed=33)[:, None])*(.80+.20*sstep(-.5, 1.6, w)[:, None])*(1-.86*sstep(.1, 1.3, lake(P_[:, 0], P_[:, 2]))[:, None]))
    # ---- 入口の広間 ----
    I.spot('entry', 0, -1.5, 180); I.spot('exit', 0, 2.4, 0)
    with b.at(0, 0, 4.4):
        for z in (0, -2.2): b.on((0, 0, z), tset, 2.9, 4.1, 0)
        b.quad((-6, -.5, .6), (6, -.5, .6), (6, 7, .6), (-6, 7, .6), Paint(NON, '#cfe4f2', em=.9), both=True); [b.box((q*2.85, 2., .3), (1.1, 4.8, .8), RUB, r=.08) for q in (-1, 1)] if False else None
    I.light(0, 3.0, 3.6, '#dcecff', 5.5, 17, size=1.2, dyn=False); b.wall(0, 4.8, 7, .5, 0, -2, 8)
    I.on(-5.6, -9.4, 40, barrel); I.on(-6.4, -8.6, 0, barrel); I.on(-4.9, -10.4, 20, crate, .7, .6, .6); I.on(6.6, -8.2, -40, orebox); I.on(5.6, -11.4, -20, crate); I.put('mn_brazier', 4.0, -3.6); I.put('mn_ore', -6.4, -2.6, 30, sc=.8); b.on((6.9, 0, -5.4, -np.pi/2), rack, 1.8, 'axe', 4)
    MAIN = [(0, 3.4), (0, -8), (-1.5, -15), (-6, -23.5), (-10.4, -33), (-10.0, -40), (-8, -50), (-3, -58.5), (2.6, -57.4), (9, -50.4), (20, -46.6), (32, -46.4), (42.6, -51.6), (47.6, -61), (48.6, -70), (54.6, -79.4), (57.6, -92), (57, -101)]; rails(I, MAIN)
    rails(I, [(52, -108), (44, -110), (34, -113), (24, -114), (19, -115)])
    for i, (x, z, a) in enumerate(along([(-.8, -13.5), (-6, -23.5), (-10.4, -33)], 4.6)[:4]): I.on(x, z, a, tset, 2.75, 3.9, [1, 0, -1, 0][i])
    for i, (x, z, a) in enumerate(along([(-10.2, -40), (-8, -50), (-4, -57)], 4.8, 1.2)): I.on(x, z, a, tset, 2.85, 4.0, [-1, 0, 1, 0][i % 4])
    for i, (x, z, a) in enumerate(along([(48.4, -69), (54.6, -79.4), (57.6, -92)], 4.8, 2.)): I.on(x, z, a, tset, 2.85, 4.0, [1, 0, -1, 0, 1][i % 5])
    for i, (x, z, a) in enumerate(along([(43, -110.3), (34, -113), (27, -114)], 5., 1.)): I.on(x, z, a, tset, 2.85, 4.0, [0, 1, 0, -1][i % 4])
    for i, (x, z, a) in enumerate(along([(4, -114.8), (-2, -118), (-7, -127), (-3, -135)], 5., 1.)): I.on(x, z, a, tset, 2.75, 3.95, [1, 0, -1, 0, 1, 0][i % 6])
    # 曲がり角と小部屋
    I.put('mn_cart', -13.6, -38.6, 20); I.on(-15.6, -36.4, 0, orebox); I.on(-5.6, -38.4, 0, crystal, 6, .7, CRY, .5, True, 1.2, 9); I.on(-31.6, -33.4, 0, crystal, 7, .8, ['#7fe0e0', '#8fc4f0'], .5, True, 1.4, 10); I.on(-24.6, -26.2, 0, barrel); I.chest(-31.4, -28.6, 100); I.put('campfire', -27.4, -30.8, sc=.8); I.on(-26.0, -32.4, 30, crate, .6, .5, .5); I.on(-29.6, -28.2, 0, sack); b.on((-24.0, I.y(-24, -32.6)+2.5, -32.8), 'lantern', 0, 0, 0, arm=0, post=True, size=1.1, k=2.2, rng=12); b.beam((-24.0, -1, -33.0), (-24.0, 3.0, -33.0), .16, .16, LOG, r=.02); b.beam((-24, 2.9, -33.1), (-24, 2.9, -32.6), .1, .1, LOG, r=.01); I.ore(-28.6, -34.4); I.ore(-16.4, -31.4); I.put('mn_brazier', -8.0, -31.2)
    # ---- 地底湖 ----
    def span(x0, z0, x1, z1, y, n, w=1.35):
        L = np.hypot(x1-x0, z1-z0); a = np.arctan2(x1-x0, z1-z0); m = int(L/.34)
        with b.at((x0+x1)/2, y, (z0+z1)/2, a):
            for i in range(m): b.box((b.u(-.04, .04), -.05, -L/2+L*(i+.5)/m), (2*w+b.u(-.05, .12), .10, L/m-.025), PLANK.dim(b.u(.7, .95)), r=0, grain='x')
            [b.beam((q*(w-.25), -.22, -L/2), (q*(w-.25), -.22, L/2), .20, .26, LOG, r=0) for q in (-1, 1)]
            for i in range(n+1):
                z = -L/2+L*i/n
                for q in (-1, 1): b.beam((q*(w+.02), -2.6, z), (q*(w+.02), 1.05, z), .15, .15, LOG, r=.02)
                if i < n: [b.tube([(q*(w+.02), .95, z), (q*(w+.04), .72, z+L/n/2), (q*(w+.02), .95, z+L/n)], .022, ROPE, seg=4) for q in (-1, 1)]
            b.floor(0, 0, w-.05, L/2+.5, .02)
        for q, t in ((1, 0.), (-1, 1.)): c, s_ = np.cos(a), np.sin(a); X, Z = x0+(x1-x0)*t+c*q*w, z0+(z1-z0)*t-s_*q*w; b.on((X, y+1.35, Z), 'lantern', 0, 0, 0, arm=0, post=True, size=1.1, k=2.0, rng=12)
    span(6.6, -62.6, 20.2, -65.6, -1.86, 5); span(28.8, -66.6, 42.8, -63.8, -1.86, 5)
    I.on(24.6, -68.4, 0, crystal, 13, 2.3, ['#a988d8', '#977ae6', '#bda2ee'], .40, True, 4.6, 24); I.on(21.6, -68.2, 0, crystal, 6, 1., CRY, .55, False); I.on(27.6, -68.6, 0, crystal, 6, 1.1, CRY, .55, False)
    for x, z, s_, c, k in ((44.6, -76.4, 1.9, ['#8fc4f0', '#7fe0e0'], 3.6), (6.4, -77.6, 1.7, ['#a58af0', '#b79adf'], 3.4), (25, -80.4, 1.8, ['#7fe0e0', '#8fc4f0'], 3.6), (-1.4, -53.6, .9, CRY, 1.6), (13.6, -45.4, 1.1, ['#b79adf', '#e0a8d8'], 2.0), (50.2, -54.0, 1.2, ['#8fc4f0', '#b79adf'], 2.2), (36.6, -43.6, .8, ['#7fe0e0'], 1.4)): I.on(x, z, 0, crystal, 9, s_, c, .58, True, k, 10+5*s_, .7)
    for i in range(20):                                              # 天井の水晶と鍾乳石
        a = b.u(0, TAU); q = np.sqrt(b.u(.02, .9)); x, z = 24+26*q*np.cos(a), -62+19*q*np.sin(a); d, y0, h = I.dist(np.array([x]), np.array([z])); cy = float(y0[0]+h[0]*(.42+.58*np.sin(np.clip(d[0]/(h[0]*.85), 0, 1)*np.pi/2)))
        if i % 3 == 0: b.on((x, cy+.3, z, 0, np.pi), crystal, 7, b.u(1.1, 2.2), CRY, .55, True, 3.4, 16, .75, True)
        else: b.on((x, cy+.4, z), stal, b.u(1.6, 4.2), b.u(.3, .6))
    [I.on(x, z, 0, stal, b.u(.8, 2.), b.u(.3, .5), True) for x, z in ((2.6, -73.6), (0.4, -70), (48.6, -68.4), (12, -78.6), (34.6, -81), (51, -58), (19, -43.6), (46.8, -72.6))]
    I.chest(24.4, -63.9, 0); I.flower(27.0, -64.2); I.flower(8.6, -51.6); I.ore(4.4, -75.2); I.ore(39.4, -45.4); I.ore(50.4, -66.2)
    I.light(33, 13, -55, '#bcd8ff', 3.2, 26, size=1., dyn=False)
    for i in range(17):                                              # 湖を囲む壁の水晶(灯りは焼き込みだけ)
        a = i/17*TAU+.15; x, z = 24+27.4*np.cos(a), -62+20.4*np.sin(a)
        if abs(x-1) < 7 and abs(z+59) < 8 or abs(x-48) < 6 and abs(z+72) < 7: continue
        c = [['#b79adf', '#a58af0'], ['#7fe0e0', '#8fc4f0'], ['#d8a0e0', '#b79adf']][i % 3]; s_ = b.u(.8, 1.7); b.on((x, I.y(x, z)+b.u(-.2, 2.6)*(i % 2), z, np.arctan2(24-x, -62-z), .7), crystal, 7, s_, c, .6, True, 2.2*s_, 7+3*s_, .7, True)
    # ---- 採掘場 ----
    with b.at(63.6, I.y(63.6, -113), -113, -.5):                        # 木の起重機
        b.box((0, .25, 0), (2.2, .5, 2.2), RUB, r=.08); b.tube([(0, 0, 0), (0, 6.4, 0)], [.26, .2], LOG, seg=8); b.beam((0, 5.6, 0), (-4.6, 7.0, 1.2), .26, .3, LOG, r=.03); b.beam((0, 2.8, 0), (-2.4, 6.2, .6), .18, .2, LOG, r=.02); b.beam((0, 5.6, 0), (1.8, 5.4, -.5), .22, .26, LOG, r=.03); b.box((1.8, 5.0, -.5), (.8, .8, .8), RUB, r=.06); b.tube([(-4.5, 7.0, 1.2), (-4.5, 2.6, 1.2)], .03, IRON, seg=4); b.on((-4.5, 1.6, 1.2), orebox); b.post(0, 0, 1., 0, 4)
    I.put('mn_cart', 51.0, -108.2, 70, dy=.18); I.put('mn_ore', 47.0, -101.6, 10, sc=1.2); I.put('mn_ore', 68.6, -110.6, 70, sc=1.1); I.put('mn_ore', 56.6, -118.4, 0, sc=1.3); I.put('mn_cart2', 61.6, -97.2, 30); I.put('mn_brazier', 52.4, -99.6); I.put('mn_brazier', 66.4, -101.6); I.on(68.6, -106.4, -80, table, 1.7, .8); b.on((68.6, I.y(68.6, -106.4)+.75, -106.4), candle); b.on((68.6, I.y(68.6, -106.4)+.75, -105.9), books, 2)
    for x, z in ((49.4, -114.6), (66.6, -118.0), (72.2, -108.6), (60.0, -121.4)): I.on(x, z, b.u(0, 360), crystal, 5, .6, ['#e2b65c', '#f0c880'], .35, True, .9, 7); I.ore(x+.8, z+.9)
    [I.on(71.6, -100.6-i*.0, 0, pick) for i in range(0)]; I.on(44.8, -103.6, 30, orebox); I.on(46.4, -114.2, 0, barrel); I.on(47.2, -114.8, 0, barrel); [I.on(x, z, a, tset, 3.2, 5.2, 0) for x, z, a in ((74.0, -102.6, 68),)]
    for i, (x, z, h_) in enumerate(((69.0, -115.4, 5.4), (50.2, -117.6, 5.0))): b.on((x, I.y(x, z), z, [-.6, .7][i], -.22), ladder, h_)
    I.chest(86.4, -100.4, -100); b.on((84.4, I.y(84.4, -102.6)+2.4, -102.4), 'lantern', 0, 0, 0, arm=0, post=True, size=1.1, k=2.4, rng=13); b.beam((84.4, -3.6, -102.7), (84.4, .4, -102.7), .16, .16, LOG, r=.02); b.beam((84.4, .25, -102.8), (84.4, .25, -102.3), .1, .1, LOG, r=.01); I.on(87.4, -97.4, -70, crate, .9, .8, .8); I.on(87.0, -96.4, -40, crate, .7, .6, .6); I.on(80.4, -103.6, 0, barrel); I.on(81.2, -104.0, 30, barrel); I.put('mn_ore', 84.8, -94.6, 0, sc=.7); I.on(85.6, -96.0, 0, crystal, 7, .9, ['#7fe0e0', '#8fc4f0'], .5, True, 1.8, 10); I.ore(81.6, -95.8); I.on(82.4, -103.2, 0, skull, .8)
    # ---- 昇降機 ----
    x, z, y0, y1 = 16., -128.4, -12., -4.
    for q in (-1, 1):
        for r_ in (-1, 1): b.beam((x+q*1.75, y0-.3, z+r_*1.75), (x+q*1.75, 5.4, z+r_*1.75), .36, .36, LOG, r=.04); b.post(x+q*1.75, z+r_*1.75, .3, y0-1, 6)
    for y in (-8., -4.3, -.6, 2.4, 5.2):
        for q in (-1, 1): b.beam((x-1.9, y, z+q*1.75), (x+1.9, y, z+q*1.75), .24, .26, LOG, r=0); b.beam((x+q*1.75, y, z-1.9), (x+q*1.75, y, z+1.9), .24, .26, LOG, r=0)
    for y in (-8., -.6): [b.beam((x+q*1.75, y+.1, z-1.6), (x+q*1.75, y+2.9, z+1.6), .14, .16, LOG, r=0) for q in (-1, 1)]
    b.box((x, 5.7, z), (4.6, .3, 4.6), PLANK, r=.03); [b.on((x+q*.7, 6.7, z, np.pi/2), wheel, 1.0, .14, IRON, 8) for q in (-1, 1)]; b.tube([(x-1.6, 6.7, z), (x+1.6, 6.7, z)], .1, IRON, seg=6); [b.tube([(x+q*.7, 6.7, z), (x+q*.7, -3.0+3.4, z)], .035, IRON, seg=4) for q in (-1, 1)]
    with b.at(x, -4.06, z): b.box((0, -.08, 0), (3.0, .16, 3.0), PLANK, r=.02); [b.box((q*1.4, 1.6, r_*1.4), (.12, 3.3, .12), IRON, r=0) for q in (-1, 1) for r_ in (-1, 1)]; b.box((0, 3.3, 0), (3.0, .16, 3.0), PLANK, r=.02); [b.beam((-1.4, h_, q*1.4), (1.4, h_, q*1.4), .07, .07, IRON, r=0) for q in (-1,) for h_ in (.6, 1.1)]; b.on((0, 2.7, 0), 'lantern', 0, 0, 0, arm=0, post=True, size=1.2, k=2.4, rng=14)
    b.box((x, -4.12, -125.9), (3.2, .22, 1.6), PLANK, r=.02)
    for q in (-1, 1): [b.box((x+q*(2.2+i*1.7), -3.45, -124.7), (.16, 1.25, .16), LOG, r=.02) for i in range(5)]; b.beam((x+q*1.9, -2.95, -124.7), (x+q*9.2, -2.95, -124.7), .12, .14, LOG, r=.02); b.beam((x+q*1.9, -3.5, -124.7), (x+q*9.2, -3.5, -124.7), .09, .12, LOG, r=.02); b.on((x+q*2.2, -2.2, -124.7), 'lantern', 0, 0, 0, arm=0, post=True, size=1.15, k=2.2, rng=13)
    for i in range(23): b.box((x+b.u(-.1, .1), -4.06+b.u(-.012, .012), -117.26-.37*i), (23.4, .12, .345), PLANK.dim(b.u(.62, .86)), r=0, grain='x', skip='y-' if i < 16 else '')
    b.quad((3.5, -12, -123.4), (28.5, -12, -123.4), (28.5, -12, -127.9), (3.5, -12, -127.9), DIRT, n=(10, 3)); b.box((x, -4.22, -125.45), (23.4, .34, .3), LOG, r=.03); [b.beam((x+q, -4.3, -125.5), (x+q, -12.2, -125.9), .3, .3, LOG, r=.03) for q in (-9.5, -5.5, 5.5, 9.5)]
    I.spot('lift1', 16, -121.6, 180); I.spot('lift2', 16, -133.6, 180); I.put('mn_cart', 21.6, -115.4, 80); I.on(24.0, -120.0, 0, orebox); I.on(9.4, -121.4, 30, barrel); I.on(8.6, -120.6, 0, barrel); I.on(11.6, -106.0, 0, crate, .8, .7, .7); I.on(12.6, -105.8, .3, crate); I.put('mn_brazier', 22.4, -107.6); I.chest(9.0, -108.6, 40); I.ore(21.6, -142.4); I.on(8.6, -141.6, 0, crystal, 8, 1.0, ['#8fc4f0', '#7fe0e0'], .5, True, 2.0, 12); I.on(23.4, -139.6, 0, skull, 1.); I.on(22.0, -131.0, 0, stal, 1.6, .5, True)
    # ---- 竜の巣 ----
    cx, cz = 13., -199.; Y = -13.
    I.spot('boss', 12.5, -187.5, 0); I.spot('boss_c', 12.5, -170.5, 180); I.spot('nest', 13, -195.2, 180, y=None); 
    f = lambda P_: np.maximum(np.hypot(np.hypot(P_[:, 0], P_[:, 2])/5.6, P_[:, 1]/1.15)-1, -(np.hypot(np.hypot(P_[:, 0], P_[:, 2])/3.0, (P_[:, 1]-1.35)/1.05)-1)*1.)*1.1+.10*fbm(P_, .9, 2, seed=2)
    with b.at(cx, Y, cz):
        V, F, N = iso(f, (-6.4, -.4, -6.4), (6.4, 1.6, 6.4), .30, 1500); P_, F, N, U, _ = tri_uv(V, F, N, .6); b.emit(P_, N, U, F, Paint(FUR, '#94784e', var=0, us=.6), shade=1+.2*fbm(P_, .8, 2)[:, None], raw=True, var=0)
        for i in range(150):                                          # 巣の枝と骨
            a = b.u(0, TAU); r_ = b.u(3.0, 5.7); h_ = max(.12, 1.12-.42*((r_-3.9)/1.1)**2); L = b.u(1.4, 3.2); t = a+np.pi/2+b.u(-.5, .5); p0 = A([r_*np.cos(a), h_+b.u(-.1, .2), r_*np.sin(a)]); d = A([np.cos(t), b.u(-.12, .22), np.sin(t)])*L/2
            if i % 9 == 0: bone(b, tuple(p0-d*.8), tuple(p0+d*.8), .07)
            else: b.tube([tuple(p0-d), tuple(p0+A([0, .10, 0])), tuple(p0+d)], [.03, b.u(.06, .13), .03], Paint(BAR, b.pick(['#7a5f48', '#8d7054', '#6a5340']), us=.8), seg=4)
        for i in range(26): a = b.u(0, TAU); r_ = b.u(.2, 2.3); b.card((r_*np.cos(a), .36+.05*r_**2, r_*np.sin(a)), (np.cos(a)*.3, 1, np.sin(a)*.3), .9, .9, 6, b.pick(['#d8c088', '#c9ad74', '#e6d3a0']), roll=b.u(0, 6), sway=0)
    b.wall(cx, cz, 0, 0, 0, 0, 0) if False else None; I.block.append(lambda x, z: np.hypot(x-cx, z-cz) < 5.3); I.extra = {}; I.spots['egg'] = [cx, round(Y+.42, 3), cz, 0.]
    I.light(13, 13, -197, '#fff0cf', 9., 34, size=2.6, dyn=False); I.light(13, 1.5, -190, '#ffeccb', 4.2, 36, size=2.5, dyn=False)
    I.sun = [(unit(A([.10, 1., .10])), slin(hexc('#ffeac0'))*6.5, .05)]; I.sky = tuple(slin(hexc('#a9cdf0'))*3.4); I.bounce = 1.25
    I.shafts = [('nest', lambda k: [k.lathe([(r1, -13.2), (r0, 24)], Paint(NON, '#fff0cc', var=0), seg=20, c=(13, 0, -197)) for r0, r1 in ((4.6, 7.4), (3.0, 5.0), (1.5, 2.9))], lambda P_: .34*sstep(-13.4, -7, P_[:, 1])*(1-.35*sstep(6, 24, P_[:, 1]))), ('crack', lambda k: [k.lathe([(r1, -2.6), (r0, 16)], Paint(NON, '#bcd8ff', var=0), seg=14, c=(33, 0, -55), sq=.6) for r0, r1 in ((.9, 3.0), (.5, 1.6))], lambda P_: .30*sstep(-2.6, 5, P_[:, 1])), ('door', lambda k: [k.on((0, 2.2, 5., 0, np.pi/2+.10), lambda k, r0=r0, r1=r1: k.lathe([(r1, -13), (r0, 0)], Paint(NON, '#dcecff', var=0), seg=18)) for r0, r1 in ((2.4, 4.2), (1.7, 2.9), (.9, 1.6))], lambda P_: .13*sstep(-7.5, 4., P_[:, 2]))]
    for x, z, r_, h_ in ((33.6, -199.6, 2.8, 1.5), (-7.0, -201.6, 2.6, 1.4), (25.6, -208.4, 2.0, 1.1), (1.6, -209.0, 2.2, 1.2), (37.0, -188.8, 1.5, .8), (-11.6, -190.6, 1.4, .7)): I.on(x, z, 0, gold, r_, h_, int(abs(x))+1); b.post(x, z, r_*.8, Y-1, Y+2)
    for x, z, a, s_ in ((36.0, -179.6, 60, 1.5), (-12.4, -177.0, -50, 1.7), (30.4, -211.0, 20, 1.2)): I.on(x, z, a, ribs, 7, s_); b.post(x, z, 1.6*s_, Y-1, Y+2)
    for x, z, a, s_ in ((31.0, -174.0, 200, 1.4), (-8.0, -182.6, 60, 1.1), (20.6, -209.6, 160, 1.0), (-3.6, -169.0, 30, .8), (27.4, -165.4, 220, .8)): I.on(x, z, a, skull, s_); b.post(x, z, .6*s_, Y-1, Y+1.2)
    I.on(31.4, -203.8, -140, coffer); I.on(-5.4, -197.6, 120, coffer); I.chest(34.6, -193.6, -100); I.chest(-9.8, -196.6, 100); [b.on((x, Y, z, a, .16), sword, 1.3, .09, GOLD) for x, z, a in ((32.6, -198.4, .4), (-6.0, -200.4, 2.), (26.4, -207.4, 1.))]; b.on((34.4, Y+.9, -200.6, .6, -.5), shield, .9, '#35507a', 'star'); b.on((-8.0, Y+.8, -202.4, .3, -.6), shield, .8, '#c9553d', 'moon')
    for i in range(12):
        a = i/12*TAU+.2; r_ = 27.4+b.u(-1.2, 1.2); x, z = 12+r_*np.cos(a), -186+r_*np.sin(a)
        if z > -164 and abs(x-13) < 9: continue
        I.on(x, z, 0, stal, b.u(2.4, 6.5), b.u(.8, 1.5), True); b.post(x, z, 1.0, Y-1, Y+4)
    for i in range(30):
        a = b.u(0, TAU); q = b.u(7, 27); x, z = 12+q*np.cos(a), -186+q*np.sin(a)
        if np.hypot(x-13, z+197) < 8: continue
        d, y0, h = I.dist(np.array([x]), np.array([z])); cy = float(y0[0]+h[0]*(.42+.58*np.sin(np.clip(d[0]/(h[0]*.85), 0, 1)*np.pi/2))); b.on((x, cy+.6, z), stal, b.u(2., 6.5), b.u(.4, .9))
    for i in range(110):                                             # 光の落ちる所の草花
        a = b.u(0, TAU); q = b.u(5.4, 9.6); x, z = cx+q*np.cos(a), cz+3+q*np.sin(a)
        if I.dist(np.array([x]), np.array([z]))[0][0] < 1: continue
        y = I.y(x, z); b.card((x, y-.02, z), (b.u(-1, 1), .5, b.u(-1, 1)), .5, .42, 3 if i % 3 else 0, b.pick(['#8fb068', '#a9c27a', '#7a9a58']), anchor=0, sway=.1) if i % 5 else b.card((x, y+.12, z), (b.u(-.3, .3), 1, b.u(-.3, .3)), .55, .55, 2, b.pick(['#f4efe4', '#b79adf']), roll=b.u(0, 6), sway=.05)
    for i in range(34):                                              # 穴の縁から垂れる蔓
        a = b.u(0, TAU); q = 5.6+b.u(-.5, .9); x, z = 13+q*np.cos(a), -197+q*np.sin(a); L = b.u(2.6, 6.); b.card((x, 17.5+b.u(-1.5, 1.), z), (np.cos(a+b.u(-.7, .7)), 0, np.sin(a)), 2.2, L, 5, b.pick(['#7da05c', '#94b268', '#5f8448']), anchor=1, sway=.35)
    for x, z, k in ((5.6, -161.6, 2.2), (20.0, -161.0, 2.2)): I.put('mn_brazier', x, z)
    I.light(33, -9, -196, '#ffc46a', 2.4, 15); I.light(-7, -9, -198, '#ffc46a', 2.4, 15); I.flower(21.4, -196.4); I.flower(5.4, -193.0); I.flower(17.0, -204.6)
    # ---- 部屋 ----
    I.room('hall', 0, -7, 7.5, 21); I.room('bend', -11, -35.5, 6.4, 22); I.room('pocket', -28, -30.4, 4.6, 22); I.room('shore', 28, -47.5, 5, 23); I.room('east', 47, -60, 5, 24); I.room('quarry', 57.4, -106, 12, 25); I.room('store', 83, -99, 4.8, 26); I.room('lift', 16, -114, 8, 27); I.room('landing', 14.6, -138.6, 5.6, 28); I.room('nest', 12.5, -184, 22, 26, False)
    I.mirror = dict(y=W, box=[-4, -86, 56, -40], tint='#7f8fb8'); I.lakes = [lambda k: k.quad((5, W, -49), (45, W, -49), (45, W, -79), (5, W, -79), Paint(NON, '#2f5f7c', slot=WATER, var=0), n=(24, 18))]
    I.zones = [dict(x=24, z=-62, r=22, f=10, air=dict(up='#8f9cf0', dn='#5a62b0', amb=.20, fog='#2a2f58', d=.007)), dict(x=12, z=-188, r=27, f=14, air=dict(up='#b4a68c', dn='#7a6448', amb=.17, fog='#3a3440', d=.006))]
    I.air = dict(up='#a8937c', dn='#7a5c4a', amb=.17, body=1.9, fog='#2c2126', d=.010, max=.80, key='#ffe9c8', keyk=.55, keyd=[.18, .95, .22], shadow=.7, sky='#a9cdf0', far=120); I.pal = {1: '#d9c9ab', 2: '#66718a', 3: '#8a6248', 4: '#c9553d'}
    return I.finish((-40, -220, 94, 8))
