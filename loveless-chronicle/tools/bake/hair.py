"""髪型。すべて房(lock)のあつまり"""
from body import *
def _r(seed): return np.random.default_rng(seed)
def cap_base(B, back=-30, side=-8, front=30, off=.007):
    """地肌をおおう土台。生えぎわより前は切る"""
    H = B.H; e = ell(H+[0, .030, -.014], (.0920+off, .1010+off, .1080+off))
    def cut(p):
        q = p - A3(H+[0, .030, -.014]); el = np.degrees(np.arctan2(q[:, 1], np.sqrt(q[:, 0]**2+q[:, 2]**2))); az = np.abs(np.degrees(np.arctan2(q[:, 0], q[:, 2]))); lim = np.where(az < 62, front - (az/62)**3*8, np.where(az < 100, front-8 + (side-front+8)*np.clip((az-62)/22, 0, 1), side + (back-side)*np.clip((az-100)/30, 0, 1))); return (lim - el)/57.3*.105
    return I(.006, e, S(cut))
def rows(B, spec, seed, k=.0055, base=None):
    """spec: [(方位の列, 仰角, 長さ, 太さ, 引数)]"""
    r = _r(seed); L = [base] if base is not None else []
    for azs, el, ln, w, kw in spec:
        for i, a in enumerate(azs):
            j = r.uniform(-1, 1, 5); q = dict(kw); to = q.pop('spread', 0); L.append(B.lock(a+j[0]*3, el+j[1]*3, ln*(1+j[2]*.13), w*(1+j[3]*.12), to=a*(1+to)+j[4]*7, ph=j[0]*3, **q))
    return U(k, *L)
rng_ = lambda a, b, n: list(np.linspace(a, b, n))
nape = lambda ln, n=7, el=4: (rng_(124, 236, n), el, ln, .0175, dict(lift=(.001, .006), drop=-20, out=-.34, tip=.05))      # えりあし。うなじに沿って細くなる
def bangs(B, spec, seed, lift=(.006, .018), sq=.40, fine=5, tip=.05):
    """前髪。spec: [(方位, 仰角, 長さ, 太さ, 先の方位)]"""
    r = _r(seed); L = [B.lock(a, e, l, w, to=t, lift=lift, drop=-70, sq=sq, n=10, tip=tip, turn=1.7, root=.7) for a, e, l, w, t in spec]
    for i in range(fine): a, e, l, w, t = spec[int(r.integers(len(spec)))]; d = r.uniform(-9, 9); L.append(B.lock(a+d, e, l*r.uniform(.86, 1.08), w*.36, to=t+d*1.7, lift=(lift[0]+.004, lift[1]+.003), drop=-70, sq=.7, n=10, tip=.05, turn=1.7))
    return U(.0045, *L)
def short(B):
    b = cap_base(B, -32, -8, 36); F = bangs(B, [(-58, 72, .150, .0215, -72), (-36, 78, .155, .0260, -46), (-12, 80, .150, .0270, -20), (10, 80, .128, .0230, 20), (30, 78, .152, .0265, 44), (54, 72, .152, .0225, 70)], 2, lift=(.008, .023))
    return U(.0045, F, rows(B, [([-88, -76, 76, 88], 58, .150, .0205, dict(lift=(.005, .015), drop=-60, tip=.05)), (rng_(100, 260, 8), 62, .185, .0265, dict(lift=(.006, .020), drop=-20, out=.30, tip=.06)), (rng_(108, 252, 7), 30, .145, .0225, dict(lift=(.004, .013), drop=-20, out=.35, tip=.05)), nape(.118), (rng_(8, 344, 11), 79, .128, .0180, dict(lift=(.008, .024), drop=-60, spread=.10, tip=.04))], 3, base=b))
def swept(B):
    b = cap_base(B, -32, -8, 40); L = [b]; r = _r(5); H = B.H
    for i, x in enumerate(np.linspace(-.066, .066, 9)):
        j = r.uniform(-1, 1, 3); y0 = .098 - (x/.09)**2*.028; p = [H+[x*.92, y0-.012, .088-abs(x)*.25], H+[x*1.0, y0+.028+j[0]*.004, .066], H+[x*1.08, y0+.040+j[1]*.006, .015], H+[x*1.12, y0+.024, -.055], H+[x*1.05, y0-.030, -.112], H+[x*.95, y0-.088+j[2]*.012, -.132]]; L.append(tube(p, [.013, .021, .023, .023, .020, .005], .55, [[0, .5, 1], [0, 1, .4], [0, 1, 0], [0, 1, -.5], [0, .4, -1], [0, .2, -1]]))
    L.append(B.lock(16, 66, .105, .013, to=30, lift=(.006, .020), drop=-60)); L.append(rows(B, [(rng_(100, 260, 9), 26, .128, .0195, dict(lift=(.002, .010), drop=-24, out=.06, tip=.05)), nape(.112), ([-80, 80], 36, .085, .018, dict(lift=(.002, .006), drop=-60))], 6)); return U(.006, *L)
def bob(B):
    b = cap_base(B, -34, -12, 36); F = bangs(B, [(-50, 74, .158, .0235, -58), (-30, 78, .160, .0265, -34), (-8, 80, .152, .0265, -10), (14, 80, .150, .0255, 14), (34, 78, .160, .0260, 38), (53, 74, .158, .0230, 60)], 12, lift=(.007, .019), fine=6)
    return U(.0045, F, rows(B, [([-76, -64, 64, 76], 62, .262, .0205, dict(lift=(.008, .019), drop=-16, out=-.10, tip=.10)), ([-94, 94], 60, .268, .027, dict(lift=(.008, .022), drop=-12, out=-.12, tip=.22)),
        (rng_(108, 252, 8), 64, .300, .031, dict(lift=(.008, .025), drop=-14, out=-.12, tip=.25)), (rng_(100, 260, 7), 34, .235, .029, dict(lift=(.006, .016), drop=-14, out=-.18, tip=.35)), ([40, 100, 160, 220, 280, 330], 85, .13, .026, dict(lift=(.010, .022), drop=-60, tip=.1))], 11, k=.0045, base=b))
def wolf(B):
    b = cap_base(B, -34, -10, 34); return rows(B, [(rng_(-56, 56, 8), 76, .142, .021, dict(spread=-.10, lift=(.005, .019), drop=-60)), ([-78, -68, 68, 78], 58, .205, .019, dict(lift=(.005, .014), drop=-14, out=.10)), (rng_(100, 260, 8), 64, .215, .026, dict(lift=(.005, .018), drop=-16, out=.35)),
        (rng_(112, 248, 8), 26, .235, .022, dict(lift=(.004, .012), drop=-16, out=.12, tip=.08)), (rng_(30, 330, 7), 86, .10, .023, dict(lift=(.010, .026), drop=-60))], 21, base=b)
def pony(B):
    b = cap_base(B, -42, -14, 36, .009); H = B.H; L = [rows(B, [(rng_(-46, 46, 6), 74, .124, .021, dict(spread=.12, lift=(.005, .015), drop=-60)), ([-72, 72], 60, .225, .0145, dict(lift=(.005, .012), drop=-10, out=.02, tip=.06))], 31, base=b)]
    for a in np.linspace(-150, 150, 13):
        q0, d0 = B.scalp(a, 18 if abs(a) > 70 else 62, .004); e = H+[0, .062, -.128]; m = (q0+e)/2 + d0*.018; m2, _ = B.scalp(a*.5+(180 if a > 0 else -180)*.5, 34, .010); L.append(tube([q0, (q0+m2)/2+d0*.010, m2, e], [.012, .020, .019, .012], .5, [d0, d0, d0, [0, .3, -1]]))
    r = _r(8)
    for i in range(8):
        a = i/8*6.28; j = r.uniform(-1, 1, 4); o = np.array([np.cos(a)*.018, np.sin(a)*.014, 0]); L.append(tube([H+[0, .062, -.120]+o*.4, H+[0, .058, -.165]+o*1.2, H+[j[0]*.01, -.010, -.196]+o*1.9, H+[j[1]*.02, -.12, -.190]+o*2.0, H+[j[2]*.03, -.24+j[3]*.03, -.170]+o*1.3], [.011, .019, .023, .020, .003]))
    return U(.0055, *L), torus(H+[0, .062, -.134], .017, .007, (0, .1, 1))
def long(B, wave=0.0, L0=.50, seed=41, bang=.134, side=.42):
    b = cap_base(B, -36, -12, 34, .009); return rows(B, [(rng_(-50, 50, 7), 76, bang, .0225, dict(spread=.05, lift=(.005, .015), drop=-60)), ([-72, -62, 62, 72], 62, side, .0185, dict(lift=(.006, .013), drop=-10, out=.02, wave=wave*.6, n=12, gz=.06, tip=.06)), ([-96, 96], 60, L0*.92, .024, dict(lift=(.006, .016), drop=-10, out=.03, wave=wave, n=13)),
        (rng_(110, 250, 9), 66, L0+.08, .030, dict(lift=(.006, .020), drop=-12, out=.05, wave=wave, n=14, tip=.10)), (rng_(118, 242, 7), 30, L0, .030, dict(lift=(.004, .012), drop=-12, out=.02, wave=wave, n=13, tip=.12)), (rng_(20, 340, 6), 86, .13, .026, dict(lift=(.008, .015), drop=-60))], seed, base=b)
def bun(B):
    b = cap_base(B, -42, -14, 38, .009); H = B.H; L = [rows(B, [([-34, -14, 14, 34], 70, .100, .024, dict(spread=1.1, lift=(.004, .010), drop=-60)), ([-70, 70], 52, .13, .012, dict(lift=(.004, .010), drop=-20, tip=.06))], 51, base=b), U(.012, ball(H+[0, .075, -.128], .046), torus(H+[0, .075, -.122], .036, .017, (0, .25, 1)))]
    for a in np.linspace(-160, 160, 13): q0, d0 = B.scalp(a, 10 if abs(a) > 70 else 58, .004); m2, _ = B.scalp(a*.45+(180 if a > 0 else -180)*.55, 36, .008); L.append(tube([q0, m2, H+[0, .070, -.110]], [.014, .020, .014], .5, [d0, d0, [0, .3, -1]]))
    return U(.006, *L)
def twin(B):
    b = cap_base(B, -42, -14, 34, .009); H = B.H; L = [rows(B, [(rng_(-48, 48, 7), 76, .130, .022, dict(lift=(.005, .015), drop=-60))], 61, base=b)]
    for sx in (-1, 1):
        for i in range(5): a = i/5*6.28; o = np.array([0, np.cos(a), np.sin(a)])*.014; L.append(tube([H+[sx*.092, .040, -.030]+o*.3, H+[sx*.140, .045, -.030]+o, H+[sx*.172, -.020, -.020]+o*1.5, H+[sx*.165, -.115, -.010]+o*1.2, H+[sx*.150, -.19, 0]+o*.4], [.012, .020, .023, .019, .003]))
    return U(.0055, *L)
def spiky(B):
    b = cap_base(B, -32, -8, 34); return rows(B, [nape(.105), (rng_(-54, 54, 6), 72, .100, .025, dict(spread=.3, lift=(.006, .030), drop=-60, tip=.04)), (rng_(75, 285, 9), 50, .120, .027, dict(lift=(.004, .038), drop=-60, tip=.04)), (rng_(100, 260, 7), 18, .095, .024, dict(lift=(.004, .026), drop=-30, out=.6, tip=.04)), (rng_(0, 320, 8), 80, .080, .025, dict(lift=(.012, .045), drop=-60, tip=.04))], 71, base=b)
def mane(B):      # 長く荒れた髪(シオン)
    b = cap_base(B, -36, -12, 36, .009); return rows(B, [(rng_(-54, 54, 7), 78, .190, .019, dict(spread=-.02, lift=(.006, .024), drop=-60, tip=.05)), ([-76, -64, 64, 76], 62, .36, .0185, dict(lift=(.006, .016), drop=-8, out=.05, wave=.005, n=12, tip=.04)), (rng_(96, 264, 11), 66, .66, .027, dict(lift=(.006, .024), drop=-12, out=.10, wave=.008, n=15, tip=.05)), (rng_(110, 250, 8), 30, .60, .027, dict(lift=(.004, .014), drop=-12, out=.05, wave=.008, n=14, tip=.05))], 81, base=b)
def bald(B): H = B.H; return rows(B, [(rng_(92, 268, 11), 4, .062, .020, dict(lift=(.002, .008), drop=-40, tip=.3)), (rng_(100, 260, 9), 16, .050, .018, dict(lift=(.001, .005), drop=-40, tip=.4))], 91)
def beard(B, L=.10, full=True):
    H = B.H; r = _r(101); q = []
    for a in np.linspace(-1, 1, 11 if full else 5):
        j = r.uniform(-1, 1, 3); x = a*.066*(1 if full else .35); y0 = -.052 + a*a*.052 if full else -.082; z0 = .092 - a*a*.075; q.append(tube([H+[x, y0, z0-.004], H+[x*1.0, y0-.028, z0+.010], H+[x*.72+j[0]*.004, y0-.03-L*.55, z0+.006-abs(a)*.004], H+[x*.40+j[1]*.004, y0-.03-L*(1-.35*a*a), z0-.012]], [.010, .0185, .0165, .003], .6, [[a, 0, 1]]*4))
    if full: q += [tube([H+[sx*.004, -.050, .104], H+[sx*.022, -.054, .099], H+[sx*.046, -.068, .082]], [.0062, .0085, .002]) for sx in (-1, 1)]
    return U(.005, *q)
