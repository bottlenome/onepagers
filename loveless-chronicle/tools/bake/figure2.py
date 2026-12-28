"""衣装の部品(鎧・外套・帽子など)"""
from figure import *
def lathe(c, prof, ax=(0, 1, 0), th=.005, sx=1.0, sz=1.0):
    """回転体の殻。prof: [(高さ, 半径)]"""
    P = A3(prof); c = A3(c)
    def f(p):
        q = p - c; r = np.sqrt((q[:, 0]/sx)**2 + (q[:, 2]/sz)**2); X = np.stack([q[:, 1], r], 1); best = np.full(len(p), 1e9, F)
        for i in range(len(P)-1):
            a, b = P[i], P[i+1]; ba = b-a; h = np.clip(((X-a) @ ba)/float(ba @ ba), 0, 1); best = np.minimum(best, np.linalg.norm(X-a-h[:, None]*ba, axis=1))
        return (best - th)*min(sx, sz, 1)
    return S(f)
class Fig2(Fig):
    def pants(s, slot='sub', y0=.34, off=.010, bag=.008, tris=1700, tone=.45, surf='cloth'): s.add(U(.02, s.torso(off*.6, .85, 1.05), s.leg(off, y0, .96, bag=bag)), tris, slot, surf, bones=['hips', 'spine']+LEGS, tone=tone)
    def top(s, slot='main', off=.014, y0=.92, y1=1.405, sl=1.0, soff=.012, flare=.004, puff=0.0, droop=0.0, tris=3200, tone=.5, surf='cloth', shade=None, gloss=.12):
        s.add(U(.022, s.torso(off, y0, y1), s.sleeve(soff, sl, flare, puff=puff, droop=droop)) if sl else I(.004, s.torso(off, y0, y1), S(lambda p: -(s.B.arm(p) - .014))), tris, slot, surf, bones=UP, step=.0068, shade=shade, tone=tone, gloss=gloss)
    def cuff(s, t0, t1, off, slot='trim', surf='cloth', flare=0.0, tris=380, gloss=.3, tone=.5, droop=0.0, em=0.0): s.add(s.sleeve(off, t1, flare, t0=t0, droop=droop), tris, slot, surf, bones=ARM_L+ARM_R, gloss=gloss, tone=tone, em=em)
    def robe(s, y0=1.05, y1=.10, r0=(.136, .106), r1=(.27, .24), slot='main', tris=2600, wave=8, amp=.05, pw=.85, hem='trim', hw=.028, front=None, tone=.5, ph=0.0, bones=('hips',), surf='cloth', th=.007):
        k = dict(th=th, wave=wave, amp=amp, pw=pw, ph=ph); d = s.skirt(y0, y1, r0, r1, **k)
        cut = None if front is None else S(lambda p: -np.maximum(np.maximum(front*np.clip((s.Y(y0)-p[:, 1])/s.Y(y0-y1), 0, 1)**.7+.004 - np.abs(p[:, 0]), -p[:, 2]), -9))
        s.add(d if cut is None else D(.004, d, S(lambda p: np.maximum(np.abs(p[:, 0]) - (front*np.clip((s.Y(y0)-p[:, 1])/s.Y(y0-y1), 0, 1)**.7+.002), -p[:, 2]))), tris, slot, surf, skirt=1, bones=list(bones), tone=tone)
        if hem:
            h = I(.002, s.skirt(y0, y1, r0, r1, **{**k, 'th': th+.004}), slab(1, s.Y(y1)-.002, s.Y(y1)+hw)); h = h if front is None else D(.004, h, S(lambda p: np.maximum(np.abs(p[:, 0]) - (front*np.clip((s.Y(y0)-p[:, 1])/s.Y(y0-y1), 0, 1)**.7+.002), -p[:, 2]))); s.add(h, 900, hem, 'cloth', skirt=1, bones=list(bones), gloss=.4)
    def panel(s, x, w, y0, y1, r0, r1, slot='sub', side=1, tris=420, off=.012, wave=8, amp=.05, pw=.85, tone=.5, trim=None, w1=None, ph=0.0, em=0.0):   # 前後の垂れ布
        w1 = w1 or w; fl = lambda t: s.skirt(y0, y1, r0, r1, th=t, wave=wave, amp=amp, pw=pw, ph=ph); wx = lambda p: w + (w1-w)*np.clip((s.Y(y0)-p[:, 1])/s.Y(y0-y1), 0, 1)
        s.add(I(.002, fl(off), S(lambda p: np.maximum(np.abs(p[:, 0]-x) - wx(p), -side*p[:, 2]))), tris, slot, skirt=1, bones=['hips'], tone=tone, em=em)
        if trim: s.add(I(.002, fl(off+.004), S(lambda p: np.maximum(np.maximum(np.abs(p[:, 0]-x) - wx(p)-.002, wx(p)-.012 - np.abs(p[:, 0]-x)), -side*p[:, 2]))), 420, trim, skirt=1, bones=['hips'], gloss=.4)
    def bib(s, w, y0, y1, off, slot='sub', x=0, side=1, tris=420, trim=None, tone=.5, surf='cloth', gloss=.15, em=0.0):   # 胴に沿う布
        b = lambda ww, o: I(.003, s.B.torso.off(o), S(lambda p: np.maximum(np.maximum(np.abs(p[:, 0]-x) - ww, -side*p[:, 2]), np.maximum(s.Y(y0)-p[:, 1], p[:, 1]-s.Y(y1))))); s.add(b(w, off), tris, slot, surf, bones=TOR, tone=tone, gloss=gloss, em=em)
        if trim: s.add(D(.002, b(w+.002, off+.004), S(lambda p: np.abs(p[:, 0]-x) - w+.010)), 420, trim, bones=TOR, gloss=.4)
    def breast(s, off=.026, y0=1.10, y1=1.375, slot='metal', trim='trim', ridge=.010, tris=2200, gloss=.85, tone=.5, surf='metal', arm=.020):
        B = s.B; b = B.bk; base = U(.05, B.torso.off(off), ell((0, s.Y(1.26), .035*b), (.112*b+off, .12*s.B.h, .082*b+off+ridge))); lim = S(lambda p: np.maximum(np.maximum(s.Y(y0) - .035*np.exp(-(p[:, 0]/.05)**2) - p[:, 1], p[:, 1] - s.Y(y1) + .055*np.exp(-(p[:, 0]/.055)**2)*(p[:, 2] > 0)), -(B.arm(p) - arm)))
        s.add(I(.006, base, lim), tris, slot, surf, bones=['spine', 'chest', 'neck'], gloss=gloss, tone=tone, step=.0062)
        if trim:
            e = I(.004, base.off(.004), S(lambda p: np.abs(lim(p)+.008) - .008)); s.add(e, 1500, trim, 'metal', bones=['spine', 'chest', 'neck'], gloss=.85, step=.005)
    def pauldron(s, r=.088, lames=2, slot='metal', trim='trim', side=0, up=.010, tris=700, out=.012, spike=0, surf='metal', tone=.5, glow=False):
        q0 = s.B.J['armL'] + A3((out, up, 0)); D0 = A3(s.B.ad); n = A3((-.62, -.95, 0)); n = n/np.linalg.norm(n); bn = ['clavL', 'armL'] if side > 0 else ['clavR', 'armR'] if side < 0 else ['clavL', 'armL', 'clavR', 'armR']
        fin = lambda d: d.mir() if side == 0 else d if side > 0 else S(lambda p: d(p*A3([-1, 1, 1])))
        for i in range(lames+1):
            q = q0 + D0*(.034*i) ; rr = r*(1.0 - .02*i); m = 1.0-.05*i; e = ell(q, (rr*1.05*m, rr*.95*m, rr*1.05*m)); k = plane(n, float(n @ q) + .012); s.add(fin(I(.005, e.sh(.005), k, slab(0, .02, 9))), tris, slot, surf, bones=bn, gloss=.85, step=.0055, power=2, tone=tone-.03*i)
            if trim: s.add(fin(I(.004, U(0, *[S(lambda p, q=q, rr=rr: np.sqrt((np.sqrt(np.maximum((((p-q)/A3((1.05*m, .95*m, 1.05*m)) - np.outer(((p-q)/A3((1.05*m, .95*m, 1.05*m))) @ n, n))**2).sum(1), 0)) - rr*.985)**2 + (((p-q) @ n) - .010)**2) - .0068)]), slab(0, .02, 9))), 560, trim, 'metal', bones=bn, gloss=.85, step=.0046, power=2)
        if spike: s.add(fin(cap(q0+A3((.02, r*.8, 0)), q0+A3((.05, r*.8+spike, 0)), .018, .002)), 160, trim or slot, 'metal', bones=bn, power=2, step=.005)
        if glow: s.add(fin(I(.002, ell(q0, (r*1.09, r*.99, r*1.09)).sh(.004), S(lambda p: np.abs(p[:, 2]-q0[2])-.006), plane(n, float(n @ q0)))), 200, 'glow', 'none', bones=bn, em=.9, power=2, step=.005)
    def vambrace(s, t0=.60, t1=.95, off=.014, slot='metal', trim='trim', flare=.004, side=0, surf='metal', gloss=.85, tone=.5):
        fin = lambda d: d if side == 0 else I(0, d, S(lambda p: -side*p[:, 0])); bn = ['foreL', 'foreR'] if side == 0 else ['foreL'] if side > 0 else ['foreR']; s.add(fin(s.sleeve(off, t1, flare, t0=t0)), 700, slot, surf, bones=bn, gloss=gloss, step=.0058, tone=tone)
        if trim: s.add(fin(s.sleeve(off+.005, t0+.05, 0, t0=t0-.008)), 340, trim, 'metal', bones=bn, gloss=.85, step=.005)
    def greave(s, y0=.10, y1=.48, off=.016, slot='metal', trim='trim', knee=True, surf='metal', gloss=.85, tone=.5):
        s.add(s.leg(off, y0, y1), 1000, slot, surf, bones=['shinL', 'shinR'], gloss=gloss, step=.0065, tone=tone); s.add(I(.005, s.B.foot.off(off*.8), slab(1, .002, s.Y(.13))), 700, slot, surf, bones=['footL', 'toeL', 'footR', 'toeR'], gloss=gloss, tone=tone-.05)
        if trim: s.add(s.leg(off+.005, y1-.03, y1+.004), 380, trim, 'metal', bones=['shinL', 'shinR'], gloss=.85, step=.005)
        if knee: k = s.B.J['shinL']; s.add(U(.01, ell(k+A3((0, .018, .040)), (.044, .052, .026)), ell(k+A3((0, .030, .056)), (.018, .030, .016))).mir(), 420, slot, surf, bones=LEGS, gloss=gloss, tone=tone+.04)
    def tasset(s, n=5, y0=1.02, y1=.80, r0=(.150, .118), r1=(.186, .158), slot='metal', trim='trim', gap=True, tris=1200, th=.007, surf='metal', gloss=.85, tone=.5):
        fl = lambda t: s.skirt(y0, y1, r0, r1, th=t); m = lambda w: S(lambda p: w - np.abs(np.sin(np.arctan2(p[:, 0], p[:, 2])*n/2+np.pi/2*(n % 2 == 0)))*.12); s.add(I(.006, fl(th), S(lambda p: -(m(.012)(p))*-1)) if gap else fl(th), tris, slot, surf, skirt=.8, bones=['hips'], gloss=gloss, step=.006, tone=tone)
        if trim: s.add(I(.003, fl(th+.004), slab(1, s.Y(y1)-.002, s.Y(y1)+.016), S(lambda p: m(.012)(p))), 700, trim, 'metal', skirt=.8, bones=['hips'], gloss=.85, step=.0052)
    def collar(s, y=1.40, h=.06, r=(.078, .070), r1=(.092, .086), slot='main', open=.04, th=.006, tris=600, trim=None, back=0.0, surf='cloth', gloss=.2, tone=.5, bones=('chest', 'neck')):
        b = s.B.bk**.5
        def f(p): t = np.clip((p[:, 1]-s.Y(y))/h, 0, 1.4); rx = (r[0]+(r1[0]-r[0])*t)*b; rz = (r[1]+(r1[1]-r[1])*t)*b; z = p[:, 2]+.018; k = np.sqrt((p[:, 0]/rx)**2+(z/rz)**2); top = s.Y(y)+h*(1+back*np.clip(-z/rz, -1, 1)); return np.maximum(np.abs((k-1)*min(r)*b*.95)-th, np.maximum(s.Y(y)-.02-p[:, 1], p[:, 1]-top))
        d = S(f); o = S(lambda p: np.maximum(np.abs(p[:, 0]) - open*(.5+np.clip((p[:, 1]-s.Y(y))/h, 0, 1.4)), -p[:, 2]-.0)); s.add(D(.004, d, o) if open else d, tris, slot, surf, bones=list(bones), step=.0055, gloss=gloss, tone=tone)
    def capelet(s, y0=1.42, y1=1.13, r0=(.075, .072), r1=(.275, .185), slot='sub', trim='trim', tris=1700, wave=7, amp=.04, th=.006, pw=.62, tone=.5, surf='cloth', hw=.018):
        k = dict(th=th, wave=wave, amp=amp, pw=pw, c0=(0, -.016), c1=(0, -.012)); d = s.skirt(y0, y1, r0, r1, **k); s.add(d, tris, slot, surf, bones=['chest', 'clavL', 'armL', 'clavR', 'armR'], power=3, it=14, tone=tone)
        if trim: s.add(I(.002, s.skirt(y0, y1, r0, r1, **{**k, 'th': th+.004}), slab(1, s.Y(y1)-.002, s.Y(y1)+hw)), 800, trim, bones=['chest', 'clavL', 'armL', 'clavR', 'armR'], power=3, it=14, gloss=.4)
    def fur(s, y=1.40, r=.120, t=.040, slot='sub', tone=.62, sz=.82, tris=1800, dy=.0):
        c = A3((0, s.Y(y), -.016)); b = s.B.bk; T = S(lambda p: (lambda q: np.sqrt((np.sqrt((q[:, 0])**2+(q[:, 2]/sz)**2)-r*b)**2+(q[:, 1]+dy*np.abs(q[:, 0]))**2)*.9 - t)(p-c)); g = np.random.default_rng(4); D3 = g.normal(size=(26, 3)); D3 /= np.linalg.norm(D3, axis=1, keepdims=True); ph = g.uniform(0, 6.28, 26); s.add(S(lambda p: T(p) - .010*np.abs(np.sin((p @ A3(D3[:13].T))*95 + ph[:13]).mean(1)*2.2)), tris, slot, 'fur', bones=['chest', 'neck', 'clavL', 'clavR', 'armL', 'armR'], power=3, tone=tone, step=.0062)
    def shoes(s, slot='leather', tris=700, tone=.42): s.add(I(.006, U(.01, s.B.foot.off(.007), s.leg(.009, .03, .16)), slab(1, .001, 9)), tris, slot, 'leather', bones=['shinL', 'shinR', 'footL', 'toeL', 'footR', 'toeR'], gloss=.35, tone=tone)
    def buttons(s, xs, ys, off, r=.009, slot='trim'):
        B = s.B; P = []
        for y in ys:
            for x in xs:
                z = np.linspace(.03, .20, 120); q = A3(np.stack([np.full(120, x), np.full(120, s.Y(y)), z], 1)); d = B.torso(q) - off; i = int(np.argmax(d > 0)); P.append(ell((x, s.Y(y), z[i]), (r, r, r*.55)))
        s.add(U(0, *P), 60*len(P), slot, 'metal', bones=TOR, gloss=.8, step=.0032)
def feather(p0, d, up, L, w, c=.12, n=7):        # 羽根(紙の翼・羽根ペン)
    p0, d, up = A3(p0), A3(d)/np.linalg.norm(d), A3(up); P = [p0 + d*L*t + up*c*L*np.sin(t*1.5) for t in np.linspace(0, 1, n)]; nr = np.cross(d, up); return tube(P, np.interp(np.linspace(0, 1, n), np.linspace(0, 1, 7), [w*.35, w*.8, w, w*.95, w*.75, w*.45, .003]), .22, nr/np.linalg.norm(nr))
