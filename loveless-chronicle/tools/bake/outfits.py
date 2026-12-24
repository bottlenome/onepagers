"""衣装。python outfits.py <名前_型…> で一部だけ作れる(例: warrior_A)。結果は assets/models/people/wear_*.bin"""
import sys, os, json, time
from tailor import *
from sdf import write_bin
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../assets/models/people'); OUT = {}
def pal(main, sub, trim, leather='#6b4a32', metal='#b9bec8', glow='#8fe8ff', **k): return dict(main=main, sub=sub, trim=trim, leather=leather, metal=metal, glow=glow, **k)
def wear(name, p, kinds='AB'):
    def d(fn): OUT[name] = (fn, p, kinds); return fn
    return d
neckv = lambda f, side, v, pw=2.: (lambda a: side-(side-f)*np.clip(1-np.abs((A(a)+180) % 360-180)/v, 0, 1)**pw)        # 前の開いた襟ぐり: f=前の深さ side=肩 v=幅(度)
hem = lambda f, s_, b, l=0., r=0.: (lambda a: b+(f-b)*(.5+.5*np.cos(D2(a)))+(s_-(f+b)/2)*np.sin(D2(a))**2+np.where(A(a) > 0, l, r)*np.abs(np.sin(D2(a))))       # すその高さ: 前・横・後ろ と、左右の足し分

@wear('warrior', pal('#a8362f', '#3a4157', '#dcb970', '#5e3f2d'))
def warrior(f):
    """短い赤い上着と片側だけの腰布。左肩に丸い肩当て、短い襟巻き"""
    g = f.f; f.skin(neck=(.35, 1), hands=False); f.both(f.trouser, .44, 1.04, ((.44, .001), (.50, .006), (.6, .007), (.9, .005), (1.05, .003)), tone=.92, stack=.6)
    f.top(.98, 1.415, [(1., .004), (1.1, .003), (1.3, .004)], slot='sub', tone=.80, lip='t', under=40); f.both(f.sleeve, .10, .74, ((.1, .002), (.5, .005), (.66, .004), (.74, .001)), slot='sub', tone=.80, lip='')
    T = f.top(lambda a: 1.045+.012*np.cos(D2(a)), neckv(1.26, 1.428, 46, 1.3), [(1.0, .013), (1.09, .007), (1.25, .010), (1.42, .010)], a0=[(1.03, 26), (1.12, 13), (1.3, 11)], a1=[(1.03, 334), (1.12, 347), (1.3, 349)], lip='btlr', belt=0, inner='sub', th=.004); T.band('t', .012, pat=2); T.band('l', .014, pat=2); T.band('r', .014, pat=2); T.band('b', .016, pat=2)
    f.both(lambda: f.sleeve(-.075, .30, ((-.075, -.012), (-.02, -.002), (.03, .007), (.10, .013), (.30, .019)), nv=9, nu=20, lip='b', amt=.8).band('b', .016, pat=2))
    K = f.skirt(1.035, lambda a: np.interp(A(a) % 360, [20, 70, 130, 200, 262], [.93, .62, .54, .60, .90]), (.200, .225, .235), l0=.003, n=9, amp=.018, a0=22, a1=262, in_slot='sub', nu=40, m=12); K.band('b', .020, pat=3); K.band('l', .012); K.band('r', .012)
    f.belt(1.035, .038); f.belt(.995, .026, tilt=.020, ph=70, tone=.85, size=.9, tail=False, a=38); f.pouch(-72, .990, 1.); f.pouch(-104, .984, .82, tone=1.12)
    P = [(-46, 1.442), (-20, 1.33), (26, 1.19), (66, 1.10), (120, 1.075), (178, 1.15), (218, 1.30), (238, 1.41), (250, 1.445)]; f.strap(lambda t: f.U(np.interp(t, np.linspace(0, 1, 9), [q[0] for q in P]), np.interp(t, np.linspace(0, 1, 9), [q[1] for q in P]), .001), .030, .004, 0., n=44, pat=1); p, n = f.U(A([-9.]), A([1.300]), .004); f.buckle(p[0], n[0], .042, .038, slot='trim', up=(.70, .70, 0))
    f.scarf(.066, .024, 1.412, 'sub', tone=1.3); f.tail(-164, 1.400, .046, .080, .52, slot='sub', tone=1.3); f.tail(-176, 1.402, .044, .070, .40, slot='sub', tone=1.2, phase=2., out=.02, l=.002)
    S = f.onside(1, f.pauldron, .090, 2); q, n = S(A([0.]), A([.004]), A([.004])); f.stud(q[0], n[0], .012, .008, slot='trim', w=f.shw)
    f.both(f.glove, .70, .004, .045, tone=.95, trim='trim'); f.both(f.boot, .47, cuff=.046, strap=((.20, .018),), trim='trim', sslot='leather')
    f.both(lambda: f.rimplate(f.legS(0, .520, .012), [(-.036, .036), (0, .058), (.036, .036), (.040, 0), (.026, -.036), (0, -.054), (-.026, -.036), (-.040, 0)], rim=.005, slot='metal', w=f.wl, dome=.008))

SL_IN = ((-.075, -.012), (-.02, -.002), (.03, .007))            # そで付け: 胴の布の下から、なめらかに出る
def eas(*q): return SL_IN+tuple(q)
def path2(f, P, l=.001): t = np.linspace(0, 1, len(P)); return lambda q: f.U(np.interp(q, t, [p[0] for p in P]), np.interp(q, t, [p[1] for p in P]), l)
def ring_hem(f, S, e='b', **k): S.band(e, **k); return S
def boots(f, y1=.47, **k): f.both(f.boot, y1, **k)
def pants(f, y0, slot='sub', tone=.92, e=.007, **k): f.both(f.trouser, y0, 1.04, ((y0, .001), (y0+.06, e*.8), (.6, e), (.9, e*.7), (1.05, .003)), slot=slot, tone=tone, **{'stack': .6, **k})

@wear('mage', pal('#465a96', '#efe6cf', '#d5ac58', '#5b4030', '#c9ced8', '#8fd8ff'))
def mage(f):
    """星をぬいとった紺の長衣。折り紙のような肩掛けと、広いそで"""
    f.skin(neck=(.35, 1), hands=True); pants(f, .40, 'leather', .55); boots(f, .43, cuff=.030, trim='trim', ease=((0, .003), (.3, .004), (.43, .005)))
    I = f.top(1.0, 1.425, [(1., .004), (1.4, .004)], slot='sub', lip='t', under=44); f.both(f.sleeve, .55, .985, ((.55, .001), (.7, .004), (.9, .003), (.985, .003)), slot='sub', nv=8, lip='b', cut=None)
    K = f.skirt(1.045, hem(.60, .56, .50), (.185, .20, .20), l0=.003, slot='sub', n=9, amp=.014, inner='sub', in_tone=.75, nu=44, nv=9, m=16); K.band('b', .034, pat=8, pslot='main', slot='sub', tone=.98); K.band('b', .006, slot='trim')
    C = f.skirt(1.05, hem(.32, .27, .22), (.235, .255, .275), l0=.006, n=9, amp=.022, a0=[(0, 14), (.4, 24), (1, 40)], a1=[(0, 346), (.4, 336), (1, 320)], in_slot='sub', in_tone=.95, nu=48); C.band('b', .040, pat=8, pslot='trim', slot='main', tone=.80); C.band('b', .007); C.band('l', .010); C.band('r', .010)
    T = f.top(1.04, neckv(1.30, 1.43, 40, 1.2), [(1.0, .010), (1.09, .007), (1.25, .009), (1.42, .009)], a0=[(1.03, 14), (1.2, 11), (1.3, 11)], a1=[(1.03, 346), (1.2, 349), (1.3, 349)], lip='tlr', belt=14); T.band('l', .011); T.band('r', .011)
    S = lambda: f.sleeve(-.075, .90, eas((.10, .011), (.45, .013), (.70, .030), (.90, .052)), hang=.085, nv=15, nu=22, inner='sub', in_tone=.95, lip='b', th=.003).band('b', .028, pat=8, pslot='trim', slot='main', tone=.80).band('b', .006); f.both(S)
    f.sash(1.052, .062, .003, slot='sub', tone=.92); f.belt(1.052, .020, .003, slot='leather', size=1.2, tail=False)
    f.strap(path2(f, [(24, 1.035), (30, 1.00), (36, .955)]), .012, .003, n=6, tone=.9); q, n = f.U(A([37.]), A([.905]), .020); n = unit(n[0]*A((1, 0, 1))); o, x, y, z = f.frame(q[0], n); R = np.stack([x, y, z], 1); w = f.one(q[0], f.wk)          # 腰に下げた本
    v, t = rbox(q[0], (.038, .052, .0125), .004, R, 1); f.add(v, t, norms(v, t, same(v)), slot='leather', layer='leather', tone=.62, gloss=.2, w=w); v, t = rbox(q[0]+x*.003, (.0365, .049, .0100), .002, R, 1); f.add(v+x*.002, t, norms(v, t, same(v)), slot='raw', layer='paper', tone=(.86, .80, .66), w=w)
    fl = f.flat(q[0]+z*.0128, z, y); f.plate(fl, [(-.030, -.044), (.030, -.044), (.030, .044), (-.030, .044)], .0012, .0006, .05, slot='trim', w=w); f.plate(fl, [(-.026, -.040), (.026, -.040), (.026, .040), (-.026, .040)], .0020, .0006, .05, slot='main', layer='leather', tone=.9, w=w); f.gem(q[0]+z*.0145, z, .007, w=w, em=.3)
    H = lambda a: (np.interp(np.abs(a), [0, 30, 60, 180], [1.205, 1.225, 1.24, 1.13])-.018*(np.abs((a/22.5) % 2-1)), .300-.030*(np.abs((a/22.5) % 2-1)))
    P = f.poncho(H, .58, gap=.016, ge=.026, nu=64, amp=.0, slot='main', in_slot='sub', in_tone=.95, ink=lambda K: [K.line([(i*22.5-180, .04), (i*22.5-180, .5), (i*22.5-180, 1.0)], .0045, .0040*(1 if i % 2 else -1)) for i in range(17)] and K.drape(12, .4)); P.band('b', .022, pat=8, pslot='trim', slot='main', tone=.80); P.band('b', .006)
    f.collar(.062, .660, .006, .026, dy=-.008, open=26, slot='main', inner='sub', in_tone=.95, back=1.5).band('t', .007); p, n = f.U(A([0.]), A([1.355]), .018); f.gem(p[0], n[0], .013, .017, .009)
    for a in (-13, 13): f.plate(f.flat(p[0]+n[0]*.001, n[0]), [(np.sign(a)*.012, .010), (np.sign(a)*.046, .024), (np.sign(a)*.052, .006), (np.sign(a)*.040, -.012), (np.sign(a)*.012, -.008)], .003, .0015, .03, slot='trim', w=f.one(p[0]))

@wear('priest', pal('#f3ede0', '#4a86ae', '#dcb45c', '#8a6a4a', '#d9d4c4', '#ffe6a0'))
def priest(f):
    """白い長衣に青い前垂れ。肩に短い掛け布、腰に鈴"""
    f.skin(neck=(.35, 1)); f.both(f._legskin, .30, .80); boots(f, .40, slot='main', layer='leather', cuff=.0, trim='trim', tone=.92, ease=((0, .003), (.3, .0035), (.40, .004)), sslot='leather', stone=.7)
    K = f.skirt(1.06, hem(.17, .15, .13), (.225, .235, .245), l0=.004, n=10, amp=.024, slot='main', inner='sub', in_tone=1.0, nu=60, nv=13, m=26); K.band('b', .038, pat=6, pslot='trim', slot='sub'); K.band('b', .007)
    f.top(1.045, 1.43, [(1.0, .008), (1.09, .005), (1.25, .007), (1.42, .006)], lip='t', belt=18); S = lambda: f.sleeve(-.075, .90, eas((.10, .010), (.45, .012), (.70, .026), (.90, .046)), hang=.070, nv=15, nu=22, inner='sub', in_tone=1., lip='b', th=.003).band('b', .030, pat=6, pslot='trim', slot='sub').band('b', .006); f.both(S); f.both(f.sleeve, .60, .985, ((.6, .001), (.75, .004), (.985, .003)), slot='main', tone=.93, nv=7, lip='b')
    f.sash(1.065, .058, .003, slot='sub'); Q = f.panel(1.02, .22, .115, .155, 0, .008, nv=13, nu=8, slot='sub', wave=.003, m=3, amt=.5, point=.0); Q.band('b', .034, pat=8, pslot='sub', slot='trim'); Q.band('l', .009); Q.band('r', .009)
    B = f.panel(1.02, .24, .10, .14, 180, .008, nv=11, nu=6, slot='sub', wave=.003, m=3, amt=.5); B.band('l', .008); B.band('r', .008); B.band('b', .020)
    st = lambda a: f.strap(path2(f, [(a*.70, 1.355), (a*.60, 1.32), (a*.52, 1.24), (a*.62, 1.13), (a*.62, 1.095)], .002), .046, .003, 0., slot='sub', n=16, pat=0); [st(a) for a in (34, -34)]          # 肩から下がる帯
    H = lambda a: (np.interp(np.abs(a), [0, 26, 60, 180], [1.285, 1.265, 1.25, 1.19]), 0*a+.235); P = f.poncho(H, .58, gap=.014, ge=.022, nu=52, nv=8, amp=.004, n=12, slot='main', in_slot='sub', in_tone=1., m=18, amt=.7); P.band('b', .024, pat=6, pslot='trim', slot='sub'); P.band('b', .006)
    f.collar(.046, .67, .004, .005, dy=-.008, slot='main', inner='main', open=12).band('t', .008); p, n = f.U(A([0.]), A([1.355]), .016); f.gem(p[0], n[0], .011, .011, .008, cut=10)
    for i in range(8): b = np.radians(i*45+22.5); f.plate(f.flat(p[0]+n[0]*.002, n[0], (np.sin(b), np.cos(b), 0)), [(-.0042, .013), (.0042, .013), (0, .030)], .003, .001, .03, slot='trim', w=f.one(p[0]))
    f.strap(path2(f, [(-40, 1.055), (-42, 1.00), (-43, .965)], .006), .006, .003, n=6, slot='trim', layer='cloth'); q, n = f.U(A([-43.]), A([.955]), .016); g = f.one(q[0], f.wk); v, t, _ = lathe([(.0, .020), (.007, .018), (.011, .008), (.013, -.008), (.019, -.016), (.017, -.018), (.0, -.014)], 14, q[0], (0, 1, 0)); f.add(v, orient(v, t, unit(v-q[0])), None, slot='trim', layer='metal', gloss=.9, w=g); f.stud(q[0]-A((0, .020, 0)), (0, -1, 0), .005, .006, slot='trim', w=g)

@wear('thief', pal('#4f6e4c', '#2f343f', '#c98f4a', '#5d4230', '#aeb4bf', '#b6ffb0'))
def thief(f):
    """深い襟巻き頭巾と革の胴着、片側だけの短い外套。腕は包帯と指なし手袋"""
    f.skin(neck=(.35, 1), arm=(.10, .80)); pants(f, .50, 'sub', .95, e=.004); boots(f, .56, cuff=.040, strap=((.18, .016), (.30, .016), (.40, .016)), ease=((0, .003), (.3, .004), (.56, .006)), tone=.92)
    f.top(.96, 1.42, [(1., .004), (1.4, .004)], slot='sub', tone=.95, lip='b', nv=17); f.both(lambda: f.sleeve(-.075, .20, eas((.20, .005)), nv=6, nu=18, slot='sub', tone=.95, lip='b', amt=.5).band('b', .012, slot='sub', tone=1.35))
    V = f.top(lambda a: 1.03-.03*np.cos(D2(a)), neckv(1.245, 1.405, 60, 1.1), [(1.0, .011), (1.09, .007), (1.25, .010), (1.42, .009)], slot='leather', layer='leather', a0=[(1.0, 4), (1.3, 5)], a1=[(1.0, 356), (1.3, 355)], lip='btlr', gloss=.25, ink=lambda K: [K.mir(q, .98, q-3, 1.40, .0022, -.0016, valley=0, tip=.95) for q in (34, 100)] and K.torso(.45, 1.0, 0)); V.band('t', .012, slot='leather', layer='leather', tone=1.35, pat=1, pslot='sub'); V.band('b', .014, slot='leather', layer='leather', tone=1.35, pat=1, pslot='sub'); V.band('l', .010, slot='leather', layer='leather', tone=1.35); V.band('r', .010, slot='leather', layer='leather', tone=1.35)
    for y in (1.07, 1.125, 1.18): f.strap(lambda t: f.U(-20+40*t, 0*t+y, .001), .013, .003, n=8, tone=.72); p, n = f.U(A([0.]), A([y]), .003); f.buckle(p[0], n[0], .022, .020, slot='trim', th=.0025, bar=.0032, m=12)
    f.belt(1.005, .036, tilt=.012, ph=40); f.belt(.965, .022, tilt=.022, ph=-70, tone=.8, a=-34, tail=False); f.pouch(66, .985, .95); f.pouch(94, .985, .8, tone=1.15); f.pouch(-100, .955, 1.05, tone=.9)
    K = f.skirt(1.0, lambda a: np.interp(A(a) % 360, [150, 200, 250, 292], [.86, .60, .64, .84]), (.20, .215, .215), l0=.002, n=9, amp=.014, a0=150, a1=292, in_slot='sub', nu=24, m=8); K.band('b', .010, tone=.9); K.band('l', .008, tone=.9); K.band('r', .008, tone=.9)
    for i in range(4): a = 112+i*9; p, n = f.U(A([a]), A([1.20-.033*i]), .006); W = f.one(p[0]); d = unit(A((.35, -.92, 0))); f.blade(p[0]-d*.02, d, n[0], .055, .013, 'leaf', slot='metal', layer='metal', gloss=.9, weight=W, nu=2, nv=4, ink=None, fold=.25)          # 投げ小刀
    f.strap(path2(f, [(-52, 1.43), (-20, 1.32), (30, 1.20), (74, 1.13), (118, 1.13), (172, 1.22), (214, 1.35), (236, 1.43)]), .026, .0035, n=36, tone=.84, pat=1); P2 = lambda y, w: f.strap(lambda t: f.G(t*360, 0*t+y+.008*np.sin(D2(t*360)), .0065), w, .003, 0., n=20, closed=True, weight=f.wl, tone=.85, pat=1); f.onside(-1, P2, .80, .022); f.onside(-1, P2, .745, .016)
    f.both(f._hand, 620); f.both(lambda: f.sleeve(.70, .985, ((.70, .010), (.80, .005), (.985, .003)), nv=8, nu=16, slot='leather', layer='leather', gloss=.2, lip='bt').band('t', .010, slot='leather', layer='leather', tone=1.3)); f.both(lambda: [f.strap(lambda t: f.M(t*360+60, 0*t+q, crv(((.70, .010), (.80, .005), (.985, .003)))(q)+.001), .010, .0025, 0., n=14, closed=True, weight=lambda p: f.wa(f.armt(p)), tone=.7) for q in (.78, .88)])
    f.both(lambda: f.sleeve(.44, .60, ((.44, .004), (.60, .004)), nv=6, nu=16, slot='sub', tone=2.1, lip='bt', ink=lambda K: [K.line([(-20, .44+.022*i), (180, .45+.022*i), (380, .462+.022*i)], .0016, -.0014) for i in range(8)]))
    H = lambda a: (np.interp(np.abs(a), [0, 30, 60, 180], [1.285, 1.30, 1.31, 1.27]), 0*a+.10); f.poncho(H, .58, gap=.014, ge=.016, nu=44, nv=7, amp=.010, n=9, slot='main', in_slot='main', in_tone=.7, m=14).band('b', .010, tone=.9)
    C = f.cape(.66, (62, 158), 1.40, .010, w1=(.33, .06), n=5, amp=.020, slot='main', in_slot='sub', nu=16, nv=13, cut=lambda u: .10*np.abs(u)*(u < 0)-.03*(u > .5)+.018*np.abs(((u*5) % 2)-1), m=9); C.band('b', .012, tone=.9); C.band('r', .010, tone=.9)
    f.scarf(.078, .031, 1.420, 'main', tone=1.08, turns=2, tilt=.22, step=.026, amt=1.1); hood_down(f, 'main', .95)

def hood_down(f, slot, tone=1., s=1.):          # 背に落とした頭巾
    h, b = f.h, f.b**.6; a = np.linspace(-112, 112, 23); t = np.linspace(0, 1, 9); aa, tt = np.meshgrid(a, t); c, sn = np.cos(D2(aa)), np.sin(D2(aa)); R = .070*b+.050*b*np.sin(np.pi*tt)*s; y = 1.46*h-.020*c*h*0-tt*.15*h*s*(.35+.65*c**2)+.018*np.sin(np.pi*tt); z = -.030-R*c-.010*tt; x = sn*R*(1.05-.12*tt)*(1-.35*tt*c); G = np.stack([x, y, z], -1); f.sheet(G[::-1], False, f.wt, slot=slot, inner=slot, in_tone=.6*tone, tone=tone, lip='blr', out=(0, 1.42*h, .0), ink=lambda K: [K.st(q, .95, q*.5, .1, .012, .0050, K.j(.1), asym=K.j(.4), tip=.5) for q in (-90, -60, -34, -10, 14, 40, 66, 92)], co=(aa[::-1], tt[::-1]), wrap=0, solid=False, tag='hood')

@wear('knight', pal('#3a5c9e', '#2b3040', '#dfba66', '#4e3a2e', '#c9d0dc', '#9fdcff'))
def knight(f, cape=True):
    """青い外套と陣羽織の板金鎧"""
    f.skin(neck=(.45, 1), hands=False); pants(f, .50, 'sub', .8, e=.004)
    f.top(.98, 1.42, [(1., .004), (1.4, .004)], slot='sub', tone=.85, lip='t', under=70); f.both(f.sleeve, .02, .78, ((0, .002), (.5, .006), (.78, .003)), slot='sub', tone=.85, lip='')
    K = f.skirt(1.03, hem(.60, .54, .58), (.215, .235, .215), l0=.003, n=9, amp=.020, a0=[(0, 26), (1, 40)], a1=[(0, 334), (1, 320)], slot='main', inner='sub', nu=52, nv=12, m=20); K.band('b', .032, pat=3); K.band('l', .012); K.band('r', .012)
    P = f.panel(1.03, .50, .104, .124, 0, .005, nv=11, nu=6, slot='main', wave=.003, m=3, amt=.5, point=.045); P.band('b', .012); P.band('l', .009); P.band('r', .009)
    c = A((0, .70*f.h, float(f.HR(A([0.]), A([.70]))[0])-.008+.003)); w = f.one(c, f.wk); fl = f.flat(c, (0, 0, 1)); f.plate(fl, [(0, .040), (.030, .028), (.030, -.006), (.018, -.030), (0, -.044), (-.018, -.030), (-.030, -.006), (-.030, .028)], .0020, .0008, .05, slot='trim', w=w, layer='cloth', gloss=0.); f.plate(f.flat(c+A((0, 0, .002)), (0, 0, 1)), [(0, .032), (.023, .022), (.023, -.005), (.014, -.024), (0, -.035), (-.014, -.024), (-.023, -.005), (-.023, .022)], .0015, .0006, .05, slot='sub', w=w, layer='cloth'); [f.blade(c+A((0, 0, .0045)), d, (0, 0, 1), L_, .012, 'leaf', slot='trim', layer='cloth', weight=w, nu=2, nv=3, ink=None) for d, L_ in (((0, 1, 0), .026), ((0, -1, 0), .030), ((1, .15, 0), .019), ((-1, .15, 0), .019))]          # 盾の紋
    plates(f, 'metal', 'trim'); cuirass(f); f.both(tassets, f)
    S = f.uS(0, 1.27, .001); f.rimplate(S, [(-.018, .030), (0, .040), (.018, .030), (.023, 0), (0, -.044), (-.023, 0)], rim=.004, th=.004, slot='main', layer='metal', gloss=.6); q, n = f.U(A([0.]), A([1.272]), .008); f.gem(q[0], n[0], .009, .012, .006)
    f.belt(1.035, .032, l=.002, size=1.15)
    f.both(f.pauldron, .098, 3, r=.074, bulge=.014); f.both(gauntlet, f); f.collar(.046, .665, .010, .016, slot='metal', layer='metal', inner='metal', in_tone=.5, gloss=.9, dy=-.010).band('t', .008, layer='metal', gloss=.9)
    if cape: C = f.cape(.20, 100, 1.408, .016, w1=.37, n=7, slot='main', in_slot='sub', in_tone=1.0, amp=.026); C.band('b', .034, pat=5, pslot='main'); C.band('l', .012); C.band('r', .012); [f.gem(*[k[0] for k in f.U(A([a]), A([1.392]), .012)], r=.014, slot='main', em=0, h=.006) for a in (54, -54)]

def cuirass(f, hi=neckv(1.335, 1.425, 46, 1.6), slot='metal', rslot='trim', tone=1., bot=1.040, lames=2, lo=1.165, dip=.040, ridge=.008, etch=True, k=1.):
    """胴鎧: 腹の重ね板の上に、中央に稜のとおった胸板をのせる"""
    d = lambda a: (A(a)+180) % 360-180; st = (lo-bot)/lames
    for i in range(lames): v0 = bot+i*st; f.top(lambda a: v0+.016*np.cos(D2(a))-.010*np.exp(-(d(a)/16)**2), lambda a: 0*A(a)+v0+st+.030, lambda a, v: .0075+.0022*i+.0035*ss(v0+.030, v0-.005, v)+.0025*np.exp(-(d(a)/9)**2), slot=slot, layer='metal', gloss=.9, tone=tone*.93, ink=None, nu=40, nv=4, lip='b').band('b', .0065, slot=rslot, layer='metal', gloss=.9)
    e = lambda a: lo-dip*np.exp(-(d(a)/30)**2)-.012*np.cos(D2(a))-.006*np.exp(-(d(a)/8)**2)
    L = lambda a, v: .0125+k*(.0125*np.exp(-((np.abs(d(a))-30)/24)**2)*np.exp(-((v-1.258)/.058)**2)+.0060*np.exp(-(d(a)/40)**2)*ss(1.12, 1.24, v)*ss(1.41, 1.34, v)+ridge*np.exp(-(d(a)/6.5)**2)*ss(1.11, 1.19, v)*ss(1.39, 1.33, v)+.0055*np.exp(-((np.abs(d(a))-152)/22)**2)*np.exp(-((v-1.31)/.06)**2))+.0030*ss(.018, 0, v-e(a))
    ink = (lambda K: [K.mir(1, 1.150, 34, 1.205, .0030, .0014, .35, valley=0, tip=.9) if False else None, K.line([(-78, 1.345), (-60, 1.262), (-40, 1.205), (-18, 1.172), (0, 1.160), (18, 1.172), (40, 1.205), (60, 1.262), (78, 1.345)], .0030, -.0022), K.line([(-72, 1.350), (-55, 1.270), (-37, 1.217), (-17, 1.185), (0, 1.173), (17, 1.185), (37, 1.217), (55, 1.270), (72, 1.350)], .0022, -.0014)]) if etch else None
    B = f.top(e, hi, L, slot=slot, layer='metal', gloss=.9, tone=tone, ink=ink, nu=56, nv=14, lip='bt'); B.band('t', .013, slot=rslot, layer='metal', gloss=.9); B.band('b', .013, slot=rslot, layer='metal', gloss=.9); return B
def tassets(f, a=54, v=1.010, n=3, w=.060, slot='metal', rslot='trim', tone=1., l=.004, step=.052, point=.018):          # 腰の垂れ板(片側)
    for i in range(n)[::-1]: k = 1+.10*i; S = f.uS(a, v-step*i, l+.0025*(n-1-i)); q = [(-w*k, .036), (w*k, .036), (w*k*1.03, -.018), (w*.55*k, -.030-point*.6*(i == n-1)), (0, -.034-point*(i == n-1)), (-w*.55*k, -.030-point*.6*(i == n-1)), (-w*k*1.03, -.018)]; f.rimplate(S, q, rim=.005, th=.0035, slot=slot, rslot=rslot, w=f.wk, tone=tone, gloss=.9, dome=.004)
def gauntlet(f, slot='metal', rslot='trim', t0=.62, flare=.022, tone=1., big=1.):
    f._hand(620, 'leather', 'leather', .0016, .7, gloss=.2); G = f.sleeve(t0, .985, ((t0, flare*big), (t0+.10, .012*big), (.92, .006*big), (.985, .007*big)), nv=9, nu=20, slot=slot, layer='metal', tone=tone, gloss=.9, ink=None, lip='bt', inner=None); G.band('t', .010, slot=rslot, layer='metal', gloss=.9); G.band('b', .007, slot=rslot, layer='metal', gloss=.9)
    w = f.rigid('handL'); q = f.hq            # 手の甲の板
    for al, z, hw, hl, l in ((.024, 0, .036, .024, .0015), (.060, 0, .037, .024, .0045)): f.rimplate(f.handS(al, z, l), [(-hw*q, hl*q), (hw*q, hl*q), (hw*.96*q, -hl*.8*q), (hw*.5*q, -hl*1.05*q), (0, -hl*1.2*q), (-hw*.5*q, -hl*1.05*q), (-hw*.96*q, -hl*.8*q)], rim=.0036, th=.003, slot=slot, rslot=rslot, w=w, h=.02, tone=tone, gloss=.9)
    return G
def plates(f, slot='metal', rslot='trim', y1=.50, tone=1., knee=True, side=None, thigh=True):          # 脚の板金
    def one():
        B = f.boot(y1, slot=slot, layer='metal', gloss=.9, cuff=0, wrinkle=0., tone=tone, ease=((0, .004), (.10, .008), (.16, .010), (.30, .011), (y1, .012)), trim=None, sslot='leather', extra=None); B.band('t', .010, slot=rslot, layer='metal', gloss=.9)
        f.strap(lambda t: f.G(t*360, 0*t+.118, .0095), .010, .003, 0., slot=rslot, layer='metal', n=20, closed=True, weight=f.wl); f.strap(lambda t: f.G(0*t, .16+t*(y1-.20), .0125), .009, .003, 0., slot=slot, layer='metal', n=9, weight=f.wl, tone=1.15*tone)
        if knee: f.rimplate(f.legS(0, .520, .013), [(-.044, .030), (-.022, .050), (0, .066), (.022, .050), (.044, .030), (.048, 0), (.030, -.036), (0, -.060), (-.030, -.036), (-.048, 0)], rim=.005, slot=slot, rslot=rslot, w=f.wl, dome=.012, tone=tone)
        if thigh: S = f.legS(28, .715, .009); f.rimplate(S, [(-.066, .078), (0, .092), (.066, .078), (.060, -.040), (.034, -.080), (0, -.092), (-.034, -.080), (-.060, -.040)], rim=.006, slot=slot, rslot=rslot, w=f.wl, dome=.004, tone=tone); [f.strap(lambda t: f.G(t*360, 0*t+y, .0065), .012, .003, 0., n=18, closed=True, weight=f.wl, tone=.8) for y in (.748, .680)]
    f.both(one) if side is None else f.onside(side, one)

@wear('archmage', pal('#4a3b70', '#a2455a', '#dcbc7a', '#cfc0a4', '#c9b27a', '#ffb46a'))
def archmage(f):
    """床にとどく紫の長衣。高い襟、肩にひらく羽根ペン"""
    f.skin(neck=(.30, 1)); f.both(f._legskin, .30, .80); boots(f, .36, slot='sub', layer='cloth', cuff=0, trim='trim', tone=.7, wrinkle=.6)
    I = f.skirt(1.05, hem(.12, .11, .09), (.195, .21, .22), l0=.003, slot='sub', n=10, amp=.018, inner='sub', in_tone=.6, nu=52, nv=12, m=22); I.band('b', .030, pat=7, pslot='sub', slot='trim')
    f.top(1.0, 1.42, .005, slot='sub', lip='t', under=48, belt=12); f.both(f.sleeve, .55, .985, ((.55, .001), (.7, .004), (.985, .003)), slot='sub', nv=8, lip='b'); f.panel(1.02, .34, .075, .105, 0, .008, nv=11, nu=6, slot='trim', tone=.62, wave=.002, m=3, amt=.5, pat=0).band('b', .030, pat=7, pslot='trim', slot='sub')
    C = f.skirt(1.055, hem(.10, .06, .045), (.255, .285, .330), l0=.006, n=11, amp=.026, a0=[(0, 16), (.35, 28), (1, 42)], a1=[(0, 344), (.35, 332), (1, 318)], in_slot='sub', in_tone=.95, nu=60, nv=14, m=26); C.band('b', .050, pat=7, pslot='trim', slot='main', tone=.62); C.band('b', .008); C.band('l', .020, pat=2, pslot='sub'); C.band('r', .020, pat=2, pslot='sub')
    T = f.top(1.04, neckv(1.24, 1.43, 44, 1.2), [(1.0, .010), (1.09, .006), (1.25, .009), (1.42, .010)], a0=[(1.03, 16), (1.2, 12), (1.3, 12)], a1=[(1.03, 344), (1.2, 348), (1.3, 348)], lip='tlr', belt=14); T.band('l', .018, pat=2, pslot='sub'); T.band('r', .018, pat=2, pslot='sub')
    f.both(lambda: f.sleeve(-.075, .94, eas((.10, .011), (.42, .013), (.66, .036), (.94, .078)), hang=.150, nv=17, nu=24, inner='sub', in_tone=.95, lip='b', th=.003).band('b', .034, pat=7, pslot='trim', slot='main', tone=.62).band('b', .007))
    f.sash(1.060, .072, .003, slot='sub', tone=.85); f.strap(lambda t: f.U(t*360-180, 1.082+0*t, .002), .012, .003, 0., slot='trim', layer='metal', n=44, closed=True); f.strap(lambda t: f.U(t*360-180, 1.036+0*t, .002), .012, .003, 0., slot='trim', layer='metal', n=44, closed=True); p, n = f.U(A([0.]), A([1.06]), .004); f.gem(p[0], n[0], .020, .024, .012, em=.6, cut=10)
    f.collar(.105, .575, .006, .060, open=38, slot='main', inner='sub', in_tone=.95, back=1.35, nv=8, nu=36, pw=1.7).band('t', .010); Q = f.poncho(lambda a: (np.interp(np.abs(a), [0, 24, 60, 180], [1.315, 1.29, 1.27, 1.21]), 0*a+.16), .57, gap=.016, ge=.026, nu=48, nv=7, a0=16, a1=344, slot='trim', tone=.66, in_slot='sub', ink=None, amp=.0, pat=0); Q.band('b', .020, pat=7, pslot='trim', slot='main', tone=.62); Q.band('b', .006); Q.band('l', .010); Q.band('r', .010)
    p, n = f.U(A([0.]), A([1.335]), .012); f.gem(p[0], n[0], .014, .020, .010, em=.7); f.strap(path2(f, [(-17, 1.33), (0, 1.302), (17, 1.33)], .016), .006, .003, n=12, slot='trim', layer='metal')
    def quills():               # 羽根ペンの扇
        b = f.S0+f.an*.052*f.ka+A((-.018, .008, -.030)); w = f.mixw(chest=.35, clavL=.65)
        for i, (el, az, L) in enumerate(((78, 150, .27), (62, 138, .30), (45, 128, .29), (28, 120, .25), (12, 114, .20))): e, z = np.radians(el), np.radians(az); d = A((np.cos(e)*np.sin(z), np.sin(e), np.cos(e)*np.cos(z))); f.blade(b+A((.010*i, -.010*i, .004*i)), d, A((-.25, .1, 1.)), L, .052, 'feather', bend=-.45, slot='leather', layer='cloth', tone=1.12-.03*i, weight=w, nu=4, nv=9, fold=.10, in_tone=.85)
        for i in range(3): f.plate(f.flat(b+A((.004, .004-.022*i, .012)), A((.3, .2, 1.))), [(-.012, .012), (.012, .012), (.012, -.012), (-.012, -.012)], .006, .002, .03, slot='trim', w=w)
    f.both(quills)

@wear('paladin', pal('#f4eee2', '#5488c0', '#e6b95e', '#7c5a3e', '#ece9e2', '#ffeeb0'))
def paladin(f):
    """白と金の鎧。左肩に紙の翼、背に光の輪"""
    f.skin(neck=(.45, 1), hands=False); pants(f, .50, 'sub', .55, e=.004)
    f.top(.98, 1.42, .004, slot='sub', tone=.55, lip='t', under=70); f.both(f.sleeve, .02, .78, ((0, .002), (.5, .006), (.78, .003)), slot='sub', tone=.55, lip='')
    K = f.skirt(1.04, hem(.50, .60, .36), (.215, .235, .265), l0=.003, n=9, amp=.022, a0=[(0, 24), (1, 34)], a1=[(0, 336), (1, 326)], slot='main', inner='sub', in_tone=1., nu=52, nv=12, m=22); K.band('b', .030, pat=6, pslot='trim', slot='sub'); K.band('b', .007); K.band('l', .012); K.band('r', .012)
    P = f.panel(1.03, .42, .100, .125, 0, .006, nv=11, nu=6, slot='sub', wave=.003, m=3, amt=.5, point=.045); P.band('b', .012); P.band('l', .009); P.band('r', .009); q, n = f.HW(A([0.]), A([.70])), 0; c = A((0, .70*f.h, float(q[0])-.008+.012)); w = f.one(c, f.wk)
    for i in range(8): b = i*np.pi/4; f.blade(c, (np.sin(b), np.cos(b), 0), (0, 0, 1), .034 if i % 2 == 0 else .024, .012, 'leaf', slot='trim', layer='metal', gloss=.9, weight=w, nu=2, nv=3, ink=None)
    plates(f, 'metal', 'trim'); cuirass(f, etch=False)
    for sd in (1, -1): f.strap(path2(f, [(sd*3, 1.10), (sd*16, 1.17), (sd*34, 1.215), (sd*50, 1.27), (sd*54, 1.335)], .001), .010, .003, 0., slot='trim', layer='metal', n=16)
    p, n = f.U(A([0.]), A([1.262]), .003); f.gem(p[0], n[0], .017, .021, .011, slot='sub', em=.05, cut=10)
    for i, a in enumerate((-62, -34, 34, 62)): f.blade(p[0]+n[0]*.002, (np.sin(np.radians(a*1.5)), .25+.25*(i in (1, 2)), 0), n[0], .062, .020, 'leaf', slot='trim', layer='metal', gloss=.9, bend=-.25, weight=f.one(p[0]), nu=2, nv=5, ink=None, fold=.25)
    f.belt(1.045, .036, slot='trim', layer='metal', buckle=False, pat=0); p, n = f.U(A([0.]), A([1.045]), .002); f.gem(p[0], n[0], .014, .014, .008, slot='sub', em=.05)
    for a in (58, -58): S = f.uS(a, .975, .004); f.rimplate(S, [(-.052, .046), (.052, .046), (.056, -.010), (.034, -.052), (0, -.070), (-.034, -.052), (-.056, -.010)], rim=.006, slot='metal', w=f.wk, dome=.006)
    f.onside(-1, f.pauldron, .098, 3, r=.074, bulge=.014); f.onside(1, f.pauldron, .106, 3, r=.078, bulge=.016, ridge=.005); f.both(gauntlet, f); f.collar(.050, .665, .010, .018, dy=-.010, slot='metal', layer='metal', inner='sub', in_tone=.6, gloss=.9).band('t', .009, layer='metal', gloss=.9)
    b = f.S0+f.an*.078*f.ka+A((-.020, .004, -.018)); w = f.mixw(chest=.25, clavL=.75)             # 紙の翼
    for r_, (n_, L0, e0, e1) in enumerate(((7, .34, 84, 6), (6, .22, 80, 0), (5, .13, 74, -4))):
        for i in range(n_): e = np.radians(e0+(e1-e0)*i/(n_-1)); L = L0*(1-.055*i); d = A((np.cos(e)*.80, np.sin(e), -np.cos(e)*.60)); f.blade(b+A((.006*i, -.007*i, .010*r_-.002*i)), d, A((.35, 0., 1.)), L, L0*.17+.014, 'feather', bend=.30, slot='main', tone=(1., .97, .94)[r_], layer='paper', weight=w, nu=2, nv=7, fold=.06, in_tone=.86)
    f.gem(b+A((-.004, .002, .034)), A((.2, .3, 1.)), .014, .014, .009, slot='sub', em=.05, w=w); c = A((0, 1.515*f.h, -.215*f.b**.4)); w = f.mixw(chest=1.); up = A((0, .10, 1))
    f.ringbar(c, up, .235, .0048, slot='glow', w=w, em=.75, layer='none', m=56); f.ringbar(c-A((0, 0, .004)), up, .205, .0034, slot='trim', w=w, m=52); f.ringbar(c-A((0, 0, .004)), up, .168, .0022, slot='trim', w=w, m=48)
    for i in range(24): a = i*np.pi/12; d = A((np.sin(a), np.cos(a), -.10*np.cos(a))); big = i % 6 == 0; f.blade(c+d*.238, d, up, .092 if big else .050 if i % 3 == 0 else .026, .020 if big else .013, 'leaf', slot='glow' if i % 3 == 0 else 'trim', layer='none' if i % 3 == 0 else 'metal', em=.6 if i % 3 == 0 else 0, gloss=.9, weight=w, nu=2, nv=3, ink=None)
    for i in range(12): a = (i+.5)*np.pi/6; d = A((np.sin(a), np.cos(a), -.10*np.cos(a))); f.stud(c+d*.186, up, .0065, .004, slot='trim', w=w)
    s_ = A((0, 1.36*f.h, -.150*f.b**.5)); f.strap(lambda t: (s_*(1-t[:, None])+(c-A((0, .168, 0)))*t[:, None], np.repeat(A([[0, 0, -1.]]), len(t), 0)), .016, .005, 0., slot='trim', layer='metal', n=6, weight=w)

@wear('ninja', pal('#353b5c', '#a83a44', '#cbb88c', '#453832', '#9aa0ae', '#b6e8ff'))
def ninja(f):
    """打ち合わせの上衣と、すその締まった袴。長い赤い襟巻きが二すじ流れる"""
    f.skin(neck=(.35, 1), arm=(.05, .72)); f.both(f.trouser, .37, 1.04, ((.37, .002), (.41, .012), (.52, .030), (.70, .026), (.90, .010), (1.05, .003)), slot='main', tone=.84, stack=1.6, amt=1.25)
    f.both(lambda: f.boot(.41, slot='sub', layer='cloth', tone=.62, cuff=0, wrinkle=.3, ease=((0, .0025), (.1, .003), (.41, .005)), sslot='leather', extra=lambda K: [K.line([(-20, .12+.030*i), (180, .132+.030*i), (380, .15+.030*i)], .0020, -.0018) for i in range(10)])); f.both(lambda: [f.strap(lambda t: f.G(t*360+30, 0*t+y, .0058), .012, .0025, 0., slot='trim', layer='cloth', n=18, closed=True, weight=f.wl, tone=.9) for y in (.375, .135)])
    f.top(1.0, 1.42, .003, slot='leather', layer='cloth', tone=.7, lip='t', under=60, pat=25); f.both(lambda: f.sleeve(-.05, .30, ((-.05, .001), (.3, .003)), nv=8, slot='leather', layer='cloth', tone=.7, lip='b', pat=25, ink=None))
    W1 = f.top(1.02, lambda a: np.interp((A(a)+180) % 360-180, [-180, -60, -34, 0, 34, 60, 180], [1.42, 1.42, 1.38, 1.26, 1.14, 1.10, 1.10]), [(1.0, .009), (1.09, .006), (1.42, .007)], lift=lambda a, v: -.0055*ss(-2, 12, a)*(np.abs(a) < 90), a0=-180, a1=56, slot='main', lip='tr', belt=8); W2 = f.top(1.02, lambda a: np.interp((A(a)+180) % 360-180, [-180, -60, -34, 0, 34, 60, 180], [1.42, 1.10, 1.14, 1.26, 1.38, 1.42, 1.42]), [(1.0, .013), (1.09, .010), (1.42, .010)], a0=-56, a1=180, slot='main', lip='tl', belt=8)
    [x.band('t', .020, slot='trim', th=.0035) for x in (W1, W2)]; f.both(lambda: f.sleeve(-.075, .14, ((-.075, -.012), (-.02, .0), (.05, .009), (.14, .012)), nv=6, nu=18, slot='main', lip='b', amt=.5).band('b', .012, slot='trim'))
    f.sash(1.055, .085, .004, slot='sub', tone=.95, amt=1.2); f.strap(lambda t: f.U(t*360-180, 1.055+0*t, .002), .012, .003, 0., slot='trim', layer='cloth', n=44, closed=True); f.bow(*[x[0] for x in f.U(A([168.]), A([1.055]), .010)], L=.060, w=.050, slot='sub', tails=.20, tw=.040, droop=.4, z=-.03)
    K = f.skirt(1.03, hem(.80, .90, .74), (.19, .20, .215), l0=.004, n=9, amp=.012, a0=[(0, 6), (1, 26)], a1=[(0, 354), (1, 334)], slot='main', inner='sub', nu=44, nv=6, m=14); K.band('b', .010, slot='trim')
    f.both(lambda: f.sleeve(.52, .985, ((.52, .008), (.70, .006), (.985, .003)), nv=10, nu=16, slot='sub', tone=.75, lip='bt', ink=lambda K: [K.line([(-20, .54+.040*i), (180, .56+.040*i), (380, .58+.040*i)], .0020, -.0018) for i in range(11)])); f.both(lambda: f.rimplate(f.armS(0, .74, .008), [(-.028, .062), (.028, .062), (.030, 0), (.024, -.062), (-.024, -.062), (-.030, 0)], rim=.004, slot='metal', rslot='trim', w=lambda p: f.wa(f.armt(p)), dome=.003, tone=.8)); f.both(f._hand, 620, 'leather', 'leather', .0014, .8, gloss=.1)
    f.onside(1, f.pauldron, .074, 2, slot='metal', rslot='trim', r=.066, bulge=.008, tone=.8); f.scarf(.076, .032, 1.424, 'sub', tone=1.05, turns=2, tilt=.20, step=.026, amt=1.1)
    f.tail(172, 1.41, .060, .120, 1.02, slot='sub', back=.20, out=.10, tone=1.05, l=.010, fold=.014, tw=.02); f.tail(-174, 1.41, .056, .105, .82, slot='sub', back=.26, out=.12, tone=.98, l=.006, phase=2.2, fold=.014, tw=.02)
    p, n = f.U(A([-96.]), A([1.02]), .012); f.pouch(-60, 1.015, .8, tone=.9)

@wear('sage', pal('#3c7f77', '#f0e4c8', '#c4933f', '#7a5a3e', '#c9b27a', '#c9f7d0'))
def sage(f):
    """重ね着の長衣に斜めの帯。背に巻物の筒、首に大きな数珠"""
    f.skin(neck=(.35, 1)); pants(f, .30, 'sub', .8, e=.010); boots(f, .26, slot='leather', cuff=0, wrinkle=.6, trim=None, ease=((0, .0025), (.26, .004)))
    I = f.skirt(1.045, hem(.24, .20, .20), (.195, .205, .215), l0=.003, slot='sub', n=10, amp=.018, inner='sub', in_tone=.7, nu=52, nv=11, m=20); I.band('b', .030, pat=5, pslot='trim', slot='main')
    f.top(1.0, 1.425, .005, slot='sub', lip='t', under=48, belt=12); f.both(f.sleeve, .50, .95, ((.5, .001), (.7, .010), (.95, .022)), slot='sub', nv=9, nu=18, lip='b', inner='sub', hang=.03)
    C = f.skirt(1.055, hem(.44, .40, .36), (.225, .240, .255), l0=.006, n=10, amp=.022, a0=[(0, 18), (1, 30)], a1=[(0, 342), (1, 330)], in_slot='trim', in_tone=.8, nu=54, m=22); C.band('b', .038, pat=5, pslot='trim', slot='main', tone=.72); C.band('b', .007); C.band('l', .012); C.band('r', .012)
    T = f.top(1.04, neckv(1.18, 1.43, 52, 1.1), [(1.0, .010), (1.09, .007), (1.25, .009), (1.42, .010)], a0=[(1.03, 18), (1.2, 12), (1.3, 12)], a1=[(1.03, 342), (1.2, 348), (1.3, 348)], lip='tlr', belt=14); T.band('t', .022, pat=0, slot='sub', tone=.95); T.band('l', .014); T.band('r', .014)
    f.both(lambda: f.sleeve(-.075, .78, eas((.10, .011), (.40, .016), (.60, .038), (.78, .062)), hang=.105, nv=14, nu=22, inner='trim', in_tone=.8, lip='b', th=.003).band('b', .030, pat=5, pslot='trim', slot='main', tone=.72).band('b', .006))
    f.sash(1.060, .070, .003, slot='trim', tone=.92); D_ = f.strap(path2(f, [(-58, 1.44), (-34, 1.36), (4, 1.23), (44, 1.12), (78, 1.075), (120, 1.10), (180, 1.24), (222, 1.37), (240, 1.44)], .003), .052, .004, 0., slot='trim', layer='cloth', n=44, pat=6, pslot='sub'); P = f.panel(1.03, .52, .070, .100, 46, .008, nv=9, nu=5, slot='trim', tone=.95, m=3, wave=.004); P.band('b', .022, pat=2, pslot='sub', slot='main')
    q, n = f.U(A([172.]), A([1.24]), .044); c = q[0]; d = unit(A((.60, .80, -.05))); w = f.mixw(chest=1.)            # 巻物の筒
    v, t, _ = lathe([(0, -.200), (.034, -.200), (.037, -.190), (.037, -.160), (.033, -.156), (.033, .156), (.037, .160), (.037, .190), (.034, .200), (0, .200)], 18, c, d); f.add(v, orient(v, t, unit(v-c)), None, ang=40, slot='leather', layer='leather', gloss=.3, w=w)
    for o in (-.175, .175): v, t, _ = lathe([(.038, -.016), (.0395, -.012), (.0395, .012), (.038, .016)], 18, c+d*o, d); f.add(v, orient(v, t, unit(v-c-d*o)), None, ang=40, slot='trim', layer='metal', gloss=.9, w=w)
    for k_, e in ((.020, .030), (-.012, .022), (.004, -.020)): v, t, _ = lathe([(0, .19), (.010, .19), (.011, .262), (.0, .262)], 10, c+unit(np.cross(d, (0, 0, 1)))*k_+A((0, 0, e*.6)), d); f.add(v, orient(v, t, unit(v-c-d*.225)), None, ang=40, slot='sub', layer='paper', tone=.52, w=w)
    X = np.linspace(-158, 158, 200); V_ = np.interp(np.abs(X), [0, 14, 40, 80, 158], [1.195, 1.215, 1.305, 1.40, 1.445]); P, N = f.U(X, V_, .008); L = np.concatenate([[0], np.cumsum(np.linalg.norm(np.diff(P, axis=0), axis=1))]); n = 35             # 大玉の数珠
    for i in range(n): q = L[-1]*(i+.5)/n; c = A([np.interp(q, L, P[:, j]) for j in range(3)]); mid = i == n//2; r = (.0170 if mid else .0125 if abs(i-n//2) % 6 == 0 else .0108)*f.b**.4; v, t, _ = lathe([(0, -r), (r*.80, -r*.58), (r*.80, r*.58), (0, r)] if not mid else [(0, -r), (r*.72, -r*.7), (r, 0), (r*.72, r*.7), (0, r)], 7 if not mid else 9, c, (0, 1, 0)); f.add(v, orient(v, t, unit(v-c)), unit(v-c), slot='glow' if mid else 'trim' if abs(i-n//2) % 6 == 0 else 'leather', layer='none' if mid else 'wood', gloss=.9, em=.4 if mid else 0, tone=.5 if mid else .60, w=f.one(c))

@wear('rune_knight', pal('#37506c', '#7c3040', '#cdd3de', '#3c332f', '#727e90', '#62ecff'))
def rune_knight(f):
    """左右の違う鎧。左腕の大きな籠手と、鎧を走る光る文字"""
    f.skin(neck=(.45, 1), hands=False); pants(f, .50, 'main', .55, e=.005)
    f.top(.98, 1.42, .004, slot='main', tone=.5, lip='t', under=70); f.both(f.sleeve, .02, .80, ((0, .002), (.5, .006), (.8, .003)), slot='main', tone=.5, lip='')
    rag = lambda y, k=.05: (lambda a: y+k*np.abs(((A(a)/23) % 2)-1)+.03*np.sin(D2(A(a)*3)))
    K = f.skirt(1.04, lambda a: np.interp(A(a) % 360, [20, 90, 180, 260, 330], [.72, .56, .44, .56, .80])+.045*np.abs(((A(a)/19) % 2)-1), (.205, .225, .250), l0=.003, n=9, amp=.022, a0=[(0, 20), (1, 28)], a1=[(0, 340), (1, 322)], slot='sub', inner='sub', in_tone=.6, nu=64, nv=11, m=20)
    plates(f, 'metal', 'trim', side=1); plates(f, 'metal', 'trim', side=-1, thigh=False, tone=.92); cuirass(f, neckv(1.325, 1.425, 46, 1.6), etch=False)
    for sd in (1, -1): f.rimplate(f.uS(sd*36, 1.215, .001), [(sd*x, y) for x, y in ((-.046, .070), (.050, .085), (.062, .010), (.030, -.062), (-.046, -.090))], rim=.005, th=.0045, slot='main', layer='metal', gloss=.7, tone=.95)
    glow = lambda P, w=.0045, l=.004, W=None, n=14: f.strap(P if callable(P) else path2(f, P, l), w, .0012, 0., slot='glow', layer='none', gloss=0., em=.95, n=n, weight=W)
    glow([(0, 1.33), (0, 1.20), (0, 1.09)]); [glow([(0, 1.255), (sd*16, 1.225), (sd*24, 1.17), (sd*20, 1.11)]) for sd in (1, -1)]; [glow([(sd*30, 1.31), (sd*44, 1.26), (sd*40, 1.18)], .0035) for sd in (1, -1)]; p, n = f.U(A([0.]), A([1.255]), .004); f.gem(p[0], n[0], .013, .017, .008, em=.9)
    f.onside(1, tassets, f, 50, 1.012, 3, .072); f.onside(-1, tassets, f, 58, 1.008, 2, .056)
    f.belt(1.045, .034); f.onside(1, lambda: (f.pauldron(.112, 3, r=.082, bulge=.018, tuck=.026, th=.0045), [f.blade(f.cup(.012, .082*f.ka**.75, .060*f.ka**.75, .018)(A([x]), A([.030]), A([.004]))[0][0], A((.45, .80, z_)), A((-.6, .5, 0)), L, .052, 'leaf', slot='metal', layer='metal', gloss=.9, weight=f.shw, nu=2, nv=5, ink=None, fold=.45, bend=-.35, th=.007, rib=0) for x, z_, L in ((-.038, -.55, .13), (0, 0, .17), (.038, .45, .13))])); f.onside(-1, f.pauldron, .080, 2, r=.066)
    def big():
        G = gauntlet(f, big=1.55, t0=.56); S = f.armS(0, .74, .020); f.rimplate(S, [(-.040, .095), (0, .125), (.040, .095), (.044, 0), (.030, -.080), (0, -.100), (-.030, -.080), (-.044, 0)], rim=.005, slot='main', layer='metal', gloss=.7, w=lambda p: f.wa(f.armt(p)), dome=.008); W = lambda p: f.wa(f.armt(p)); q = lambda P: (lambda t: S(np.interp(t, np.linspace(0, 1, len(P)), [a[0] for a in P]), np.interp(t, np.linspace(0, 1, len(P)), [a[1] for a in P]), 0*t+.0125)); glow(q([(0, .095), (0, .02), (0, -.07)]), .0045, W=W); [glow(q([(0, y), (sd*.016, y-.012), (sd*.026, y+.006)]), .0035, W=W, n=6) for y in (.055, .015, -.025) for sd in (1, -1)]
        for i in range(3): p, n = f.M(A([0.]), A([.60+.07*i]), .030); f.blade(p[0], f.an*.75-f.ad*.65, f.ad, .100-.018*i, .044, 'leaf', slot='metal', layer='metal', gloss=.9, weight=W, nu=2, nv=4, ink=None, fold=.45, th=.007)
    f.onside(1, big); f.onside(-1, gauntlet, f, tone=.92); f.collar(.056, .665, .010, .022, dy=-.010, slot='metal', layer='metal', inner='main', in_tone=.5, gloss=.9).band('t', .008, layer='metal', gloss=.9)
    C = f.cape(.34, (100, 168), 1.408, .016, w1=(.36, .10), n=6, amp=.026, slot='sub', in_slot='sub', in_tone=.6, nu=26, nv=17, cut=lambda u: .16*(u < 0)*np.abs(u)+.055*np.abs(((u*7) % 2)-1), m=14)

def bake(name, kind):
    fn, p, _ = OUT[name]; f = Fit(kind); fn(f); m = f.pack(p); m['skel'] = kind; f.out = m; return m, f
if __name__ == '__main__':
    sel = sys.argv[1:]; todo = [(n, k) for n in OUT for k in OUT[n][2] if not sel or f'{n}_{k}' in sel or n in sel]
    for n, k in todo: t = time.time(); m, f = bake(n, k); print(f'{n}_{k}', '点', len(m['v']), '面', len(m['f']), write_bin(os.path.join(ROOT, f'wear_{n}_{k}.bin'), {f'wear_{n}_{k}': m}, {})//1024, 'KB しわの絵', m['fold'] and (m['fold'][1], m['fold'][2], len(m['fold'][0])//1024), round(time.time()-t, 1), 's', flush=True); os.environ.get('ATLAS') and f.atlas.save(f'/tmp/claude-0/s/007426715279/scratchpad/shots/atlas_{n}_{k}.png')
