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
    f.top(.98, 1.452, [(1., .004), (1.1, .003), (1.3, .004), (1.42, .004), (1.45, .003)], slot='sub', tone=.80, lip='t', under=40); f.both(f.sleeve, .10, .74, ((.1, .002), (.5, .005), (.66, .004), (.74, .001)), slot='sub', tone=.80, lip='')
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
    K = f.skirt(1.045, hem(.60, .59, .58), (.185, .20, .20), l0=.003, slot='sub', n=9, amp=.014, a0=-64, a1=64, inner='sub', in_tone=.75, nu=18, nv=9, m=7); K.band('b', .034, pat=8, pslot='main', slot='sub', tone=.98); K.band('b', .006, slot='trim'); K.band('l', .006, slot='trim'); K.band('r', .006, slot='trim')
    C = f.skirt(1.05, hem(.32, .27, .22), (.235, .255, .275), l0=.006, n=9, amp=.022, a0=[(0, 14), (.4, 24), (1, 40)], a1=[(0, 346), (.4, 336), (1, 320)], in_slot='sub', in_tone=.95, nu=48); C.band('b', .040, pat=8, pslot='trim', slot='main', tone=.80); C.band('b', .007); C.band('l', .010); C.band('r', .010)
    T = f.top(1.04, neckv(1.30, 1.43, 40, 1.2), [(1.0, .010), (1.09, .007), (1.25, .009), (1.42, .009)], a0=[(1.03, 14), (1.2, 11), (1.3, 11)], a1=[(1.03, 346), (1.2, 349), (1.3, 349)], lip='tlr', belt=14); T.band('l', .011); T.band('r', .011)
    S = lambda: f.sleeve(-.075, .90, eas((.10, .011), (.45, .013), (.70, .030), (.90, .052)), hang=.085, nv=15, nu=22, inner='sub', in_tone=.95, lip='b', th=.003).band('b', .028, pat=8, pslot='trim', slot='main', tone=.80).band('b', .006); f.both(S)
    f.sash(1.052, .062, .003, slot='sub', tone=.92); f.belt(1.052, .020, .003, slot='leather', size=1.2, tail=False)
    f.strap(path2(f, [(24, 1.035), (30, 1.00), (36, .955)]), .012, .003, n=6, tone=.9); q, n = f.U(A([37.]), A([.905]), .020); n = unit(n[0]*A((1, 0, 1))); o, x, y, z = f.frame(q[0], n); R = np.stack([x, y, z], 1); w = f.hang(q[0]-y*.052, 1.0*f.h)          # 腰に下げた本
    v, t = rbox(q[0], (.038, .052, .0125), .004, R, 1); f.add(v, t, norms(v, t, same(v)), slot='leather', layer='leather', tone=.62, gloss=.2, w=w); v, t = rbox(q[0]+x*.003, (.0365, .049, .0100), .002, R, 1); f.add(v+x*.002, t, norms(v, t, same(v)), slot='raw', layer='paper', tone=(.86, .80, .66), w=w)
    fl = f.flat(q[0]+z*.0128, z, y); f.plate(fl, [(-.030, -.044), (.030, -.044), (.030, .044), (-.030, .044)], .0028, .0008, .05, slot='trim', w=w); f.plate(fl, [(-.026, -.040), (.026, -.040), (.026, .040), (-.026, .040)], .0054, .0008, .05, slot='main', layer='leather', tone=.9, w=w); f.gem(q[0]+z*.0178, z, .007, w=w, em=.3)
    H = lambda a: (np.interp(np.abs(a), [0, 30, 60, 180], [1.205, 1.225, 1.24, 1.13])-.018*(np.abs((a/22.5) % 2-1)), .300-.030*(np.abs((a/22.5) % 2-1)))
    P = f.poncho(H, .68, gap=.016, ge=.026, nu=64, amp=.0, slot='main', in_slot='sub', in_tone=.95, ink=lambda K: [K.line([(i*22.5-180, .04), (i*22.5-180, .5), (i*22.5-180, 1.0)], .0045, .0040*(1 if i % 2 else -1)) for i in range(17)] and K.drape(12, .4)); P.band('b', .022, pat=8, pslot='trim', slot='main', tone=.80); P.band('b', .006)
    f.collar(.062, .660, .006, .026, dy=-.008, open=26, slot='main', inner='sub', in_tone=.95, back=1.5).band('t', .007); p, n = f.U(A([0.]), A([1.355]), .018); f.gem(p[0], n[0], .013, .017, .009)
    for a in (-13, 13): f.plate(f.flat(p[0]+n[0]*.001, n[0]), [(np.sign(a)*.012, .010), (np.sign(a)*.046, .024), (np.sign(a)*.052, .006), (np.sign(a)*.040, -.012), (np.sign(a)*.012, -.008)], .003, .0015, .03, slot='trim', w=f.one(p[0]))

@wear('priest', pal('#f3ede0', '#4a86ae', '#dcb45c', '#8a6a4a', '#d9d4c4', '#ffe6a0'))
def priest(f):
    """白い長衣に青い前垂れ。肩に短い掛け布、腰に鈴"""
    f.skin(neck=(.35, 1)); f.both(f._legskin, .30, .56); boots(f, .40, slot='main', layer='leather', cuff=.0, trim='trim', tone=.92, ease=((0, .003), (.3, .0035), (.40, .004)), sslot='leather', stone=.7)
    K = f.skirt(1.06, hem(.17, .15, .13), (.225, .235, .245), l0=.004, n=10, amp=.024, slot='main', inner='sub', in_tone=1.0, nu=60, nv=13, m=26); K.band('b', .038, pat=6, pslot='trim', slot='sub'); K.band('b', .007)
    f.top(1.045, 1.43, [(1.0, .008), (1.09, .005), (1.25, .007), (1.42, .006)], lip='t', belt=18); S = lambda: f.sleeve(-.075, .90, eas((.10, .010), (.45, .012), (.70, .026), (.90, .046)), hang=.070, nv=15, nu=22, inner='sub', in_tone=1., lip='b', th=.003).band('b', .030, pat=6, pslot='trim', slot='sub').band('b', .006); f.both(S); f.both(f.sleeve, .60, .985, ((.6, .001), (.75, .004), (.985, .003)), slot='main', tone=.93, nv=7, lip='b')
    f.sash(1.065, .058, .003, slot='sub'); Q = f.panel(1.02, .22, .115, .155, 0, .008, nv=13, nu=8, slot='sub', wave=.003, m=3, amt=.5, point=.0); Q.band('b', .034, pat=8, pslot='sub', slot='trim'); Q.band('l', .009); Q.band('r', .009)
    B = f.panel(1.02, .24, .10, .14, 180, .008, nv=11, nu=6, slot='sub', wave=.003, m=3, amt=.5); B.band('l', .008); B.band('r', .008); B.band('b', .020)
    st = lambda a: f.strap(path2(f, [(a*.60, 1.30), (a*.56, 1.27), (a*.52, 1.22), (a*.62, 1.13), (a*.62, 1.095)], .002), .046, .003, 0., slot='sub', n=16, pat=0); [st(a) for a in (34, -34)]          # 肩から下がる帯
    H = lambda a: (np.interp(np.abs(a), [0, 26, 60, 180], [1.285, 1.265, 1.25, 1.19]), 0*a+.235); P = f.poncho(H, .68, gap=.014, ge=.022, nu=52, nv=8, amp=.004, n=12, slot='main', in_slot='sub', in_tone=1., m=18, amt=.7); P.band('b', .024, pat=6, pslot='trim', slot='sub'); P.band('b', .006)
    f.collar(.046, .67, .004, .005, dy=-.008, slot='main', inner='main', open=12).band('t', .008); p, n = f.U(A([0.]), A([1.355]), .016); f.gem(p[0], n[0], .011, .011, .008, cut=10)
    for i in range(8): b = np.radians(i*45+22.5); f.plate(f.flat(p[0]+n[0]*.002, n[0], (np.sin(b), np.cos(b), 0)), [(-.0042, .013), (.0042, .013), (0, .030)], .003, .001, .03, slot='trim', w=f.one(p[0]))
    f.strap(path2(f, [(-40, 1.055), (-42, 1.00), (-43, .965)], .006), .006, .003, n=6, slot='trim', layer='cloth'); q, n = f.U(A([-43.]), A([.955]), .016); g = f.hang(q[0]-A((0, .022, 0)), 1.0*f.h); v, t, _ = lathe([(.0, .020), (.007, .018), (.011, .008), (.013, -.008), (.019, -.016), (.017, -.018), (.0, -.014)], 14, q[0], (0, 1, 0)); f.add(v, orient(v, t, unit(v-q[0])), None, slot='trim', layer='metal', gloss=.9, w=g); f.stud(q[0]-A((0, .020, 0)), (0, -1, 0), .005, .006, slot='trim', w=g)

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
    H = lambda a: (np.interp(np.abs(a), [0, 30, 60, 180], [1.285, 1.30, 1.31, 1.27]), 0*a+.10); f.poncho(H, .74, l0=.007, gap=.019, ge=.018, nu=44, nv=7, amp=.010, n=9, slot='main', in_slot='main', in_tone=.7, m=14).band('b', .010, tone=.9)
    C = f.cape(.66, (62, 158), 1.40, .010, w1=(.33, .06), n=5, amp=.020, slot='main', in_slot='sub', nu=16, nv=13, cut=lambda u: .10*np.abs(u)*(u < 0)-.03*(u > .5)+.018*np.abs(((u*5) % 2)-1), m=9); C.band('b', .012, tone=.9); C.band('r', .010, tone=.9)
    f.scarf(.078, .031, 1.420, 'main', tone=1.08, turns=2, tilt=.22, step=.026, amt=1.1); hood_down(f, 'main', .95)

def hood_down(f, slot, tone=1., s=1.):          # 背に落とした頭巾
    h, b = f.h, f.b**.6; a = np.linspace(-112, 112, 23); t = np.linspace(0, 1, 9); aa, tt = np.meshgrid(a, t); c, sn = np.cos(D2(aa)), np.sin(D2(aa)); R = .070*b+.050*b*np.sin(np.pi*tt)*s; y = 1.46*h-.020*c*h*0-tt*.15*h*s*(.35+.65*c**2)+.018*np.sin(np.pi*tt); z = -.030-R*c-.010*tt; x = sn*R*(1.05-.12*tt)*(1-.35*tt*c); G = np.stack([x, y, z], -1); f.sheet(G[::-1], False, f.wt, slot=slot, inner=slot, in_tone=.6*tone, tone=tone, lip='blr', out=(0, 1.42*h, .0), ink=lambda K: [K.st(q, .95, q*.5, .1, .012, .0050, K.j(.1), asym=K.j(.4), tip=.5) for q in (-90, -60, -34, -10, 14, 40, 66, 92)], co=(aa[::-1], tt[::-1]), wrap=0, solid=False, tag='hood')

@wear('knight', pal('#3a5c9e', '#2b3040', '#dfba66', '#4e3a2e', '#c9d0dc', '#9fdcff'))
def knight(f, cape=True):
    """青い外套と陣羽織の板金鎧"""
    f.skin(neck=(.60, 1), hands=False); f.nape(slot='sub', tone=0.8); pants(f, .50, 'sub', .8, e=.004)
    f.top(.98, 1.42, [(1., .004), (1.4, .004)], slot='sub', tone=.85, lip='t', under=70); f.both(f.sleeve, .02, .78, ((0, .002), (.5, .006), (.78, .003)), slot='sub', tone=.85, lip='')
    K = f.skirt(1.03, hem(.60, .54, .58), (.215, .235, .215), l0=.003, n=9, amp=.020, a0=[(0, 26), (1, 40)], a1=[(0, 334), (1, 320)], slot='main', inner='sub', nu=52, nv=12, m=20); K.band('b', .032, pat=3); K.band('l', .012); K.band('r', .012)
    P = f.panel(1.03, .50, .104, .124, 0, .005, nv=11, nu=6, slot='main', wave=.003, m=3, amt=.5, point=.045); P.band('b', .012); P.band('l', .009); P.band('r', .009)
    c = A((0, .70*f.h, float(f.HR(A([0.]), A([.70]))[0])-.008+.003)); w = f.one(c, f.wk); fl = f.flat(c, (0, 0, 1)); f.plate(fl, [(0, .040), (.030, .028), (.030, -.006), (.018, -.030), (0, -.044), (-.018, -.030), (-.030, -.006), (-.030, .028)], .0020, .0008, .05, slot='trim', w=w, layer='cloth', gloss=0.); f.plate(f.flat(c+A((0, 0, .002)), (0, 0, 1)), [(0, .032), (.023, .022), (.023, -.005), (.014, -.024), (0, -.035), (-.014, -.024), (-.023, -.005), (-.023, .022)], .0015, .0006, .05, slot='sub', w=w, layer='cloth'); [f.blade(c+A((0, 0, .0045)), d, (0, 0, 1), L_, .012, 'leaf', slot='trim', layer='cloth', weight=w, nu=2, nv=3, ink=None) for d, L_ in (((0, 1, 0), .026), ((0, -1, 0), .030), ((1, .15, 0), .019), ((-1, .15, 0), .019))]          # 盾の紋
    plates(f, 'metal', 'trim'); cuirass(f, etch=False); [f.strap(path2(f, [(q*76, 1.335), (q*60, 1.262), (q*42, 1.212), (q*20, 1.180), (q*3, 1.168)], .0025), .009, .003, .0004, slot='metal', layer='metal', n=14, tone=1.12) for q in (1, -1)]; f.both(tassets, f)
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
    e = f.uS(a, v-step*(n-1), l)(A([0.]), A([-.034-point]), A([0.]))[0][0]; w_ = f.hang(e, (v+.036)*f.h)
    for i in range(n)[::-1]: k = 1+.10*i; S = f.uS(a, v-step*i, l+.0025*(n-1-i)); q = [(-w*k, .036), (w*k, .036), (w*k*1.03, -.018), (w*.55*k, -.030-point*.6*(i == n-1)), (0, -.034-point*(i == n-1)), (-w*.55*k, -.030-point*.6*(i == n-1)), (-w*k*1.03, -.018)]; f.rimplate(S, q, rim=.005, th=.0035, slot=slot, rslot=rslot, w=w_, tone=tone, gloss=.9, dome=.004)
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
    f.collar(.105, .575, .006, .060, bk=.018, open=38, tuck=2, slot='main', inner='sub', in_tone=.95, back=1.35, nv=8, nu=36, pw=1.7).band('t', .010, lift=.0018); Q = f.poncho(lambda a: (np.interp(np.abs(a), [0, 24, 60, 180], [1.315, 1.29, 1.27, 1.21]), 0*a+.16), .57, gap=.016, ge=.026, nu=48, nv=7, a0=16, a1=344, slot='trim', tone=.66, in_slot='sub', ink=None, amp=.0, pat=0); Q.band('b', .020, pat=7, pslot='trim', slot='main', tone=.62); Q.band('b', .006); Q.band('l', .010); Q.band('r', .010)
    p, n = f.U(A([0.]), A([1.335]), .012); f.gem(p[0], n[0], .014, .020, .010, em=.7); f.strap(path2(f, [(-17, 1.33), (0, 1.302), (17, 1.33)], .016), .006, .003, n=12, slot='trim', layer='metal')
    def quills():               # 羽根ペンの扇
        b = f.S0+f.an*.052*f.ka+A((-.018, .008, -.030)); w = f.mixw(chest=.35, clavL=.65)
        for i, (el, az, L) in enumerate(((78, 150, .27), (62, 138, .30), (45, 128, .29), (28, 120, .25), (12, 114, .20))): e, z = np.radians(el), np.radians(az); d = A((np.cos(e)*np.sin(z), np.sin(e), np.cos(e)*np.cos(z))); f.blade(b+A((.010*i, -.010*i, .004*i)), d, A((-.25, .1, 1.)), L, .052, 'feather', bend=-.45, slot='leather', layer='cloth', tone=1.12-.03*i, weight=w, nu=4, nv=9, fold=.10, in_tone=.85)
        for i in range(3): f.plate(f.flat(b+A((.004, .004-.022*i, .012)), A((.3, .2, 1.))), [(-.012, .012), (.012, .012), (.012, -.012), (-.012, -.012)], .006, .002, .03, slot='trim', w=w)
    f.both(quills)

@wear('paladin', pal('#f4eee2', '#5488c0', '#e6b95e', '#7c5a3e', '#ece9e2', '#ffeeb0'))
def paladin(f):
    """白と金の鎧。左肩に紙の翼、背に光の輪"""
    f.skin(neck=(.60, 1), hands=False); f.nape(slot='sub', tone=0.9); pants(f, .50, 'sub', .55, e=.004)
    f.top(.98, 1.42, .004, slot='sub', tone=.55, lip='t', under=70); f.both(f.sleeve, .02, .78, ((0, .002), (.5, .006), (.78, .003)), slot='sub', tone=.55, lip='')
    K = f.skirt(1.04, hem(.50, .60, .36), (.215, .235, .265), l0=.003, n=9, amp=.022, a0=[(0, 24), (1, 34)], a1=[(0, 336), (1, 326)], slot='main', inner='sub', in_tone=1., nu=52, nv=12, m=22); K.band('b', .030, pat=6, pslot='trim', slot='sub'); K.band('b', .007); K.band('l', .012); K.band('r', .012)
    P = f.panel(1.03, .42, .100, .125, 0, .006, nv=11, nu=6, slot='sub', wave=.003, m=3, amt=.5, point=.045); P.band('b', .012); P.band('l', .009); P.band('r', .009); q, n = f.HW(A([0.]), A([.70])), 0; c = A((0, .70*f.h, float(q[0])-.008+.012)); w = f.one(c, f.wk)
    for i in range(8): b = i*np.pi/4; f.blade(c, (np.sin(b), np.cos(b), 0), (0, 0, 1), .034 if i % 2 == 0 else .024, .012, 'leaf', slot='trim', layer='metal', gloss=.9, weight=w, nu=2, nv=3, ink=None)
    plates(f, 'metal', 'trim'); cuirass(f, etch=False)
    for sd in (1, -1): f.strap(path2(f, [(sd*3, 1.10), (sd*16, 1.17), (sd*34, 1.215), (sd*50, 1.27), (sd*54, 1.335)], .001), .010, .003, 0., slot='trim', layer='metal', n=16)
    p, n = f.U(A([0.]), A([1.262]), .003); f.gem(p[0], n[0], .017, .021, .011, slot='sub', em=.05, cut=10)
    for i, a in enumerate((-62, -34, 34, 62)): f.blade(p[0]+n[0]*.002, (np.sin(np.radians(a*1.5)), .25+.25*(i in (1, 2)), 0), n[0], .062, .020, 'leaf', slot='trim', layer='metal', gloss=.9, bend=-.25, weight=f.one(p[0]), nu=2, nv=5, ink=None, fold=.25)
    f.belt(1.045, .036, slot='trim', layer='metal', buckle=False, pat=0); p, n = f.U(A([0.]), A([1.045]), .002); f.gem(p[0], n[0], .014, .014, .008, slot='sub', em=.05)
    for a in (58, -58): S = f.uS(a, .975, .004); f.rimplate(S, [(-.052, .046), (.052, .046), (.056, -.010), (.034, -.052), (0, -.070), (-.034, -.052), (-.056, -.010)], rim=.006, slot='metal', w=f.hang(S(A([0.]), A([-.070]), A([0.]))[0][0], 1.021*f.h), dome=.006)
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
    f.skin(neck=(.46, 1), arm=(.27, .72), hands=False); f.both(f.trouser, .37, 1.04, ((.37, .002), (.41, .012), (.52, .030), (.70, .026), (.90, .010), (1.05, .003)), slot='main', tone=.84, stack=1.6, amt=1.25)
    f.both(lambda: f.boot(.41, slot='sub', layer='cloth', tone=.62, cuff=0, wrinkle=.3, ease=((0, .0025), (.1, .003), (.41, .005)), sslot='leather', extra=lambda K: [K.line([(-20, .12+.030*i), (180, .132+.030*i), (380, .15+.030*i)], .0020, -.0018) for i in range(10)])); f.both(lambda: [f.strap(lambda t: f.G(t*360+30, 0*t+y, .0058), .012, .0025, 0., slot='trim', layer='cloth', n=18, closed=True, weight=f.wl, tone=.9) for y in (.375, .135)])
    f.top(1.0, 1.42, .003, slot='leather', layer='cloth', tone=.7, lip='t', under=60, pat=25); f.both(lambda: f.sleeve(-.05, .30, ((-.05, -.016), (.04, .001), (.3, .003)), nv=8, slot='leather', layer='cloth', tone=.7, lip='b', pat=25, ink=None))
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
    f.top(1.0, 1.425, .005, slot='sub', lip='t', under=38, belt=12); f.both(f.sleeve, .50, .95, ((.5, .001), (.7, .010), (.95, .022)), slot='sub', nv=9, nu=18, lip='b', inner='sub', hang=.03)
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
    f.skin(neck=(.60, 1), hands=False); f.nape(slot='main', tone=0.5); pants(f, .50, 'main', .55, e=.005)
    f.top(.98, 1.42, .004, slot='main', tone=.5, lip='t', under=70); f.both(f.sleeve, .02, .80, ((0, .002), (.5, .006), (.8, .003)), slot='main', tone=.5, lip='')
    rag = lambda y, k=.05: (lambda a: y+k*np.abs(((A(a)/23) % 2)-1)+.03*np.sin(D2(A(a)*3)))
    K = f.skirt(1.04, lambda a: np.interp(A(a) % 360, [20, 90, 180, 260, 330], [.72, .56, .44, .56, .80])+.045*np.abs(((A(a)/19) % 2)-1), (.205, .225, .250), l0=.003, n=9, amp=.022, a0=[(0, 20), (1, 28)], a1=[(0, 340), (1, 322)], slot='sub', inner='sub', in_tone=.6, nu=64, nv=11, m=20)
    plates(f, 'metal', 'trim', side=1); plates(f, 'metal', 'trim', side=-1, thigh=False, tone=.92); cuirass(f, neckv(1.325, 1.425, 46, 1.6), etch=False)
    for sd in (1, -1): f.rimplate(f.uS(sd*36, 1.215, .001), [(sd*x, y) for x, y in ((-.046, .070), (.050, .085), (.062, .010), (.030, -.062), (-.046, -.090))], rim=.005, th=.0045, slot='main', layer='metal', gloss=.7, tone=.95)
    glow = lambda P, w=.0048, l=.0072, W=None, n=16: f.strap(P if callable(P) else path2(f, P, l), w, .0012, 0., slot='glow', layer='none', gloss=0., em=.95, n=n, weight=W)
    glow([(0, 1.33), (0, 1.20), (0, 1.09)]); [glow([(0, 1.255), (sd*16, 1.225), (sd*24, 1.17), (sd*20, 1.11)]) for sd in (1, -1)]; [glow([(sd*30, 1.31), (sd*44, 1.26), (sd*40, 1.18)], .0035) for sd in (1, -1)]; p, n = f.U(A([0.]), A([1.255]), .004); f.gem(p[0], n[0], .013, .017, .008, em=.9)
    f.onside(1, tassets, f, 50, 1.012, 3, .072); f.onside(-1, tassets, f, 58, 1.008, 2, .056)
    f.belt(1.045, .034); f.onside(1, lambda: (f.pauldron(.112, 3, r=.082, bulge=.018, tuck=.026, th=.0045), [f.blade(f.cup(.012, .082*f.ka**.75, .060*f.ka**.75, .018)(A([x]), A([.030]), A([.004]))[0][0], A((dx, 1., -.12)), A((-.30, .10, 1)), L, .058, 'leaf', slot=sl, layer='metal' if sl == 'metal' else 'none', gloss=.9, em=0 if sl == 'metal' else .55, weight=f.shw, rigid=True, nu=2, nv=5, ink=None, fold=.30, bend=.25, th=.009, rib=0) for x, dx, L, sl in ((-.030, .25, .20, 'metal'), (-.004, .62, .25, 'metal'), (.022, 1.05, .20, 'metal'), (-.016, .45, .15, 'glow'), (.010, .85, .14, 'glow'))])); f.onside(-1, f.pauldron, .080, 2, r=.066)
    def big():
        G = gauntlet(f, big=1.55, t0=.56); S = f.armS(0, .74, .020); f.rimplate(S, [(-.040, .095), (0, .125), (.040, .095), (.044, 0), (.030, -.080), (0, -.100), (-.030, -.080), (-.044, 0)], rim=.005, slot='main', layer='metal', gloss=.7, w=lambda p: f.wa(f.armt(p)), dome=.008); W = lambda p: f.wa(f.armt(p)); q = lambda P: (lambda t: S(np.interp(t, np.linspace(0, 1, len(P)), [a[0] for a in P]), np.interp(t, np.linspace(0, 1, len(P)), [a[1] for a in P]), 0*t+.0125)); glow(q([(0, .095), (0, .02), (0, -.07)]), .0045, W=W); [glow(q([(0, y), (sd*.016, y-.012), (sd*.026, y+.006)]), .0035, W=W, n=6) for y in (.055, .015, -.025) for sd in (1, -1)]
        for i in range(3): p, n = f.M(A([0.]), A([.60+.07*i]), .030); f.blade(p[0], f.an*.85-f.ad*.60, A((0, 0, 1.)), .135-.022*i, .050, 'leaf', slot='metal', layer='metal', gloss=.9, weight=W, nu=2, nv=4, ink=None, fold=.30, th=.008, bend=.2); f.blade(p[0]+f.ad*.012+A((0, 0, .004)), f.an*.8-f.ad*.65, A((0, 0, 1.)), .080-.012*i, .026, 'leaf', slot='glow', layer='none', em=.55, weight=W, nu=2, nv=3, ink=None, fold=.3, bend=.2)
    f.onside(1, big); f.onside(-1, gauntlet, f, tone=.92); f.collar(.056, .665, .010, .022, dy=-.010, slot='metal', layer='metal', inner='main', in_tone=.5, gloss=.9).band('t', .008, layer='metal', gloss=.9)
    C = f.cape(.34, (100, 168), 1.408, .016, w1=(.36, .10), n=6, amp=.026, slot='sub', in_slot='sub', in_tone=.6, nu=26, nv=17, cut=lambda u: .16*(u < 0)*np.abs(u)+.055*np.abs(((u*7) % 2)-1), m=14)

# ================= 主要人物 =================
def torn(y, k=.03, n=26, seed=1, up=1.):          # 破れたすそ
    rg = np.random.default_rng(seed); x = np.linspace(-180, 180, n+1)+np.r_[0, rg.uniform(-4.5, 4.5, n-1), 0]; z = rg.uniform(-.4, up, n+1)*k; z[1::2] += .35*k; z[-1] = z[0]; yf = fcall(y); return lambda a: yf(a)+np.interp((A(a)+180) % 360-180, x, z)
def script(K, v0=.2, v1=.95, dv=.09, seed=1, a0=-180, a1=180, w=.0017, amp=-.0012, wd=(4, 13), gap=2.6):       # 書きつけの列
    rg = np.random.default_rng(seed)
    for v in np.arange(v0, v1, dv):
        a = a0+rg.uniform(0, 5)
        while a < a1: l = rg.uniform(*wd); K.line([(a, v), (min(a+l, a1), v+rg.uniform(-.004, .004))], w, amp) if rg.random() < .88 else None; a += l+gap
def flower(f, p, n, r=.014, k=5, slot='sub', w=None, cslot='trim', kind='petal', tone=1., cup=.35, spin=0., layer='cloth'):          # 小さな花
    o, x, y, z = f.frame(p, n); w = w or f.one(p)
    for i in range(k): a = i/k*TAU+spin; d = x*np.sin(a)+y*np.cos(a)+z*cup; f.blade(A(p)+z*.001, d, z, r, r*1.05, kind, slot=slot, weight=w, nu=2, nv=4, tone=tone*(1-.06*(i % 2)), ink=None, bend=-.5, in_tone=.85, layer=layer)
    f.stud(A(p)+z*.001, z, r*.26, r*.30, slot=cslot, w=w)
def leafs(f, a, v, n, L, w, slot='main', dn=1.0, out=.35, l=.004, tone=(1., .9), weight=None, fan=0., kind='leaf', nu=4, nv=6, bend=.35, fold=.12, layer='cloth', in_tone=.7, ink=True, jit=.0, seed=1, up=0., hug=None):       # 帯の上の a の列に、葉・花びらをならべる。hug: 下の布に沿わせる(すきま m)
    rg = np.random.default_rng(seed)
    for i, x in enumerate(np.atleast_1d(A(a))):
        v_ = float(fcall(v)(A([x]))[0]); p, q = f.U(A([x]), A([v_]), l); q = unit(q[0]*A((1, 0, 1))); s_ = unit(np.cross((0, 1, 0), q))
        o_, b_ = out, bend
        if hug is not None: t = np.linspace(.2, 1, 9); sl = (f.HW(np.full(9, float(x)), v_-t*L/f.h)+hug-np.hypot(p[0, 0], p[0, 2]+.008))/(t*L); sm, st = float(np.clip(sl[:4].max(), .02, 1.3)), float(np.clip(sl[4:].max(), .02, 1.0)); b_ = float(np.clip((sm-st)/.3, 0, 1.3)); o_ = sm+.2*b_; b_ = bend-b_
        e_ = q if hug is None else A((np.sin(D2(x)), 0, np.cos(D2(x)))); d = unit(-A((0, 1, 0))*dn+e_*o_+s_*(fan*x/90.+rg.uniform(-jit, jit))+A((0, up, 0))); f.blade(p[0], d, q, L*(1+rg.uniform(-jit, jit)), w, kind, bend=b_, slot=slot, tone=tone[i % len(tone)], weight=weight, nu=nu, nv=nv, fold=fold, layer=layer, in_tone=in_tone, ink=ink)

def petals(f, y0, y1, n, dep, r, amp=.020, off=0., slot='main', tone=1., l=.004, w=None, m=9, dye=None, in_tone=.8, nv=8, gap=.008, **k):       # 花びらのように分かれたすそ: 一枚ごとに丸くふくらむ
    x = lambda a: ((A(a)-off)/360*n+.5) % 1*2-1; yf = fcall(y1); S = f.skirt(y0, lambda a: yf(a)+dep*(np.abs(x(a))**2.4), r, l0=l, wv=lambda a: .9-1.55*np.abs(x(a))**2.0, amp=amp, slot=slot, inner=slot, in_tone=in_tone, nu=n*m, nv=nv, tone=tone, w=w, gap=gap, dye=dye, ink=lambda K: [(K.line([(off+(i+.5)*360/n, .02), (off+(i+.5)*360/n, 1.0)], .0045, -.0040), K.line([(off+i*360/n, .05), (off+i*360/n, .80)], .0030, .0016), [K.st(off+i*360/n+sg*3, .20, off+i*360/n+sg*150/n, .86, .0055, .0014, 0, tip=.6) for sg in (1, -1)]) for i in range(n)], **k); return S
@wear('brave', pal('#f3ead9', '#c2452e', '#e2b659', '#4b3a35', '#d3d8e3', '#ffe0a0'))
def brave(f):
    """勇者。紙の白の長い上着に、朱の外套。左肩と前腕だけ、銀の板金"""
    f.skin(neck=(.45, 1), hands=False); pants(f, .46, 'leather', .80); f.top(.98, 1.445, [(1., .004), (1.4, .004)], slot='leather', tone=.78, lip='t', under=42); f.both(f.sleeve, .30, .80, ((.30, .002), (.55, .005), (.80, .003)), slot='leather', tone=.78, lip='')
    K = f.skirt(1.045, hem(.70, .60, .50), (.205, .225, .250), l0=.004, n=9, amp=.022, a0=[(0, 14), (.4, 26), (1, 44)], a1=[(0, 346), (.4, 334), (1, 316)], in_slot='sub', in_tone=1., nu=52, nv=12, m=22); K.band('b', .034, pat=6, pslot='trim', slot='sub'); K.band('b', .008); K.band('l', .012); K.band('r', .012)
    T = f.top(lambda a: 1.035+.010*np.cos(D2(a)), neckv(1.24, 1.430, 44, 1.3), [(1.0, .012), (1.09, .008), (1.25, .011), (1.42, .010)], a0=[(1.03, 12), (1.2, 9), (1.3, 9)], a1=[(1.03, 348), (1.2, 351), (1.3, 351)], lip='btlr', belt=10, inner='sub', in_tone=1., th=.004); T.band('t', .015, pat=2); T.band('l', .015, pat=2); T.band('r', .015, pat=2)
    f.both(lambda: f.sleeve(-.075, .52, eas((.10, .012), (.35, .016), (.52, .022)), nv=11, nu=20, inner='sub', in_tone=1., lip='b', amt=.9).band('b', .026, slot='sub').band('b', .007))
    f.sash(1.052, .058, .003, slot='sub', tone=.96); f.belt(1.050, .026, .004, size=1.1); f.tail(62, 1.030, .050, .072, .34, slot='sub', back=.02, out=.02); f.pouch(-72, .990, .95)
    P = [(48, 1.438), (24, 1.34), (-14, 1.20), (-60, 1.10), (-120, 1.085), (-182, 1.18), (-222, 1.33), (-246, 1.44)]; f.strap(lambda t: f.U(np.interp(t, np.linspace(0, 1, 8), [q[0] for q in P]), np.interp(t, np.linspace(0, 1, 8), [q[1] for q in P]), .001), .026, .004, 0., n=44, pat=1)
    C = f.cape(.17, 108, 1.412, .012, w1=.40, n=8, slot='sub', in_slot='main', in_tone=.72, amp=.028); C.band('b', .038, pat=6, pslot='sub', slot='trim'); C.band('l', .011); C.band('r', .011)
    f.scarf(.070, .024, 1.415, 'sub', turns=1, tone=1.05); p, n = f.U(A([0.]), A([1.352]), .012); f.gem(p[0], n[0], .016, .020, .010, em=.3)
    f.onside(1, f.pauldron, .098, 3, r=.074, bulge=.014); f.both(gauntlet, f); f.both(f.boot, .50, cuff=.050, strap=((.18, .018), (.27, .018)), trim='trim', sslot='leather', tone=.92)
    f.both(lambda: f.rimplate(f.legS(0, .530, .013), [(-.038, .034), (0, .060), (.038, .034), (.042, 0), (.028, -.036), (0, -.056), (-.028, -.036), (-.042, 0)], rim=.005, slot='metal', w=f.wl, dome=.010))

@wear('lila', pal('#f7f2ea', '#b49ade', '#dcc08a', '#8d78b8', '#e3d3a4', '#e6d2ff'), 'B')
def lila(f):
    """破れた頁を重ねた白い服。すそは藤色のインクに染まり、背に大きな結び布"""
    f.skin(neck=(0, 1), arm=(-.05, 1.), bare=.34); f.both(f._legskin, .535, .86); boots(f, .22, slot='main', layer='leather', tone=.97, cuff=0, trim='sub', wrinkle=.4, sslot='leather', ease=((0, .003), (.22, .0045)))
    f.both(lambda: f.trouser(.18, .565, ((.18, .001), (.25, .0022), (.565, .0028)), amt=.20, stack=0, nv=9, nu=18, slot='sub', tone=.90, lip='t').band('t', .013, slot='main')); f.both(lambda: f.bow(*[k[0] for k in f.G(A([20.]), A([.560]), .006)], L=.026, w=.022, slot='main', weight=lambda p: f.wl(p), tails=.05, tw=.012))
    dy = ((.74, .62, 1.0), .0, .55); P = f.skirt(1.05, hem(.610, .600, .580), (.185, .195, .200), l0=.003, n=13, amp=.018, slot='sub', tone=.96, inner='sub', in_tone=.8, nu=60, nv=7, m=18); P.ruffle('b', .034, 17, .010, 'main', rows=2, mul=5)
    for i, (y1, r, sd) in enumerate(((.665, .192, 3), (.755, .186, 5), (.865, .174, 9))): f.skirt(1.062, torn(y1, .050, 20, sd), (r-.004, r+.008, r+.014), l0=.003, n=8+i, amp=.017, seed=sd, slot='main', inner='main', in_tone=.88, nu=64, nv=6, m=7, amt=.5, pat=27, pslot='leather', pk=.80, dye=dy, tone=1.-.03*i)
    f.top(1.045, neckv(1.425, 1.43, 40, 1.2), [(1.0, .006), (1.09, .0035), (1.25, .0055), (1.42, .004)], slot='main', lip='t', belt=8, nu=40, amt=.8); C = f.top(lambda a: 1.045-.018*np.cos(D2(a)), lambda a: 1.190+.022*np.cos(D2(A(a)*2))-.014*np.exp(-(((A(a)+180) % 360-180)/10)**2), .0085, slot='sub', tone=.92, lip='bt', belt=0, nu=44, nv=7, ink=lambda K: [K.mir(q, 1.04, q*1.05, 1.21, .0026, -.0016, valley=0, tip=.95) for q in (22, 52, 90, 140)]); C.band('t', .008); C.band('b', .008)
    for i in range(4): v = 1.075+.028*i; f.strap(lambda t: f.U(-9+18*t, 0*t+v+.010*(t*2-1), .001), .0055, .002, n=4, slot='main', layer='cloth'); f.strap(lambda t: f.U(-9+18*t, 0*t+v-.010*(t*2-1), .002), .0055, .002, n=4, slot='main', layer='cloth')
    f.both(lambda: f.sleeve(-.075, .19, ((-.075, -.010), (-.02, .004), (.05, .026), (.13, .024), (.19, .006)), nv=9, nu=24, slot='main', lip='b', puff=1.).ruffle('b', .020, 11, .005, 'main', rows=2, mul=3)); f.both(lambda: f.strap(lambda t: f.M(t*360, 0*t+.185, .0075), .010, .003, 0., n=16, closed=True, slot='sub', layer='cloth', weight=lambda p: f.wa(f.armt(p))))
    def slv(): S = f.sleeve(.40, .93, ((.40, .0035), (.52, .006), (.70, .022), (.93, .052)), hang=.115, nv=13, nu=24, slot='main', inner='sub', in_tone=.96, lip='bt', th=.003, dye=((.74, .62, 1.0), .0, .42), pat=27, pslot='leather', pk=.80); S.band('t', .012, slot='sub'); S.band('b', .006, slot='trim')
    f.both(slv); f.sash(1.052, .066, .004, slot='sub', tone=1.06); p, n = f.U(A([180.]), A([1.050]), .012); f.bow(p[0], n[0], L=.150, w=.115, slot='sub', tails=.46, tw=.066, droop=.30, spread=.42, z=-.05, tone=1.06, amt=1.2, knot=1.3); f.bow(p[0]+n[0]*.012+A((0, .012, 0)), n[0], L=.095, w=.075, slot='main', droop=-.15, amt=1.)
    f.collar(.026, .70, .0025, .008, slot='main', inner='main', dy=-.006, nu=30).ruffle('t', .020, 15, .006, 'main', rows=2, mul=3); p, n = f.U(A([0.]), A([1.402]), .010); f.bow(p[0], n[0], L=.050, w=.040, slot='sub', tails=.085, tw=.022, droop=.2, weight=lambda q: f.wt(q)); f.gem(p[0]+n[0]*.022, n[0], .0095, .0115, .007, em=.6)
    for a, v, r, t in ((62, 1.050, .024, 1.1), (74, 1.028, .019, .96), (52, 1.022, .017, 1.18), (66, 1.000, .014, 1.05)): q, m = f.U(A([a]), A([v]), .012); flower(f, q[0], m[0]+A((0, .3, 0)), r, 4, 'sub', f.one(q[0], f.wk), tone=t, spin=a)

@wear('bartolo', pal('#7d5838', '#3a3d47', '#a98a50', '#50392a', '#96938c', '#ffb46a'), 'C')
def bartolo(f):
    """使いこんだ鎧に毛皮の肩掛け。胸の紋章は、削りとった跡だけが残る"""
    f.skin(neck=(.35, 1), hands=False); pants(f, .50, 'sub', .9, e=.007); f.top(.98, 1.42, .005, slot='sub', tone=.8, lip='t', under=70); f.both(f.sleeve, .02, .80, ((0, .003), (.5, .009), (.8, .004)), slot='sub', tone=.8, lip='', amt=1.2)
    f.skirt(1.03, hem(.700, .690, .680), (.245, .262, .262), l0=.003, n=8, amp=.012, slot='metal', layer='scale', tone=.62, gloss=.5, inner='sub', in_tone=.6, nu=52, nv=7, m=10, amt=.4)
    for a, y1 in ((0, .50), (180, .44)): P = f.panel(1.05, y1, .200, .235, a, .008, nv=11, nu=8, slot='main', wave=.004, m=4, amt=.9, point=.0); P.band('b', .020, slot='leather', layer='leather'); P.band('l', .012, slot='leather', layer='leather'); P.band('r', .012, slot='leather', layer='leather')
    plates(f, 'metal', 'leather', tone=.90, thigh=False); cuirass(f, neckv(1.345, 1.425, 46, 1.6), rslot='leather', tone=.95, etch=False, ridge=.004, dip=.030)
    S = f.uS(0, 1.285, .003); f.rimplate(S, [(0, .056), (.044, .042), (.046, -.006), (.028, -.044), (0, -.064), (-.028, -.044), (-.046, -.006), (-.044, .042)], rim=.005, th=.0035, slot='metal', rslot='metal', w=f.wt, tone=.70, rtone=.9) if False else f.plate(S, [(0, .056), (.044, .042), (.046, -.006), (.028, -.044), (0, -.064), (-.028, -.044), (-.046, -.006), (-.044, .042)], .0030, .0012, .02, slot='metal', tone=.66, w=f.wt)
    for i, (x0, y0, x1, y1) in enumerate(((-.034, .034, .024, -.030), (-.020, .044, .036, -.008), (-.038, .008, .010, -.050), (.030, .036, -.010, .008))): f.strap(lambda t: S(x0+(x1-x0)*t, y0+(y1-y0)*t, 0*t+.0034), .0042, .0007, 0., slot='metal', layer='metal', n=4, tone=1.25, weight=f.wt)          # 削り跡
    f.belt(1.045, .056, l=.003, size=1.6); f.belt(1.000, .034, l=.003, tilt=.022, ph=60, tone=.8, a=-26, size=1.1); f.pouch(-60, .99, 1.25); f.pouch(-84, .985, 1.05, tone=1.15); f.pouch(78, .985, 1.3, tone=.9)
    f.strap(path2(f, [(-40, 1.44), (-14, 1.33), (26, 1.21), (62, 1.13), (100, 1.11), (160, 1.20), (206, 1.33), (232, 1.44)], .001), .040, .004, n=40, tone=.92, pat=1); q, m = f.U(A([-14.]), A([1.33]), .006); f.buckle(q[0], m[0], .050, .048, slot='metal')
    f.onside(1, f.pauldron, .104, 4, rslot='leather', r=.080, bulge=.016, tone=.95); f.onside(-1, f.pauldron, .104, 3, rslot='leather', r=.080, bulge=.016, tone=.95); f.both(gauntlet, f, rslot='leather', tone=.95, big=1.1); [f.both(lambda: [f.stud(q[0], n[0], .0065, .005, slot='trim', w=lambda p: f.wa(f.armt(p))) for q, n in (f.M(A([a]), A([.70]), .019) for a in (-50, 0, 50))])]
    fr = dict(slot='raw', tone=A((.66, .57, .49)), weight=f.wt, layer='cloth'); f.fur(lambda t: f.U(-178+356*t, 1.402+.012*np.cos(D2(-178+356*t))-.030*np.exp(-((np.abs(-178+356*t))/40)**2), .020), .046, 74, .085, rows=3, **fr)
    C = f.cape(.40, 100, 1.40, .020, w1=.36, n=6, slot='main', in_slot='sub', in_tone=.7, amp=.026, tone=.78, cut=lambda u: .045*np.abs(((u*6) % 2)-1)+.02*np.sin(u*7), m=14)

@wear('nerine', pal('#d9657d', '#f6efe2', '#cfae5e', '#7c5a48', '#c9d0d8', '#a4ecd0'), 'B')
def nerine(f):
    """花びらを重ねた短い服。片側だけの花びらの外套、長い手袋、矢筒"""
    G_ = dict(slot='raw', tone=(A((.40, .56, .36)), A((.34, .49, .31)))); f.skin(neck=(0, 1), arm=(-.05, .50), hands=False); f.both(f._legskin, .56, .86)
    f.both(lambda: f.boot(.625, slot='sub', layer='leather', tone=.97, cuff=0, wrinkle=.5, ease=((0, .003), (.3, .0035), (.625, .0045)), trim=None, sslot='leather', strap=((.17, .012), (.26, .012)))); f.both(lambda: [f.blade(p[0], unit(-A((0, 1, 0))+n[0]*.55), n[0], .088, .074, 'petal', bend=-.45, slot='main', weight=lambda q: f.wl(q), nu=4, nv=6, tone=t, cup=-.25) for (p, n), t in ((f.G(A([a]), A([.612]), .007), t) for a, t in ((-90, .9), (-30, 1.0), (30, 1.06), (90, .94), (150, .9), (210, .98)))]); f.both(lambda: f.strap(lambda t: f.G(t*360, 0*t+.612, .0075), .010, .003, 0., n=20, closed=True, weight=f.wl, slot='trim', layer='metal'))
    P = f.skirt(1.045, hem(.715, .70, .68), (.172, .182, .188), l0=.003, n=14, amp=.014, slot='sub', inner='sub', in_tone=.8, nu=60, nv=6, m=18); P.band('b', .008); P.ruffle('b', .018, 22, .006, 'sub', rows=1, mul=3)
    dy = ((1.10, 1.02, 1.04), .0, .45); [petals(f, 1.050+.003*j, hem(y, y-.012, y-.030), n, d, (r, r+.010, r+.014), am, off, tone=t, dye=dy, l=.003+.002*j) for j, (y, n, d, r, am, off, t) in enumerate(((.735, 8, .115, .196, .026, 0, .84), (.800, 8, .105, .186, .026, 22, .95), (.880, 7, .085, .168, .024, 6, 1.07)))]
    f.top(1.035, lambda a: 1.325+.030*np.cos(D2(A(a)*2))-.016*np.exp(-(((A(a)+180) % 360-180)/16)**2), [(1.0, .007), (1.09, .0038), (1.25, .006), (1.36, .004)], slot='main', lip='t', belt=8, nu=44, amt=.6).band('t', .010); B = f.panel(1.31, 1.05, .070, .050, 0, .0015, nv=8, nu=4, slot='sub', wave=0, amt=.1, w=f.wt, over=False); B.band('l', .006); B.band('r', .006); [f.strap(lambda t: f.U(-9+18*t, 0*t+v+.012*(2*t-1)*sg, .002), .005, .002, n=4, slot='trim', layer='cloth') for v in (1.10, 1.145, 1.19, 1.235) for sg in (1, -1)]
    petals(f, 1.338, lambda a: 1.272+.012*np.cos(D2(A(a)*2)), 11, .034, (.128, .152, .132), .012, 16, w=f.wt, nv=5, m=7, l=.004, tone=.97, dye=((1.10, 1.02, 1.04), .0, .5), gap=.010); petals(f, 1.342, lambda a: 1.300+.012*np.cos(D2(A(a)*2)), 11, .024, (.122, .146, .128), .010, 0, w=f.wt, nv=4, m=7, l=.007, tone=1.08, gap=.012)          # 胸元の花びらの襟
    f.strap(lambda t: f.N(t*360-180, 0*t+.80, .002), .020, .003, 0., n=28, closed=True, slot='main', layer='cloth', weight=f.wt); p, n = f.N(A([0.]), A([.80]), .004); f.gem(p[0], n[0], .008, .010, .006, em=.4)
    f.both(lambda: [f.blade(f.S0+f.an*(.040-.010*j)*f.ka+f.ad*(.004+.012*j)+A((0, 0, z)), unit(f.ad*.9+f.an*.40+A((0, 0, z*7))), f.an+A((0, 0, z*6)), L, .085, 'petal', bend=-.7, slot='main', tone=t, weight=f.mixw(clavL=.35, armL=.65), nu=5, nv=6, cup=-.12) for j, z, L, t in ((0, -.030, .135, .90), (0, .034, .135, .94), (1, .002, .150, 1.06))])
    f.both(lambda: f.sleeve(.30, .985, ((.30, .0035), (.7, .003), (.985, .0024)), nv=12, nu=16, slot='sub', tone=1., lip='bt', amt=.6).band('t', .012)); f.both(f._hand, 620, 'sub', 'cloth', .0014, .98); f.onside(1, lambda: (f.sleeve(.60, .955, ((.60, .008), (.955, .0055)), nv=7, nu=18, slot='leather', layer='leather', gloss=.3, lip='bt').band('t', .008, slot='trim', layer='metal').band('b', .008, slot='trim', layer='metal'), f.rimplate(f.armS(0, .775, .0095), [(0, .055), (.018, .030), (.018, -.030), (0, -.055), (-.018, -.030), (-.018, .030)], rim=.003, slot='leather', rslot='trim', w=lambda p: f.wa(f.armt(p)), dome=.002, tone=1.2)))
    f.belt(1.050, .026, l=.006, slot='leather', size=.9); leafs(f, [-34, -20, 24, 40, 150, 200], 1.045, 6, .085, .036, out=.45, l=.012, weight=f.wk, bend=-.4, **G_)
    for a, v, r in ((34, 1.052, .030), (47, 1.030, .021), (24, 1.034, .018)): q, m = f.U(A([a]), A([v]), .018); flower(f, q[0], m[0]+A((0, .3, 0)), r, 6, 'main', f.one(q[0], f.wk), tone=1.12)
    c, n = f.U(A([-118.]), A([.985]), .050); d = unit(A((-.16, 1., -.24))); w = f.one(c[0], f.wk); v, t, _ = lathe([(0, -.215), (.026, -.210), (.033, -.190), (.036, .150), (.041, .168), (.036, .172), (.034, .165)], 16, c[0], d); f.add(v, orient(v, t, unit(v-c[0]-d*((v-c[0]) @ d)[:, None])), None, ang=40, slot='leather', layer='leather', gloss=.3, w=w)          # 矢筒
    for o in (-.150, .105): v, t, _ = lathe([(.036, -.011), (.0385, -.008), (.0385, .008), (.036, .011)], 16, c[0]+d*o, d); f.add(v, orient(v, t, unit(v-c[0]-d*o)), None, ang=40, slot='trim', layer='metal', gloss=.9, w=w)
    X_ = unit(np.cross(d, (0, 0, 1))); Z_ = np.cross(d, X_)
    for i, (x, z) in enumerate(((.014, .006), (-.012, .012), (.002, -.016), (-.016, -.008), (.018, -.012))): b = c[0]+X_*x+Z_*z+d*.10; v, t, _ = lathe([(.0022, 0), (.0022, .135+.012*(i % 3))], 5, b, d); f.add(v, orient(v, t, unit(v-b)), None, slot='leather', layer='wood', tone=.8, w=w); e = b+d*(.080+.012*(i % 3)); [f.blade(e, unit(d*1.+X_*np.cos(q)*.16+Z_*np.sin(q)*.16), X_*-np.sin(q)+Z_*np.cos(q), .056, .018, 'feather', slot='sub' if i % 2 else 'main', weight=w, nu=2, nv=4, ink=None) for q in (.4, 2.5, 4.6)]
    lob = lambda u, n, o: ((u*n+o) % 1)*2-1
    for j, (y1, a, w1, n, o, t) in enumerate(((.60, (72, 166), (.27, .02), 2.0, .0, .84), (.80, (70, 160), (.25, .00), 2.0, .5, .96), (1.00, (68, 154), (.23, -.02), 2.0, .0, 1.08))): f.cape(y1, a, 1.395-.004*j, .010+.008*j, w1=w1, n=3, amp=.012, slot='main', in_slot='main', in_tone=.8, nu=26, nv=12-2*j, back=.11+.05*j, tone=t, gap=.010+.010*j, dye=((1.10, 1.02, 1.04), .0, .5), cut=lambda u, n=n, o=o: .15*np.abs(lob(u, n/2, o))**2.4+.05*(u < 0)*np.abs(u), ink=lambda K: [K.st(-20+q*30, .05, -30+q*42, .92, .014, .0035, .1, tip=.6) for q in range(-2, 5)])
    q, m = f.U(A([74.]), A([1.395]), .018); flower(f, q[0], m[0]+A((0, .25, .25)), .040, 6, 'main', f.mixw(chest=.4, clavL=.6), tone=1.12); leafs(f, [60, 86], 1.392, 2, .075, .034, out=.6, l=.010, weight=f.mixw(chest=.4, clavL=.6), **G_)

@wear('sion', pal('#2a2734', '#8f8a9c', '#c9c4d4', '#33303a', '#8b90a2', '#f4efe2'), 'A')
def sion(f):
    """墨に染まった銀の鎧。右の半身から、光る文字がほどけていく"""
    f.skin(neck=(.40, 1), hands=False); pants(f, .50, 'main', .9, e=.004); f.top(.98, 1.42, .004, slot='main', tone=.85, lip='t', under=70); f.both(f.sleeve, .02, .80, ((0, .002), (.5, .006), (.8, .003)), slot='main', tone=.9, lip='')
    rg = np.random.default_rng(5); K = f.skirt(1.045, torn(lambda a: .17+.10*np.clip(-np.sin(D2(A(a))), 0, 1), .085, 24, 7), (.225, .245, .285), l0=.003, n=10, amp=.026, a0=[(0, 18), (.4, 26), (1, 44)], a1=[(0, 342), (.4, 334), (1, 316)], slot='main', inner='sub', in_tone=.42, nu=70, nv=14, m=22, pat=27, pslot='trim', pk=.42); K.band('l', .014); K.band('r', .014)
    plates(f, 'metal', 'trim', side=1, tone=.92); f.onside(-1, lambda: f.boot(.50, slot='leather', tone=.8, cuff=.0, trim='trim', ease=((0, .003), (.3, .004), (.5, .006)), strap=((.20, .014), (.32, .014), (.42, .014)))); f.onside(-1, lambda: f.rimplate(f.legS(0, .520, .010), [(-.040, .030), (0, .058), (.040, .030), (.042, 0), (0, -.058), (-.042, 0)], rim=.005, slot='metal', rslot='trim', w=f.wl, dome=.010, tone=.8))
    cuirass(f, neckv(1.32, 1.425, 44, 1.5), rslot='trim', tone=.92, etch=False, ridge=.010); f.belt(1.045, .036, l=.002, slot='leather', buckle=False, tone=.9); f.onside(1, tassets, f, 54, 1.012, 3, .066, tone=.92); f.onside(-1, tassets, f, 60, 1.008, 2, .052, tone=.8)
    S = f.uS(0, 1.235, .004); f.plate(S, [(-.020, .062), (.020, .062), (.028, .010), (0, -.074), (-.028, .010)], .0045, .0016, .02, slot='trim', w=f.wt); f.strap(lambda t: S(0*t, .030-.100*t, 0*t+.0048), .0030, .0008, 0., slot='glow', layer='none', em=.95, n=6, weight=f.wt); q, n = S(A([0.]), A([.030]), A([.0046])); f.stud(q[0], n[0], .0062, .003, slot='glow', layer='none', em=.9, w=f.one(q[0]))          # 胸のペン先
    p, n = f.U(A([0.]), A([1.045]), .003); f.gem(p[0], n[0], .015, .018, .009, em=.6)
    f.onside(1, lambda: (f.pauldron(.106, 4, r=.080, bulge=.017, tuck=.026, th=.0045, tone=.92), [f.blade(f.cup(.012, .080*f.ka**.75, .060*f.ka**.75, .017)(A([x]), A([.026]), A([.004]))[0][0], A((.55, .78, z_)), A((-.6, .5, 0)), L, .040, 'feather', slot='metal', layer='metal', gloss=.9, weight=f.shw, rigid=True, nu=2, nv=6, ink=None, fold=.30, bend=-.5, th=.005, tone=.9) for x, z_, L in ((-.045, -.60, .17), (-.016, -.20, .21), (.016, .15, .19), (.044, .55, .14))])); f.onside(1, gauntlet, f, tone=.92, big=1.15)
    f.onside(-1, lambda: f.glove(.62, .005, .0, 'leather', .8, 620, 0, None)); f.onside(-1, lambda: f.sleeve(.40, .97, ((.40, .009), (.60, .014), (.97, .040)), hang=.05, nv=11, nu=20, slot='main', inner='main', in_tone=.7, lip='b', tone=.95, pat=27, pslot='trim', pk=.42))
    f.collar(.085, .585, .010, .050, open=46, tuck=-1, slot='main', inner='sub', in_tone=.40, back=1.35, nv=7, nu=34, pw=1.6).band('t', .008)
    C = f.cape(.13, (104, 108), 1.408, .016, w1=(.40, .36), n=7, slot='main', in_slot='sub', in_tone=.42, amp=.030, nu=30, nv=18, cut=lambda u: .10*(u < 0)*np.abs(u)+.070*np.abs(((u*8.5) % 2)-1)+.025*np.sin(u*13), m=18, extra=None) if False else f.cape(.13, (104, 108), 1.408, .016, w1=(.40, .36), n=7, slot='main', in_slot='sub', in_tone=.42, amp=.030, nu=30, nv=18, cut=lambda u: .10*(u < 0)*np.abs(u)+.070*np.abs(((u*8.5) % 2)-1)+.025*np.sin(u*13), m=18)
    WA = lambda p: f.wa(f.armt(p), -1)              # ほどけていく文字: 右腕と右肩のまわりを漂う
    for i in range(46):
        t = rg.uniform(-.05, .96); ph = rg.uniform(-120, 170); L = .020+.085*rg.random()**1.7*(1.2-t*.5); p, n = f.M(A([ph]), A([t]), L+.012); p, n = p[0]*A((-1, 1, 1))+A((0, .10*L/.05*rg.random(), 0)), n[0]*A((-1, 1, 1)); s_ = rg.uniform(.0045, .0105)*(1.2-6*L); o, x, y, z = f.frame(p, unit(n+rg.normal(0, .5, 3))); a = rg.uniform(0, 6.3); w = f.wa(A([t]), -1); W_ = lambda q, w=w: (np.repeat(w[0], len(q), 0), np.repeat(w[1], len(q), 0)); X = x*np.cos(a)+y*np.sin(a); Y = -x*np.sin(a)+y*np.cos(a)
        for (u0, v0, u1, v1) in ([(-1, .8, 1, .8), (0, .8, 0, -1), (-.7, -.1, .7, -.1)], [(-.8, 1, -.8, -1), (-.8, .2, .8, .9), (-.8, -.2, .9, -1)], [(-1, 1, 1, 1), (1, 1, -.6, -1), (-1, 0, .3, .2)], [(-.9, -.9, .9, -.9), (0, 1, -.9, -.9), (0, 1, .9, -.9)])[i % 4]: A0, B0 = o+X*u0*s_+Y*v0*s_, o+X*u1*s_+Y*v1*s_; f.strap(lambda q: (A0*(1-q[:, None])+B0*q[:, None], np.repeat(z[None], len(q), 0)), s_*.34, s_*.16, 0., slot='glow', layer='none', em=.95, n=2, weight=W_)
    f.strap(lambda t: (lambda q: (q[0]*A((-1, 1, 1)), q[1]*A((-1, 1, 1))))(f.M(t*820, .04+.86*t, .030+.012*np.sin(t*9))), .0050, .0012, 0., slot='glow', layer='none', em=.95, n=70, weight=lambda p: f.wa(f.armt(p*A((-1, 1, 1))), -1))

@wear('heath', pal('#7a5a88', '#4a4048', '#b0834a', '#4a3a34', '#8a7a6e', '#d9b2ff'), 'C')
def heath(f):
    """百年待った騎士。錆びた全身鎧に、ヒースの花が根づいている"""
    pants(f, .50, 'sub', .7, e=.005); f.top(.98, 1.42, .005, slot='sub', tone=.6, lip='t', under=70); f.collar(.075, .60, .004, .003, slot='sub', tone=.55); f.both(f.sleeve, .02, .80, ((0, .003), (.5, .008), (.8, .004)), slot='sub', tone=.6, lip='')
    K = f.skirt(1.04, torn(.46, .11, 22, 4), (.270, .285, .290), l0=.003, n=9, amp=.026, a0=[(0, 16), (1, 28)], a1=[(0, 344), (1, 332)], slot='main', inner='sub', in_tone=.7, nu=62, nv=11, m=16, tone=.86)
    plates(f, 'metal', 'trim', tone=.88); cuirass(f, neckv(1.345, 1.425, 46, 1.6), rslot='trim', tone=.90, etch=False, ridge=.012, k=1.25); f.both(tassets, f, 52, 1.010, 4, .078, tone=.9); f.belt(1.045, .046, l=.003, size=1.5, tone=.8)
    f.both(lambda: f.pauldron(.122, 4, r=.094, bulge=.022, tuck=.030, th=.005, tone=.9, ridge=.006)); f.both(gauntlet, f, tone=.88, big=1.35); f.collar(.075, .640, .012, .030, slot='metal', layer='metal', inner='sub', in_tone=.5, gloss=.8, dy=-.014, tone=.9).band('t', .010, layer='metal', gloss=.8)
    C = f.cape(.14, 104, 1.405, .024, w1=.46, n=7, slot='main', in_slot='sub', in_tone=.6, amp=.034, nu=30, nv=18, tone=.84, cut=lambda u: .080*np.abs(((u*8) % 2)-1)+.05*np.sin(u*5+1)*(u > 0), m=18)
    rg = np.random.default_rng(3); g = A((.36, .46, .30))
    def heather(p, n, up, L, w):            # ヒースのひと枝: 茎と、鈴のような小花
        o = A(p); d = unit(A(up)); T = np.linspace(0, 1, 6); B = o+d*L*T[:, None]+unit(A(n))*(.018*np.sin(T*2.2))[:, None]*L*8; r = .0022; m = unit(np.cross(d, n)); f.strap(lambda t: (np.stack([np.interp(t, T, B[:, j]) for j in range(3)], 1), np.repeat(unit(A(n))[None], len(t), 0)), .005, .003, 0., slot='leather', layer='cloth', tone=1.1, n=5, weight=w)
        for i in range(int(L/.0085)): t = .22+.78*i/(L/.0085); c = A([np.interp(t, T, B[:, j]) for j in range(3)]); a = i*2.4; e = unit(m*np.cos(a)+unit(A(n))*(np.sin(a)*.8+.35)+d*.35); q = c+e*.0085; v, tt, _ = lathe([(0, .0075), (.0055, .004), (.0062, -.003), (.003, -.0070)], 5, q, e); f.add(v, orient(v, tt, unit(v-q)), unit(v-q), slot='main', layer='cloth', tone=.5*rg.uniform(1.25, 1.75)*A((1.08, .92, 1.10)), w=w); 
        for i in range(4): t = .05+.12*i; c = A([np.interp(t, T, B[:, j]) for j in range(3)]); f.blade(c, unit(d+m*(1 if i % 2 else -1)*.9), n, .030, .008, 'leaf', slot='raw', tone=g*rg.uniform(.85, 1.2), weight=w, nu=2, nv=3, ink=None)
    for a, v, L, dx in ((40, 1.36, .15, .4), (56, 1.375, .19, .7), (70, 1.37, .16, 1.1), (28, 1.33, .11, .2), (96, 1.38, .15, .9), (-120, 1.36, .13, -.6)): p, n = f.U(A([a]), A([v]), .004); heather(p[0], n[0], A((dx*.5, 1, .25)), L, f.one(p[0]))
    for a, v, L in ((-30, 1.10, .10), (-44, 1.08, .12), (-20, 1.075, .08), (150, 1.16, .13), (120, 1.10, .10)): p, n = f.U(A([a]), A([v]), .004); heather(p[0], n[0], n[0]*.7+A((0, .9, 0)), L, f.one(p[0], f.wk))
    for sd, y, a in ((1, .56, 20), (1, .30, -30), (-1, .50, 60)): p, n = f.G(A([a]), A([y]), .016); q = A((sd, 1, 1)); heather(p[0]*q, n[0]*q, n[0]*q*.8+A((0, .9, 0)), .09, lambda z: f.wl(z))

@wear('laurel', pal('#40604e', '#ddd6ba', '#c2a04e', '#6a5038', '#a99a62', '#b6ffb0'), 'A')
def laurel(f):
    """樹皮と根におおわれた古い王の衣"""
    bark = dict(slot='leather', layer='wood', gloss=0.); f.skin(neck=(.30, 1)); f.both(f._legskin, .20, .60); f.both(lambda: f.boot(.30, slot='leather', layer='wood', cuff=0, tone=.9, ease=((0, .004), (.3, .006))))
    I = f.skirt(1.05, hem(.09, .08, .06), (.205, .22, .235), l0=.003, slot='sub', n=10, amp=.020, inner='sub', in_tone=.6, nu=54, nv=12, m=22); I.band('b', .036, pat=5, pslot='sub', slot='trim'); f.top(1.0, 1.42, .005, slot='sub', lip='t', under=48, belt=12); f.both(f.sleeve, .55, .985, ((.55, .001), (.7, .006), (.985, .010)), slot='sub', nv=8, lip='b')
    C = f.skirt(1.055, torn(lambda a: .07-.03*np.cos(D2(A(a))), .06, 26, 8), (.255, .290, .350), l0=.006, n=11, amp=.028, a0=[(0, 16), (.35, 26), (1, 42)], a1=[(0, 344), (.35, 334), (1, 318)], in_slot='sub', in_tone=.7, nu=70, nv=14, m=26, dye=((.62, .55, .46), .0, .30)); C.band('l', .022, pat=5, pslot='main'); C.band('r', .022, pat=5, pslot='main')
    T = f.top(1.04, neckv(1.22, 1.43, 44, 1.2), [(1.0, .010), (1.09, .007), (1.25, .009), (1.42, .010)], a0=[(1.03, 16), (1.2, 12), (1.3, 12)], a1=[(1.03, 344), (1.2, 348), (1.3, 348)], lip='tlr', belt=14); T.band('l', .018, pat=5, pslot='main'); T.band('r', .018, pat=5, pslot='main')
    f.both(lambda: f.sleeve(-.075, .92, eas((.10, .011), (.42, .014), (.66, .040), (.92, .084)), hang=.180, nv=17, nu=24, inner='sub', in_tone=.8, lip='b', th=.003).band('b', .032, pat=5, pslot='main', slot='trim').band('b', .006))
    f.sash(1.060, .064, .003, slot='trim', tone=.8); p, n = f.U(A([0.]), A([1.06]), .004); f.gem(p[0], n[0], .018, .024, .012, em=.6, cut=8); P = f.panel(1.03, .30, .070, .110, 0, .008, nv=12, nu=6, slot='trim', tone=.75, m=3, amt=.5, wave=.003); P.band('b', .030, pat=6, pslot='trim', slot='main')
    gr = (A((.44, .56, .36)), A((.36, .48, .31)), A((.52, .60, .36)))
    for j, (n_, v, L, w, o) in enumerate(((13, 1.335, .150, .070, .55), (12, 1.365, .125, .062, .75), (11, 1.392, .100, .052, 1.0))): leafs(f, np.arange(n_)*360/n_+14*j, v, n_, L, w, 'raw', out=o, tone=gr, l=.010+.005*j, weight=f.wt, bend=-.7, jit=.12, seed=j, nu=4, nv=6)
    rg = np.random.default_rng(9)
    def root(P, r0, r1, W, em=0., n=None, k=6, tone=1.): P = A(P); n = n or max(6, len(P)*4); t = np.linspace(0, 1, n); Q = np.stack([CubicSpline(np.linspace(0, 1, len(P)), P[:, j])(t) for j in range(3)], 1); T_ = unit(np.gradient(Q, axis=0)); u = np.cross(T_, (0, 0, 1.)); u = unit(np.where(np.linalg.norm(u, axis=1, keepdims=True) < .1, np.cross(T_, (1., 0, 0)), u)); b = np.cross(T_, u); a = np.arange(k+1)/k*TAU; R = r0+(r1-r0)*t; nn = np.cos(a)[:, None, None]*u+np.sin(a)[:, None, None]*b; G = Q[None]+nn*(R*(1+.18*np.sin(t*37)))[None, :, None]; v = G.reshape(-1, 3); m = nn.reshape(-1, 3); f.add(v, orient(v, quads(n-1, k), m), m, tone=.5*tone, w=W, wid=.7, **bark)
    for sd in (1, -1):           # 肩から角のように伸びる枝
        w = f.mixw(chest=.35, clavL=.65) if sd > 0 else f.mixw(chest=.35, clavR=.65); q = A((sd, 1, 1)); b = f.S0*q+A((sd*-.02, .045, -.035))
        for e in ([(0, 0, 0), (.05, .09, -.02), (.10, .17, -.05), (.12, .27, -.04)], [(.05, .09, -.02), (.12, .12, -.01), (.19, .19, .01)], [(.09, .15, -.05), (.07, .22, -.08), (.09, .30, -.12)], [(0, 0, .02), (.08, .03, .02), (.15, .08, .0)]): root([b+A(x)*q for x in e], .0125 if e[0] == (0, 0, 0) else .0085, .0028, w)
        for x, d in (((.12, .27, -.04), (.2, 1, 0)), ((.19, .19, .01), (1, .7, .2)), ((.09, .30, -.12), (-.2, 1, -.3)), ((.15, .08, 0), (1, .2, .2)), ((.10, .17, -.05), (1, .6, .3)), ((.05, .09, -.02), (-.2, .8, .8))): [f.blade(b+A(x)*q, unit(A(d)*q+rg.normal(0, .35, 3)), A((0, .3, 1)), .055, .026, 'leaf', slot='raw', tone=gr[i % 3]*1.1, weight=w, nu=2, nv=4, ink=None, fold=.2) for i in range(2)]
    for i, (a0, da, v0, v1, r) in enumerate(((150, 55, .05, 1.02, .016), (-155, -60, .06, .98, .015), (112, 58, .04, .90, .013), (-105, -62, .05, .94, .013), (62, 38, .06, .80, .011), (-66, -34, .05, .72, .011), (178, 24, .05, .74, .012), (136, -40, .06, .60, .009), (-128, 44, .05, .62, .009), (88, -26, .05, .50, .008), (-88, 24, .05, .46, .008))):         # すそから這いあがる根
        t = np.linspace(0, 1, 11); wob = 7*np.sin(t*9+i*1.7)*(1-t*.4)+3*np.sin(t*21+i); aa_ = a0+da*t+wob; vv_ = v0+(v1-v0)*t; p, n = f.U(aa_, vv_, .004); root(p, r, r*.22, f.wk, n=30, k=5, tone=.85+.05*(i % 4))
        for k_ in range(2): u = .25+.3*k_; q0, m0 = f.U(A([np.interp(u, t, aa_)]), A([np.interp(u, t, vv_)]), .010); sg = 1 if (i+k_) % 2 else -1; q1, _ = f.U(A([np.interp(u, t, aa_)+sg*14.]), A([np.interp(u, t, vv_)+.05]), .006); q2, _ = f.U(A([np.interp(u, t, aa_)+sg*20.]), A([np.interp(u, t, vv_)+.13]), .004); root([q0[0], q1[0], q2[0]], r*.45, .002, f.wk, n=9, k=4)
    f.onside(1, lambda: [root(f.M(np.linspace(a, a+200, 6), np.linspace(.62, 1.0, 6), .013)[0], .007, .003, lambda p: f.wa(f.armt(p)), n=18) for a in (0, 120, 240)])

@wear('elf', pal('#5c8a56', '#efe9d2', '#c9a85a', '#7a5c40', '#c9d0c0', '#c9ffb0'), 'AB')
def elf(f):
    """木の葉を重ねた上着"""
    f.skin(neck=(.35, 1)); pants(f, .46, 'sub', .74, e=.003, stack=.2); boots(f, .52, slot='leather', cuff=.030, cslot='main', trim='trim', wrinkle=.6)
    K = f.skirt(1.045, hem(.60, .56, .52) if f.f else hem(.74, .72, .70), (.200, .212, .218), l0=.003, slot='sub', n=9, amp=.016, inner='sub', in_tone=.75, nu=48, nv=8, m=16); K.band('b', .022, pat=6, pslot='main', slot='sub', tone=.98); K.band('b', .005)
    f.top(1.0, 1.425, .005, slot='sub', lip='t', under=50, belt=12); f.both(lambda: f.sleeve(-.075, .95, eas((.10, .007), (.45, .009), (.70, .015), (.95, .022)), nv=15, nu=20, slot='sub', lip='b', inner='sub').band('b', .024, pat=6, pslot='main', slot='sub', tone=.98))
    T = f.top(1.03, neckv(1.20, 1.415, 56, 1.1), [(1.0, .010), (1.09, .007), (1.25, .009), (1.42, .008)], a0=[(1.03, 6), (1.2, 7), (1.3, 7)], a1=[(1.03, 354), (1.2, 353), (1.3, 353)], lip='tlrb', belt=12); T.band('t', .010); T.band('l', .010); T.band('r', .010)
    for j, (n, L, w, v, t) in enumerate(((9, .230, .105, 1.045, .84), (9, .165, .092, 1.050, 1.0))): leafs(f, np.arange(n)*360/n+20*j, v, n, L, w, 'main', hug=.007+.004*j, tone=(t, t*.92), l=.004+.004*j, weight=f.wk, bend=.10, nu=4, nv=6, jit=.03, seed=j)
    f.belt(1.052, .026, l=.006, slot='leather', size=.9, bslot='trim'); f.pouch(-66, 1.02, .8)
    H = lambda a: (np.interp(np.abs(a), [0, 26, 60, 180], [1.300, 1.285, 1.27, 1.20])-.020*np.abs(np.sin(D2(a*4.5))), .19-.030*np.abs(np.sin(D2(a*4.5)))); P = f.poncho(H, .70, gap=.013, ge=.020, nu=64, nv=7, amp=.0, slot='main', in_slot='main', in_tone=.7, tone=1.06, ink=lambda K: [K.line([(i*20-180, .05), (i*20-180, .95)], .0030, -.0018) for i in range(19)]); P.band('b', .007)
    f.collar(.034, .672, .004, .008, slot='main', inner='main', dy=-.006, open=16).band('t', .006); p, n = f.U(A([0.]), A([1.372]), .012); f.gem(p[0], n[0], .010, .013, .007, em=.4); [f.blade(p[0]-n[0]*.002, (sd, .15, 0), n[0], .042, .018, 'leaf', slot='trim', layer='metal', gloss=.9, nu=2, nv=5, ink=None, fold=.2) for sd in (1, -1)]
    f.both(lambda: f.sleeve(.66, .93, ((.66, .014), (.93, .010)), nv=6, nu=18, slot='leather', layer='leather', gloss=.2, lip='bt').band('t', .008, slot='trim').band('b', .008, slot='trim'))

# ================= 町の人 =================
def shirt(f, slot='sub', t1=.95, l=.006, cuff=True, tone=1., puff=0., fr=48, band=None): f.top(1.0, 1.425, l, slot=slot, lip='t', under=fr, belt=12, tone=tone); S = lambda: (lambda q: q.band('b', .022, slot=band or slot, tone=tone*.95) if cuff else q)(f.sleeve(.56, t1, ((.56, .001), (.70, .006), (t1-.05, .009), (t1, .006)), nv=8, nu=18, slot=slot, lip='b', tone=tone)); f.both(S)          # 上着の下に着る: 見えるのは袖口だけ

@wear('villager', pal('#7d6a4a', '#ece0c8', '#b0643c', '#5a4230'), 'AB')
def villager(f):
    """麻のシャツに袖なしの上着。袖をまくり、首に布を巻く"""
    f.skin(neck=(.35, 1), arm=(.55, 1.0)); pants(f, .29, 'leather', 1.05, e=.010, stack=.5); boots(f, .36, slot='leather', tone=.72, cuff=.024, trim=None)
    f.top(.985, 1.425, .006, slot='sub', lip='t', under=48, belt=14); f.both(lambda: f.sleeve(-.075, .64, eas((.10, .008), (.45, .013), (.60, .016), (.64, .013)), nv=13, nu=20, slot='sub', lip='b', amt=1.2).band('b', .030, tone=.94, slot='sub'))
    V = f.top(lambda a: 1.00-.02*np.cos(D2(A(a)*2)), neckv(1.16, 1.415, 50, 1.2), [(1.0, .013), (1.09, .009), (1.25, .011), (1.42, .010)], a0=[(1.0, 13), (1.18, 9), (1.3, 9)], a1=[(1.0, 347), (1.18, 351), (1.3, 351)], lip='btlr', belt=12); [V.band(e, .009, tone=.72, slot='main') for e in 'btlr']; f.both(lambda: f.sleeve(-.075, .075, ((-.075, .0105), (-.03, .0118), (.02, .0128), (.075, .0118)), nv=5, nu=20, lip='b', amt=.4).band('b', .009, tone=.72, slot='main'));          # 袖ぐり: 短い袖にして、シャツとの境をきれいに切る
    [f.button(8, v, slot='trim') for v in (1.04, 1.085, 1.13)] if False else [f.stud(*[k[0] for k in f.U(A([a]), A([v]), .002)], r=.0065, h=.004, slot='trim') for v in (1.045, 1.09, 1.135) for a in (17, -17)]
    f.belt(1.015, .036, l=.002); f.pouch(-62, .995, 1.05); f.pouch(70, .990, .85, tone=.85); f.scarf(.074, .026, 1.420, 'trim', turns=1, tilt=.20); q, n = f.U(A([6.]), A([1.355]), .016); f.bow(q[0], n[0], L=.028, w=.034, slot='trim', tails=.085, tw=.040, droop=.5, spread=.35, weight=f.one(q[0])); f.both(lambda: f.rimplate(f.legS(0, .515, .012), [(-.032, .036), (.032, .036), (.034, -.034), (-.034, -.034)], rim=.003, th=.0015, slot='sub', rslot='trim', w=f.wl, layer='cloth', rlayer='cloth', gloss=0., tone=.72))          # ひざ当て布

@wear('dress', pal('#a4604f', '#f2e9d8', '#d9b26a', '#6a4a36'), 'B')
def dress(f):
    """ふくらんだ袖のブラウスに胴衣とエプロン"""
    f.skin(neck=(.0, 1), arm=(.40, 1.0)); f.both(f._legskin, .12, .40); f.both(lambda: f.boot(.13, slot='leather', cuff=0, wrinkle=0, trim=None, tone=.95, ease=((0, .003), (.13, .004)), strap=((.095, .010),)))
    P = f.skirt(1.05, hem(.215, .205, .195), (.212, .225, .231), l0=.002, n=11, amp=.022, slot='sub', inner='sub', in_tone=.8, nu=60, nv=6, m=18); P.ruffle('b', .030, 17, .008, 'sub', rows=1, mul=5)
    K = f.skirt(1.058, hem(.255, .245, .235), (.222, .236, .242), l0=.004, n=11, amp=.026, slot='main', inner='main', in_tone=.7, nu=60, nv=11, m=26); K.band('b', .030, pat=4, pslot='main', slot='trim'); K.band('b', .006, slot='sub')
    f.top(1.03, lambda a: 1.405-.050*np.exp(-(((A(a)+180) % 360-180)/38)**2), [(1.0, .005), (1.09, .0035), (1.25, .006), (1.40, .005)], slot='sub', lip='t', belt=8, nu=44).ruffle('t', .016, 26, .004, 'sub', rows=1, mul=3)
    f.both(lambda: f.sleeve(-.075, .50, ((-.075, -.010), (-.02, .004), (.08, .020), (.32, .030), (.45, .022), (.50, .007)), nv=13, nu=24, slot='sub', lip='b', puff=1.1).ruffle('b', .022, 11, .005, 'sub', rows=1, mul=3)); f.both(lambda: f.strap(lambda t: f.M(t*360, 0*t+.495, .0085), .012, .003, 0., n=16, closed=True, slot='trim', layer='cloth', weight=lambda p: f.wa(f.armt(p))))
    B = f.top(lambda a: 1.040-.020*np.cos(D2(a)), lambda a: 1.245+.045*np.exp(-((np.abs((A(a)+180) % 360-180)-52)/30)**2)+.03*ss(110, 170, np.abs((A(a)+180) % 360-180)), [(1.0, .010), (1.09, .0065), (1.25, .010), (1.33, .009)], a0=[(1.03, 9), (1.25, 12)], a1=[(1.03, 351), (1.25, 348)], slot='main', lip='btlr', belt=8, nu=44); [B.band(e, .009) for e in 'btlr']; f.both(lambda: f.strap(path2(f, [(52, 1.285), (50, 1.34), (62, 1.388), (116, 1.396), (136, 1.35), (140, 1.27)], .004), .024, .003, n=18, slot='main', layer='cloth', tone=.95))
    for i in range(5): v = 1.065+.038*i; [f.strap(lambda t: f.U(-11+22*t, 0*t+v+.012*(2*t-1)*sg, .003), .005, .002, n=4, slot='trim', layer='cloth') for sg in (1, -1)]
    AP = f.panel(1.055, .36, .210, .300, 0, .006, nv=10, nu=10, slot='sub', wave=.006, m=8, amt=.9); AP.band('b', .020, pat=2, pslot='sub', slot='trim'); AP.band('l', .006, slot='sub', tone=.9); AP.band('r', .006, slot='sub', tone=.9); f.sash(1.052, .034, .005, slot='sub', tone=.97, amt=.6); p, n = f.U(A([180.]), A([1.052]), .010); f.bow(p[0], n[0], L=.085, w=.060, slot='sub', tails=.26, tw=.040, droop=.35)
    q = f.panel(.750, .645, .080, .072, 22, .009, nv=4, nu=4, slot='sub', wave=0, amt=.2, tone=.95); q.band('t', .010, slot='trim')

@wear('elder', pal('#6d6a5a', '#c9bb9c', '#8a5a3c', '#5a4636'), 'AB')
def elder(f):
    """重い長衣に、房のついた肩掛け"""
    f.skin(neck=(.35, 1)); f.both(f._legskin, .119, .30); f.both(lambda: f.boot(.13, slot='leather', cuff=0, wrinkle=0, trim=None, ease=((0, .003), (.13, .004))))
    K = f.skirt(1.055, hem(.105, .095, .085), (.220, .230, .238), l0=.004, n=10, amp=.024, slot='main', inner='main', in_tone=.6, nu=58, nv=12, m=26); K.band('b', .032, pat=2, pslot='main', slot='trim'); f.top(1.04, 1.43, [(1.0, .010), (1.09, .009), (1.25, .010), (1.42, .008)], slot='main', lip='t', belt=16); f.both(lambda: f.sleeve(-.075, .94, eas((.10, .011), (.45, .014), (.70, .022), (.94, .034)), hang=.045, nv=15, nu=22, slot='main', inner='sub', in_tone=.8, lip='b').band('b', .026, pat=2, pslot='main', slot='trim')); f.both(f.sleeve, .62, .985, ((.62, .001), (.75, .004), (.985, .003)), slot='sub', nv=7, lip='b')
    f.sash(1.055, .050, .003, slot='trim', tone=.9); P = f.panel(1.03, .40, .055, .085, 0, .008, nv=10, nu=4, slot='trim', tone=.9, m=3, wave=.003); P.band('b', .020, pat=2, pslot='trim', slot='sub')
    H = lambda a: (np.interp(np.abs(a), [0, 24, 60, 120, 180], [1.10, 1.17, 1.22, 1.16, 1.02]), 0*a+.34); S = f.poncho(H, .68, gap=.016, ge=.026, nu=56, nv=9, amp=.008, n=11, slot='sub', in_slot='sub', in_tone=.7, m=20, pat=22, pslot='trim', pk=.4); S.band('b', .016, slot='trim'); P_, N_, _ = S.edge('b', A([0., .004])); L = rowlen(P_[:1], 1)[0]; g = np.linspace(0, L[-1], 57)[:-1]
    for x in g: c = A([np.interp(x, L, P_[0][:, j]) for j in range(3)]); e = unit(A([np.interp(x, L, N_[0][:, j]) for j in range(3)])); f.strap(lambda t: (c+A((0, -.036, 0))*t[:, None]+e*.004, np.repeat(e[None], len(t), 0)), .0085, .003, 0., slot='trim', layer='cloth', n=2, tone=.95, weight=f.one(c))
    S.mark(); p, n = f.U(A([0.]), A([1.335]), .016); f.gem(p[0], n[0], .013, .013, .008, slot='trim', em=0, cut=8); f.collar(.034, .67, .004, .006, dy=-.008, slot='main', inner='main', open=14)

@wear('merchant', pal('#4f6e86', '#d8c49c', '#caa04e', '#5c4028'), 'AB')
def merchant(f):
    """刺しゅうの縁どりの長い上着。帯に財布と巻き尺"""
    f.skin(neck=(.35, 1)); pants(f, .40, 'leather', .95, e=.008); boots(f, .42, cuff=.034, trim='trim', cslot='leather'); shirt(f, 'sub', .97, .005)
    V = f.top(lambda a: 1.01-.025*np.exp(-(((A(a)+180) % 360-180)/18)**2), neckv(1.27, 1.415, 40, 1.3), [(1.0, .010), (1.09, .007), (1.25, .009), (1.42, .007)], slot='trim', tone=.78, lip='bt', belt=12, pat=22, pslot='sub', pk=.35, nu=24, a0=[(1.0, -34), (1.2, -34), (1.34, -44), (1.42, -62)], a1=[(1.0, 34), (1.2, 34), (1.34, 44), (1.42, 62)]); [f.stud(*[k[0] for k in f.U(A([0.]), A([v]), .001)], r=.0062, h=.004, slot='trim', tone=1.2) for v in (1.03, 1.075, 1.12, 1.165, 1.21)]
    C = f.skirt(1.05, hem(.48, .42, .38), (.215, .228, .240), l0=.005, n=8, amp=.022, a0=[(0, 24), (1, 40)], a1=[(0, 336), (1, 320)], in_slot='sub', in_tone=.85, nu=50, nv=10, m=18); C.band('b', .034, pat=5, pslot='main', slot='trim', tone=.95); C.band('l', .022, pat=5, pslot='main'); C.band('r', .022, pat=5, pslot='main')
    T = f.top(1.035, neckv(1.12, 1.43, 60, 1.0), [(1.0, .014), (1.09, .011), (1.25, .013), (1.42, .012)], a0=[(1.03, 26), (1.2, 22), (1.35, 20)], a1=[(1.03, 334), (1.2, 338), (1.35, 340)], lip='tlr', belt=14); T.band('l', .022, pat=5, pslot='main'); T.band('r', .022, pat=5, pslot='main'); T.band('t', .012)
    f.both(lambda: f.sleeve(-.075, .80, eas((.10, .013), (.45, .015), (.68, .022), (.80, .030)), hang=.02, nv=14, nu=22, slot='main', inner='sub', in_tone=.85, lip='b').band('b', .034, pat=5, pslot='main', slot='trim', tone=.95))
    f.sash(1.045, .058, .005, slot='sub', tone=.92); f.belt(1.030, .024, l=.002, tilt=.012, ph=-60, a=22, tail=False); f.pouch(-46, 1.005, 1.15); f.pouch(62, 1.000, 1.0, tone=.85); q, n = f.U(A([-72.]), A([.955]), .022); v, t, _ = lathe([(0, .030), (.010, .028), (.012, .018), (.026, .004), (.031, -.014), (.024, -.032), (0, -.038)], 12, q[0], (0, 1, 0)); f.add(v, orient(v, t, unit(v-q[0])), unit(v-q[0]), slot='leather', layer='leather', tone=.72, w=f.one(q[0], f.wk)); f.strap(lambda t: (q[0]+A((0, .020, 0))+(np.stack([np.sin(t*TAU), 0*t, np.cos(t*TAU)], 1))*.0125, np.stack([np.sin(t*TAU), 0*t, np.cos(t*TAU)], 1)), .006, .003, 0., slot='trim', n=10, closed=True, weight=f.one(q[0], f.wk))
    f.scarf(.072, .024, 1.424, 'trim', tone=1.0, turns=1, tilt=.18); p, n = f.U(A([0.]), A([1.365]), .016); f.gem(p[0], n[0], .010, .012, .007, slot='main', em=.05)

@wear('guard', pal('#3f5f96', '#59606e', '#d9b768', '#4e3a2e', '#a9b1be'), 'A')
def guard(f):
    """町の衛兵。鎖かたびらの上に、町の色の陣羽織"""
    f.skin(neck=(.40, 1), hands=False); pants(f, .44, 'sub', .8, e=.007); boots(f, .46, cuff=.030, trim=None, tone=.9); f.top(1.0, 1.42, .007, slot='metal', layer='scale', tone=.62, gloss=.5, lip='t', amt=.4); f.both(lambda: f.sleeve(-.075, .50, eas((.10, .009), (.45, .012), (.50, .013)), nv=11, nu=20, slot='metal', layer='scale', tone=.62, gloss=.5, lip='b', amt=.4)); f.both(f.sleeve, .40, .80, ((.40, .002), (.6, .006), (.8, .004)), slot='sub', tone=.9, nv=7, lip='')
    f.skirt(1.03, hem(.76, .755, .75), (.200, .210, .212), l0=.003, n=8, amp=.012, slot='metal', layer='scale', tone=.62, gloss=.5, inner='sub', in_tone=.5, nu=46, nv=6, m=8, amt=.4)
    for a, y1 in ((0, .60), (180, .56)): P = f.panel(1.04, y1, .185, .215, a, .013, nv=8, nu=8, slot='main', wave=.004, m=5, amt=.8); P.band('b', .018); P.band('l', .008); P.band('r', .008)
    f.top(1.03, neckv(1.36, 1.425, 46, 1.4), [(1.0, .014), (1.09, .011), (1.25, .013), (1.42, .012)], slot='main', lip='t', belt=14, nu=44).band('t', .010); S = f.uS(0, 1.255, .002); f.plate(S, [(0, .046), (.036, .034), (.036, -.006), (.022, -.036), (0, -.052), (-.022, -.036), (-.036, -.006), (-.036, .034)], .0022, .0008, .02, slot='trim', layer='cloth', gloss=0., w=f.wt); f.plate(lambda X, Y, H: S(X, Y, A(H)+.0022), [(-.016, -.026), (.016, -.026), (.0135, .004), (.020, .008), (.020, .024), (.012, .024), (.012, .016), (.0045, .016), (.0045, .024), (-.0045, .024), (-.0045, .016), (-.012, .016), (-.012, .024), (-.020, .024), (-.020, .008), (-.0135, .004)], .0016, .0006, .02, slot='main', layer='cloth', gloss=0., w=f.wt, tone=.8)
    f.belt(1.035, .040, l=.003); f.pouch(66, 1.01, .95); f.both(f.pauldron, .080, 1, slot='metal', rslot='metal', r=.070, bulge=.010, tone=.9); f.both(f.glove, .66, .006, .030, 'leather', 1.0, 560, .016); f.collar(.030, .668, .008, .014, slot='metal', layer='scale', inner='sub', in_tone=.5, tone=.62, gloss=.5, dy=-.012)
    f.both(lambda: f.rimplate(f.legS(0, .515, .010), [(-.036, .034), (0, .050), (.036, .034), (.038, -.010), (0, -.048), (-.038, -.010)], rim=.004, slot='metal', rslot='metal', w=f.wl, dome=.010, tone=.9))

@wear('smith', pal('#8a5a3c', '#d6c8ac', '#a9803e', '#4a352a', '#8d9099'), 'C')
def smith(f):
    """袖のない肌着に、焼けこげのある厚い革の前掛け"""
    f.skin(neck=(.0, 1), arm=(.0, .72), hands=False); pants(f, .29, 'sub', .42, e=.012, stack=.6); boots(f, .36, cuff=.026, trim=None, tone=.85); f.top(.98, lambda a: 1.395-.045*np.exp(-(((A(a)+180) % 360-180)/40)**2), .006, slot='sub', lip='t', belt=14, amt=1.1).band('t', .010, slot='sub', tone=.85); f.both(lambda: f.sleeve(-.075, .13, eas((.10, .010), (.13, .011)), nv=6, nu=20, slot='sub', lip='b', amt=.6).band('b', .012, slot='sub', tone=.85))
    ink = lambda K: [K.st(q, .15+.2*(i % 3), q+K.j(6), .55+.2*(i % 2), .010, .0022, K.j(.1), tip=.5) for i, q in enumerate((-22, -9, 4, 16, 25))]; B = f.top(1.03, lambda a: 1.335-.10*ss(16, 34, np.abs((A(a)+180) % 360-180)), .0125, slot='main', layer='leather', gloss=.25, lip='tlr', a0=-36, a1=36, nu=18, nv=10, ink=ink); [B.band(e, .010, slot='main', layer='leather', tone=.72, pat=1, pslot='sub') for e in 'tlr']; P = f.panel(1.045, .44, .300, .380, 0, .010, nv=11, nu=12, slot='main', layer='leather', gloss=.25, wave=.004, m=5, amt=.7, point=0.); [P.band(e, .012, slot='main', layer='leather', tone=.72, pat=1, pslot='sub') for e in 'blr']
    f.both(lambda: f.strap(path2(f, [(15, 1.325), (20, 1.385), (40, 1.425), (140, 1.42), (166, 1.34), (190, 1.22), (212, 1.10), (222, 1.05)], .003), .026, .004, n=24, tone=1.1, pat=1)); f.belt(1.045, .050, l=.003, size=1.5); f.pouch(78, .99, 1.2, tone=1.1); Q = f.panel(.92, .76, .150, .140, -12, .014, nv=4, nu=5, slot='main', layer='leather', tone=.86, wave=0, amt=.2); Q.band('t', .012, slot='main', layer='leather', tone=.68)
    f.both(f.glove, .60, .009, .050, 'leather', 1.15, 620, .030); q, n = f.U(A([-68.]), A([.99]), .020); d = unit(A((-.05, -1, .06))); w = f.one(q[0], f.wk); v, t, _ = lathe([(.0, -.03), (.0095, -.028), (.0085, .19), (0, .195)], 8, q[0], d); f.add(v, orient(v, t, unit(v-q[0]-d*((v-q[0]) @ d)[:, None])), None, slot='leather', layer='wood', tone=.95, w=w); v, t = rbox(q[0]-d*.034, (.020, .017, .044), .004, np.eye(3), 1); f.add(v, t, norms(v, t, same(v)), slot='metal', layer='metal', gloss=.8, tone=.4, w=w)          # 腰の槌

@wear('king', pal('#7c3140', '#f3ecdf', '#e2ba62', '#5a4030', '#d9c48a', '#ffd9a0'), 'A')
def king(f):
    """白い毛皮のふちどりの長衣と外套"""
    f.skin(neck=(.35, 1)); f.both(f._legskin, .147, .30); f.both(lambda: f.boot(.16, slot='trim', layer='cloth', tone=.8, cuff=0, wrinkle=0, trim=None, ease=((0, .003), (.16, .004)))); I = f.skirt(1.05, hem(.10, .09, .08), (.205, .215, .205), l0=.003, slot='sub', n=9, amp=.020, inner='sub', in_tone=.7, nu=52, nv=11, m=22); I.band('b', .036, pat=5, pslot='main'); f.top(1.0, 1.42, .005, slot='sub', lip='t', under=48, belt=12)
    C = f.skirt(1.055, hem(.08, .07, .06), (.250, .262, .236), l0=.006, n=10, amp=.022, a0=[(0, 18), (1, 38)], a1=[(0, 342), (1, 322)], slot='main', inner='sub', in_tone=.8, nu=58, nv=13, m=24, pat=23, pslot='trim', pk=.42); C.band('l', .030, slot='sub', tone=1.0); C.band('r', .030, slot='sub', tone=1.0); C.band('b', .040, slot='sub', tone=1.0)
    T = f.top(1.04, neckv(1.20, 1.43, 46, 1.2), [(1.0, .011), (1.09, .008), (1.25, .010), (1.42, .010)], a0=[(1.03, 18), (1.2, 13), (1.3, 13)], a1=[(1.03, 342), (1.2, 347), (1.3, 347)], lip='tlr', belt=14, pat=23, pslot='trim', pk=.42); T.band('l', .016); T.band('r', .016); f.both(lambda: f.sleeve(-.075, .92, eas((.10, .011), (.45, .014), (.68, .030), (.92, .056)), hang=.09, nv=16, nu=22, slot='main', inner='sub', in_tone=.9, lip='b', pat=23, pslot='trim', pk=.42).band('b', .036, slot='sub')); f.both(f.sleeve, .60, .985, ((.60, .001), (.75, .004), (.985, .003)), slot='trim', tone=.9, nv=7, lip='b')
    f.sash(1.058, .050, .003, slot='trim', tone=.95); p, n = f.U(A([0.]), A([1.058]), .004); f.gem(p[0], n[0], .018, .018, .011, slot='main', em=.05, cut=10); C2 = f.cape(.05, 104, 1.405, .018, w1=.44, n=7, slot='main', in_slot='sub', in_tone=.9, amp=.026, nv=17, back=.27, gap=.020); C2.band('b', .050, slot='sub'); C2.band('l', .036, slot='sub'); C2.band('r', .036, slot='sub')
    wh = dict(slot='raw', tone=A((.93, .91, .87)), weight=f.wt); f.fur(lambda t: f.U(-176+352*t, 1.385+.020*np.cos(D2(-176+352*t))-.045*np.exp(-((np.abs(-176+352*t))/34)**2), .018), .040, 70, .050, rows=4, spots=5, spread=1.5, **wh)
    f.strap(path2(f, [(-58, 1.385), (-30, 1.29), (0, 1.245), (30, 1.29), (58, 1.385)], .050), .014, .005, n=22, slot='trim', layer='metal', weight=f.wt); p, n = f.U(A([0.]), A([1.235]), .034); f.gem(p[0], n[0], .017, .021, .011, slot='main', em=.05, cut=10)

@wear('scholar', pal('#5b5470', '#e6dcc2', '#b98e4a', '#5a4030', '#c9b27a', '#ffe6a0'), 'AB')
def scholar(f):
    """学者の長衣。胸に二すじの白い帯、腰に本と巻物"""
    f.skin(neck=(.35, 1)); pants(f, .20, 'leather', .8, e=.006); boots(f, .28, slot='leather', cuff=0, trim=None, tone=.8, ease=((0, .003), (.28, .005))); shirt(f, 'sub', .97, .005, fr=38); I = f.skirt(1.045, hem(.42, .40, .38), (.198, .208, .214), l0=.003, slot='sub', n=9, amp=.016, inner='sub', in_tone=.7, nu=46, nv=8, m=16); I.band('b', .016, slot='trim')
    C = f.skirt(1.05, hem(.22, .19, .17), (.228, .242, .256), l0=.005, n=9, amp=.024, a0=[(0, 20), (1, 38)], a1=[(0, 340), (1, 322)], in_slot='trim', in_tone=.7, nu=54, nv=12, m=22); C.band('b', .024, slot='trim'); T = f.top(1.035, neckv(1.16, 1.43, 54, 1.1), [(1.0, .012), (1.09, .009), (1.25, .011), (1.42, .010)], a0=[(1.03, 22), (1.2, 17), (1.35, 16)], a1=[(1.03, 338), (1.2, 343), (1.35, 344)], lip='tlr', belt=14)
    for S in (C, T): [S.band(e, .034, slot='sub', tone=1.0) for e in 'lr']; [S.band(e, .008) for e in 'lr']
    f.both(lambda: f.sleeve(-.075, .88, eas((.10, .012), (.45, .015), (.66, .030), (.88, .050)), hang=.085, nv=15, nu=22, slot='main', inner='trim', in_tone=.7, lip='b').band('b', .024, slot='trim')); f.sash(1.045, .044, .004, slot='trim', tone=.85); f.collar(.040, .668, .004, .008, dy=-.008, slot='sub', inner='sub', open=16); p, n = f.U(A([0.]), A([1.385]), .012); f.bow(p[0], n[0], L=.034, w=.026, slot='trim', tails=.065, tw=.018, droop=.3, weight=f.one(p[0]))
    q, n = f.U(A([-52.]), A([.930]), .020); n = unit(n[0]*A((1, 0, 1))); o, x, y, z = f.frame(q[0], n); R = np.stack([x, y, z], 1); w = f.hang(q[0]-y*.050, 1.02*f.h); v, t = rbox(q[0], (.036, .050, .0135), .004, R, 1); f.add(v, t, norms(v, t, same(v)), slot='main', layer='leather', tone=.40, gloss=.2, w=w); v, t = rbox(q[0]+x*.003, (.0345, .047, .0110), .002, R, 1); f.add(v+x*.002, t, norms(v, t, same(v)), slot='raw', layer='paper', tone=(.88, .82, .68), w=w); f.strap(lambda t: (q[0]+z*.0138+y*(.05-.10*t[:, None])+x*(-.012), np.repeat(z[None], len(t), 0)), .010, .002, 0., n=3, weight=w); f.strap(path2(f, [(-46, 1.045), (-50, 1.00), (-52, .978)], .008), .012, .003, n=5)
    for i, (a, dy) in enumerate(((50, 0), (62, .012))): q, n = f.U(A([a]), A([.965+dy]), .020); d = unit(A((.12 if i else -.05, 1, .05))); w = f.hang(q[0]-d*.085, 1.02*f.h); v, t, _ = lathe([(0, -.085), (.014, -.085), (.015, -.080), (.015, .080), (.014, .085), (0, .085)], 10, q[0], d); f.add(v, orient(v, t, unit(v-q[0])), None, ang=40, slot='raw', layer='paper', tone=(.90, .84, .70), w=w); v, t, _ = lathe([(.0155, -.010), (.0168, -.008), (.0168, .008), (.0155, .010)], 10, q[0], d); f.add(v, orient(v, t, unit(v-q[0])), None, slot='trim', layer='cloth', w=w)

LONG = 'mage priest archmage sage laurel dress elder merchant king scholar'.split()          # すそがひざより下まである服
def bake(name, kind):
    fn, p, _ = OUT[name]; f = Fit(kind); f.long = name in LONG; f.meta.update({'long': 1} if f.long else {}); fn(f); m = f.pack(p); m['skel'] = kind; f.out = m; return m, f
if __name__ == '__main__':
    sel = sys.argv[1:]; todo = [(n, k) for n in OUT for k in OUT[n][2] if not sel or f'{n}_{k}' in sel or n in sel]
    for n, k in todo: t = time.time(); m, f = bake(n, k); print(f'{n}_{k}', '点', len(m['v']), '面', len(m['f']), write_bin(os.path.join(ROOT, f'wear_{n}_{k}.bin'), {f'wear_{n}_{k}': m}, {})//1024, 'KB しわの絵', m['fold'] and (m['fold'][1], m['fold'][2], len(m['fold'][0])//1024), round(time.time()-t, 1), 's', flush=True)
