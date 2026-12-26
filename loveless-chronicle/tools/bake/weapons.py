"""武器・盾・小道具。にぎりが原点、刃は +z、刃先の向き(幅)は y"""
import sys
from figure2 import *
MET, WOOD, LEA, PAP, NON = 3, 4, 2, 14, 0
class W:
    def __init__(s): s.M = Model(); s.sd = []
    def sdf(s, d, tris, slot, surf, lo, hi, step=.0035, tone=.5, gloss=.5, em=0.0, col=None):
        v, f, n = mesh(d, lo, hi, step, tris); a = sao(d, v, n, .05, .8); c = hexc(col) if col else [tone]*3; s.M.raw(v, f, n, c, [surf, em*255, gloss*255, SL.get(slot, slot) if slot else 0], np.zeros((len(v), 4), np.uint8), np.zeros((len(v), 4), np.uint8), a)
    def tri(s, V, slot, surf, tone=.5, gloss=.85, em=0.0, col=None, smooth=False):    # 面ごとに独立した頂点
        V = A3(V).reshape(-1, 3, 3); n = np.cross(V[:, 1]-V[:, 0], V[:, 2]-V[:, 0]); L = np.linalg.norm(n, axis=1); ok = L > 1e-10; V = V[ok]; n = n[ok]/L[ok, None]; c = hexc(col) if col else [tone]*3; k = len(V)*3; s.M.raw(V.reshape(-1, 3), np.arange(k).reshape(-1, 3), np.repeat(n, 3, 0), c, [surf, em*255, gloss*255, SL.get(slot, slot) if slot else 0], np.zeros((k, 4), np.uint8), np.zeros((k, 4), np.uint8), None)
    def blade(s, sec, slot='metal', t0=.5, tone=.5, em=0.0, fuller=None, side=0, y0=0.0, col=None, gloss=.95):
        """sec: [(z, 刃の側の幅, 峰の側の幅, 厚み, 中心y)] """
        P = []; 
        for q in sec: z, a, b, t = q[:4]; cy = q[4] if len(q) > 4 else 0; P.append([(0, cy+a, z), (t, cy+(a-b)*.5*side, z), (0, cy-b, z), (-t, cy+(a-b)*.5*side, z)])
        V = []
        for A, B in zip(P[:-1], P[1:]):
            for i in range(4): j = (i+1) % 4; V += [A[i], A[j], B[i], A[j], B[j], B[i]]
        V = A3(V).reshape(-1, 3, 3); c = A3([np.mean([q[1] for q in np.concatenate(P)]) if 0 else 0, 0, 0]); n = np.cross(V[:, 1]-V[:, 0], V[:, 2]-V[:, 0]); mid = V.mean(1); ctr = np.stack([np.zeros(len(mid)), np.interp(mid[:, 2], [q[0] for q in sec], [(q[4] if len(q) > 4 else 0)+(q[1]-q[2])*.5 for q in sec]), mid[:, 2]], 1); fl = (n*(mid-ctr)).sum(1) < 0; V[fl] = V[fl][:, ::-1]; s.tri(V, slot, MET, tone, gloss, em, col)
    def grip(s, z0, z1, r=.0135, slot='leather', surf=LEA, wrap=True, tone=.42): d = cap((0, 0, z0), (0, 0, z1), r, r*.92); d = S(lambda p, d=d: d(p) - .0014*np.sin((p[:, 2]*1.0+np.arctan2(p[:, 1], p[:, 0])*.0025)*520)) if wrap else d; s.sdf(d, 340, slot, surf, (-.03, -.03, z0-.03), (.03, .03, z1+.03), .0036, tone, .35)
    def done(s, **meta): m = s.M.pack(); m['b'] = None; m['meta'] = meta; return m
WP = {}
def wp(name, pal=None, **meta):
    def d(fn): WP[name] = (fn, pal or {}, meta); return fn
    return d
B3 = lambda x, y, z0, z1: ((-x, -y, z0), (x, y, z1))
# ---- 剣 ----
@wp('wooden_stick', dict(leather='#8a6a45'), kind='sword', len=.80)
def _(w): w.sdf(tube([(0, 0, -.10), (.004, .006, .15), (-.004, -.004, .42), (.006, .010, .72)], [.013, .0145, .0135, .011]), 420, 'leather', WOOD, *B3(.05, .05, -.14, .78), step=.0042, tone=.52); w.sdf(cap((0, .004, .40), (.03, .035, .47), .009, .004), 80, 'leather', WOOD, (-.03, -.03, .36), (.06, .07, .50), tone=.46)
def hilt(w, gw=.075, gz=.075, pz=-.085, slot='trim', bar=None, pom=.019, gr=.0135): w.grip(pz+.012, gz-.012, gr); w.sdf(bar or U(.006, cap((0, -gw, gz+.010), (0, 0, gz), .009, .0135), cap((0, gw, gz+.010), (0, 0, gz), .009, .0135)), 340, slot, MET, (-.04, -gw-.04, gz-.05), (.04, gw+.04, gz+.06), tone=.5, gloss=.85); w.sdf(ball((0, 0, pz), pom), 140, slot, MET, (-.03, -.03, pz-.03), (.03, .03, pz+.03), gloss=.85)
def straight(L, wd, t, z0=.08, tip=.12, taper=.8): return [(z0, wd, wd, t), (z0+(L-tip)*.5, wd*(1+taper)/2, wd*(1+taper)/2, t*.95), (z0+L-tip, wd*taper, wd*taper, t*.8), (z0+L-tip*.4, wd*taper*.55, wd*taper*.55, t*.6), (z0+L, .0008, .0008, .0008)]
@wp('copper_sword', dict(metal='#c98a5c', trim='#8a6440'), kind='sword', len=.80)
def _(w): hilt(w, .062); w.blade(straight(.66, .026, .0060, tip=.10, taper=.95))
@wp('iron_sword', dict(metal='#a9adb5', trim='#6d6f78'), kind='sword', len=.88)
def _(w): hilt(w, .078); w.blade(straight(.74, .027, .0062))
@wp('steel_sword', dict(metal='#d4dae4', trim='#c9a45a', leather='#33435f'), kind='sword', len=.95)
def _(w): hilt(w, .088, bar=U(.006, cap((0, -.088, .098), (0, 0, .075), .008, .014), cap((0, .088, .098), (0, 0, .075), .008, .014), ball((0, -.09, .099), .013), ball((0, .09, .099), .013))); w.blade(straight(.82, .030, .0066, tip=.16)); w.blade([(.09, .008, .008, .0082), (.50, .006, .006, .0074), (.62, .001, .001, .0060)], 'trim', tone=.42)
@wp('mithril_sword', dict(metal='#cfeef2', trim='#e9f4f5', leather='#3f6d78', glow='#a8f4ff'), kind='sword', len=1.0)
def _(w): hilt(w, .07, bar=U(.004, *[feather((0, sx*.012, .078), (0, sx*.9, .55), (0, 0, 1), .13, .017, .2) for sx in (-1, 1)], ell((0, 0, .080), (.017, .022, .018)))); w.blade([(.085, .016, .016, .007), (.20, .034, .034, .0066), (.46, .025, .025, .006), (.74, .030, .030, .005), (.88, .016, .016, .004), (.96, .001, .001, .001)]); w.sdf(ell((0, 0, .080), (.0195, .010, .011)), 120, 'glow', NON, *B3(.03, .03, .05, .11), em=.8)
@wp('legendary_sword', dict(metal='#f3ead0', trim='#e5b84e', leather='#7a2f3a', glow='#ffd98a'), kind='sword', len=1.08)
def _(w):
    hilt(w, .10, bar=U(.004, *[feather((0, sx*.010, .080+.012*i), (0, sx*(.95-.18*i), .16+.32*i), (0, 0, 1), .15-.025*i, .016, .25) for sx in (-1, 1) for i in range(3)], ell((0, 0, .085), (.020, .026, .024))), pom=.021); w.blade([(.10, .030, .030, .0076), (.36, .027, .027, .0070), (.40, .036, .036, .0066), (.80, .029, .029, .0055), (.94, .018, .018, .0045), (1.05, .001, .001, .001)]); w.blade([(.10, .010, .010, .0092), (.60, .007, .007, .0080), (.76, .001, .001, .006)], 'glow', em=.55); w.sdf(ell((0, 0, .086), (.023, .014, .015)), 140, 'main', NON, *B3(.04, .04, .05, .12), gloss=.95)
@wp('orichalcum_sword', dict(metal='#e8936a', trim='#f6d9a0', leather='#2f2a44', glow='#ff9a5a'), kind='sword', len=1.12)
def _(w): hilt(w, .09, bar=U(.004, box((0, 0, .082), (.017, .040, .016), .006), *[cap((0, sx*.035, .085), (0, sx*.095, .055), .012, .005) for sx in (-1, 1)], *[cap((0, sx*.035, .085), (0, sx*.080, .135), .011, .004) for sx in (-1, 1)])); w.blade([(.095, .024, .024, .0085), (.30, .038, .038, .0078), (.34, .026, .026, .0076), (.78, .038, .038, .0062), (.95, .022, .022, .005), (1.09, .001, .001, .001)]); w.blade([(.10, .007, .007, .0102), (.86, .005, .005, .0072), (.92, .001, .001, .005)], 'glow', em=.8)
@wp('cursed_sword', dict(metal='#5a4a68', trim='#8d7a5c', leather='#2a2030', glow='#c26bff'), kind='sword', len=1.02)
def _(w): hilt(w, .08, bar=U(.004, *[tube([(0, sx*.01, .078), (0, sx*.05, .070), (0, sx*.085, .095), (0, sx*.080, .135)], [.013, .012, .009, .002]) for sx in (-1, 1)])); w.blade([(.085, .026, .026, .0072), (.20, .020, .034, .007, .004), (.33, .036, .020, .0068, -.004), (.47, .020, .034, .0064, .005), (.61, .034, .019, .006, -.004), (.75, .018, .030, .0054, .004), (.88, .020, .012, .0044, 0), (.99, .001, .001, .001, .006)]); w.blade([(.09, .006, .006, .0086), (.70, .004, .004, .0072), (.80, .001, .001, .005)], 'glow', em=.8)
@wp('sion_sword', dict(metal='#4a4b58', trim='#c9c4d4', leather='#1d1c26', glow='#f6f0e2'), kind='sword', len=1.35)
def _(w): hilt(w, .12, pz=-.14, bar=U(.004, *[feather((0, sx*.012, .080), (0, sx*.95, -.12+.4*i), (0, 0, 1), .17-.04*i, .018, .3) for sx in (-1, 1) for i in range(2)], ell((0, 0, .084), (.022, .026, .024)))); w.blade([(.10, .042, .042, .0095), (.55, .036, .036, .0088), (1.05, .030, .030, .007), (1.20, .020, .020, .0055), (1.34, .001, .001, .001)]); w.blade([(.10, .013, .013, .0112), (.90, .008, .008, .0088), (1.05, .001, .001, .007)], 'glow', em=.9)
@wp('great_sword', dict(metal='#8f7f72', trim='#b0834a', leather='#3a2c26'), kind='great', len=1.75)
def _(w): w.grip(-.24, .10, .0165); w.sdf(U(.006, cap((0, -.15, .13), (0, 0, .105), .013, .020), cap((0, .15, .13), (0, 0, .105), .013, .020), ball((0, 0, -.26), .028)), 620, 'trim', MET, (-.05, -.20, -.31), (.05, .20, .18), gloss=.8); w.blade([(.12, .056, .056, .012), (.70, .050, .050, .011), (1.35, .046, .046, .0095), (1.52, .030, .030, .007), (1.68, .001, .001, .001)]); w.blade([(.12, .016, .016, .0140), (1.10, .012, .012, .0118), (1.25, .001, .001, .009)], 'trim', tone=.36)
# ---- 短剣 ----
@wp('dagger', dict(metal='#c3c8d0', trim='#9a7a4a'), kind='dagger', len=.42)
def _(w): hilt(w, .042, gz=.062, pz=-.062, pom=.015, gr=.012); w.blade(straight(.30, .019, .005, z0=.065, tip=.12, taper=.85))
@wp('ninja_blade', dict(metal='#d7dde6', trim='#b8934c', leather='#7a2f3a'), kind='dagger', len=.62)
def _(w): w.grip(-.075, .062, .0125); w.sdf(box((0, 0, .070), (.026, .030, .0045), .003), 160, 'trim', MET, *B3(.05, .05, .05, .09)); w.blade([(.074, .015, .013, .0045, 0), (.30, .0145, .012, .0042, -.010), (.44, .013, .010, .0038, -.024), (.52, .001, .006, .001, -.040)], side=-1)
@wp('phantom_blade', dict(metal='#9fd8e6', trim='#d6f3ff', leather='#2c3a58', glow='#8fe8ff'), kind='dagger', len=.62)
def _(w): w.grip(-.075, .060, .012); w.sdf(U(.004, *[cap((0, 0, .066), (0, sx*.055, .066+.030*sx), .010, .003) for sx in (-1, 1)]), 200, 'trim', MET, *B3(.03, .08, .02, .12)); w.blade([(.070, .018, .012, .005, 0), (.24, .026, .012, .0046, .004), (.40, .018, .010, .004, -.012), (.54, .001, .001, .001, -.040)], side=-1, em=.18); w.blade([(.08, .004, .004, .0062, 0), (.44, .003, .003, .005, -.010), (.48, .001, .001, .004, -.016)], 'glow', em=.9)
@wp('elf_dagger', dict(metal='#d9efe0', trim='#c9a24a', leather='#3f6249', glow='#b9f5c4'), kind='dagger', len=.56)
def _(w): hilt(w, .040, gz=.062, pz=-.066, pom=.013, gr=.0118, bar=U(.004, *[feather((0, sx*.008, .062), (0, sx*.75, .66), (0, 0, 1), .085, .013, .25) for sx in (-1, 1)], ell((0, 0, .064), (.013, .017, .014)))); w.blade([(.068, .012, .012, .0050, 0), (.15, .026, .024, .0050, .002), (.30, .020, .018, .0044, -.004), (.42, .010, .012, .0034, -.012), (.50, .001, .001, .001, -.018)]); w.blade([(.075, .003, .003, .0064, 0), (.38, .002, .002, .0046, -.008), (.42, .0006, .0006, .0008, -.012)], 'glow', em=.5)
# ---- 杖 ----
def shaft(w, z0=-.62, z1=.80, r=.0135, surf=WOOD, slot='leather', wob=.006, tone=.5): z = np.linspace(z0, z1, 8); w.sdf(tube([(wob*np.sin(i*2.1), wob*np.cos(i*1.7), q) for i, q in enumerate(z)], [r*.85, r, r*1.02, r*1.05, r, r*1.02, r*1.08, r*1.1]), 760, slot, surf, *B3(.05, .05, z0-.04, z1+.04), step=.0046, tone=tone, gloss=.35)
@wp('wooden_staff', dict(leather='#7d6040'), kind='staff', len=1.45)
def _(w): shaft(w); w.sdf(U(.012, tube([(0, 0, .78), (0, .03, .86), (0, .085, .90), (0, .105, .84), (0, .070, .80)], [.015, .015, .013, .010, .005]), cap((0, 0, .70), (.02, -.03, .76), .010, .004)), 420, 'leather', WOOD, (-.04, -.06, .66), (.05, .14, .94), step=.0042)
@wp('magic_staff', dict(leather='#5a4058', trim='#d2a955', glow='#7fc8ff'), kind='staff', len=1.55)
def _(w): shaft(w, wob=.002); w.sdf(U(.004, torus((0, 0, .90), .070, .008, (1, 0, 0)), torus((0, 0, .795), .017, .006, (0, 0, 1)), cap((0, 0, .79), (0, 0, .835), .013, .009), cap((0, -.066, .93), (0, -.095, .985), .008, .002), cap((0, .066, .93), (0, .095, .985), .008, .002)), 900, 'trim', MET, (-.03, -.12, .76), (.03, .12, 1.0), gloss=.9); w.sdf(ball((0, 0, .90), .034), 260, 'glow', NON, *B3(.05, .05, .85, .95), em=.8, gloss=.9)
@wp('sage_staff', dict(leather='#4c5a4a', trim='#c9a45a', glow='#c9f7d0', sub='#efe2c4'), kind='staff', len=1.6)
def _(w): shaft(w, wob=.003); w.sdf(U(.004, cyl((0, -.085, .90), (0, .085, .90), .034, .006), torus((0, -.088, .90), .034, .007, (0, 1, 0)), torus((0, .088, .90), .034, .007, (0, 1, 0)), cap((0, -.12, .90), (0, .12, .90), .009)), 760, 'sub', PAP, (-.06, -.15, .84), (.06, .15, .96), tone=.52); w.sdf(U(.003, torus((0, -.088, .90), .036, .0085, (0, 1, 0)), torus((0, .088, .90), .036, .0085, (0, 1, 0)), ball((0, .124, .90), .014), ball((0, -.124, .90), .014), cap((0, 0, .80), (0, 0, .865), .017, .012)), 760, 'trim', MET, (-.06, -.15, .78), (.06, .15, .96), gloss=.85); w.sdf(ell((0, 0, .975), (.016, .016, .030)), 160, 'glow', NON, *B3(.03, .03, .93, 1.02), em=.7)
@wp('spirit_staff', dict(leather='#6b8a6a', trim='#dcefc8', glow='#a8ffcf', main='#5e9a5a'), kind='staff', len=1.65)
def _(w): shaft(w, wob=.010, r=.013); w.sdf(U(.008, tube([(0, 0, .78), (.01, .05, .86), (0, .085, .95), (0, .050, 1.03), (0, .005, 1.05)], [.014, .012, .010, .007, .003]), tube([(0, 0, .78), (-.01, -.05, .85), (0, -.075, .93), (0, -.04, .99)], [.013, .011, .008, .003])), 620, 'leather', WOOD, (-.04, -.12, .74), (.04, .13, 1.08), tone=.56); w.sdf(ball((0, 0, .93), .026), 200, 'glow', NON, *B3(.04, .04, .89, .97), em=.9); w.sdf(U(.001, *[feather((0, y, z), d, (1, 0, 0), .065, .015, .3) for y, z, d in ((.085, .95, (0, .9, .4)), (.05, .87, (0, .8, -.3)), (-.075, .93, (0, -.9, .3)), (-.05, .85, (0, -.8, -.4)), (.02, 1.05, (0, -.5, .8)))]), 520, 'main', NON, (-.05, -.17, .80), (.05, .17, 1.14), step=.0038, tone=.6)
@wp('demon_staff', dict(leather='#2f2636', trim='#8d7f9a', glow='#ff5a7a', metal='#4a4256'), kind='staff', len=1.75)
def _(w): shaft(w, wob=.004, r=.015, tone=.46); w.sdf(U(.006, *[tube([(0, 0, .78), (sx*.03, sy*.06, .85), (sx*.05, sy*.105, .96), (sx*.02, sy*.055, 1.08)], [.016, .014, .011, .002]) for sx, sy in ((.4, 1), (.4, -1), (-.9, .35), (-.9, -.35))]), 1100, 'metal', MET, (-.09, -.15, .74), (.09, .15, 1.11), tone=.44); w.sdf(ell((0, 0, .93), (.030, .030, .042)), 260, 'glow', NON, *B3(.05, .05, .87, .99), em=.95)
# ---- 弓 ----
def bow(w, L, k, r, slot='leather', surf=WOOD, tips=True): P = [(0, -k*np.sin(abs(t)*1.45)**2+(.055*max(0, abs(t)-.82)/.18), t*L) for t in np.linspace(-1, 1, 17)]; w.sdf(tube(P, [r*(.42+.75*(1-abs(t))**.7) for t in np.linspace(-1, 1, 17)], .7, (1, 0, 0)), 1100, slot, surf, (-.04, -k-.05, -L-.05), (.04, .08, L+.05), step=.0046, tone=.5, gloss=.5); return P
@wp('elf_bow', dict(leather='#8a6a42', trim='#e0c070', main='#6a9a5c'), kind='bow', tip=[-.150, .62], len=1.3)
def _(w): bow(w, .66, .20, .017); w.grip(-.055, .055, .0165, tone=.36); w.sdf(U(.001, *[feather((0, -.02-.045*abs(s_), s_*.22), (0, .55*(1 if i % 2 else -.7), s_*.85), (1, 0, 0), .085, .014, .3) for s_ in (-1, 1) for i in range(2)]), 520, 'main', NON, (-.04, -.20, -.36), (.04, .12, .36), step=.004, tone=.6); w.sdf(U(0, *[torus((0, -.012, s_*.075), .0185, .0045, (0, 0, 1)) for s_ in (-1, 1)]), 300, 'trim', MET, *B3(.04, .05, -.1, .1), gloss=.9)
@wp('nerine_bow', dict(leather='#efe3d0', trim='#d9b45a', main='#d9627c'), kind='bow', tip=[-.165, .70], len=1.45)
def _(w): bow(w, .74, .22, .018, surf=NON); w.grip(-.06, .06, .0165, slot='main'); w.sdf(U(.001, *[feather((0, -.02-.05*abs(s_), s_*(.10+.02*i)), (np.sin(a)*.8, .5*np.cos(a), s_*.8), (0, 1, 0), .11, .013, .7) for s_ in (-1, 1) for i, a in enumerate((-.9, 0, .9))]), 760, 'main', NON, (-.10, -.20, -.30), (.10, .14, .30), step=.004, tone=.56)
@wp('short_bow', dict(leather='#6a4c32'), kind='bow', tip=[-.115, .47], len=1.0)
def _(w): bow(w, .50, .155, .016); w.grip(-.05, .05, .016, tone=.36)
@wp('arrow', dict(leather='#a98a60', metal='#c9ced8', main='#c8574a'), kind='arrow', len=.74)
def _(w): w.sdf(cap((0, 0, -.36), (0, 0, .34), .0042), 120, 'leather', WOOD, *B3(.02, .02, -.39, .37), step=.0040); w.blade([(.33, .011, .011, .004), (.40, .0005, .0005, .0005)]); [w.tri([(0, 0, -.35), (np.cos(a)*.026, np.sin(a)*.026, -.36), (np.cos(a)*.022, np.sin(a)*.022, -.27), (0, 0, -.35), (np.cos(a)*.022, np.sin(a)*.022, -.27), (0, 0, -.24)], 'main', PAP, gloss=.1) for a in (0, 2.09, 4.19)]
# ---- 敵の武器 ----
@wp('axe', dict(metal='#9a9da6', leather='#5a4430'), kind='sword', len=.95)
def _(w): w.sdf(cap((0, 0, -.16), (0, 0, .72), .016, .014), 260, 'leather', WOOD, *B3(.04, .04, -.2, .76), step=.0046); w.sdf(I(.004, ell((0, .035, .60), (.016, .165, .150)), S(lambda p: .012-p[:, 1]), S(lambda p: .11-np.sqrt((p[:, 1]-.03)**2*1.2+(p[:, 2]-.46)**2)), S(lambda p: .10-np.sqrt((p[:, 1]-.05)**2+(p[:, 2]-.80)**2))), 700, 'metal', MET, (-.03, -.02, .40), (.03, .24, .80), gloss=.8); w.sdf(cap((0, .02, .60), (0, -.09, .60), .020, .006), 160, 'metal', MET, (-.03, -.13, .55), (.03, .06, .65), gloss=.8)
@wp('club', dict(leather='#6a5238', metal='#8a8d96'), kind='sword', len=.95)
def _(w): w.sdf(tube([(0, 0, -.14), (0, .004, .20), (.004, -.004, .52), (0, 0, .78)], [.017, .024, .052, .062]), 700, 'leather', WOOD, *B3(.09, .09, -.18, .86), step=.006); r = np.random.default_rng(1); w.sdf(U(0, *[cap((np.cos(a)*.045, np.sin(a)*.045, z), (np.cos(a)*.095, np.sin(a)*.095, z+.01), .013, .002) for a, z in zip(np.linspace(0, 15, 14), np.linspace(.50, .80, 14))]), 900, 'metal', MET, *B3(.12, .12, .44, .86), step=.005, gloss=.7)
@wp('spear', dict(metal='#c3c9d3', leather='#6a5036', main='#8a3f3a'), kind='staff', len=1.9)
def _(w): shaft(w, -.75, 1.0, .0125, wob=.0); w.blade([(1.0, .012, .012, .009), (1.05, .032, .032, .008), (1.12, .024, .024, .0065), (1.27, .001, .001, .001)]); w.sdf(ell((0, 0, .97), (.030, .030, .045)), 240, 'main', 11, *B3(.05, .05, .91, 1.03))
@wp('scythe', dict(metal='#8d93a4', leather='#2f2836', glow='#9affc8'), kind='staff', len=1.9)
def _(w): shaft(w, -.70, 1.02, .014, wob=.008, tone=.46); w.blade([(1.02+.02, .02, .02, .008, .02), (1.05, .045, .030, .008, .14), (1.02, .040, .026, .007, .28), (.95, .026, .018, .006, .42), (.84, .001, .001, .001, .54)])
@wp('hammer', dict(metal='#8a8f9a', leather='#5a4430', trim='#b98e4a'), kind='sword', len=.85)
def _(w): w.sdf(cap((0, 0, -.14), (0, 0, .58), .016, .015), 220, 'leather', WOOD, *B3(.04, .04, -.18, .62), step=.0046); w.sdf(U(.006, box((0, 0, .60), (.045, .10, .048), .010), box((0, .10, .60), (.050, .014, .053), .006), box((0, -.10, .60), (.050, .014, .053), .006)), 420, 'metal', MET, (-.07, -.14, .53), (.07, .14, .67), gloss=.75)
# ---- 盾・小道具(面は +z、上は +y) ----
def heater(p, w, h0, h1): y = p[:, 1]; t = np.clip((h1-y)/(h1-h0), 0, 1); return np.abs(p[:, 0]) - w*np.where(t < .35, 1.0, np.sqrt(np.maximum(1-((t-.35)/.65)**2, 0)))
def curved(p, k): return p[:, 2] + k*(p[:, 0]**2)
@wp('shield_knight', dict(main='#2f528f', metal='#c6ccd6', trim='#dcb768'), kind='shield')
def _(w):
    b = lambda o: S(lambda p: np.maximum(np.maximum(heater(p, .215+o, -.36-o, .27+o)*.8, p[:, 1]-.27-o), np.abs(curved(p, 1.1))-.012)); w.sdf(b(0), 700, 'main', MET, (-.26, -.40, -.09), (.26, .31, .05), step=.006, gloss=.5, tone=.52); rim = S(lambda p: np.maximum(np.abs(np.maximum(heater(p, .215, -.36, .27)*.8, p[:, 1]-.27))-.012, np.abs(curved(p, 1.1))-.017)); w.sdf(rim, 1100, 'metal', MET, (-.26, -.40, -.10), (.26, .31, .05), step=.0056, gloss=.85); w.sdf(S(lambda p: np.maximum(np.minimum(np.maximum(np.abs(p[:, 0])-.016, np.abs(p[:, 1]-.0)-.20), np.maximum(np.abs(p[:, 1]-.07)-.016, np.abs(p[:, 0])-.13)), np.abs(curved(p, 1.1)-.006)-.0125)), 420, 'trim', MET, (-.17, -.24, -.06), (.17, .24, .05), step=.0056, gloss=.85)
@wp('shield_tower', dict(main='#6d5a48', metal='#8c867c', trim='#a98a50'), kind='shield')
def _(w):
    f = lambda o: S(lambda p: np.maximum(np.maximum(np.abs(p[:, 0])-.29-o, np.maximum(-.55-o-p[:, 1]+.5*np.abs(p[:, 0])*.5, p[:, 1]-.50-o+p[:, 0]**2*.9)), np.abs(curved(p, 1.3))-.017)); w.sdf(f(0), 760, 'main', WOOD, (-.33, -.60, -.15), (.33, .56, .06), step=.0085, tone=.5); w.sdf(S(lambda p: np.maximum(np.abs(np.maximum(np.abs(p[:, 0])-.29, np.maximum(-.55-p[:, 1]+.5*np.abs(p[:, 0])*.5, p[:, 1]-.50+p[:, 0]**2*.9)))-.018, np.abs(curved(p, 1.3))-.023)), 1000, 'metal', MET, (-.34, -.61, -.16), (.34, .57, .06), step=.0078, gloss=.7); w.sdf(U(.01, S(lambda p: np.maximum(np.abs(p[:, 0])-.026, np.maximum(np.abs(p[:, 1])-.50, np.abs(curved(p, 1.3)-.006)-.018))), S(lambda p: np.maximum(np.abs(p[:, 1]-.02)-.026, np.maximum(np.abs(p[:, 0])-.27, np.abs(curved(p, 1.3)-.006)-.018))), ell((0, .02, .015), (.085, .085, .045))), 900, 'metal', MET, (-.32, -.54, -.14), (.32, .54, .08), step=.0078, gloss=.7, tone=.46)
@wp('shield_round', dict(main='#8a5a3a', metal='#a9adb5', trim='#c9a45a'), kind='shield')
def _(w): R = lambda p: np.sqrt(p[:, 0]**2+p[:, 1]**2); w.sdf(S(lambda p: np.maximum(R(p)-.23, np.abs(p[:, 2]+.9*R(p)**2)-.011)), 520, 'main', WOOD, (-.26, -.26, -.08), (.26, .26, .04), step=.0066); w.sdf(U(.006, torus((0, 0, -.048), .232, .0125, (0, 0, 1)), ell((0, 0, .006), (.058, .058, .034))), 900, 'metal', MET, (-.27, -.27, -.08), (.27, .27, .06), step=.0056, gloss=.8)
@wp('book', dict(main='#f4efe4', sub='#fffaf0', trim='#b79adf', leather='#d9c08a'), kind='book')
def _(w): w.sdf(U(.003, box((0, 0, .030), (.115, .155, .0055), .004), box((0, 0, -.030), (.115, .155, .0055), .004), box((-.112, 0, 0), (.010, .155, .032), .009)), 460, 'main', PAP, (-.14, -.18, -.05), (.14, .18, .05), step=.0044, tone=.50); w.sdf(box((.002, 0, 0), (.106, .147, .026), .003), 160, 'sub', PAP, (-.12, -.17, -.04), (.12, .17, .04), step=.0048, tone=.46); w.sdf(U(.002, *[box((sx*.100, sy*.140, sz*.030), (.018, .018, .0072), .004) for sx in (-1, 1) for sy in (-1, 1) for sz in (-1, 1)], torus((0, .03, .034), .030, .0026, (0, 0, 1))), 900, 'leather', MET, (-.14, -.18, -.05), (.14, .18, .05), step=.004, gloss=.8); w.sdf(tube([(.03, .15, .0), (.032, -.17, .004), (.036, -.24, .010)], [.007, .007, .009], .25, (0, 0, 1)), 160, 'trim', 1, (0, -.27, -.03), (.07, .18, .04), step=.004)
@wp('book_open', dict(main='#f4efe4', sub='#fffaf0', trim='#b79adf', leather='#d9c08a'), kind='book')
def _(w):
    c = lambda p: np.abs(p[:, 0]); w.sdf(S(lambda p: np.maximum(np.maximum(c(p)-.235, np.abs(p[:, 1])-.155), np.abs(p[:, 2]-.10*c(p)+.012)-.005)*.9), 420, 'main', PAP, (-.26, -.18, -.04), (.26, .18, .05), step=.0052, tone=.5); w.sdf(S(lambda p: np.maximum(np.maximum(c(p)-.222, np.abs(p[:, 1])-.147), np.abs(p[:, 2]-.10*c(p)-.012-.018*np.sin(np.clip(c(p)/.222, 0, 1)*3.0)**.8)-.014)*.8), 900, 'sub', PAP, (-.25, -.17, -.03), (.25, .17, .07), step=.0052, tone=.5)
@wp('quill', dict(main='#f6f1e6', trim='#3a3340'), kind='quill')
def _(w): w.sdf(feather((0, 0, .02), (0, .18, 1), (0, -1, 0), .30, .026, .18, 10), 420, 'main', PAP, (-.04, -.06, -.02), (.04, .12, .36), step=.004, tone=.52); w.sdf(cap((0, 0, -.09), (0, .012, .10), .0022, .0034), 90, 'trim', NON, *B3(.02, .03, -.11, .12), step=.003)
@wp('lantern', dict(metal='#6a6f7a', glow='#ffc978', trim='#b98e4a'), kind='prop')
def _(w): w.sdf(U(.003, cyl((0, -.16, 0), (0, -.148, 0), .058, .003), cyl((0, -.012, 0), (0, 0, 0), .054, .003), cap((0, 0, 0), (0, .03, 0), .030, .008), torus((0, .055, 0), .024, .0035, (1, 0, 0)), *[cap((np.cos(a)*.048, -.15, np.sin(a)*.048), (np.cos(a)*.045, -.008, np.sin(a)*.045), .0042) for a in (0.78, 2.35, 3.93, 5.5)]), 900, 'metal', MET, (-.08, -.18, -.08), (.08, .10, .08), step=.0042, gloss=.6); w.sdf(cyl((0, -.145, 0), (0, -.015, 0), .040, .010), 260, 'glow', NON, *((-.06, -.17, -.06), (.06, .01, .06)), step=.005, em=1.0)
if __name__ == '__main__':
    from multiprocessing import Pool
    global_names = list(WP); 
    def one(k): fn, p, meta = WP[k]; w = W(); fn(w); m = w.done(pal=p, **meta); return k, m
    with Pool(3) as pool: r = dict(pool.map(one, global_names))
    for k, m in r.items(): print(k, len(m['f']), end='  ')
    print(); print(write_bin(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../assets/models/weapons.bin'), r, {})//1024, 'KB')
