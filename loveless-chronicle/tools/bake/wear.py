"""職業・住人・主要人物の衣装"""
from figure2 import *
def pal(main, sub, trim, leather='#6b4a32', metal='#b9bec8', glow='#8fe8ff', **k): return dict(main=main, sub=sub, trim=trim, leather=leather, metal=metal, glow=glow, **k)
OUT = {}
def wear(name, p, kinds='AB', detail=.8):
    def d(fn): OUT[name] = (fn, p, kinds, detail); return fn
    return d

@wear('warrior', pal('#a9503f', '#4d5367', '#d6b572'))
def warrior(f):
    """綿入れの上着、左肩に大きな丸い肩当て、短い襟巻き"""
    B = f.B; b = B.bk; Y = f.Y; f.neck(); f.pants(); f.boots(.47); f.gloves(.62)
    quilt = lambda v, n: 1 - .13*np.exp(-((((v[:, 0]*.7+v[:, 1])*17) % 1-.5)/.10)**2) - .13*np.exp(-((((v[:, 0]*.7-v[:, 1])*17) % 1-.5)/.10)**2)
    f.top(off=.016, sl=.60, soff=.014, shade=quilt); k = dict(wave=6, amp=.04, pw=.8); f.add(f.skirt(1.03, .745, (.146, .116), (.212, .180), th=.007, **k), 1700, 'main', skirt=1, bones=['hips']); f.hem(1.03, .745, (.146, .116), (.212, .180), w=.022, **k)
    f.cuff(.53, .60, .024); f.bib(.018, .93, 1.36, .021, 'trim'); f.belt(1.035, .028, .025, pouch=((58, 1.0), (-70, .85)))
    c = A3((0, Y(1.20), 0)); R = rotm((0, 0, 1), 40); f.add(I(.003, f.torso(.024, 1.0, 1.42), S(lambda p: np.abs(((p-c) @ R)[:, 1]) - .017)), 700, 'leather', 'leather', bones=TOR, gloss=.4, tone=.42)
    f.pauldron(.100, 1, side=1, up=.012); q = B.J['armL'] + A3((.03, .10, 0)); f.add(ball(q, .017), 140, 'trim', 'metal', bones=['clavL', 'armL'], power=2, step=.005, gloss=.85)
    sc = U(.012, torus((0, Y(1.418), -.012), .076*b**.5, .026, (0, 1, .18), 1.05), tube([(.045, Y(1.40), .070), (.060, Y(1.33), .098*b+.024), (.066, Y(1.245), .100*b+.026)], [.024, .030, .034], .35, (0, .1, 1)), tube([(.030, Y(1.40), .074), (.022, Y(1.35), .102*b+.028), (.018, Y(1.29), .104*b+.030)], [.022, .027, .030], .35, (0, .1, 1))); f.add(sc, 1300, 'sub', bones=['chest', 'neck'], tone=.62)

@wear('mage', pal('#4a5c9a', '#e9dfc6', '#cda552'))
def mage(f):
    """紙を折ったような肩掛けと広い袖"""
    f.neck(); f.pants('sub', tone=.36); f.boots(.40); f.hands(); f.top(sl=.98, soff=.012, flare=.040, droop=.05, y1=1.40); f.cuff(.90, .99, .017, flare=.040, droop=.05); f.robe(1.06, .30, r1=(.26, .225), front=.075, wave=9); f.bib(.05, .95, 1.38, .020, 'sub', trim='trim'); f.belt(1.05, .024, .030, slot='sub', buckle=True, pouch=((62, .9),))
    f.capelet(1.415, 1.20, r1=(.235, .165), slot='sub', wave=10, amp=.055); f.collar(1.40, .055, slot='main', open=.03)
    f.add(U(.004, box((-.155*f.B.bk-.02, f.Y(.955), .02), (.018, .055, .042), .004), box((-.155*f.B.bk-.02, f.Y(.955), .02), (.021, .058, .010), .003)), 200, 'leather', 'leather', rigid='hips', tone=.6)

@wear('priest', pal('#efe8d8', '#4c86a8', '#d8b05c'))
def priest(f):
    """長い白衣と前垂れ、腰の小さな鐘"""
    f.neck(); f.shoes(); f.hands(); f.top(sl=.96, soff=.013, flare=.026, droop=.03); f.cuff(.86, .97, .018, slot='sub', flare=.026, droop=.03); R = dict(y0=1.07, y1=.075); f.robe(1.07, .075, r1=(.255, .235), wave=7, amp=.04); f.panel(0, .062, 1.07, .16, (.136, .106), (.246, .226), 'sub', trim='trim', wave=7, amp=.04, w1=.088); f.panel(0, .062, 1.07, .16, (.136, .106), (.246, .226), 'sub', side=-1, trim='trim', wave=7, amp=.04, w1=.088)
    f.bib(.055, 1.0, 1.40, .021, 'sub', trim='trim'); f.bib(.055, 1.0, 1.40, .021, 'sub', side=-1); f.belt(1.055, .028, .016, slot='trim', buckle=False); f.capelet(1.42, 1.235, r1=(.225, .155), slot='main', wave=0, tone=.54); f.fur(1.405, .080, .026, 'main', tone=.58, sz=.9, tris=900)
    q = A3((.095*f.B.bk, f.Y(.955), .125*f.B.bk+.01)); f.add(U(.004, lathe(q, [(.02, .003), (.016, .012), (0, .018), (-.022, .025), (-.027, .029)], th=.003), ball(q+A3((0, -.026, 0)), .007), torus(q+A3((0, .026, 0)), .007, .002, (0, 0, 1))), 320, 'trim', 'metal', rigid='hips', step=.0032, gloss=.85)

@wear('thief', pal('#56704a', '#2f333d', '#c08a4a'))
def thief(f):
    """深い襟巻き頭巾、革の胴着、片側だけの短い外套"""
    B = f.B; Y = f.Y; f.neck(); f.pants(off=.007, bag=.004, tone=.5); f.boots(.52, tone=.40); f.arms(.10); f.top('sub', off=.007, sl=.22, soff=.008, tris=2000); f.gloves(.50, cuff=.006, tone=.40)
    for t in (.58, .68, .78): f.cuff(t, t+.035, .010, slot='trim', surf='leather', tris=240)
    f.top('leather', off=.017, y0=.98, sl=0, surf='leather', tris=2000, gloss=.35, tone=.52); f.bib(.007, 1.0, 1.36, .023, 'trim'); f.tasset(4, 1.04, .86, (.148, .116), (.176, .148), 'leather', None, surf='leather', gloss=.35, tone=.46, tris=900); f.belt(1.045, .028, .020, pouch=((48, .9), (95, .9), (-55, 1.0), (-100, .8))); f.belt(.985, .034, .011, tilt=-9, buckle=False)
    f.add(U(.018, torus((0, Y(1.41), -.018), .088, .032, (0, 1, .22), 1.12), ell((0, Y(1.375), -.105*B.bk), (.085, .075, .038)), torus((0, Y(1.375), -.006), .108*B.bk**.5, .026, (0, 1, .10), 1.10)), 1500, 'main', bones=['chest', 'neck', 'clavL', 'clavR'], tone=.55); f.cape(1.375, .80, .15, .21, slot='main', slot2='sub', trim=.018, z0=-.115, nu=10, nv=8, scallop=.03)
    k = B.J['shinL']; f.add(ell(k+A3((0, .012, .036)), (.040, .046, .022)).mir(), 260, 'trim', 'leather', bones=LEGS, gloss=.35)

@wear('knight', pal('#2f528f', '#2c303a', '#dcb768', metal='#c6ccd6'))
def knight(f):
    """全身の板金鎧と長い外套"""
    f.neck(); f.pants(off=.008, tone=.5); f.greave(); f.top('sub', off=.012, sl=1.0, soff=.009, tris=2000, tone=.5); f.breast(); f.pauldron(.098, 2, up=.016); f.gloves(.72, slot='metal', surf='metal', tone=.46); f.vambrace(); f.cuff(.42, .62, .014, slot='metal', surf='metal', gloss=.85, tris=460); f.robe(1.045, .80, (.142, .112), (.196, .166), wave=6, amp=.03, tris=1200, hw=.016); f.tasset(5, 1.045, .885, (.150, .120), (.176, .148)); f.belt(1.05, .030, .020)
    f.collar(1.385, .060, (.092, .086), (.104, .098), 'metal', open=.0, surf='metal', gloss=.85, tris=700); f.cape(1.385, .22, .17, .33, slot='main', slot2='sub', trim=.026, z0=-.135, off=.012)
    f.add(I(.003, f.B.torso.off(.044), S(lambda p: np.maximum(np.abs(p[:, 0]) + np.abs(p[:, 1]-f.Y(1.27))*.75 - .036, -p[:, 2]))), 200, 'trim', 'metal', bones=['chest'], step=.005, gloss=.85)

@wear('archmage', pal('#453764', '#99485c', '#d9bc78', leather='#d8cbb0', glow='#ffb46a'))
def archmage(f):
    """床まである長衣、立ち襟、肩に羽根ペンの扇"""
    B = f.B; Y = f.Y; f.neck(); f.pants('sub', tone=.34); f.shoes('main', tone=.36); f.hands(); f.top(sl=1.0, soff=.012, flare=.060, droop=.09, tris=3000); f.cuff(.92, 1.01, .018, flare=.060, droop=.09); f.robe(1.07, .06, r1=(.31, .30), front=.12, wave=9, amp=.055, tris=2800); f.robe(1.05, .16, (.126, .098), (.215, .195), slot='sub', wave=6, amp=.03, tris=1300); f.bib(.060, .98, 1.385, .021, 'sub', trim='trim')
    f.belt(1.065, .026, .034, slot='sub', buckle=True); f.collar(1.395, .150, (.082, .078), (.150, .128), 'main', open=.085, back=.25, tris=900); f.capelet(1.41, 1.265, r1=(.225, .160), slot='main', wave=0, tone=.44)
    q = B.J['armL'] + A3((.0, .035, -.01)); fe = [feather(q+A3((.012*i-.03, .004*i, -.030+.012*i)), (.62+.02*i, .55-.17*i, -.52+.10*i), (0, 1, 0), .33-.014*abs(i-2), .030, .18) for i in range(6)]; f.add(U(.002, *fe).mir(), 1900, 'leather', 'paper', bones=['clavL', 'armL', 'clavR', 'armR'], tone=.62, power=1, step=.0058); sh = [cap(q+A3((.012*i-.03, .004*i, -.030+.012*i)), q+A3((.012*i-.03, .004*i, -.030+.012*i))+A3((.62+.02*i, .55-.17*i, -.52+.10*i))*.10, .008, .006) for i in range(6)]; f.add(U(.004, ball(q+A3((-.005, .008, -.01)), .040), *sh).mir(), 700, 'trim', 'metal', bones=['clavL', 'armL', 'clavR', 'armR'], power=1, step=.005, gloss=.8)
    f.add(ell((0, Y(1.372), .098*B.bk+.024), (.020, .024, .010)), 120, 'glow', 'none', rigid='chest', em=.55, step=.0035, gloss=.9)

@wear('paladin', pal('#f1ebdc', '#5a8cc2', '#e2b85e', metal='#e9e7e2'))
def paladin(f):
    """白と金の鎧。左肩に紙の翼、背に栞の光輪"""
    B = f.B; Y = f.Y; f.neck(); f.pants(off=.008, tone=.36); f.greave(); f.top('sub', off=.012, sl=1.0, soff=.009, tris=1900, tone=.44); f.breast(ridge=.014); f.pauldron(.092, 1, side=-1, up=.014); f.pauldron(.080, 0, side=1, up=.010); f.gloves(.72, slot='metal', surf='metal', tone=.46); f.vambrace(); f.robe(1.05, .30, (.142, .112), (.262, .235), wave=8, amp=.045, front=.105, tris=2200, hw=.024); f.belt(1.055, .030, .024, slot='sub'); f.panel(0, .045, 1.04, .62, (.140, .110), (.200, .176), 'sub', trim='trim', wave=0, w1=.058)
    f.collar(1.385, .055, (.092, .086), (.100, .094), 'metal', open=0, surf='metal', gloss=.85, tris=600)
    q = B.J['armL'] + A3((-.005, .040, -.02)); W = [feather(q+A3((.004*i, -.010*i, -.012*i)), (.80-.05*i, .62-.27*i, -.42-.05*i), (0, 1, 0), .34-.030*i, .034-.002*i, .20) for i in range(5)]; f.add(U(.002, *W), 1700, 'metal', 'paper', bones=['clavL', 'armL'], power=1, tone=.54, step=.0058); f.add(U(.006, ell(q+A3((.02, 0, -.015)), (.050, .040, .050))), 260, 'trim', 'metal', bones=['clavL', 'armL'], power=1, gloss=.85)
    c = A3((0, Y(1.42), -.185)); ray = [box(c+A3((np.cos(a)*.170, np.sin(a)*.170, 0)), (.030 if i % 2 else .046, .0075, .003), .002, rotm((0, 0, 1), np.degrees(a))) for i, a in enumerate(np.linspace(0, 6.2832, 17)[:-1])]; f.add(U(.002, torus(c, .118, .0065, (0, 0, 1)), torus(c, .138, .0035, (0, 0, 1)), *ray, cap((0, Y(1.33), -.11), c+A3((0, -.118, 0)), .008)), 2200, 'trim', 'metal', rigid='chest', gloss=.9, step=.0042)

@wear('ninja', pal('#2e3556', '#9a3541', '#c8b485'))
def ninja(f):
    """打ち合わせの上衣と、長くなびく二本の襟巻き"""
    B = f.B; Y = f.Y; b = B.bk; f.neck(); f.pants('main', off=.018, bag=.018, y0=.30, tone=.42); f.leg_wrap = None; f.add(f.leg(.010, .06, .40), 1000, 'sub', bones=LEGS, tone=.34); f.shoes(tone=.30)
    for y in (.13, .19, .25, .31): f.add(f.leg(.014, y, y+.016), 200, 'trim', bones=['shinL', 'shinR'], tone=.46)
    f.top(off=.014, sl=.62, soff=.016, flare=.012, tris=2600); f.gloves(.60, cuff=.004, tone=.30); f.vambrace(.62, .92, .013, slot='sub', trim='trim', surf='leather', gloss=.4, tone=.42)
    for sx, t, sl_ in ((1, .021, 'trim'), (-1, .026, 'trim')):
        c = A3((sx*.028, Y(1.24), 0)); R = rotm((0, 0, 1), sx*23); f.add(I(.003, f.torso(t, 1.02, 1.415), S(lambda p, c=c, R=R: np.maximum(np.abs(((p-c) @ R)[:, 0]) - .012, -p[:, 2]))), 420, sl_, bones=TOR, gloss=.2)
    f.robe(1.05, .83, (.144, .114), (.192, .164), wave=5, amp=.05, tris=1200, hem='trim', hw=.012); f.belt(1.055, .027, .040, slot='sub', buckle=False); f.add(U(.004, tube([(-.05, Y(1.05), .125*b), (-.075, Y(.93), .165*b), (-.080, Y(.80), .185*b)], [.020, .026, .030], .25, (0, .2, 1)), tube([(-.035, Y(1.05), .127*b), (-.035, Y(.95), .160*b), (-.03, Y(.86), .180*b)], [.018, .024, .026], .25, (0, .2, 1))), 500, 'sub', skirt=1, bones=['hips'])
    f.add(U(.014, torus((0, Y(1.425), -.014), .072, .030, (0, 1, .16), 1.05), torus((0, Y(1.455), -.006), .068, .024, (0, 1, .25), 1.05)), 1000, 'sub', bones=['chest', 'neck'], tone=.55)
    for sx in (-1, 1): s_strip(f, sx)
def s_strip(f, sx, slot='sub', L=1.25, w=.045, x=.055, z=-.10):          # 長い布(外套の骨で揺れる)
    B = f.B; nu, nv = 3, 16; v = []; W = np.zeros(((nu+1)*(nv+1), len(BONES))); n = 'cpL' if sx > 0 else 'cpR'
    for j in range(nv+1):
        t = j/nv
        for i in range(nu+1):
            u = i/nu*2-1; v.append((sx*(x+.06*t)+u*w*(.7+.5*t), f.Y(1.44) - L*t*.86, z - .13*t + .012*np.cos(u*1.6)*t + .02*np.sin(t*5))); k = j*(nu+1)+i; q = t*3
            W[k, IX['chest']] = max(0, 1-q)
            for m in range(3): W[k, IX[n+str(m+1)]] = max(0, 1-abs(q-m-1)) if m < 2 else min(1, max(0, q-2))
    W /= np.maximum(W.sum(1, keepdims=True), 1e-6); f.sheets.append(dict(v=A3(v), nu=nu, nv=nv, W=W, slot=SL[slot], slot2=SL[slot], trim=0, th=.004))

@wear('sage', pal('#3b8078', '#efe2c4', '#bd8c3e', glow='#c9f7d0'))
def sage(f):
    """重ね着の長衣、斜めの掛け布、背の巻物筒"""
    B = f.B; Y = f.Y; b = B.bk; f.neck(); f.shoes(); f.hands(); f.top('sub', off=.012, sl=1.0, soff=.012, flare=.042, droop=.06, tris=2600); f.cuff(.90, 1.01, .017, slot='main', flare=.042, droop=.06, tris=520); f.robe(1.07, .10, (.134, .104), (.245, .225), slot='sub', wave=8, amp=.04, hem='trim'); f.robe(1.075, .34, (.142, .112), (.262, .235), slot='main', wave=8, amp=.05, front=.13, tris=2200); f.belt(1.065, .030, .044, slot='trim', buckle=False); f.add(U(.006, *[tube([(sx*.012, Y(1.05), .128*b), (sx*.030, Y(.90), .170*b), (sx*.036, Y(.70+.05*sx), .205*b)], [.009, .009, .012]) for sx in (-1, 1)]), 300, 'trim', skirt=1, bones=['hips'])
    c = A3((0, Y(1.24), 0)); R = rotm((0, 0, 1), 34); f.add(I(.006, f.torso(.026, 1.0, 1.42), S(lambda p: np.abs(((p-c) @ R)[:, 1]) - .055)), 1300, 'main', bones=TOR, tone=.56); f.add(I(.003, f.torso(.030, 1.0, 1.42), S(lambda p: np.abs(np.abs(((p-c) @ R)[:, 1]) - .052) - .005)), 700, 'trim', bones=TOR); f.collar(1.40, .045, slot='main', open=.02)
    a0, a1 = A3((-.13, Y(1.02), -.155*b)), A3((.15, Y(1.40), -.150*b)); f.add(U(.003, cyl(a0, a1, .040, .008), torus(a0*.93+a1*.07, .041, .006, a1-a0), torus(a0*.07+a1*.93, .041, .006, a1-a0), torus(a0*.5+a1*.5, .041, .005, a1-a0)), 700, 'leather', 'leather', rigid='chest', tone=.55, gloss=.4); f.add(U(.002, *[cyl(a1+A3(o), a1+A3(o)+(a1-a0)*.13, .013, .002) for o in ((.012, .008, .010), (-.014, .004, -.008), (.004, .012, -.016))]), 260, 'sub', 'paper', rigid='chest', tone=.56, step=.005)

@wear('rune_knight', pal('#2f4058', '#7a2f40', '#c9ced8', metal='#6d7788', glow='#62ecff'))
def rune_knight(f):
    """左右非対称。左腕だけ大きな籠手、光る符の筋"""
    B = f.B; Y = f.Y; b = B.bk; f.neck(); f.pants(off=.008, tone=.30); f.greave(slot='metal', trim='trim'); f.top('main', off=.012, sl=1.0, soff=.009, tris=2200, tone=.42); f.breast(slot='metal', trim='trim', y0=1.13); f.gloves(.70, tone=.30)
    f.pauldron(.112, 3, side=1, up=.020, glow=True); f.vambrace(.52, .98, .026, side=1, flare=.010); f.pauldron(.074, 0, side=-1); f.add(I(0, f.sleeve(.0305, .94, .010, t0=.58), S(lambda p: np.maximum(np.abs(p[:, 2]-.004-.010*np.sin(p[:, 0]*90)) - .0045, -p[:, 0]))), 300, 'glow', 'none', bones=['foreL'], em=.9, step=.0045)
    f.robe(1.05, .82, (.144, .114), (.190, .162), wave=0, tris=1000, hem='trim', hw=.014); fl = lambda t: f.skirt(1.045, .18, (.150, .120), (.285, .265), th=t, wave=7, amp=.05, pw=.8); m = S(lambda p: np.maximum(p[:, 0]+.03, -p[:, 2]*.0-9)); f.add(I(.004, fl(.007), m), 1500, 'sub', skirt=1, bones=['hips']); f.add(I(.003, fl(.011), m, slab(1, Y(.18)-.002, Y(.21))), 420, 'trim', skirt=1, bones=['hips']); f.belt(1.055, .030, .022); f.belt(.995, .036, .012, tilt=11, buckle=False, pouch=((60, .8),))
    g = lambda x0, y0, x1, y1: S(lambda p: np.maximum((lambda q, a, d: np.linalg.norm(q-a-np.clip(((q-a) @ d)/float(d @ d), 0, 1)[:, None]*d, axis=1))(p[:, :2], A3((x0, Y(y0))), A3((x1-x0, Y(y1-y0)))) - .0042, -p[:, 2])); base = U(.05, B.torso.off(.026), ell((0, Y(1.26), .035*b), (.112*b+.026, .12*B.h, .082*b+.036))).off(.0045); f.add(I(0, base, U(0, g(0, 1.17, 0, 1.31), g(0, 1.31, .055, 1.27), g(0, 1.31, -.055, 1.27), g(0, 1.24, .045, 1.20), g(0, 1.24, -.045, 1.20))), 600, 'glow', 'none', bones=['chest', 'spine'], em=.9, step=.0042)

# ================= 住人 =================
@wear('villager', pal('#7d6a4a', '#e8dcc2', '#a8743c'), 'A', .55)
def villager(f):
    f.neck(); f.hands(); f.arms(.45); f.pants('leather', off=.012, bag=.014, tone=.46); f.boots(.34, sole=False); f.top('sub', off=.012, sl=.66, soff=.016, puff=.004, y0=.96, tris=2600, tone=.52); f.cuff(.60, .68, .022, 'sub', tone=.58); f.top('main', off=.019, y0=.99, sl=0, tris=1700); f.belt(1.03, .026, .016, pouch=((62, .9),)); f.buttons((0,), (1.10, 1.17, 1.24, 1.31), .019, .008)
    f.add(U(.01, torus((0, f.Y(1.418), -.012), .070, .020, (0, 1, .2), 1.05), ell((0, f.Y(1.385), .072), (.028, .030, .016))), 420, 'trim', bones=['chest', 'neck'])
@wear('dress', pal('#a4604f', '#efe6d2', '#d9b26a'), 'B', .6)
def dress(f):
    f.neck(); f.hands(); f.shoes(); f.top('sub', off=.012, sl=.52, soff=.018, puff=.018, tris=2500, tone=.52); f.cuff(.47, .53, .024, 'main'); f.arms(.40); f.top('main', off=.017, y0=1.03, y1=1.33, sl=0, tris=1700); f.robe(1.08, .16, (.128, .100), (.275, .250), wave=11, amp=.055, tris=2400, hem='trim', hw=.018); f.panel(0, .085, 1.07, .34, (.128, .100), (.248, .225), 'sub', wave=11, amp=.055, w1=.135, off=.013); f.belt(1.075, .022, .014, slot='trim', buckle=False); f.buttons((0,), (1.12, 1.18, 1.24), .018, .007)
@wear('elder', pal('#6d6a5a', '#b9a988', '#8a5a3c'), 'AB', .55)
def elder(f):
    f.neck(); f.hands(); f.shoes(); f.top(off=.018, sl=.98, soff=.016, flare=.022, droop=.03); f.robe(1.08, .09, (.142, .114), (.235, .215), wave=6, amp=.035, tris=2000); f.belt(1.04, .030, .014, slot='trim', buckle=False); f.capelet(1.43, 1.10, r1=(.262, .185), slot='sub', wave=6, amp=.06, trim='trim'); f.add(torus((0, f.Y(1.42), -.012), .074, .024, (0, 1, .2), 1.08), 420, 'sub', bones=['chest', 'neck'], tone=.55)
@wear('merchant', pal('#5a6e86', '#c9b48e', '#caa04e'), 'AB', .6)
def merchant(f):
    f.neck(); f.hands(); f.pants('leather', tone=.40); f.boots(.42); f.top(off=.018, sl=.97, soff=.015, flare=.012); f.cuff(.80, .98, .022, 'sub', flare=.012, tone=.54); f.robe(1.07, .46, (.142, .114), (.235, .205), wave=6, amp=.04, front=.05, tris=1700); f.fur(1.405, .092, .030, 'sub', tone=.52, tris=1100); f.belt(1.055, .030, .018, pouch=((55, 1.05), (-60, 1.05))); f.buttons((-.03, .03), (1.14, 1.21, 1.28), .019, .009)
@wear('guard', pal('#3f5f96', '#7d8794', '#d9b768'), 'A', .6)
def guard(f):
    f.neck(); f.pants(tone=.40); f.boots(.46); f.top('metal', off=.014, sl=.62, soff=.014, surf='scale', gloss=.6, tone=.42, tris=2600); f.gloves(.60); f.vambrace(.64, .92, .014, trim=None); f.robe(1.04, .72, (.144, .114), (.200, .170), slot='metal', wave=8, amp=.04, hem=None, tris=1000, surf='scale', tone=.40); f.bib(.105, 1.0, 1.39, .021, 'main'); f.bib(.105, 1.0, 1.39, .021, 'main', side=-1); f.panel(0, .085, 1.05, .60, (.144, .114), (.215, .186), 'main', trim='trim', w1=.10); f.panel(0, .085, 1.05, .60, (.144, .114), (.215, .186), 'main', side=-1, trim='trim', w1=.10); f.belt(1.05, .030, .022); f.pauldron(.078, 0, side=0, trim=None)
    f.add(I(.003, f.B.torso.off(.028), S(lambda p: np.maximum(np.abs(np.sqrt(p[:, 0]**2+(p[:, 1]-f.Y(1.25))**2)-.030)-.006, -p[:, 2]))), 220, 'trim', bones=['chest', 'spine'], step=.005)
@wear('smith', pal('#8a5a3c', '#cfc2a8', '#a9803e'), 'C', .6)
def smith(f):
    f.neck(); f.arms(.10); f.pants('sub', off=.014, bag=.016, tone=.36); f.boots(.38, tone=.36); f.top('sub', off=.012, sl=.20, soff=.014, tris=2200, tone=.50); f.gloves(.62, tone=.34); f.bib(.125, .98, 1.33, .024, 'main', surf='leather', gloss=.3); f.panel(0, .150, 1.06, .46, (.146, .118), (.196, .180), 'main', w1=.165, wave=0, off=.012); f.belt(1.05, .034, .020, pouch=((66, 1.1), (-66, .9)))
    for sx in (-1, 1): f.add(I(.003, f.torso(.026, 1.2, 1.44), S(lambda p, sx=sx: np.abs(p[:, 0]*sx - .085*f.B.bk) - .014)), 320, 'leather', 'leather', bones=TOR, tone=.46)
@wear('king', pal('#7c3140', '#efe8da', '#e2ba62'), 'A', .75)
def king(f):
    f.neck(); f.hands(); f.shoes('trim'); f.top(off=.018, sl=.98, soff=.014, flare=.030, droop=.04); f.cuff(.86, .99, .022, 'sub', surf='fur', flare=.030, droop=.04, tone=.54); f.robe(1.08, .07, (.142, .114), (.255, .240), wave=8, amp=.045, tris=2400); f.panel(0, .05, 1.07, .12, (.142, .114), (.250, .234), 'trim', w1=.07, wave=8, amp=.045); f.bib(.045, 1.0, 1.39, .023, 'trim'); f.belt(1.06, .030, .024, slot='trim'); f.cape(1.39, .05, .19, .42, slot='main', slot2='sub', trim=.05, z0=-.13); f.fur(1.395, .125, .044, 'sub', tone=.56)
@wear('scholar', pal('#5b5470', '#ddd2b8', '#b98e4a'), 'AB', .6)
def scholar(f):
    f.neck(); f.hands(); f.pants('leather', tone=.38); f.shoes(); f.top(off=.016, sl=.98, soff=.014, flare=.018); f.cuff(.90, .99, .020, 'sub', flare=.018); f.robe(1.08, .20, (.140, .112), (.240, .212), wave=7, amp=.04, front=.055, tris=2000); f.bib(.040, 1.0, 1.38, .020, 'sub'); f.capelet(1.42, 1.20, r1=(.230, .160), slot='main', wave=0, tone=.44); f.belt(1.05, .026, .014); f.add(U(.004, box((.165, f.Y(.95), .03), (.020, .062, .048), .005), box((.169, f.Y(.95), .03), (.020, .056, .042), .004)), 220, 'trim', 'leather', rigid='hips', tone=.44)
@wear('elf', pal('#5c8a56', '#e9e4cc', '#c9a85a'), 'AB', .65)
def elf(f):
    """木の葉を重ねたような上着"""
    f.neck(); f.hands(); f.pants('sub', off=.006, bag=.002, tone=.44); f.boots(.50, tone=.50); f.top('sub', off=.010, sl=.97, soff=.009, flare=.014, tris=2400); f.cuff(.72, .97, .016, 'main', flare=.014); f.top('main', off=.018, y0=1.0, sl=0, tris=1700)
    for i, (y1, r, n, ph) in enumerate(((.60, (.225, .195), 6, 0), (.74, (.205, .176), 6, 3.14), (.88, (.182, .154), 6, 0))): k = dict(th=.006); f.add(I(.004, f.skirt(1.07, y1, (.140+.004*i, .112+.004*i), r, **k), S(lambda p, y1=y1, n=n, ph=ph: (f.Y(y1)+.11*np.abs(np.sin((np.arctan2(p[:, 0], p[:, 2])*n+ph)/2))**1.5 - p[:, 1])*.8)), 1100, 'main', skirt=1, bones=['hips'], tone=.40+.07*i)
    f.belt(1.065, .028, .016, slot='trim', buckle=False); f.capelet(1.42, 1.27, r1=(.205, .145), slot='main', wave=7, amp=.09, tone=.56)
# ================= 主要人物 =================
@wear('lila', pal('#f3eee4', '#b79adf', '#d9c08a', leather='#d8cbb8', glow='#e6d2ff'), 'B', 1.0)
def lila(f):
    """すその破れた頁のような白い服と、薄紫の大きな結び帯"""
    B = f.B; Y = f.Y; f.neck(); f.hands(); f.arms(.40); f.shoes('leather', tone=.52); f.legs(.06, .60); f.top('main', off=.011, sl=.62, soff=.014, flare=.050, tris=2800, y1=1.395); tear = lambda n, a, s0: (lambda p: a*(np.abs(((np.arctan2(p[:, 0], p[:, 2])*n/6.2832+s0) % 1)-.5)*1.3 + np.abs(((np.arctan2(p[:, 0], p[:, 2])*n*2.37/6.2832+s0*3) % 1)-.5)*.7))
    for i, (y0, y1, r, sl_, tn) in enumerate(((1.085, .36, (.262, .240), 'main', .46), (1.09, .50, (.245, .222), 'main', .50), (1.095, .66, (.222, .200), 'main', .54))): t = tear(13+i*4, .085, .3*i); f.add(I(.003, f.skirt(y0, y1, (.126+.003*i, .098+.003*i), r, th=.005, wave=9, amp=.05, ph=i*1.1), S(lambda p, t=t, y1=y1: (Y(y1)+t(p)-p[:, 1])*.75)), 2000, sl_, 'paper', skirt=1, bones=['hips'], tone=tn, step=.0062)
    f.belt(1.095, .020, .030, slot='sub', buckle=False); f.collar(1.392, .030, (.066, .064), (.072, .070), 'sub', open=.012, tris=420); c = A3((0, Y(1.10), -.108*B.bk-.015))
    f.add(U(.006, ball(c, .022), *[tube([c, c+A3((sx*.055, .045, -.018)), c+A3((sx*.125, .030, -.030)), c+A3((sx*.090, -.012, -.030)), c], [.012, .024, .020, .022, .012], .3, A3((0, .3, 1))) for sx in (-1, 1)]), 700, 'sub', bones=['spine', 'chest'], tone=.52)
    for sx in (-1, 1): f.add(tube([c, c+A3((sx*.040, -.10, -.050)), c+A3((sx*.070, -.28, -.090)), c+A3((sx*.085, -.44, -.105))], [.013, .024, .030, .026], .22, A3((0, .3, 1))), 300, 'sub', skirt=1, bones=['hips'], tone=.50)
    f.capelet(1.41, 1.265, r1=(.190, .135), slot='sub', wave=12, amp=.07, trim=None, tone=.52); f.add(U(.004, *[ell((.0, Y(1.375), .080), (.009, .016, .008), rotm((0, 0, 1), a)).mv(A3((np.sin(np.radians(a))*-.013, np.cos(np.radians(a))*.013, .006))) for a in (45, 135, 225, 315)], ball((0, Y(1.375), .088), .006)), 260, 'glow', 'none', rigid='chest', em=.10, step=.0028)
@wear('bartolo', pal('#7a5638', '#3a3d47', '#a98a50', metal='#8c867c', leather='#5a4030'), 'C', .95)
def bartolo(f):
    """使い込んだ鎧に毛皮の肩掛け。紋章は削り取ってある"""
    B = f.B; Y = f.Y; f.neck(); f.pants(off=.010, tone=.46); f.greave(trim=None); f.boots(.12, cuff=0); f.top('sub', off=.014, sl=1.0, soff=.012, tris=2200, tone=.46); f.breast(off=.030, trim='leather', tone=.46); f.gloves(.66, tone=.40); f.vambrace(.60, .94, .018, trim='leather'); f.pauldron(.098, 2, trim='leather', up=.012, tone=.46); f.robe(1.05, .72, (.146, .118), (.205, .180), slot='main', wave=7, amp=.05, tris=1400, hem=None, tone=.46); f.tasset(5, 1.05, .87, (.156, .126), (.186, .160), trim=None, tone=.42)
    f.belt(1.055, .036, .028, pouch=((60, 1.15), (-62, 1.0), (100, .9))); f.fur(1.415, .115, .050, 'main', tone=.60, dy=.10, tris=2400); f.cape(1.40, .52, .20, .33, slot='main', slot2='sub', trim=0, z0=-.150, scallop=.05, off=.02)
    f.add(I(.002, U(.05, B.torso.off(.030), ell((0, Y(1.26), .035*B.bk), (.112*B.bk+.030, .12*B.h, .082*B.bk+.040))).off(.002), S(lambda p: np.maximum(np.abs(np.sqrt((p[:, 0]-.03)**2+(p[:, 1]-Y(1.27))**2)-.026)-.0025-.002*np.sin(np.arctan2(p[:, 0]-.03, p[:, 1]-Y(1.27))*9), -p[:, 2]))), 300, 'leather', 'metal', bones=['chest', 'spine'], tone=.30, step=.0045)
@wear('nerine', pal('#d06a7c', '#f3ecdc', '#c9a85a', leather='#7c5a48', glow='#ffc0cf'), 'B', .95)
def nerine(f):
    """反り返る花びらを重ねた短衣、長い手袋、花弁の片外套"""
    B = f.B; Y = f.Y; f.neck(); f.pants('sub', off=.005, bag=0, tone=.42); f.boots(.60, tone=.52); f.top('sub', off=.010, sl=.40, soff=.010, puff=.012, tris=2400); f.gloves(.46, slot='sub', surf='cloth', tone=.52, cuff=.006); f.top('main', off=.017, y0=1.02, y1=1.33, sl=0, tris=1700); f.bib(.007, 1.04, 1.32, .023, 'trim'); f.belt(1.08, .026, .013, slot='trim', buckle=False)
    for i, (y1, r, w) in enumerate(((.66, (.250, .225), .46), (.76, (.225, .200), .5), (.88, (.196, .170), .54))): f.add(I(.004, f.skirt(1.085, y1, (.128+.004*i, .100+.004*i), r, th=.0055, pw=1.5), S(lambda p, y1=y1, i=i: (Y(y1)+.15*np.abs(np.sin((np.arctan2(p[:, 0], p[:, 2])*6+3.14*i)/2))**1.3 - p[:, 1])*.75)), 1300, 'main' if i != 1 else 'sub', skirt=1, bones=['hips'], tone=w)
    q = B.J['armL']; f.pauldron(.066, 0, slot='trim', trim=None, side=1, surf='metal', tris=360); f.cape(1.375, .70, .12, .22, slot='main', slot2='sub', trim=.014, z0=-.105, nu=10, nv=9, scallop=.08); f.add(U(.003, *[feather((0, Y(1.36), .083), (np.sin(a), np.cos(a), .25), (0, 0, 1), .050, .009, .5) for a in np.linspace(-2.0, 2.0, 6)], ball((0, Y(1.36), .090), .007)), 420, 'glow', 'none', rigid='chest', em=.05, step=.003)
    a0, a1 = A3((-.10, Y(1.06), -.125)), A3((.07, Y(1.42), -.150)); f.add(U(.003, cap(a0, a1, .034, .042), torus(a1, .043, .006, a1-a0), torus(a0*.5+a1*.5, .040, .004, a1-a0)), 420, 'leather', 'leather', rigid='chest', gloss=.4); f.add(U(0, *[U(.001, cap(a1+A3(o), a1+A3(o)+(a1-a0)*.16, .0028), box(a1+A3(o)+(a1-a0)*.20, (.011, .026, .0016), .001)) for o in ((.015, 0, .008), (-.012, .004, .010), (.004, .010, -.014), (.02, .004, -.012))]), 420, 'main', 'paper', rigid='chest', step=.004, tone=.6)
@wear('sion', pal('#26242f', '#8f8a9c', '#c9c4d4', metal='#7f8494', glow='#f4efe2', leather='#2a2630'), 'A', 1.0)
def sion(f):
    """墨に染まった銀の鎧。右半身は文字にほどけて白く光る"""
    B = f.B; Y = f.Y; b = B.bk; f.neck(); f.pants(off=.008, slot='main', tone=.5); f.greave(trim='trim', tone=.42); f.top('main', off=.012, sl=1.0, soff=.009, tris=2200, tone=.46); f.breast(tone=.40); f.gloves(.70, slot='metal', surf='metal', tone=.40); f.vambrace(tone=.40); f.pauldron(.104, 3, up=.020, spike=.10, tone=.40, side=1); f.pauldron(.080, 1, up=.012, tone=.36, side=-1)
    tear = lambda p: .16*np.abs(((p[:, 0]*7.3+p[:, 2]*3.1) % 1)-.5)+.09*np.abs(((p[:, 0]*19.1-p[:, 2]*7) % 1)-.5); f.add(I(.003, f.skirt(1.05, .16, (.146, .118), (.285, .275), th=.006, wave=7, amp=.06), S(lambda p: (Y(.16)+tear(p)-p[:, 1])*.6), S(lambda p: np.minimum(-p[:, 2]*1.0-9, 9)*0+np.where(p[:, 2] > 0, .085*np.clip((Y(1.05)-p[:, 1])/.5, 0, 1) + .012 - np.abs(p[:, 0]), -1))), 2400, 'main', skirt=1, bones=['hips'], tone=.54); f.tasset(5, 1.05, .86, (.152, .122), (.180, .152), tone=.38); f.belt(1.055, .034, .020); f.cape(1.40, .06, .18, .44, slot='main', slot2='sub', trim=0, z0=-.14, nv=18, nu=14, scallop=.16, off=.01); f.collar(1.385, .085, (.092, .088), (.118, .110), 'metal', open=.030, surf='metal', gloss=.85, back=.3, tone=.40)
    g = _glyph_strip(f); f.add(g, 1500, 'glow', 'none', bones=['chest', 'spine', 'neck', 'clavR', 'armR', 'foreR'], em=.85, step=.0046)
def _glyph_strip(f):   # 右腕から胸へ走る、文字のような光る裂け目
    B = f.B; base = U(.03, B.torso.off(.041), f.sleeve(.0165, 1.0)); r = np.random.default_rng(9); seg = []
    for i in range(46):
        t = r.uniform(0, 1); c = B.J['armR']*(1-t)+B.J['handR']*t if i < 26 else A3((-r.uniform(.02, .13), f.Y(r.uniform(1.12, 1.36)), .10)); a = r.uniform(0, 6.28); L = r.uniform(.008, .026); d = A3((np.cos(a)*L, np.sin(a)*L, r.uniform(-.02, .02))); seg.append((c + A3((r.uniform(-.02, .02), r.uniform(-.03, .03), r.uniform(-.03, .05))), d))
    def lines(p):
        m = np.full(len(p), 9., F)
        for c, d in seg: v = p-c; h = np.clip((v @ d)/float(d @ d), -1, 1); w = v-h[:, None]*d; m = np.minimum(m, np.sqrt(w[:, 0]**2+w[:, 1]**2+(w[:, 2]*.35)**2)-.0042)
        return m
    return I(0, base, S(lines))
@wear('heath', pal('#7d5f86', '#4a4048', '#b0834a', metal='#7c6a5c', leather='#4a3a30', glow='#d9b0ff'), 'C', .95)
def heath(f):
    """錆びた全身鎧。ヒースの花がまとわりついた古い外套"""
    f.neck(); f.pants(off=.012, tone=.40); f.greave(tone=.46); f.top('sub', off=.016, sl=1.0, soff=.014, tris=2000); f.breast(off=.034, ridge=.020, tone=.46); f.gloves(.66, slot='metal', surf='metal', tone=.40); f.vambrace(.52, .96, .022, tone=.44); f.pauldron(.120, 4, up=.022, tone=.46); f.robe(1.05, .50, (.150, .122), (.245, .220), slot='main', wave=6, amp=.06, tris=1700, tone=.40, hem='trim'); f.tasset(5, 1.05, .80, (.160, .130), (.200, .172), tone=.44); f.belt(1.055, .040, .030); f.collar(1.385, .10, (.098, .092), (.120, .112), 'metal', open=0, surf='metal', gloss=.7, tone=.44); f.cape(1.41, .06, .20, .44, slot='main', slot2='sub', trim=.03, z0=-.16, nv=16, scallop=.10, off=.02)
    r = np.random.default_rng(3); q = [ball((sx*(.13+r.uniform(0, .10)), f.Y(1.42)+r.uniform(-.02, .05), r.uniform(-.13, .06)), r.uniform(.008, .015)) for sx in (-1, 1) for _ in range(26)]; f.add(U(.002, *q), 1500, 'glow', 'none', bones=['chest', 'clavL', 'clavR'], em=.06, step=.005, tone=.46)
@wear('laurel', pal('#40584a', '#d9d2b4', '#c2a04e', metal='#a99a62', leather='#4b3b2a', glow='#b6ffb0'), 'A', 1.0)
def laurel(f):
    """樹皮と根に食われていく王の長衣"""
    B = f.B; Y = f.Y; f.neck(); f.hands(); f.shoes(); f.top(off=.016, sl=.98, soff=.014, flare=.055, droop=.08, tris=2800); f.cuff(.90, .99, .020, flare=.055, droop=.08); f.robe(1.08, .03, (.140, .112), (.300, .290), wave=9, amp=.07, tris=2800, front=.10); f.robe(1.07, .10, (.130, .102), (.225, .205), slot='sub', wave=6, amp=.03, tris=1200, hem='trim'); f.bib(.055, .98, 1.38, .022, 'sub', trim='trim'); f.belt(1.065, .030, .020, slot='trim'); f.cape(1.40, .03, .20, .48, slot='main', slot2='leather', trim=.03, z0=-.13, scallop=.10); f.collar(1.39, .13, (.086, .082), (.150, .130), 'main', open=.07, back=.4)
    r = np.random.default_rng(12); V = []; q = B.J['armL']
    for i in range(7): a = r.uniform(-.9, .9); V.append(tube([q+A3((-.06, .02, -.05+.03*i-.05)), q+A3((.02+.02*i, .07+.02*(i % 3), -.06+.02*i)), q+A3((.08, .15+.03*(i % 4), -.10+.03*i)), q+A3((.10+.03*(i % 2), .23+.035*(i % 3), -.12+.04*i))], [.022, .016, .010, .003]))
    f.add(U(.012, *V).mir(), 1700, 'leather', 'wood', bones=['clavL', 'armL', 'clavR', 'armR'], tone=.52, power=1, step=.0065); w = [tube([B.J['handL']+A3((.02*np.cos(i), -.01, .02*np.sin(i))), B.J['foreL']+A3((.035*np.cos(i+1), 0, .035*np.sin(i+1))), B.J['armL']+A3((.05*np.cos(i+2), 0, .05*np.sin(i+2)))], [.006, .010, .012]) for i in np.linspace(0, 6.28, 6)[:-1]]; f.add(U(.006, *w).mir(), 1200, 'leather', 'wood', bones=['foreL', 'armL', 'foreR', 'armR'], tone=.46)
