"""人型の魔物の造形。python folkmon.py [名前…] で一つずつ作り直せる(結果は __pycache__/folkmon に置く)
骨の並びは人(body.BONES)の47本のあとに、耳・尾・あご・まぶた・翼などを足したもの。動きは人と同じ仕組み(HumanRig)がそのまま使える。
書き出し先は人物の部品棚 assets/models/people/<部品名>.bin と more.json(people.json と同じ作り)。共通の意匠は beasts.py の先頭を参照"""
import sys, os, json, time, pickle
import body as BD, figure2 as FG
from beasts import *
BN, BP = BD.BONES, BD.PAR
RAD = dict(hips=.13, spine=.125, chest=.14, neck=.055, head=.10, clav=.075, arm=.052, fore=.042, hand=.036, fing=.03, leg=.082, shin=.055, foot=.045, toe=.035)

class Mon:                               # 人型の骨格。左の手足だけ書けば右は鏡うつし
    def __init__(s, kind, hips, spine, chest, neck, head, H, clav, arm, la, lf, leg, shin, foot, toe, ad=43, az=0., q=1.0, bk=1.0, rad=None):
        s.kind, s.q = kind, q; V = lambda *v: A3(v); a = np.radians(ad); s.ad = nz((np.cos(a), -np.sin(a), az)); S0 = A3(arm); E = S0+s.ad*la+V(0, 0, -.006*q); W = E+s.ad*lf+V(0, 0, .016*q); s.la, s.lf = la, lf; J = dict(hips=hips, spine=spine, chest=chest, neck=neck, head=head, clavL=clav, armL=S0, foreL=E, handL=W, fingL=W+s.ad*.085*q, legL=leg, shinL=shin, footL=foot, toeL=toe)
        ly, x, z, cy, cz = leg[1], leg[0]*1.45, .10*bk, chest[1]+(neck[1]-chest[1])*.75, chest[2]; J.update(skF1=(0, ly, z), skF2=(0, ly*.73, z*1.3), skB1=(0, ly, -z), skB2=(0, ly*.73, -z*1.3), skL1=(x, ly, 0), skL2=(x*1.3, ly*.73, 0), cpL1=(.13*bk, cy, cz-.10*bk), cpL2=(.17*bk, cy*.75, cz-.16*bk), cpL3=(.20*bk, cy*.49, cz-.20*bk), cpM1=(0, cy, cz-.12*bk), cpM2=(0, cy*.75, cz-.19*bk), cpM3=(0, cy*.49, cz-.24*bk))
        s.H = H = A3(H); J.update(hrB1=H+V(0, .02, -.115), hrB2=H+V(0, -.14, -.135), hrB3=H+V(0, -.32, -.14), hrL1=H+V(.085, -.02, .035), hrL2=H+V(.095, -.14, .045))
        for b in list(J):
            if b[-1] == 'L' or (len(b) == 4 and b[2] == 'L'): J[b[:-1]+'R' if b[-1] == 'L' else b[:2]+'R'+b[3]] = M_(A3(J[b]))
        s.J = {b: A3(J[b]) for b in BN}; s.rad = {**RAD, **(rad or {})}; s.bk = bk; Z = A3((0, 0, 1)); N = nz(np.cross(s.ad, Z)); s.N = -N if N[0] > 0 else N; s.W = W; s.Z = Z; s.grip = s.P(.092, 0, .030); s.extra = []
    def P(s, al, z, nn): return s.W+s.ad*al*s.q+s.Z*z*s.q+s.N*nn*s.q           # 左手の座標: 腕の先へ, 前へ, 手のひらの側へ
    def tips(s):
        J = s.J; t = dict(hips=J['spine'], spine=J['chest'], chest=J['neck'], neck=J['head'], head=s.H+[0, .05, 0]); L = dict(clav='arm', arm='fore', fore='hand', hand='fing', leg='shin', shin='foot', foot='toe')
        for k, v in L.items():
            for d in 'LR': t[k+d] = J[v+d]
        t['fingL'] = J['fingL']+s.ad*.08*s.q; t['fingR'] = M_(t['fingL']); t['toeL'] = J['toeL']+[0, 0, .05*s.q]; t['toeR'] = M_(t['toeL']); return t
    def add(s, *a, **k): s.extra.append((a, k)); return s                       # 足す骨: ('bone'|'pair'|'chain', …)
    def start(s, name, size=1.0, pal=None, **meta):                             # この骨格で造形をはじめる
        b = Bst(name, size, pal, **meta); t = s.tips()
        for n in BN: k = n[:-1] if n[-1] in 'LR' else n; r = s.rad.get(k, .05)*(s.bk if k in ('hips', 'spine', 'chest') else 1); b.bone(n, BP[n], s.J[n], t.get(n), r/size)
        for a, k in s.extra: getattr(b, a[0])(*a[1:], **k)
        b.M = s; return b
    def frame(s, side=-1):                                                       # 持ち物の座標 → 体。刃は +z、刃先は +y(weapons.py と同じ)
        m = A3([side, 1, 1]); d = nz(s.ad*m); p = s.N*m; p = nz(p-d*(p @ d)); w = np.cross(d, p) if side < 0 else np.cross(p, d); return s.grip*m, np.stack([np.cross(d, w), d, w], 1)
    def held(s, f, side=-1): g, R = s.frame(side); return S(lambda p: f((p-g) @ R))
    def hold(s, p, side=-1): g, R = s.frame(side); return g+R @ A3(p)
    def at(s, v): q = np.stack([np.abs(v[:, 0]), v[:, 1], v[:, 2]], 1)-s.J['armL']; return (q @ s.ad)/(s.la+s.lf)          # 腕にそった位置 0=肩 1=手首
def hand(M, n=3, th=1.0, L=1.0, claw=.030, wr=.030, pw=1.0):       # 大きな手(左)。指 n 本と親指 → (手, 爪)
    P = M.P; q = M.q; R = A3(np.stack([M.ad, M.Z, M.N], 1)); H = [box(P(.045, .002, .004), (.042*q, .042*q*pw, .019*q), .017*q, R), cap(M.W-M.ad*.01, P(.03, 0, 0), wr*q, .031*q)]; C = []; r = .0125*(4/n)**.7*th
    for i, z in enumerate(np.linspace(.031, -.030, n)*pw):
        l = L*(1-.12*abs(i-(n-1)*.42)/max(n-1, 1)*2); c = .85+.12*i; a = [P(.080, z, .002), P(.080+.040*l, z*1.16, .003+.012*c), P(.080+.064*l, z*1.24, .004+.034*c), P(.080+.066*l, z*1.26, .004+.056*c)]; H.append(pipe(a, [r*1.08*q, r*q, r*.92*q, r*.72*q])); C.append(([a[3]-nz(a[3]-a[2])*.006*q, a[3]+(nz(a[3]-a[2])*.7+M.ad*.0+M.N*.5)*claw*q], [r*.74*q, .0012*q], None, None, 2))
    t = [P(.020, .032*pw, .006), P(.052, .056*pw, .022), P(.078, .054*pw, .040)]; H.append(pipe(t, [r*1.28*q, r*1.1*q, r*.82*q])); C.append(([t[2], t[2]+nz(t[2]-t[1])*claw*.9*q], [r*.72*q, .0012*q], None, None, 2)); return U(.007*q, *H), pipes(C)
def foot(M, n=3, w=1.0, l=1.0, claw=.030, h=1.0):                  # はだしの大きな足(左) → (足, 爪)
    q = M.q; a, t = M.J['footL'], M.J['toeL']; x, z = t[0], t[2]; H = [ell(a+A3((0, -.012*q, -.018*q)), (.040*q*w, .046*q*h, .050*q)), pipe([a+A3((0, 0, .01*q)), (x, .042*q*h, z-.050*q*l), (x, .028*q*h, z)], [.038*q*w, .040*q*w, .036*q*w], .72, (0, 1, 0))]; C = []
    for i in range(n): o = (i-(n-1)/2)*.032*q*w*(3/n)**.6; r = .0200*q*w*(3/n)**.5*(1.12 if i == 0 else 1); e = (x+o*1.25, r*.85, z+.046*q*l*(1-.10*abs(i-(n-1)/2))); H.append(pipe([(x+o*.8, .030*q*h, z-.02*q), e], [r*1.05, r*.92])); C.append(([(e[0], e[1]*1.05, e[2]+r*.5), (e[0]+o*.12, .006*q, e[2]+r*.6+claw*q)], [r*.62, .0012*q], None, None, 2))
    return I(.004, U(.012*q, *H), slab(1, .001, 9)), pipes(C)
def hbb(M, lo, hi, side=-1): q = np.array([M.hold((x, y, z), side) for x in (lo[0], hi[0]) for y in (lo[1], hi[1]) for z in (lo[2], hi[2])]); return [tuple(q.min(0)-.02), tuple(q.max(0)+.02)]       # 持ち物の置かれる範囲(大きくはみ出すとき)
def lines(b, on, f, L, w, slot='leather', m=3):       # 刷られた文字の行: かすれた短い線。L: [(始まり, 高さ, 長さ, 太さ)]
    for x, y, l, k in L: b.stroke(on, [f(x, y), f(x+l*.5, y+.001), f(x+l, y)], [w*k*.7, w*k, w*k*.5], slot, m=m)
OUT2, KINDS = {}, {}
def mon(name, M):
    KINDS[M.kind] = M
    def d(fn): OUT2[name] = (fn, M.kind); return fn
    return d
ARM, LEGS, TOR = ['clav', 'arm', 'fore', 'hand', 'fing'], ['leg', 'shin', 'foot', 'toe'], ['hips', 'spine', 'chest', 'neck']

# ================= ゴブリン =================
def shift(H0, H1, k): H0, H1 = A3(H0), A3(H1); return (lambda p: H1+(A3(p)-H0)*k), (lambda s: s.mv(H1-H0).scl((k,)*3, H1)), (lambda v: H0+(v-H1)/k)      # 頭をまとめて動かす・大きくする: 点, 形, 逆
GH, GX, GI = shift((0, .905, .095), (0, .812, .105), 1.17)
GOB = Mon('gob', (0, .370, -.025), (0, .440, -.045), (0, .535, -.045), (0, .655, .015), (0, .700, .050), (0, .812, .105), (.030, .632, .0), (.112, .612, -.010), .158, .160, (.070, .348, -.012), (.104, .200, .024), (.098, .052, -.018), (.112, .020, .074), q=1.30, bk=.92, ad=50, az=.14, rad=dict(arm=.036, fore=.036, hand=.045, leg=.060, shin=.042, head=.14, neck=.05))
GOB.add('bone', 'jaw', 'head', GH((0, .866, .045)), GH((0, .835, .22)), .06); GOB.add('pair', 'eye', 'head', GH((.060, .930, .195))); GOB.add('pair', 'er1', 'head', GH((.118, .915, .050)), GH((.245, .945, .000)), .05); GOB.add('pair', 'er2', 'er1', GH((.245, .945, .000)), GH((.400, .900, -.075)), .04); GOB.add('bone', 'bag1', 'chest', (.0, .635, -.125), (0, .50, -.205), .10)
@mon('mon_goblin', GOB)
def goblin():
    """文字どろぼう。背の袋に、盗んだ文字がつまっている。指先は墨でまっ黒、頭には折り紙のかぶと"""
    M = GOB; b = M.start('goblin', .55, dict(main='#7f9152', sub='#d6c697', trim='#d9b45a', hair='#4a3d2c', skin='#a8574e', leather=INK, metal='#8f8f98', glow='#ffd86a')); LT = to('#7f9152', '#c7c088'); DK = to('#7f9152', INK); X, hp, hi = GX, GH, GI
    hd = U(.035, ell((0, .925, .070), (.132, .104, .122)), ell((.062, .878, .130), (.074, .050, .070)).mir(), ell((0, .955, .150), (.100, .032, .055), rotm((1, 0, 0), 14)), pipe([(0, .790, .018), (0, .850, .050)], [.050, .070])); nose = pipe([(0, .932, .185), (0, .922, .245), (0, .895, .298), (0, .855, .328)], [.027, .026, .028, .019]); nost = ell((.018, .884, .286), (.016, .012, .018)).mir(); hd = U(.012, hd, nose, nost)
    mouth = pipe([(-.112, .884, .115), (-.070, .853, .200), (0, .845, .228), (.070, .853, .200), (.112, .884, .115)], [.007, .018, .021, .018, .007]); low = S(lambda p: np.maximum(p[:, 1]-.852, .060-p[:, 2])); up = D(.007, D(.008, hd, mouth), low); up = D(.010, up, ell((.062, .925, .196), (.033, .022, .020), rotm((0, 0, 1), -16)).mir())
    def ft(v, n): v = hi(v); return np.clip(mix(1.04-.34*ss(.2, .95, n[:, 1])-.18*noise(v, 22, 3), .75*ss(-.05, -.7, n[:, 1])+.35*ss(.16, .24, v[:, 2])*ss(.93, .88, v[:, 1]), LT)*(1-.5*ss(.26, .325, v[:, 2])[:, None]*A3([.1, .55, .6])), .1, 2)
    b.add(X(up), 540, 'main', 'none', ['neck', 'head'], tint=ft, step=.0105, name='head', gloss=.25); jw = U(.014, pipe([(-.085, .858, .085), (-.060, .838, .165), (0, .828, .200), (.060, .838, .165), (.085, .858, .085)], [.020, .027, .030, .027, .020]), ell((0, .845, .110), (.070, .020, .070)), ell((0, .815, .205), (.022, .020, .020))); b.add(X(D(.004, jw, slab(1, .853, 2))), 150, 'main', 'none', rigid='jaw', tint=lambda v, n: ft(v, n)*.96, step=.0105, gloss=.25)
    b.add(X(ell((0, .862, .115), (.080, .030, .080))), 50, None, 'none', rigid='head', col='#1a0f16', step=.016, gloss=.5); b.add(X(pipe([(0, .856, .09), (0, .857, .15), (0, .851, .195)], [.026, .030, .014], .30, (0, 1, 0))), 36, 'skin', 'none', rigid='jaw', step=.012, gloss=.7)
    b.add(X(pipes([([(x, .846, z), (x*1.06, .846+h, z+.006)], [r, .0012], None, None, 2) for x, z, h, r in ((-.055, .190, .036, .0100), (.030, .216, .022, .008), (.062, .184, .026, .009))])), 42, None, 'bone', rigid='jaw', col=TOOTH, step=.007, gloss=.5); b.add(X(pipes([([(x, .862, z), (x*1.03, .862-h, z+.003)], [r, .0012], None, None, 2) for x, z, h, r in ((-.028, .214, .022, .009), (.048, .200, .026, .010))])), 28, None, 'bone', rigid='head', col=TOOTH, step=.007, gloss=.5)
    for sx in (-1, 1): d = nz((sx*.42, .10, .90)); k = 1 if sx > 0 else .90; b.eye('eyeL' if sx > 0 else 'eyeR', hp((sx*.0610, .9270, .1900)), .046*k, d, nz((sx*-.40, 1, 0)), ((1.0, INK, 0), (.86, 'glow', .30), (.38, INK, 0)), 10, .42, (1.0, .70), hi=False)
    b.add(X(pipes([([(.018, .955, .206), (.060, .972, .196), (.104, .972, .160)], [.010, .014, .004], .7, (0, .3, 1), 4)]).mir()), 60, 'hair', 'fur', rigid='head', tone=.40, step=.009)
    e = lambda k, z=0: pipe([(.105, .912, .055), (.185, .945, .030+z), (.290, .945, -.020+z), (.405, .895, -.078)], [.030*k, .054*k, .040*k, .003], .30, nz((-.15, -.25, 1))); b.add(X(D(.006, e(1), e(.68, .030)).mir()), 200, 'main', 'none', ['er1', 'er2'], step=.0105, gloss=.25, tint=lambda v, n: (lambda q: np.where((np.abs(X(e(.68, .030))(q)) < .004)[:, None], to('#7f9152', '#b9776a'), .92)*(1-.90*ss(.345, .415, q[:, 0])[:, None]))(np.abs(v)*[1, 1, 0]+v*[0, 0, 1]), power=3)
    # 折り紙のかぶと(読めない文字の刷られた紙)
    R = rotm((0, 0, 1), -9) @ rotm((1, 0, 0), -10); hc = A3((0, .962, .055)); ht = lambda x, y, z: hp(hc+R @ A3((x, y, z)))
    for f in (1, -1):
        P = np.zeros((4, 7, 3)); 
        for j in range(4):
            for i in range(7): u = i/3-1; t = j/3; P[3-j, i] = ht(u*(.190*(1-t)+.010*t), -.018+.205*t+.020*u*u*(1-t), f*((.128*(1-t)+.004)*(1-u*u)+.0012))
        b.sheet(P[::1] if f > 0 else P[:, ::-1], ['head']*28, 'sub', surf='paper', tone=.60, tone2=.42, th=.002, rim=False, name='hat' if f > 0 else 'hatb', tint=lambda u, t, V: 1.06-.20*ss(.15, 0, t)-.12*noise(V, 30, 2)); P = np.zeros((2, 7, 3))
        for j in range(2):
            for i in range(7): u = i/3-1; P[1-j, i] = ht(u*(.196-.050*j), -.024+.066*j+.020*u*u, f*(.128*(1-u*u)*(1-.32*j)+.004+.009*(1-u*u)))
        b.sheet(P if f > 0 else P[:, ::-1], ['head']*14, 'sub', surf='paper', tone=.66, tone2=.42, th=.002, rim=False, name='brim' if f > 0 else 'brimb', tint=lambda u, t, V: 1.08-.18*noise(V, 30, 5))
    lines(b, 'brim+', lambda x, y: ht(x, y, .13), [(-.135, .026, .030, .8), (-.090, .026, .075, 1), (-.004, .026, .036, 1), (.046, .026, .082, 1), (-.120, .006, .085, 1), (-.022, .006, .060, .8), (.052, .006, .045, 1)], .0042)
    # 体・手足
    tor = U(.035, pipe([(0, .350, -.018), (0, .420, -.018), (0, .520, -.034), (0, .605, -.018), (0, .670, .012)], [.086, .096, .096, .078, .048], .86, (0, .1, 1)), ell((0, .428, .030), (.094, .078, .078)), cap((.03, .634, -.010), (.106, .618, -.010), .038, .036).mir())
    al = pipe([M.J['armL']+A3((-.01, 0, 0)), M.J['armL']+M.ad*.070, M.J['foreL'], M.J['foreL']+M.ad*.080, M.J['handL']], [.040, .034, .029, .042, .034]); hn, cl = hand(M, 3, 1.05, 1.08, .032, .030); fo, fc = foot(M, 3, 1.15, 1.10, .020)
    lg = pipe([(.066, .358, -.010), (.094, .280, .012), (.104, .200, .028), (.102, .125, -.004), (.098, .064, -.018)], [.062, .056, .042, .043, .034]); bd = U(.022, tor, U(.010, al, hn).mir(), U(.014, lg, fo).mir())
    def tint(v, n):
        t = M.at(v); m = ss(.02, .07, v[:, 2])*ss(.60, .53, v[:, 1])*ss(.33, .39, v[:, 1])*ss(.10, .055, np.abs(v[:, 0]))*.75; k = np.clip(ss(.58, .78, t+.22*(noise(v*[1, .5, 1], 26, 2)-.5))*ss(.14, .20, np.abs(v[:, 0])) + ss(.085, .038, v[:, 1]+.05*(noise(v*[1, .3, 1], 30, 5)-.5)), 0, 1); return np.clip(mix(1.02-.30*ss(.2, .95, n[:, 1])-.18*noise(v, 20, 3), m, LT)*(1-k[:, None])+k[:, None]*DK, .06, 2)
    b.add(bd, 880, 'main', 'none', TOR+ARM+LEGS, tint=tint, step=.0105, name='body', gloss=.30); b.add(U(0, cl.mir(), fc.mir()), 100, 'trim', 'bone', ['hand', 'fing', 'toe'], tone=.60, step=.0075, gloss=.6, it=0)
    # 服: 本のページをはいだ腰まき、縄の帯、左肩のひも
    nu, nv = 12, 2; P = np.zeros((nv+1, nu+1, 3)); W = []
    for j in range(nv+1):
        for i in range(nu+1): a = 2*np.pi*i/nu; t = j/nv; q = 1+.12*np.cos(a*4+1)*t; rx, rz = (.100+.046*t)*q, (.098+.038*t)*q; jg = (.030*np.abs(np.sin(i*2.4))+.018*np.sin(i*5.1)) if j == nv else 0; P[j, i] = (np.sin(a)*rx, .392-.128*t+jg, -.004+np.cos(a)*rz); f = max(np.cos(a), 0)**2; W.append({'hips': 1-.75*t, 'skF1': .75*t*f, 'skB1': .75*t*max(-np.cos(a), 0)**2, 'skL1': .75*t*max(np.sin(a), 0)**2, 'skR1': .75*t*max(-np.sin(a), 0)**2})
    b.sheet(P, W, 'sub', surf='paper', tone=.52, tone2=.36, th=.004, name='skirt', rim=False, tint=lambda u, t, V: 1.04-.36*ss(.75, 1, t)-.16*noise(V, 34, 2))
    lines(b, 'skirt+', lambda x, y: A3((np.sin(x)*.14, y, np.cos(x)*.14)), [(-.75, .352, .42, 1), (-.24, .352, .30, 1), (.16, .352, .60, 1), (-.70, .330, .30, 1), (-.30, .330, .62, 1), (.42, .330, .36, 1), (-.62, .308, .5, 1)], .0044)
    b.add(torus((0, .396, -.004), .104, .013, (0, 1, .06)), 90, 'trim', 'cloth', ['hips', 'spine'], tone=.42, step=.012); b.add(pipe([(.058, .640, .046), (.012, .560, .070), (-.058, .480, .074), (-.100, .410, .020)], [.012]*4, .5, (0, .2, 1), 6), 50, 'hair', 'leather', ['spine', 'chest', 'hips'], tone=.62, step=.011)
    # 盗んだ文字の袋
    c = A3((.012, .545, -.180)); sack = U(.03, ell(c, (.106, .102, .082)), pipe([(0, .632, -.146), (-.010, .684, -.160), (-.030, .708, -.174)], [.042, .031, .046])); b.add(sack, 210, 'sub', 'cloth', rigid='bag1', tone=.44, step=.013, tint=lambda v, n: 1.0-.30*ss(.4, 1, n[:, 1])-.25*noise(v, 22, 4)); b.add(torus((-.006, .660, -.153), .035, .009, (-.1, 1, -.25)), 48, 'trim', 'cloth', rigid='bag1', tone=.42, step=.010)
    for i, (x, y, z, k, h, u, tl) in enumerate(((-.066, .755, -.176, 3, .092, (1, .22, .3), .2), (.022, .772, -.196, 7, .080, (1, -.30, -.2), -.1))): b.add(letter(k, (x, y, z), u, (tl, 1, .0), h, .0074), 84, 'glow', 'none', rigid='bag1', tone=.62, em=.30, step=.0075, ao=.3)
    # 曲がったペン先の短剣
    nib = lambda p: np.maximum(np.maximum(np.abs(p[:, 0])*1.0-.0055, np.abs(p[:, 1]-.030*np.clip((p[:, 2]-.05)/.20, 0, 1)**2)-np.interp(p[:, 2], [.045, .075, .130, .19, .262], [.016, .030, .034, .021, .0005])), np.maximum(.045-p[:, 2], p[:, 2]-.262))*.7
    b.add(M.held(D(.002, S(nib), cyl((-.03, .010, .125), (.03, .010, .125), .0085))), 120, 'metal', 'metal', rigid='handR', tone=.62, step=.0068, gloss=.9, tint=lambda v, n: 1-.90*ss(.165, .235, ((v-M.frame()[0]) @ M.frame()[1])[:, 2])); b.add(M.held(cap((0, 0, -.060), (0, 0, .055), .015, .013)), 36, 'hair', 'leather', rigid='handR', tone=.5, step=.010)
    b.pt('tip', 'handR', M.hold((0, .03, .26))); b.pt('base', 'handR', M.hold((0, 0, .05))); b.pt('head', 'head', hp((0, .93, .08))); b.pt('chest', 'chest', (0, .55, 0)); b.pt('center', 'chest', (0, .50, 0)); b.pt('mouth', 'head', hp((0, .86, .24))); return b

# ================= コボルト =================
KOB = Mon('kob', (0, .330, -.030), (0, .395, -.055), (0, .485, -.055), (0, .598, .000), (0, .640, .035), (0, .735, .070), (.026, .588, .0), (.096, .570, -.010), .136, .140, (.062, .310, -.015), (.092, .180, .024), (.086, .048, -.018), (.098, .018, .064), q=1.18, bk=.80, ad=50, az=.16, rad=dict(arm=.032, fore=.032, hand=.040, leg=.055, shin=.038, head=.12, neck=.05))
KOB.add('bone', 'jaw', 'head', (0, .706, .080), (0, .665, .24), .035); KOB.add('pair', 'eye', 'head', (.059, .786, .166)); KOB.add('pair', 'er1', 'head', (.078, .805, .010), (.150, .930, -.030), .07)
for i, (p, q) in enumerate((((0, .335, -.095), (0, .290, -.200)), ((0, .290, -.200), (0, .235, -.310)), ((0, .235, -.310), (0, .225, -.420)), ((0, .225, -.420), (0, .260, -.520)))): KOB.add('bone', f't{i+1}', 'hips' if i == 0 else f't{i}', p, q, .05)
@mon('mon_kobold', KOB)
def kobold():
    """坑道の小さな番人。長い鼻、大きな耳、ろうそくを立てた鉄かぶと。拾った眼鏡で、読めない地図を読もうとしている"""
    M = KOB; b = M.start('kobold', .5, dict(main='#96704a', sub='#d8c39c', trim='#e4d9bd', hair='#5d4632', skin='#c4867a', leather=INK, metal='#b08d4e', glow='#ffe2a0')); LT = to('#96704a', '#dcc6a0'); DK = to('#96704a', INK)
    sn = pipe([(0, .748, .040), (0, .742, .130), (0, .722, .205), (0, .700, .275)], [.100, .086, .052, .026], .94, (0, 1, .2)); hd = U(.03, ell((0, .762, .040), (.108, .098, .104)), sn, ell((.058, .725, .100), (.050, .042, .055)).mir(), pipe([(0, .600, .004), (0, .700, .030)], [.058, .074])); up = D(.006, hd, S(lambda p: np.maximum(p[:, 1]-(.690+.12*(p[:, 2]-.25)*0), .085-p[:, 2])))
    ft = lambda v, n: np.clip(mix(1.03-.30*ss(.2, .95, n[:, 1])-.20*noise(v, 24, 3), ss(.0, -.6, n[:, 1])*.8+ss(.745, .715, v[:, 1])*ss(.10, .16, v[:, 2])*.8, LT), .1, 2); b.add(up, 430, 'main', 'fur', ['neck', 'head'], tint=ft, step=.0095, name='head'); b.add(U(.01, pipe([(0, .688, .085), (0, .680, .160), (0, .680, .235)], [.046, .034, .018], .55, (0, 1, 0))), 90, 'sub', 'fur', rigid='jaw', tone=.5, step=.010)
    b.add(ell((0, .704, .288), (.022, .019, .018)), 44, 'leather', 'none', rigid='head', gloss=.95, step=.009); b.add(pipes([([(x, .694, .245), (x*1.05, .664, .250)], [.0085, .003], .6, (0, 0, 1), 2) for x in (-.0095, .0095)]), 24, None, 'bone', rigid='head', col=TOOTH, step=.0065, gloss=.5)
    for sx in (-1, 1): [b.card(np.stack([A3((sx*.030, .716, .235))+A3((sx*.105, y, -.02))*t for t in (0, 1)]), [.0022, .0006], (0, 1, .3), ['head']*2, 'leather', 'none', ridge=0) for y in (.020, -.022)]
    # 耳
    e = lambda k, z=0: ell((.146, .905, -.018+z), (.080*k, .098*k, .026*k), rotm((0, 0, 1), -34) @ rotm((0, 1, 0), 22)); ear = U(.02, e(1), cap((.070, .805, .012), (.115, .860, -.004), .030, .036)); b.add(D(.006, ear, e(.76, .020)).mir(), 260, 'main', 'fur', ['er1'], step=.0105, tint=lambda v, n: (lambda q: np.where(((e(.80, .020)(q)) < .004)[:, None], to('#96704a', '#cf948a'), .90)*(1-.85*ss(.955, 1.0, v[:, 1]+.02*noise(v, 40, 1))[:, None]))(np.stack([np.abs(v[:, 0]), v[:, 1], v[:, 2]], 1)))
    # 眼鏡(光るレンズ)
    for sx in (-1, 1): d = nz((sx*.38, .30, .88)); b.eye('eyeL' if sx > 0 else 'eyeR', (sx*.0590, .7860, .1660), .050, d, nz((sx*-.12, 1, 0)), ((1.0, 'metal', 0), (.82, 'glow', .26), (.34, INK, 0)), 12, .34, hi=True)
    b.add(pipe([(-.018, .796, .186), (0, .806, .190), (.018, .796, .186)], [.0055]*3), 24, 'metal', 'metal', rigid='head', gloss=.8, step=.007); b.add(pipe([(.102, .795, .148), (.116, .792, .070), (.102, .790, .000)], [.0055]*3).mir(), 40, 'metal', 'metal', rigid='head', gloss=.8, step=.0075)
    # 鉄かぶとと、ろうそく
    R = rotm((1, 0, 0), -9); hc = A3((0, .800, .035)); T = lambda s_: s_.rot(R, hc); b.add(T(U(.004, I(.004, ell(hc, (.106, .092, .108)), slab(1, .806, 9)), rev(hc, [(-.002, .128), (.004, .130), (.012, .126)], 1, 1.06))), 260, 'metal', 'metal', rigid='head', step=.0105, gloss=.75, tone=.52, name='pot', tint=lambda v, n: 1.05-.35*noise(v, 20, 4, 2)); cp = hc+R @ A3((0, .084, .038)); b.add(U(.006, cyl(cp-A3((0, .01, 0)), cp+A3((0, .036, .003)), .025), ell(cp+A3((.022, .012, .012)), (.010, .022, .010)), ell(cp, (.040, .009, .040))), 110, 'trim', 'none', rigid='head', tone=.44, step=.0085, gloss=.5); b.add(cap(cp+A3((0, .034, .003)), cp+A3((0, .054, .003)), .0030), 10, 'leather', 'none', rigid='head', step=.006)
    b.add(pipe([cp+A3((0, .050, .003)), cp+A3((0, .066, .004)), cp+A3((.002, .104, -.004))], [.005, .0145, .001]), 44, None, 'none', rigid='head', em=.55, step=.007, ao=0, col='#ff9a3c'); b.stroke('pot', [hc+R @ A3((x, .06, .08)) for x in (-.05, -.02)], .005, 'leather', m=2); b.stroke('pot', [hc+R @ A3((-.036, y, .08)) for y in (.075, .035)], .005, 'leather', m=2)
    # 体・手足
    tor = U(.03, pipe([(0, .315, -.022), (0, .385, -.030), (0, .475, -.045), (0, .550, -.030), (0, .610, .002)], [.078, .088, .086, .072, .050], .90, (0, .1, 1)), ell((0, .385, .012), (.078, .070, .068)), cap((.026, .590, -.010), (.092, .574, -.010), .036, .035).mir()); al = pipe([M.J['armL']+A3((-.01, 0, 0)), M.J['armL']+M.ad*.06, M.J['foreL'], M.J['foreL']+M.ad*.07, M.J['handL']], [.038, .034, .029, .038, .030]); hn, cl = hand(M, 3, 1.1, .95, .044, .028); fo, fc = foot(M, 3, 1.15, 1.15, .024)
    lg = pipe([(.056, .318, -.012), (.082, .250, .010), (.092, .180, .028), (.090, .112, -.004), (.086, .058, -.016)], [.056, .052, .040, .036, .030]); bd = U(.02, tor, U(.010, al, hn).mir(), U(.014, lg, fo).mir())
    def tint(v, n):
        t = M.at(v); m = ss(.0, .06, v[:, 2])*ss(.08, .045, np.abs(v[:, 0])); k = np.clip(ss(.62, .82, t+.20*(noise(v*[1, .5, 1], 28, 2)-.5))*ss(.12, .17, np.abs(v[:, 0])) + ss(.080, .036, v[:, 1]+.05*(noise(v*[1, .3, 1], 30, 5)-.5)), 0, 1); return np.clip(mix(1.02-.30*ss(.2, .95, n[:, 1])-.22*noise(v, 20, 3), m, LT)*(1-k[:, None])+k[:, None]*DK, .06, 2)
    b.add(bd, 820, 'main', 'fur', TOR+ARM+LEGS, tint=tint, step=.0098, name='body'); b.add(U(0, cl.mir(), fc.mir()), 100, 'trim', 'bone', ['hand', 'fing', 'toe'], tone=.60, step=.007, gloss=.6, it=0)
    vest = I(.004, tor.off(.011), slab(1, .345, .588), S(lambda p: -np.maximum(np.abs(p[:, 0])-.034-.03*ss(.42, .58, p[:, 1]), -p[:, 2]))); b.add(vest, 300, 'hair', 'leather', ['hips', 'spine', 'chest'], tone=.62, step=.0105, gloss=.3, tint=lambda v, n: 1.08-.3*noise(v, 18, 6)); b.add(torus((0, .352, -.018), .098, .011, (0, 1, 0)), 80, 'metal', 'leather', ['hips'], tone=.4, step=.011); b.add(box((.052, .352, .074), (.020, .018, .006), .004, rotm((0, 1, 0), 26)), 24, 'metal', 'metal', rigid='hips', gloss=.8, step=.011)
    # しっぽ(穂先に墨をふくむ)・背の巻き地図
    TP = [(0, .335, -.085), (0, .290, -.190), (0, .235, -.305), (0, .222, -.410), (0, .245, -.490), (0, .275, -.560)]; b.add(U(.012, pipe(TP[:5], [.030, .022, .017, .014, .010]), pipe([(0, .222, -.395), (0, .238, -.460), (0, .262, -.520), (0, .292, -.585)], [.016, .034, .028, .002])), 170, 'skin', 'none', ['t*'], step=.0105, tone=.46, gloss=.3, tint=lambda v, n: 1-.88*ss(-.385, -.425, v[:, 2])*.98)
    r0, r1 = A3((-.150, .600, -.115)), A3((.135, .440, -.135)); b.add(cap(r0, r1, .034), 60, 'sub', 'paper', rigid='chest', tone=.60, step=.014, tint=lambda v, n: 1.05-.2*noise(v, 30, 2)); u_ = nz(r1-r0); [b.add(cyl(r0+(r1-r0)*t-u_*.008, r0+(r1-r0)*t+u_*.008, .037), 36, 'leather', 'cloth', rigid='chest', tone=1.6, step=.011) for t in (.28, .74)]; [b.stroke('body', [(-.01+.03*i, .53, .04), (0+.03*i, .53, .04)], .001, 'leather', m=2) for i in range(0)]
    # つるはし(両手で持つ)
    b.add(M.held(cap((0, 0, -.20), (0, 0, .40), .0125, .014)), 60, 'hair', 'wood', rigid='handR', tone=.80, step=.012); hz = .385; b.add(M.held(U(.004, pipe([(0, -.150, hz-.055), (0, -.075, hz-.012), (0, 0, hz), (0, .085, hz-.012), (0, .175, hz-.070)], [.003, .013, .018, .014, .002], .7, (1, 0, 0)), box((0, 0, hz), (.017, .024, .022), .005))), 130, 'metal', 'metal', rigid='handR', tone=.40, step=.0085, gloss=.8, tint=lambda v, n: 1-.88*ss(.10, .16, ((v-M.frame()[0]) @ M.frame()[1])[:, 1]))
    b.pt('tip', 'handR', M.hold((0, .15, hz-.03))); b.pt('base', 'handR', M.hold((0, 0, .12))); b.pt('head', 'head', (0, .76, .06)); b.pt('chest', 'chest', (0, .50, 0)); b.pt('center', 'chest', (0, .45, 0)); b.pt('mouth', 'head', (0, .69, .28)); b.pt('lantern', 'head', cp+A3((0, .08, 0))); return b

# ================= 大きな体の道具 =================
def limbs(M, A, L, n=3, th=1.0, hl=1.0, claw=.03, fw=1.1, fl=1.1, fclaw=.024, hw=.030, fn=3, k=.010):       # 腕 A・脚 L の太さ [つけ根 中 関節 ふくらみ 先] → (腕と手, 脚と足, つめ)
    J = M.J; a, e, w = J['armL'], J['foreL'], J['handL']; al = pipe([a-M.ad*.02, a+(e-a)*.45, e, e+(w-e)*.40, w], A); hn, cl = hand(M, n, th, hl, claw, hw); g, s_, f = J['legL'], J['shinL'], J['footL']; lg = pipe([g+A3((0, .02, 0)), g+(s_-g)*.45+A3((0, 0, .012*M.q)), s_+A3((0, 0, .006*M.q)), s_+(f-s_)*.42-A3((0, 0, .014*M.q)), f], L); fo, fc = foot(M, fn, fw, fl, fclaw); return U(k*M.q, al, hn), U(k*1.3*M.q, lg, fo), U(0, cl.mir(), fc.mir())
def inkskin(M, base, light, lm=None, arm=(.62, .80), foot_=.10, sz=1.0, ink=INK, dark=.30, nz_=.18):     # 肌: 腹は淡く背は濃く、手足の先は墨
    LT, DK = to(base, light), to(base, ink)
    def f(v, n):
        t = M.at(v); m = lm(v, n) if lm else np.zeros(len(v)); k = np.zeros(len(v))
        if arm: k = ss(arm[0], arm[1], t+.22*(noise(v*[1, .5, 1], 14/sz, 2)-.5))*ss(M.J['armL'][0]*1.12, M.J['armL'][0]*1.5, np.abs(v[:, 0]))
        if foot_: k = np.clip(k+ss(foot_, foot_*.4, v[:, 1]+.05*sz*(noise(v*[1, .3, 1], 16/sz, 5)-.5)), 0, 1)
        return np.clip(mix(1.03-dark*ss(.2, .95, n[:, 1])-nz_*noise(v, 10/sz, 3, 2), m, LT)*(1-k[:, None])+k[:, None]*DK, .06, 2)
    return f

def skirtsheet(b, slot, y0, y1, r0, r1, nu=14, nv=3, surf='cloth', tone=.5, tone2=.4, jag=0., wave=(5, .10), c=(0, 0), th=.006, tint=None, name='skirt', k=.8, seed=2.1, gloss=.15, rim=False):      # 腰布(前後左右の揺れる骨にのせる)
    P = np.zeros((nv+1, nu+1, 3)); W = []
    for j in range(nv+1):
        for i in range(nu+1): a = 2*np.pi*i/nu; t = j/nv; q = 1+wave[1]*np.cos(a*wave[0]+1)*t; rx, rz = (r0[0]+(r1[0]-r0[0])*t)*q, (r0[1]+(r1[1]-r0[1])*t)*q; P[j, i] = (np.sin(a)*rx+c[0], y0+(y1-y0)*t+jag*np.abs(np.sin((i % nu)*seed))*(j == nv), c[1]+np.cos(a)*rz); z = k*t; W.append({'hips': 1-z, 'skF1': z*max(np.cos(a), 0)**2, 'skB1': z*max(-np.cos(a), 0)**2, 'skL1': z*max(np.sin(a), 0)**2, 'skR1': z*max(-np.sin(a), 0)**2})
    b.sheet(P, W, slot, surf=surf, tone=tone, tone2=tone2, th=th, rim=rim, name=name, tint=tint, gloss=gloss)
def strap(body, p, q, w, off=.012, front=(0, 0, 1), k=.004):       # 体に巻いた帯: p, q を通る平面にそった輪
    p, q = A3(p), A3(q); n = nz(np.cross(q-p, A3(front))); return I(k, body.off(off), S(lambda x: np.abs((x-p) @ n)-w))

# ================= オーク =================
OH, OX, OI = shift((0, 1.560, .190), (0, 1.490, .230), 1.24)
ORC = Mon('orc', (0, .790, -.030), (0, .915, -.060), (0, 1.095, -.080), (0, 1.360, .030), (0, 1.395, .110), (0, 1.490, .230), (.055, 1.350, .0), (.300, 1.285, -.010), .300, .300, (.155, .745, -.010), (.200, .425, .024), (.194, .100, -.032), (.218, .030, .120), q=1.90, bk=1.85, ad=56, az=.18, rad=dict(arm=.110, fore=.105, hand=.080, leg=.130, shin=.090, foot=.075, toe=.065, head=.20, neck=.13, clav=.13))
ORC.add('bone', 'jaw', 'head', OH((0, 1.505, .160)), OH((0, 1.440, .36)), .06); ORC.add('pair', 'eye', 'head', OH((.066, 1.622, .275))); ORC.add('pair', 'er1', 'head', OH((.120, 1.630, .120)), OH((.230, 1.640, .040)), .05)
@mon('mon_orc', ORC)
def orc():
    """猪づらの大男。背のたてがみは墨筆の穂、肩当ては古い本の表紙、手には裁断機の刃"""
    M = ORC; BS = '#a07166'; b = M.start('orc', 1.0, dict(main=BS, sub='#d2b8a0', trim='#d8c79c', hair='#43353c', skin='#c98a80', leather=INK, metal='#9a9ba4', glow='#ffc470')); LT = to(BS, '#dcb8a2'); PK = to(BS, '#d08c84'); X, hp, hi = OX, OH, OI
    sk = U(.05, ell((0, 1.580, .130), (.130, .120, .150)), pipe([(0, 1.600, .160), (0, 1.560, .280), (0, 1.535, .390)], [.110, .088, .070], .92, (0, 1, 0)), ell((.090, 1.525, .180), (.078, .078, .090)).mir(), ell((.058, 1.655, .235), (.060, .034, .060), rotm((0, 0, 1), -24)).mir(), pipe([(0, 1.440, .000), (0, 1.520, .080)], [.130, .130])); R = rotm((1, 0, 0), -14); nose = U(.004, ell((0, 1.540, .412), (.084, .068, .040), R), torus((0, 1.540, .424), .058, .016, R @ A3((0, 0, 1)), 1.22)); sk = D(.008, U(.016, sk, nose), ell((.030, 1.538, .452), (.016, .026, .030)).mir(), ell((.074, 1.618, .268), (.036, .022, .028)).mir())
    low = S(lambda p: np.maximum(p[:, 1]-1.497, .130-p[:, 2])); hd = D(.012, sk, low)
    def hf(v, n): v = hi(v); return np.clip(mix(1.03-.30*ss(.2, .95, n[:, 1])-.18*noise(v, 12, 3, 2), .8*ss(.0, -.7, n[:, 1]), LT)*(1-ss(.385, .41, v[:, 2])[:, None]*(1-PK*.95))*(1-.35*ss(.04, .0, np.abs(v[:, 0]))*ss(1.62, 1.68, v[:, 1]))[:, None], .1, 2)
    b.add(X(hd), 760, 'main', 'none', ['neck', 'head'], tint=hf, step=.018, name='head', gloss=.25, sn=.006); jw = U(.02, pipe([(-.090, 1.490, .150), (-.066, 1.466, .290), (0, 1.462, .345), (.066, 1.466, .290), (.090, 1.490, .150)], [.036, .044, .046, .044, .036]), ell((0, 1.476, .22), (.075, .034, .12))); b.add(X(D(.006, jw, slab(1, 1.496, 3))), 190, 'main', 'none', rigid='jaw', tint=lambda v, n: hf(v, n)*.95, step=.020, gloss=.25); b.add(X(ell((0, 1.502, .23), (.078, .030, .12))), 40, None, 'none', rigid='head', col='#1a0f16', step=.030, gloss=.5)
    b.add(X(pipe([(.070, 1.480, .320), (.100, 1.530, .362), (.120, 1.575, .356), (.122, 1.612, .322)], [.022, .022, .016, .003]).mir()), 130, None, 'bone', rigid='jaw', col='#eee2c4', step=.014, gloss=.55, tint=lambda v, n: np.clip(1.05-.5*ss(1.56, 1.48, hi(v)[:, 1]), .3, 1.1)); b.add(X(torus((.098, 1.527, .360), .025, .0068, nz((.3, 1, .5)))), 40, 'metal', 'metal', rigid='jaw', step=.011, gloss=.9)
    for sx in (-1, 1): d = nz((sx*.52, .04, .85)); b.eye('eyeL' if sx > 0 else 'eyeR', hp((sx*.0720, 1.6190, .2740)), .040, d, nz((sx*-.45, 1, 0)), ((1.0, INK, 0), (.84, 'glow', .32), (.36, INK, 0)), 10, .42, (1.0, .66), hi=False)
    e = lambda k, z=0: pipe([(.105, 1.625, .125), (.170, 1.665, .095+z), (.260, 1.625, .040)], [.036*k, .054*k, .004], .34, nz((.1, .3, 1))); b.add(X(D(.008, e(1), e(.66, .022)).mir()), 150, 'main', 'none', ['er1'], step=.016, tint=lambda v, n: .9*(1-.8*ss(.25, .30, np.abs(v[:, 0]))))
    # 体
    tor = U(.07, pipe([(0, .750, -.015), (0, .880, -.010), (0, 1.060, -.040), (0, 1.215, -.040), (0, 1.350, .010)], [.200, .240, .265, .250, .180], .86, (0, .12, 1)), ell((0, .890, .090), (.205, .155, .150)), ell((.110, 1.165, .135), (.135, .105, .085)).mir(), cap((.06, 1.345, -.03), (.280, 1.295, -.02), .110, .118).mir(), ell((0, 1.300, -.160), (.200, .130, .120)))
    arm, leg, cl = limbs(M, [.128, .108, .086, .122, .078], [.158, .138, .096, .100, .070], 3, 1.25, .95, .026, 1.12, 1.05, .020, .044); bd = U(.045, tor, U(.03, arm, ell(M.J['armL']+A3((.012, .008, 0)), (.122, .114, .122))).mir(), leg.mir()); lm = lambda v, n: ss(.0, .10, v[:, 2])*ss(1.26, 1.10, v[:, 1])*ss(.72, .82, v[:, 1])*ss(.21, .12, np.abs(v[:, 0]))*.8
    b.add(bd, 1600, 'main', 'none', TOR+ARM+LEGS, tint=inkskin(M, BS, '#d6b29e', lm, (.60, .80), .085, 1.0), step=.021, name='body', gloss=.28); b.add(cl, 100, 'trim', 'bone', ['hand', 'fing', 'toe'], tone=.55, step=.013, gloss=.5, it=0)
    # たてがみ
    g = np.random.default_rng(2); L = [];
    for i, (y, z, l, w) in enumerate(((1.660, .260, .17, .034), (1.690, .180, .22, .042), (1.670, .090, .27, .048), (1.610, .010, .30, .052), (1.530, -.060, .31, .056), (1.440, -.130, .31, .058), (1.350, -.205, .29, .056), (1.245, -.245, .25, .052), (1.135, -.255, .20, .044))):
        for x in ((0,) if i < 1 else (-.034, .038)): L.append(tuft((x, y-.02, z), (x*4+g.normal()*.1, 1.0-.13*i, -.75-.05*i), (1, 0, .1), l, w, .22, .5, .05, up=(0, .6, -1)))
    b.add(pipes(L, .02), 500, 'hair', 'hair', ['head', 'neck', 'chest', 'spine'], tone=.62, step=.018, gloss=.45, tint=lambda v, n: 1.2-.95*ss(.10, .24, np.linalg.norm(v[:, 1:]-A3((1.26, .02)), axis=1)-.30))
    # 腰布・帯・肩当て(本の表紙)
    skirtsheet(b, 'hair', .845, .545, (.292, .245), (.365, .305), 14, 3, 'leather', .85, .5, .07, (5, .08), (0, .005), .008, lambda u, t, V: 1.1-.45*ss(.5, 1, t)-.25*noise(V, 12, 2)); b.add(U(.02, U(.045, tor, leg.mir()).off(.022), ball((0, .855, .05), .01)) if 0 else I(.006, U(.045, tor, leg.mir()).off(.030), slab(1, .820, .884)), 200, 'leather', 'leather', ['hips', 'spine'], tone=1.5, step=.024, gloss=.4); b.add(D(.004, box((0, .852, .272), (.066, .052, .016), .010), box((0, .852, .290), (.040, .028, .02), .004)), 80, 'trim', 'metal', rigid='hips', step=.018, gloss=.8)
    c = M.J['armL']*[-1, 1, 1]+A3((-.055, .100, .0)); R = rotm((0, 0, 1), 37) @ rotm((1, 0, 0), 4); T = lambda q: c+R @ A3(q); bk = U(.010, box(c, (.140, .016, .165), .008, R), cap(T((-.140, -.034, -.150)), T((-.140, -.034, .150)), .046)); b.add(bk, 190, 'hair', 'leather', ['armR', 'clavR'], step=.018, gloss=.4, name='cover', tint=lambda v, n: A3([[1.5, .75, .62]])*(1.35-.4*noise(v, 14, 3))[:, None]*.8, power=2)
    b.add(box(T((-.006, -.046, 0)), (.124, .030, .152), .004, R), 40, 'sub', 'paper', ['armR', 'clavR'], tone=.55, step=.028, power=2, tint=lambda v, n: 1-.25*(np.sin(v @ (R @ A3((0, 1, 0)))*420) > 0)); b.add(U(0, *[box(T((.116, .004, z)), (.034, .022, .034), .006, R) for z in (-.140, .140)]), 60, 'trim', 'metal', ['armR', 'clavR'], step=.016, gloss=.85, power=2); b.glyph('cover', T((.014, .04, 0)), R @ A3((0, 0, -1)), R @ A3((-1, 0, 0)), .150, 8, 'trim', .0, w=.09, gloss=.8)
    b.add(strap(tor, (-.20, 1.30, .12), (.23, .92, .12), .026, .014), 200, 'leather', 'leather', ['spine', 'chest', 'hips'], tone=1.4, step=.021, gloss=.4)
    # 裁断機の刃
    f = lambda p: np.maximum(np.maximum(np.abs(p[:, 0])-.013*np.clip((.170-p[:, 1])/.12, .30, 1), np.maximum(-.095-p[:, 1], p[:, 1]-.170-.012*np.sin(p[:, 2]*9))), np.maximum(.175-p[:, 2]-.18*np.maximum(p[:, 1]+.02, 0), p[:, 2]-.90+.35*np.maximum(p[:, 1]+.03, 0)))
    b.add(M.held(D(.003, S(f), cyl((-.05, -.045, .81), (.05, -.045, .81), .027))), 170, 'metal', 'metal', rigid='handR', step=.015, gloss=.8, tone=.52, sn=.006, tint=lambda v, n: (lambda q: 1.0-.30*noise(q, 9, 3, 2)+.35*ss(.12, .155, q[:, 1])-.86*ss(.68, .82, q[:, 2]+.12*noise(q*[1, 1, .3], 14, 6)))((v-M.frame()[0]) @ M.frame()[1])); b.add(M.held(cap((0, 0, -.14), (0, 0, .19), .029, .027)), 60, 'leather', 'leather', rigid='handR', tone=1.3, step=.02); b.add(M.held(ball((0, 0, -.145), .040)), 40, 'trim', 'metal', rigid='handR', step=.020, gloss=.8)
    b.pt('tip', 'handR', M.hold((0, .12, .88))); b.pt('base', 'handR', M.hold((0, .02, .18))); b.pt('head', 'head', hp((0, 1.58, .16))); b.pt('chest', 'chest', (0, 1.12, 0)); b.pt('center', 'chest', (0, 1.00, 0)); b.pt('mouth', 'head', hp((0, 1.49, .42))); return b

# ================= トロール =================
TRL = Mon('trl', (0, .990, -.090), (0, 1.140, -.130), (0, 1.390, -.120), (0, 1.735, .100), (0, 1.735, .220), (0, 1.760, .370), (.055, 1.730, .02), (.270, 1.660, .030), .520, .520, (.135, .940, -.050), (.200, .530, .060), (.185, .115, -.050), (.215, .032, .140), q=2.15, bk=1.55, ad=64, az=.22, rad=dict(arm=.085, fore=.085, hand=.085, leg=.115, shin=.085, foot=.080, toe=.07, head=.20, neck=.12, clav=.12))
TRL.add('bone', 'jaw', 'head', (0, 1.690, .270), (0, 1.620, .50), .06); TRL.add('pair', 'eye', 'head', (.075, 1.795, .500)); TRL.add('pair', 'er1', 'head', (.150, 1.770, .300), (.300, 1.720, .220), .05); TRL.add('pair', 'er2', 'er1', (.300, 1.720, .220), (.400, 1.590, .160), .04)
for i, (x, z) in enumerate(((0, .500), (-.105, .455), (.115, .450))): TRL.add('bone', f'mo{i+1}1', 'head', (x, 1.880, z), (x*1.1, 1.740, z+.035), .05); TRL.add('bone', f'mo{i+1}2', f'mo{i+1}1', (x*1.1, 1.740, z+.035), (x*1.1, 1.560, z+.03), .05)
@mon('mon_troll', TRL)
def troll():
    """道しるべを引きぬいて歩く苔の大男。行き先の文字はもう誰にも読めない"""
    M = TRL; BS = '#7d9088'; b = M.start('troll', 1.3, dict(main=BS, sub='#a9b39a', trim='#d6c8a0', hair='#5c7a3e', skin='#b08a7c', leather=INK, metal='#8a8f8a', glow='#ffd87a')); LT = to(BS, '#b9bfa4'); MS = to(BS, '#64853f'); NS = to(BS, '#a8867c')
    # 頭: 長い鼻、前髪のような苔
    sk = U(.06, ell((0, 1.800, .330), (.165, .135, .175)), ell((.095, 1.700, .400), (.090, .085, .100)).mir(), pipe([(0, 1.690, .04), (0, 1.730, .20)], [.150, .140]), ell((0, 1.850, .440), (.130, .048, .080))); nose = pipe([(0, 1.800, .500), (0, 1.790, .590), (0, 1.735, .675), (0, 1.650, .705), (0, 1.590, .690)], [.050, .052, .056, .062, .040]); sk = U(.03, sk, nose, ell((.050, 1.655, .665), (.034, .030, .040)).mir()); low = S(lambda p: np.maximum(p[:, 1]-1.655-.0*p[:, 2], np.maximum(.22-p[:, 2], p[:, 2]-.60))); sk = D(.012, sk, low); sk = D(.016, sk, ell((.078, 1.788, .506), (.044, .028, .030)).mir())
    hf = lambda v, n: np.clip(mix(1.03-.30*ss(.2, .95, n[:, 1])-.20*noise(v, 9, 3, 2), .75*ss(.0, -.7, n[:, 1]), LT)*(1-ss(.60, .68, v[:, 2])[:, None]*(1-NS*.95)), .1, 2); b.add(sk, 760, 'main', 'none', ['neck', 'head'], tint=hf, step=.022, name='head', gloss=.22)
    jw = U(.02, pipe([(-.130, 1.655, .280), (-.105, 1.625, .430), (0, 1.615, .510), (.105, 1.625, .430), (.130, 1.655, .280)], [.044, .052, .056, .052, .044]), ell((0, 1.630, .36), (.105, .040, .14))); b.add(D(.006, jw, slab(1, 1.650, 3)), 200, 'main', 'none', rigid='jaw', tint=lambda v, n: hf(v, n)*.95, step=.024, gloss=.22); b.add(ell((0, 1.660, .38), (.105, .034, .14)), 40, None, 'none', rigid='head', col='#1a0f16', step=.034, gloss=.5)
    b.add(pipes([([(x, 1.640, z), (x*1.02, 1.640+h, z+.012)], [r, r*.55], .8, (0, 0, 1), 2) for x, z, h, r in ((-.095, .455, .062, .020), (.058, .500, .046, .017), (.112, .430, .038, .016))]), 70, None, 'bone', rigid='jaw', col=TOOTH, step=.013, gloss=.5)
    for sx in (-1, 1): d = nz((sx*.40, .02, .92)); b.eye('eyeL' if sx > 0 else 'eyeR', (sx*.0760, 1.7920, .5080), .042, d, (0, 1, 0), ((1.0, INK, 0), (.86, 'glow', .34), (.34, INK, 0)), 10, .42, (1.0, .80), hi=False)
    e = lambda k, z=0: pipe([(.140, 1.775, .295), (.235, 1.765, .250+z), (.330, 1.690, .205+z), (.410, 1.570, .150)], [.040*k, .070*k, .058*k, .004], .30, nz((.25, .3, 1))); b.add(D(.008, e(1), e(.70, .034)).mir(), 240, 'main', 'none', ['er1', 'er2'], step=.020, tint=lambda v, n: .92*(1-.85*ss(.345, .405, np.abs(v[:, 0]))), power=3)
    # 苔の前髪(3房)と後ろ髪
    L = [tuft((x, 1.905-.10*abs(x), .455-.5*abs(x)), (x*.5, -.80, .62), (x*1.5, .3, 1), l, w, .10, .42, .05, up=(0, -1, -.35)) for x, l, w in ((-.060, .34, .050), (.012, .42, .058), (.072, .33, .050))]; b.add(pipes(L, .02), 210, 'hair', 'fur', ['mo11', 'mo12'], step=.019, tone=.52, tint=lambda v, n: 1.15-.85*ss(1.66, 1.55, v[:, 1])-.2*noise(v, 16, 3)); L = [tuft((x, 1.900-.12*abs(x), .42-.5*abs(x)), (x*1.2, -.85, .42), (x*1.5, .3, 1), l, w, .10, .42, .05, up=(0, -1, -.35)) for x, l, w in ((-.115, .33, .048), (-.165, .30, .042), (.125, .36, .050), (.175, .28, .042))]; b.add(pipes(L, .02), 240, 'hair', 'fur', ['mo21', 'mo22', 'mo31', 'mo32'], step=.019, tone=.50, tint=lambda v, n: 1.15-.85*ss(1.68, 1.57, v[:, 1])-.2*noise(v, 16, 3), power=3)
    g = np.random.default_rng(6); L = [tuft((np.sin(a)*r, y+g.normal()*.01, z-np.cos(a)*.05), (np.sin(a)*.9, -.55, -.75*np.cos(a)-.1), (np.sin(a), .5, -np.cos(a)), l, w, .10, .5, .05, up=(0, -1, 0)) for y, z, r, l, w, m in ((1.895, .33, .10, .24, .060, 5), (1.905, .10, .20, .30, .074, 6), (1.800, -.10, .26, .32, .080, 7), (1.640, -.24, .24, .28, .074, 6)) for a in np.linspace(-1.5, 1.5, m)+g.normal(size=m)*.05]
    b.add(U(.03, pipes(L, .03), ell((0, 1.880, .22), (.150, .060, .200)), ell((0, 1.790, -.05), (.250, .120, .200), rotm((1, 0, 0), -20))), 820, 'hair', 'fur', ['head', 'neck', 'chest'], step=.026, tone=.50, tint=lambda v, n: np.clip(1.20-.35*noise(v, 8, 3, 2)-.55*ss(.3, -.6, n[:, 1]), .25, 1.4), it=8)
    # 体: 猫背、ふくれた腹、長い腕
    tor = U(.09, pipe([(0, .950, -.060), (0, 1.110, -.080), (0, 1.350, -.110), (0, 1.560, -.100), (0, 1.720, .060)], [.170, .200, .230, .235, .150], .88, (0, .2, 1)), ell((0, 1.100, .070), (.195, .185, .170)), cap((.06, 1.720, -.02), (.255, 1.665, .010), .095, .105).mir(), ell((0, 1.660, -.150), (.210, .150, .150)))
    arm, leg, cl = limbs(M, [.108, .074, .082, .108, .070], [.128, .098, .088, .078, .066], 3, 1.15, 1.10, .030, 1.12, 1.10, .024, .036); bd = U(.05, tor, arm.mir(), leg.mir()); lm = lambda v, n: ss(.0, .12, v[:, 2])*ss(1.42, 1.22, v[:, 1])*ss(.88, 1.00, v[:, 1])*ss(.20, .10, np.abs(v[:, 0]))*.8; sk0 = inkskin(M, BS, '#b9bfa4', lm, (.70, .86), .105, 1.3)
    def tint(v, n): t = M.at(v); w = ss(.02, .16, np.abs(v[:, 0])-.27)*ss(.62, .40, t); m = np.clip(ss(.52, .70, noise(v, 5, 11, 2))*(ss(.1, .7, n[:, 1])+.7*w*ss(.2, -.3, n[:, 2])), 0, 1)[:, None]; return sk0(v, n)*(1-m)+m*MS
    b.add(bd, 1500, 'main', 'none', TOR+ARM+LEGS, tint=tint, step=.026, name='body', gloss=.22); b.add(cl, 100, 'trim', 'bone', ['hand', 'fing', 'toe'], tone=.5, step=.015, gloss=.5, it=0)
    skirtsheet(b, 'sub', .990, .660, (.235, .215), (.300, .260), 14, 3, 'cloth', .42, .30, .10, (5, .12), (0, -.045), .008, lambda u, t, V: 1.1-.65*ss(.55, 1, t)-.25*noise(V, 9, 2)); b.add(I(.006, bd.off(.022), slab(1, .965, 1.010), slab(0, -.35, .35)), 160, 'hair', 'cloth', ['hips', 'spine'], tone=.4, step=.026)
    for sx in (-1, 1): b.column('body', (sx*.20, 1.44, -.02), nz((0, 0, -sx)), (0, 1, 0), .115, (7, 2) if sx > 0 else (6, 9), slot='leather', em=0, w=.09, gloss=.5)
    # 折れた道しるべ(こん棒)
    b.add(M.held(U(.006, box((0, 0, .38), (.036, .036, .66), .010), S(lambda p: np.maximum(np.abs(p[:, 0])-.034, np.maximum(np.abs(p[:, 1])-.034, np.abs(p[:, 2]+.32)-.06-.10*np.abs(np.sin(p[:, 1]*60+p[:, 0]*40))))))), 160, 'trim', 'wood', rigid='handR', tone=.40, step=.022, tint=lambda v, n: 1-.3*noise(v, 14, 2)); F, Rr = M.frame()
    for i, (z, sg, tl, L_, tn) in enumerate(((.90, 1, 7, .40, .58), (.70, -1, -5, .36, .50), (.53, 1, 12, .30, .54))):
        Rb = rotm((1, 0, 0), tl); c = A3((.046, sg*.10, z)); q0 = lambda p, c=c, Rb=Rb: (p-c) @ Rb; f = lambda p, q0=q0, sg=sg, L_=L_: (lambda q: np.maximum(np.maximum(np.abs(q[:, 0])-.014, np.abs(q[:, 2])-np.minimum(.068, (L_*.62-q[:, 1]*sg)*1.05)), np.maximum(-L_*.55-q[:, 1]*sg, q[:, 1]*sg-L_*.62)))(q0(p)); b.add(M.held(S(f)), 40, 'trim', 'wood', rigid='handR', tone=tn, step=.018, name=f'sg{i}', tint=lambda v, n: 1-.30*noise(v, 11, 2))
        lines(b, f'sg{i}', lambda x, y, c=c, Rb=Rb, sg=sg: M.hold(c+Rb @ A3((.03, sg*x, y))), [(-.14, .018, .10, 1), (-.02, .016, .07, 1), (-.14, -.020, .06, 1), (-.05, -.022, .12, 1)], .0085)
        lines(b, f'sg{i}', lambda x, y, c=c, Rb=Rb, sg=sg: M.hold(c+Rb @ A3((-.03, sg*x, y))), [(-.14, .0, .20, 1.1)], .0085)
    b.pt('tip', 'handR', M.hold((0, 0, .95))); b.pt('base', 'handR', M.hold((0, 0, .20))); b.pt('head', 'head', (0, 1.80, .33)); b.pt('chest', 'chest', (0, 1.42, 0)); b.pt('center', 'chest', (0, 1.25, 0)); b.pt('mouth', 'head', (0, 1.65, .56)); return b

# ================= オーガ =================
GH2, GX2, GI2 = shift((0, 1.980, .200), (0, 1.985, .235), 1.10)
OGR = Mon('ogr', (0, .960, -.050), (0, 1.130, -.080), (0, 1.420, -.090), (0, 1.830, .050), (0, 1.850, .130), GH2((0, 1.980, .200)), (.08, 1.800, .0), (.440, 1.690, -.010), .400, .390, (.225, .900, -.010), (.285, .500, .030), (.275, .120, -.040), (.305, .035, .150), q=2.40, bk=2.7, ad=56, az=.16, rad=dict(arm=.160, fore=.135, hand=.105, leg=.190, shin=.130, foot=.10, toe=.085, head=.20, neck=.17, clav=.18))
OGR.add('bone', 'jaw', 'head', GH2((0, 1.920, .170)), GH2((0, 1.840, .40)), .07); OGR.add('pair', 'eye', 'head', GH2((.070, 2.030, .335))); OGR.add('bone', 'tk1', 'head', GH2((0, 2.120, .150)), GH2((0, 2.260, .060)), .05); OGR.add('bone', 'tk2', 'tk1', GH2((0, 2.260, .060)), GH2((0, 2.270, -.110)), .05); OGR.add('bone', 'ch1', 'chest', (-.095, 1.700, .250), (-.120, 1.580, .310), .04); OGR.add('bone', 'ch2', 'ch1', (-.120, 1.580, .310), (-.130, 1.450, .330), .04)
@mon('mon_ogre', OGR)
def ogre():
    """体じゅうに文字を彫られ、印を押す仕事だけを覚えている巨人。手には大きな印判の木づち"""
    M = OGR; BS = '#b06a50'; b = M.start('ogre', 1.35, dict(main=BS, sub='#dcc7a4', trim='#d9b868', hair='#2c2530', skin='#c4695a', leather=INK, metal='#6f737c', glow='#ffcf7a')); LT = to(BS, '#dfa883'); X, hp, hi = GX2, GH2, GI2
    sk = U(.05, ell((0, 2.030, .175), (.150, .140, .160)), ell((.090, 1.950, .220), (.085, .085, .095)).mir(), ell((0, 2.090, .275), (.135, .040, .070), rotm((1, 0, 0), 10)), pipe([(0, 1.830, .02), (0, 1.930, .10)], [.170, .150])); nose = U(.016, ell((0, 2.000, .350), (.046, .056, .052)), ell((.040, 1.978, .340), (.030, .028, .034)).mir()); sk = U(.02, sk, nose); sk = D(.012, sk, S(lambda p: np.maximum(p[:, 1]-1.920, .140-p[:, 2]))); sk = D(.014, sk, ell((.070, 2.026, .330), (.038, .024, .030), rotm((0, 0, 1), -12)).mir())
    def hf(v, n): v = hi(v); return np.clip(mix(1.03-.28*ss(.2, .95, n[:, 1])-.18*noise(v, 10, 3, 2), .75*ss(.0, -.7, n[:, 1])+.5*ss(1.99, 1.92, v[:, 1])*ss(.2, .3, v[:, 2]), LT), .1, 2)
    b.add(X(sk), 700, 'main', 'none', ['neck', 'head'], tint=hf, step=.022, name='head', gloss=.28); jw = U(.02, pipe([(-.120, 1.920, .150), (-.100, 1.885, .290), (0, 1.880, .370), (.100, 1.885, .290), (.120, 1.920, .150)], [.052, .066, .070, .066, .052]), ell((0, 1.900, .24), (.10, .05, .13))); b.add(X(D(.006, jw, slab(1, 1.916, 3))), 220, 'main', 'none', rigid='jaw', tint=lambda v, n: hf(v, n)*.96, step=.024, gloss=.28); b.add(X(ell((0, 1.922, .23), (.10, .030, .13))), 40, None, 'none', rigid='head', col='#1a0f16', step=.034, gloss=.5)
    b.add(X(pipes([([(x, 1.900, z), (x*1.05, 1.900+h, z+.010)], [r, .003], None, None, 2) for x, z, h, r in ((-.074, .345, .094, .024), (.070, .348, .074, .022), (.0, .385, .036, .016), (.110, .290, .040, .016))])), 90, None, 'bone', rigid='jaw', col=TOOTH, step=.013, gloss=.5)
    for sx in (-1, 1): d = nz((sx*.42, .02, .90)); b.eye('eyeL' if sx > 0 else 'eyeR', hp((sx*.0700, 2.0270, .3340)), .036, d, nz((sx*-.30, 1, 0)), ((1.0, INK, 0), (.86, 'glow', .32), (.36, INK, 0)), 10, .42, (1.0, .72), hi=False)
    b.add(X(U(.010, pipe([(.150, 2.030, .150), (.205, 2.060, .120), (.235, 2.085, .090)], [.034, .042, .006], .45, (.2, .1, 1))).mir()), 100, 'main', 'none', rigid='head', tone=.46, step=.020)
    b.add(X(pipes([horn([(.060, 2.130, .250), (.075, 2.215, .285), (.120, 2.300, .265)], .040, .004), ([(-.062, 2.130, .250), (-.075, 2.185, .270), (-.082, 2.205, .272)], [.040, .036, .034], None, None, 5)], .004)), 150, 'trim', 'bone', rigid='head', step=.017, gloss=.5, tint=lambda v, n: np.clip(1.05-.95*ss(2.20, 2.32, v[:, 1]+.03*noise(v, 20, 2)), .06, 1.1)); b.add(U(.02, brush([hp(q) for q in ((0, 2.120, .160), (0, 2.220, .110), (0, 2.275, .010), (0, 2.250, -.110), (0, 2.170, -.180))], [.062, .040, .058, .044, .003], k=7, amp=.12), X(ell((0, 2.120, .130), (.100, .040, .100)))), 230, 'hair', 'hair', ['head', 'tk1', 'tk2'], tone=.6, step=.018, gloss=.6); b.add(X(torus((0, 2.215, .112), .042, .014, (0, .9, -.45))), 50, 'trim', 'metal', rigid='tk1', step=.016, gloss=.8)
    # 体
    tor = U(.11, pipe([(0, .900, -.02), (0, 1.080, .00), (0, 1.370, -.030), (0, 1.590, -.040), (0, 1.800, .010)], [.285, .350, .380, .355, .235], .88, (0, .12, 1)), ell((0, 1.090, .150), (.325, .265, .250)), ell((.160, 1.510, .185), (.190, .135, .110)).mir(), cap((.09, 1.790, -.02), (.420, 1.700, -.015), .155, .165).mir(), ell((0, 1.720, -.170), (.300, .170, .160)))
    arm, leg, cl = limbs(M, [.180, .152, .120, .156, .104], [.225, .192, .135, .140, .100], 4, 1.45, .92, .022, 1.15, 1.02, .016, .044); bd = U(.07, tor, U(.04, arm, ell(M.J['armL']+A3((.015, .010, 0)), (.172, .160, .172))).mir(), leg.mir()); lm = lambda v, n: ss(.05, .20, v[:, 2])*ss(1.50, 1.28, v[:, 1])*ss(.86, 1.0, v[:, 1])*ss(.33, .16, np.abs(v[:, 0]))*.85; b.add(D(.02, bd, ell((0, 1.075, .405), (.022, .030, .03))), 1650, 'main', 'none', TOR+ARM+LEGS, tint=inkskin(M, BS, '#dfa883', lm, (.68, .84), .11, 1.35), step=.030, name='body', gloss=.30); b.add(cl, 110, 'trim', 'bone', ['hand', 'fing', 'toe'], tone=.55, step=.017, gloss=.5, it=0)
    # 彫り物(読めない文字)
    for sx in (-1, 1): b.glyph('body', (sx*.200, 1.555, .32), nz((1, 0, -sx*.45)), (0, 1, -.1), .20, 4 if sx > 0 else 9, 'leather', 0, w=.075, gloss=.4); q = M.J['armL']*[sx, 1, 1]; D_ = M.ad*[sx, 1, 1]; [b.stroke('body', [q+D_*(.18+.055*i)+A3((np.cos(a)*.16*sx*.7, np.sin(a)*.02, np.sin(a)*.17)) for a in np.linspace(-1.5, 1.7, 5)], .014-.002*i, 'leather', gloss=.4, m=8) for i in range(3)]
    b.stroke('body', [(np.sin(a)*.17, 1.080+np.cos(a)*.17, .42) for a in np.linspace(.35, 5.9, 9)], .016, 'leather', gloss=.4, m=18); [b.stroke('body', [(np.sin(a)*.20, 1.080+np.cos(a)*.20, .42), (np.sin(a)*.27, 1.080+np.cos(a)*.27, .42)], .013, 'leather', gloss=.4, m=2) for a in np.linspace(.6, 5.7, 7)]
    # 鉄の首輪と切れた鎖・腰布
    b.add(torus((0, 1.815, .045), .232, .040, nz((0, 1, .32))), 220, 'metal', 'metal', ['neck', 'chest'], step=.026, gloss=.7, tone=.46); b.add(pipes([(np.stack([A3((-.100-.012*i, 1.690-.095*i, .285+.022*i))+A3((np.sin(a)*.030*(i % 2), np.cos(a)*.058, np.sin(a)*.030*(1-i % 2))) for a in np.linspace(0, 6.283, 7)]), .0125, None, None, 7) for i in range(3)]), 170, 'metal', 'metal', ['ch1', 'ch2'], step=.0125, gloss=.8, tone=.46)
    skirtsheet(b, 'sub', .950, .520, (.415, .375), (.475, .425), 16, 3, 'cloth', .40, .30, .08, (6, .07), (0, .015), .010, lambda u, t, V: A3([[1.1, .62, .55]])*(1.15-.55*ss(.6, 1, t)-.25*noise(V, 8, 2))[:, None]); b.add(I(.006, U(.07, tor, leg.mir()).off(.036), slab(1, .905, .985)), 240, 'leather', 'leather', ['hips', 'spine'], tone=1.45, step=.034, gloss=.4); c = A3((0, .948, .435)); b.add(U(.006, cyl(c-[0, 0, .02], c+[0, 0, .022], .092)), 70, 'trim', 'metal', rigid='hips', step=.026, gloss=.8, name='bk'); b.glyph('bk', c+[0, 0, .03], (1, 0, 0), (0, 1, 0), .105, 2, 'leather', 0, w=.10)
    # 印判の木づち
    b.add(M.held(cap((0, 0, -.34), (0, 0, .74), .034, .038)), 90, 'hair', 'wood', rigid='handR', tone=1.5, step=.026); hz = .80; hd = cyl((0, -.26, hz), (0, .27, hz), .160, .02); b.add(M.held(D(.01, hd, U(0, *[torus((0, y, hz), .166, .016) for y in (-.15, .15)]))), 300, 'trim', 'wood', rigid='handR', tone=.44, step=.024, tint=lambda v, n: 1-.3*noise(v, 9, 2), name='mal'); b.add(M.held(U(0, *[torus((0, y, hz), .160, .015) for y in (-.15, .15)])), 180, 'metal', 'metal', rigid='handR', step=.020, gloss=.7, tone=.45); b.add(M.held(cyl((0, .255, hz), (0, .305, hz), .146, .01)), 90, 'skin', 'none', rigid='handR', tone=.42, step=.024, name='seal', gloss=.5); F, Rr = M.frame(); b.glyph('seal', M.hold((0, .33, hz)), Rr @ A3((1, 0, 0)), Rr @ A3((0, 0, 1)), .200, 6, 'sub', 0, w=.10); b.stroke('seal', [M.hold((np.cos(a)*.124, .33, hz+np.sin(a)*.124)) for a in np.linspace(0, 6.2, 9)], .010, 'sub', m=14, up=Rr @ A3((0, 1, 0)))
    b.pt('tip', 'handR', M.hold((0, .10, .95))); b.pt('base', 'handR', M.hold((0, 0, .25))); b.pt('head', 'head', hp((0, 2.03, .17))); b.pt('chest', 'chest', (0, 1.45, 0)); b.pt('center', 'chest', (0, 1.25, 0)); b.pt('mouth', 'head', hp((0, 1.91, .42))); return b

# ================= リザードマン =================
LIZ = Mon('liz', (0, .860, -.020), (0, .985, -.045), (0, 1.180, -.055), (0, 1.420, .030), (0, 1.480, .085), (0, 1.575, .165), (.045, 1.400, .0), (.200, 1.350, -.012), .290, .285, (.108, .815, -.010), (.150, .465, .050), (.138, .100, -.050), (.158, .030, .110), q=1.50, bk=1.22, ad=52, az=.14, rad=dict(arm=.062, fore=.055, hand=.055, leg=.090, shin=.062, foot=.050, toe=.05, head=.13, neck=.08))
LIZ.add('bone', 'jaw', 'head', (0, 1.530, .175), (0, 1.490, .42), .05); LIZ.add('pair', 'eye', 'head', (.062, 1.630, .245)); LIZ.add('chain', 't', 'hips', [(0, .860, -.120), (0, .730, -.330), (0, .520, -.560), (0, .320, -.820), (0, .185, -1.110), (0, .110, -1.420), (0, .085, -1.720)], [.12, .11, .09, .07, .06, .05]); LIZ.add('bone', 'vi1', 'hips', (-.175, .850, .075), (-.195, .720, .080), .04)
@mon('mon_lizard', LIZ)
def lizardman():
    """沼のやり使い。とさかは破れた頁、やりの穂先は大きなペン先、左腕には読めない石板のかけら"""
    M = LIZ; BS = '#5c8f82'; b = M.start('lizard', 1.0, dict(main=BS, sub='#dcd0a2', trim='#d8bd78', hair='#efe3c6', skin='#c06a5c', leather=INK, metal='#b8a26a', glow='#ffe58c')); LT = to(BS, '#dccf9e'); DK = to(BS, INK); DP = to(BS, '#33605e')
    # 頭
    sk = U(.035, ell((0, 1.605, .150), (.088, .082, .115)), pipe([(0, 1.590, .18), (0, 1.572, .31), (0, 1.552, .43)], [.082, .066, .046], .78, (0, 1, 0)), ell((.052, 1.655, .200), (.034, .022, .070), rotm((0, 0, 1), -20)).mir(), ell((.062, 1.560, .150), (.045, .055, .075)).mir(), pipe([(0, 1.420, .020), (0, 1.500, .070), (0, 1.585, .120)], [.088, .082, .080])); sk = D(.008, sk, S(lambda p: np.maximum(p[:, 1]-1.540-.010*np.sin((p[:, 2]-.2)*26), .175-p[:, 2]))); sk = D(.008, sk, ell((.066, 1.628, .250), (.024, .020, .032)).mir()); sk = D(.002, sk, ell((.020, 1.580, .445), (.008, .007, .010)).mir())
    spot = lambda v: ss(.56, .70, noise(v*[1, 1, .7], 13, 31, 2)); hf = lambda v, n: np.clip(mix(mix(1.05-.26*ss(.2, .95, n[:, 1])-.15*noise(v, 16, 3, 2), .55*spot(v)*ss(-.2, .3, n[:, 1]), DP), np.clip(ss(-.05, -.6, n[:, 1])+ss(1.565, 1.545, v[:, 1])*ss(.2, .3, v[:, 2])+ss(.5, .9, n[:, 2])*ss(1.56, 1.50, v[:, 1]), 0, 1), LT), .1, 2)
    b.add(sk, 620, 'main', 'scale', ['neck', 'head'], tint=hf, step=.0125, name='head', gloss=.5); jw = U(.015, pipe([(-.070, 1.530, .170), (-.054, 1.516, .300), (0, 1.510, .415), (.054, 1.516, .300), (.070, 1.530, .170)], [.026, .027, .027, .027, .026], .8, (0, 1, 0)), ell((0, 1.520, .25), (.060, .020, .12))); b.add(D(.004, jw, slab(1, 1.532, 3)), 150, 'sub', 'scale', rigid='jaw', tone=.47, step=.0125, gloss=.4); b.add(ell((0, 1.537, .27), (.056, .016, .12)), 36, 'skin', 'none', rigid='head', tone=.34, step=.016, gloss=.6)
    b.add(pipes([([(sx*x, 1.545, z), (sx*x*1.02, 1.545-h, z+.004)], [r, .001], None, None, 2) for sx in (-1, 1) for x, z, h, r in ((.026, .428, .026, .0075), (.044, .375, .018, .006), (.053, .325, .022, .0065), (.060, .270, .016, .0055))]), 90, None, 'bone', rigid='head', col=TOOTH, step=.0062, gloss=.5)
    for sx in (-1, 1): d = nz((sx*.72, .20, .66)); b.eye('eyeL' if sx > 0 else 'eyeR', (sx*.0640, 1.6300, .2520), .0245, d, nz((sx*-.35, 1, 0)), ((1.0, INK, 0), (.86, 'glow', .38)), 10, .5, (1.0, .84), slit=(.17, .66, INK), hi=False)
    # 破れた頁のとさか(頭から背へ)
    for i, (y, z, l, w, up, bk) in enumerate(((1.660, .245, .085, .040, .95, -.55), (1.685, .175, .150, .055, .90, -.75), (1.680, .095, .185, .062, .75, -.95), (1.620, .030, .180, .060, .55, -1.0), (1.530, -.030, .165, .056, .42, -1.0), (1.420, -.085, .150, .054, .35, -1.0), (1.290, -.130, .135, .050, .28, -1.0), (1.150, -.150, .115, .046, .20, -1.0))):
        d = nz((0, up, bk)); p0 = A3((0, y-.015, z)); sd = .02*(-1)**i; b.card(np.stack([p0, p0+d*l*.45+A3((sd*.5, 0, 0)), p0+d*l*.80+A3((sd, 0, 0)), p0+d*l+A3((sd*1.4, .01, .02))]), [w*.75, w, w*.86, w*.30], (1, 0, .05*(-1)**i), [('head' if i < 4 else 'neck' if i < 5 else 'chest')]*4, 'hair', 'paper', tone=.55-.03*(i % 2), tone2=.50, ridge=.10, tint=lambda t, k, i=i: np.clip(1.10-.80*ss(.62, 1.05, t+.12*np.sin(k*3+i*2)), .1, 1.2))
    # 体と尾
    tor = U(.045, pipe([(0, .830, -.010), (0, .960, -.012), (0, 1.140, -.030), (0, 1.300, -.030), (0, 1.410, .010)], [.128, .136, .152, .148, .100], .82, (0, .1, 1)), ell((.070, 1.255, .062), (.080, .070, .050)).mir(), cap((.045, 1.392, -.015), (.185, 1.348, -.012), .066, .070).mir(), ell((0, 1.330, -.080), (.120, .080, .070))); TP = [(0, .880, -.030), (0, .840, -.140), (0, .720, -.330), (0, .515, -.560), (0, .320, -.820), (0, .185, -1.110), (0, .110, -1.420), (0, .075, -1.740)]; tl = pipe(TP, [.120, .118, .100, .082, .064, .048, .034, .008], .94, (1, 0, 0))
    arm, leg, cl = limbs(M, [.066, .058, .046, .055, .040], [.098, .088, .060, .060, .044], 3, 1.15, 1.10, .034, 1.15, 1.18, .028, .034, 3, .008); bd = U(.030, tor, arm.mir(), leg.mir(), tl); lm = lambda v, n: ss(.0, .06, v[:, 2])*ss(.75, .85, v[:, 1])*ss(.125, .080, np.abs(v[:, 0]))+ss(-.35, -.85, n[:, 1])*(v[:, 2] < -.15)*.9; sk0 = inkskin(M, BS, '#dccf9e', lm, (.64, .84), .10, 1.05)
    def tint(v, n): m = (.65*spot(v)*ss(-.4, .3, n[:, 1]-n[:, 2]*.5))[:, None]; k = ss(-1.18, -1.40, v[:, 2]+.12*(noise(v*[1, 1, .3], 12, 4)-.5))[:, None]; band = .10*(np.sin(v[:, 1]*70) > .5)*lm(v, n); return np.clip((sk0(v, n)-band[:, None])*(1-m)+m*DP*sk0(v, n), .06, 2)*(1-k)+k*DK
    b.add(bd, 1500, 'main', 'scale', TOR+ARM+LEGS+['t*'], tint=tint, step=.0165, name='body', gloss=.5); b.add(cl, 96, 'trim', 'bone', ['hand', 'fing', 'toe'], tone=.45, step=.0105, gloss=.6, it=0)
    b.add(U(.003, pipes([tuft((0, .09+.02*i, -1.50+.06*i), (0, .55, -1), (1, 0, 0), .20, .034, .2, .35, .05) for i in range(3)], .01)), 80, 'leather', 'none', rigid='t6', step=.012, gloss=.8)
    # 身につけたもの: 革の腰巻き、胸の帯、墨つぼ、文字の首飾り
    skirtsheet(b, 'trim', .905, .600, (.165, .142), (.228, .200), 12, 2, 'leather', .40, .28, .06, (4, .10), (0, -.010), .006, lambda u, t, V: np.clip((1.1-.5*ss(.6, 1, t)-.25*noise(V, 14, 2))[:, None]*A3([[1.0, .82, .70]]), .1, 1.4)); b.add(I(.004, bd.off(.014), slab(1, .880, .922), slab(0, -.20, .20), slab(2, -.16, .3)), 140, 'leather', 'leather', ['hips', 'spine'], tone=1.5, step=.016, gloss=.4)
    b.add(strap(tor, (-.150, 1.345, .08), (.135, .98, .09), .017, .009), 150, 'leather', 'leather', ['spine', 'chest'], tone=1.45, step=.0145, gloss=.4); b.add(U(.006, rev((-.195, .690, .080), [(0, .034), (.010, .042), (.060, .042), (.078, .022), (.098, .020), (.104, .026), (.112, .026)]), cap((-.180, .800, .078), (-.172, .870, .070), .006, .006)), 130, 'metal', 'none', rigid='vi1', step=.009, gloss=.95, tone=.42, tint=lambda v, n: np.where((v[:, 1] < .762)[:, None], A3([[.12, .10, .22]]), 1.0))
    for i, a in enumerate(np.linspace(-1.05, 1.05, 5)): b.add(box((np.sin(a)*.112, 1.338-.055*np.cos(a), .052+.075*np.cos(a)), (.017, .020, .008), .005, rotm((0, 1, 0), np.degrees(a)*.8)), 24, 'hair', 'bone', rigid='chest', step=.010, tone=.52, gloss=.5)
    # 石板のかけら(左腕)
    R = A3(np.stack([M.ad, M.Z, M.N], 1)); c = M.P(-.075, .010, -.060); sl = I(.004, box(c, (.215, .175, .024), .006, R), S(lambda p: ((p-c) @ R) @ nz((.75, .66, 0))-.205), S(lambda p: ((p-c) @ R) @ nz((-.80, .60, 0))-.225), S(lambda p: ((p-c) @ R) @ nz((.40, -.92, 0))-.185-.02*np.sin(((p-c) @ R)[:, 0]*50))); b.add(rough(sl, .004, 16, 3), 200, None, 'stone', rigid='foreL', col='#8f8c86', step=.014, name='tab', gloss=.15, tint=lambda v, n: 1.1-.3*noise(v, 12, 2)); o = c-M.N*.05*M.q; u_ = M.Z; v_ = -M.ad
    for i, (x, y, g_) in enumerate(((-.075, .085, 2), (.065, .090, 9), (-.070, -.045, 7), (.070, -.050, 4))): b.glyph('tab', o+u_*x+v_*y, u_, v_, .115, g_, 'leather', 0, w=.10, gloss=.2)
    b.add(U(0, *[torus(c+M.ad*x+M.N*.050, .062, .010, M.ad) for x in (-.09, .10)]), 90, 'leather', 'leather', rigid='foreL', tone=1.4, step=.012)
    # ペン先のやり
    b.add(M.held(cap((0, 0, -.80), (0, 0, .82), .0145, .0145)), 60, 'leather', 'wood', rigid='handR', tone=2.6, step=.014, bb=hbb(M, (-.03, -.03, -.84), (.03, .03, .86))); nibw = lambda z: np.interp(z, (.80, .90, 1.02, 1.12, 1.30), (.018, .040, .052, .034, .000)); nib = S(lambda p: np.maximum(np.abs(p[:, 0]+.35*p[:, 1]**2/.05)-.0065, np.maximum((np.abs(p[:, 1])-nibw(p[:, 2]))*.75, np.maximum(.80-p[:, 2], p[:, 2]-1.30)))); nib = D(.002, nib, cyl((-.05, 0, 1.015), (.05, 0, 1.015), .012), box((0, 0, 1.16), (.05, .0022, .145), 0)); b.add(M.held(U(.004, nib, cyl((0, 0, .77), (0, 0, .84), .021))), 230, 'metal', 'metal', rigid='handR', step=.0085, tone=.55, gloss=.9, sn=.004, bb=hbb(M, (-.05, -.07, .74), (.05, .07, 1.33)), tint=lambda v, n: 1-.88*ss(1.10, 1.17, ((v-M.frame()[0]) @ M.frame()[1])[:, 2]))
    b.add(M.held(pipes([tuft((0, sy*.012, .78), (0, sy*.5, -1), (1, 0, 0), .16+.03*k, .018, .1*sy, .4, .2) for k, sy in ((0, 1), (1, -1))], .004)), 60, 'skin', 'cloth', rigid='handR', step=.0105, tone=.50, bb=hbb(M, (-.05, -.16, .5), (.05, .16, .82)))
    b.pt('tip', 'handR', M.hold((0, 0, 1.28))); b.pt('base', 'handR', M.hold((0, 0, .70))); b.pt('head', 'head', (0, 1.60, .16)); b.pt('chest', 'chest', (0, 1.22, 0)); b.pt('center', 'chest', (0, 1.08, 0)); b.pt('mouth', 'head', (0, 1.53, .46)); return b

# ================= 書き出し =================
CACHE2 = os.path.join(HERE, '__pycache__', 'folkmon'); ROOT2 = os.path.join(HERE, '../../assets/models/people')
def make2(n):
    fn, kind = OUT2[n]; b = fn(); g, sk = b.build(); k0 = next(iter(g)); r = {n if i == 0 else n+'_'+k: m for i, (k, m) in enumerate(g.items())}
    for m in r.values(): m['skel'] = kind; m.setdefault('meta', dict(pal=b.meta['pal']))
    os.makedirs(CACHE2, exist_ok=True); pickle.dump((r, kind), open(os.path.join(CACHE2, n+'.pkl'), 'wb')); return n
def skel2(M):
    b = M.start('x'); return b.skel()
if __name__ == '__main__':
    from multiprocessing import Pool
    sel = [a for a in sys.argv[1:] if a != 'pack']; todo = [n for n in OUT2 if any(x in n for x in sel)] if sel else ([] if 'pack' in sys.argv else list(OUT2))
    if len(todo) > 1:
        with Pool(2) as p: list(p.imap_unordered(make2, todo, chunksize=1))
    else: [make2(n) for n in todo]
    os.makedirs(ROOT2, exist_ok=True); parts = []; tot = 0; L = lambda v: [round(float(x), 5) for x in v]
    for n in OUT2:
        f = os.path.join(CACHE2, n+'.pkl')
        if not os.path.exists(f): print('まだない:', n); continue
        r, kind = pickle.load(open(f, 'rb'))
        for k, m in r.items(): tot += write_bin(os.path.join(ROOT2, k+'.bin'), {k: m}, {}); parts.append(k)
    json.dump({'skels': {k: skel2(M) for k, M in KINDS.items()}, 'H': {k: L(M.H) for k, M in KINDS.items()}, 'grip': {k: [L(M.grip), L(M.ad), L(M.N)] for k, M in KINDS.items()}, 'parts': sorted(parts)}, open(os.path.join(ROOT2, 'more.json'), 'w'), separators=(',', ':')); print(tot//1024, 'KB', len(parts), '部品')
