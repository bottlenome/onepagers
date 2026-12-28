"""人の体: 骨格・素体・頭・髪・手足"""
from sdf import *
SKIN = '#f0c8a8'
BONES = ['hips','spine','chest','neck','head','clavL','armL','foreL','handL','fingL','clavR','armR','foreR','handR','fingR','legL','shinL','footL','toeL','legR','shinR','footR','toeR',
         'skF1','skF2','skB1','skB2','skL1','skL2','skR1','skR2','cpL1','cpL2','cpL3','cpM1','cpM2','cpM3','cpR1','cpR2','cpR3','hrB1','hrB2','hrB3','hrL1','hrL2','hrR1','hrR2']
PAR = dict(hips=None, spine='hips', chest='spine', neck='chest', head='neck', clavL='chest', armL='clavL', foreL='armL', handL='foreL', fingL='handL', clavR='chest', armR='clavR', foreR='armR', handR='foreR', fingR='handR',
           legL='hips', shinL='legL', footL='shinL', toeL='footL', legR='hips', shinR='legR', footR='shinR', toeR='footR', skF1='hips', skF2='skF1', skB1='hips', skB2='skB1', skL1='hips', skL2='skL1', skR1='hips', skR2='skR1',
           cpL1='chest', cpL2='cpL1', cpL3='cpL2', cpM1='chest', cpM2='cpM1', cpM3='cpM2', cpR1='chest', cpR2='cpR1', cpR3='cpR2', hrB1='head', hrB2='hrB1', hrB3='hrB2', hrL1='head', hrL2='hrL1', hrR1='head', hrR2='hrR1')
IX = {b: i for i, b in enumerate(BONES)}

class Body:
    def __init__(s, kind='A'):
        s.kind = kind; k = dict(A=dict(h=1.0, sh=.166, hip=.088, bulk=1.0, leg=1.0), B=dict(h=.945, sh=.137, hip=.084, bulk=.84, leg=1.0), C=dict(h=1.10, sh=.205, hip=.100, bulk=1.32, leg=1.0))[kind]
        h, sh, hp, bk = k['h'], k['sh'], k['hip'], k['bulk']; s.h, s.sh, s.hp, s.bk = h, sh, hp, bk; Y = lambda y: y*h
        a = np.radians(43); d = np.array([np.cos(a), -np.sin(a), 0]); s.ad = d; S0 = np.array([sh, Y(1.385), -.012]); E = S0 + d*.262*h + [0, 0, -.006]; W = E + d*.236*h + [0, 0, .016]; Hn = W + d*.085*h
        J = dict(hips=(0, Y(.965), 0), spine=(0, Y(1.065), -.006), chest=(0, Y(1.195), -.012), neck=(0, Y(1.425), -.016), head=(0, Y(1.505), -.004), clavL=(.028, Y(1.388), .004), armL=S0, foreL=E, handL=W, fingL=Hn,
                 legL=(hp, Y(.935), 0), shinL=(hp+.004, Y(.510), .008), footL=(hp+.005, Y(.088), -.014), toeL=(hp+.010, .026, .098*h),
                 skF1=(0, Y(.93), .10*bk), skF2=(0, Y(.68), .13*bk), skB1=(0, Y(.93), -.10*bk), skB2=(0, Y(.68), -.13*bk), skL1=(.13*bk, Y(.93), 0), skL2=(.17*bk, Y(.68), 0),
                 cpL1=(.13*bk, Y(1.36), -.10*bk), cpL2=(.17*bk, Y(1.02), -.16*bk), cpL3=(.20*bk, Y(.66), -.20*bk), cpM1=(0, Y(1.37), -.12*bk), cpM2=(0, Y(1.02), -.19*bk), cpM3=(0, Y(.66), -.24*bk))
        s.H = np.array([0, Y(1.505)+.098, .010]); H = s.H
        J.update(hrB1=H+[0, .02, -.115], hrB2=H+[0, -.14, -.135], hrB3=H+[0, -.32, -.14], hrL1=H+[.085, -.02, .035], hrL2=H+[.095, -.14, .045])
        for b in list(J):
            if b[-1] == 'L' or (len(b) == 4 and b[2] == 'L'): q = np.array(J[b], float); J[b[:-1]+'R' if b[-1] == 'L' else b[:2]+'R'+b[3]] = q*[-1, 1, 1]
        s.J = {b: np.array(J[b], F) for b in BONES}; s.build()
    def skel(s): return [[b, -1 if PAR[b] is None else IX[PAR[b]], [round(float(x), 5) for x in s.J[b]]] for b in BONES]
    def segs(s, names):          # 重み計算用の骨の線分
        J = s.J; h, bk = s.h, s.bk; o = []; tip = dict(hips=J['spine'], spine=J['chest'], chest=J['neck'], neck=J['head'], head=J['head']+[0, .16, 0], clavL=J['armL'], armL=J['foreL'], foreL=J['handL'], handL=J['fingL'], fingL=J['fingL']+A3(s.ad)*.08, legL=J['shinL'], shinL=J['footL'], footL=J['toeL'], toeL=J['toeL']+[0, 0, .05])
        r = dict(hips=.13, spine=.125, chest=.14, neck=.055, head=.10, clav=.075, arm=.052, fore=.042, hand=.036, fing=.03, leg=.082, shin=.055, foot=.045, toe=.035)
        for n in names:
            b = n if n in tip else None
            if n[-1] == 'R' and n[:-1] in ('clav', 'arm', 'fore', 'hand', 'fing', 'leg', 'shin', 'foot', 'toe'): a = J[n]; c = tip[n[:-1]+'L']*[-1, 1, 1]; k = n[:-1]
            elif n in tip: a = J[n]; c = tip[n]; k = n[:-1] if n[-1] == 'L' else n
            else: raise KeyError(n)
            if n == 'hips': a = J['hips'] - A3([0, .03, 0]); 
            o.append((IX[n], a, c, r[k]*(bk if k in ('hips', 'spine', 'chest') else 1)))
        return o
    def build(s):
        J, h, bk, sh, hp = s.J, s.h, s.bk, s.sh, s.hp; Y = lambda y: y*h; f = s.kind == 'B'; w = bk
        # 胴
        chest = ell((0, Y(1.265), -.006), (.146*w, .150*h, .098*w)); belly = ell((0, Y(1.10), .002), ((.100 if f else .112)*w, .12*h, .080*w)); hips = ell((0, Y(.975), -.004), ((.150 if f else .134)*w, .092*h, .100*w))
        traps = cap((.03, Y(1.392), -.018), (sh*1.0, Y(1.386), -.014), .044*w, .047*w).mir(); s.neck = cap((0, Y(1.39), -.020), (0, Y(1.52), -.002), .050*w**.6, .044*w**.6); bust = U(.05, ell((.052, Y(1.262), .066), (.050, .050, .044))).mir() if f else ell((.055*w, Y(1.285), .058*w), (.068*w, .056, .040*w)).mir()
        s.torso = U(.06, chest, belly, hips, traps, bust, s.neck)
        a, e, wr = J['armL'], J['foreL'], J['handL']; k = w**.75
        s.armL = U(.03, ell(a+[.004, -.004, 0], (.056*k, .058*k, .056*k)), cap(a, e, .047*k, .037*k), cap(e, e*.55+wr*.45, .038*k, .036*k), cap(e*.55+wr*.45, wr, .036*k, .0255*k)); s.arm = s.armL.mir()
        g, n, t = J['legL'], J['shinL'], J['footL']; s.legL = U(.05, cap(g+[0, -.01, 0], n, .073*k, .045*k), cap(n, t, .043*k, .029*k), ell(n*.68+t*.32+[0, 0, -.018], (.041*k, .10*h, .043*k)), ell(g+[-.01, -.02, -.028], (.076*k, .09, .074*k))); s.leg = s.legL.mir()
        s.footL = U(.03, ell(t+[0, -.03, -.012], (.036, .045, .046)), cap(t+[.001, -.040, .02], J['toeL']+[0, .012, .015], .036, .030), box(J['toeL']+[-.001, .002, -.045], (.038, .028, .13), .024)); s.foot = I(.012, s.footL.mir(), slab(1, .002, 9))
        s.body = U(.035, s.torso, s.arm, s.leg)
        # 手: 軽くにぎった形
        D = A3(s.ad); Z = A3([0, 0, 1]); N = np.cross(D, Z); N = N/np.linalg.norm(N)  # N: 手のひらの向き(体の内側・下)
        if N[0] > 0: N = -N
        o = wr; q = .92*h*k**.5; P = lambda al, z, nn: o + D*al*q + Z*z*q + N*nn*q; R = A3(np.stack([D, Z, N], 1)); prt = [box(P(.045, .002, .004), (.040*q, .038*q, .0155*q), .014*q, R), cap(o - D*.01, P(.03, 0, 0), .0262*q, .027*q)]
        for i, (z, L, c) in enumerate([(.0285, .92, .8), (.0095, 1.0, .9), (-.0095, .95, 1.0), (-.0270, .80, 1.1)]):
            a0 = P(.082, z, .002); a1 = P(.082+.034*L, z*1.02, .002+.012*c); a2 = P(.082+.052*L, z*1.02, .002+.036*c); a3 = P(.082+.046*L, z*1.0, .002+.054*c); prt += [cap(a0, a1, .0104*q, .0098*q), cap(a1, a2, .0098*q, .0090*q), cap(a2, a3, .0090*q, .0078*q)]
        prt += [cap(P(.022, .030, .006), P(.055, .050, .022), .0145*q, .0112*q), cap(P(.055, .050, .022), P(.080, .044, .037), .0112*q, .0088*q)]
        s.handL = U(.007, *prt); s.hand = s.handL.mir(); s.grip = P(.092, 0, .030); s.gN, s.gD = N, D
        s.head_()
    def head_(s):
        H = s.H; f = s.kind != 'C'; c = s.kind == 'C'; o = lambda x, y, z: H + A3([x, y, z]); jw = 1.16 if c else 1.0
        cran = ell(o(0, .030, -.014), (.0890, .098, .105)); face = ell(o(0, -.018, .026), (.0695*jw**.5, .086, .078)); chin = ell(o(0, -.098, .060), (.017*jw, .019*jw, .022)); jaw = cap(o(.0470*jw, -.040, .006), o(.008, -.096, .056), .0205, .0165).mir(); chk = ell(o(.0315, -.036, .054), (.033, .036, .034)).mir()
        base = U(.045, cran, face, chin, jaw, chk); sock = ell(o(.0375, -.003, .1165), (.031, .021, .016)).mir(); base = D(.022, base, sock)
        nose = cap(o(0, .000, .0945), o(0, -.034, .1100), .0036, .0052 if not c else .0088); lip = ell(o(0, -.0640, .0905), (.015, .0070, .0060)); base = U(.012, base, nose); base = U(.016, base, lip)
        s.skull = base; ear = U(.006, ell(o(.0885, -.010, -.006), (.0085, .028, .0185), rotm((0, 1, 0), -18)), cap(o(.086, -.034, .0), o(.088, -.030, .004), .008, .008)); s.ear = D(.006, ear, ell(o(.097, -.006, -.001), (.006, .017, .010))).mir()
        s.elf = U(.008, tube([o(.086, -.022, .004), o(.100, -.004, -.012), o(.124, .020, -.034), o(.156, .048, -.062)], [.012, .0165, .0125, .0025], .5, A3([.45, .2, 1]))).mir(); s.headn = U(.03, base, cap(o(0, -.075, -.014), o(0, -.20, -.026), .048, .050))
    # ---- 髪の道具 ----
    def scalp(s, az, el, off=0.0):
        a, e = np.radians(az), np.radians(el); d = np.array([np.sin(a)*np.cos(e), np.sin(e), np.cos(a)*np.cos(e)]); r = np.array([.0920, .1010, .1080]) + off; return s.H + np.array([0, .030, -.014]) + d*r, d/np.linalg.norm(d)
    def lock(s, az, el, L, w, to=None, lift=(.002, .012), drop=-14, out=0.0, sq=.42, n=9, tip=.12, sway=0.0, gz=0.0, wave=0.0, ph=0.0, root=.55, turn=1.0):
        """頭皮にそって流れ、drop 度より下では垂れる一房。to: 終わりの方位"""
        to = az if to is None else to; p = []; nr = []; R = .105; free = None; st = L/(n-1); e = el
        for i in range(n):
            t = i/(n-1); a = az + (to-az)*(t**turn); of = lift[0] + (lift[1]-lift[0])*np.sin(min(t*1.25, 1)*np.pi*.5)
            if e > drop: q, d = s.scalp(a, e, of); p.append(q); nr.append(d); e -= np.degrees(st/R)
            else:
                if free is None: free = (p[-1].copy(), nr[-1].copy()); 
                hd = np.array([nr[-1][0], 0, nr[-1][2]]); hd /= max(np.linalg.norm(hd), 1e-6); q = p[-1] + np.array([0, -1, 0])*st*np.sqrt(max(.05, 1-out*out)) + hd*out*st + np.array([sway*st, 0, gz*st]) + np.array([np.cos(ph+t*7), 0, np.sin(ph+t*7)])*wave; p.append(q); nr.append(hd*.8 + nr[-1]*.2)
        W = [w*(root + (1-root)*min(1, i/(n-1)*3.2))*(1 if i/(n-1) < .45 else 1-(1-tip)*((i/(n-1)-.45)/.55)**1.5) for i in range(n)]; return tube(p, W, sq, nr)
