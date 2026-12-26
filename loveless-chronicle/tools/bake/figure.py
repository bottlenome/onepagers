"""人物を部品から組み立てる。配色枠: 1主布 2副布 3縁飾り 4髪 5肌 6革 7金属 8光"""
from body import *
import hair as HR
SL = dict(main=1, sub=2, trim=3, hair=4, skin=5, leather=6, metal=7, glow=8); SF = dict(none=0, cloth=1, leather=2, metal=3, wood=4, bone=12, paper=14, hair=15, scale=10, fur=11, face=16)
ARM_L = ['clavL', 'armL', 'foreL']; ARM_R = ['clavR', 'armR', 'foreR']; TOR = ['hips', 'spine', 'chest', 'neck']; LEGS = ['legL', 'shinL', 'legR', 'shinR']; UP = TOR + ARM_L + ARM_R

class Fig:
    def __init__(s, kind='A', detail=1.0): s.B = Body(kind); s.P = []; s.detail = detail; s.sheets = []
    Y = lambda s, y: y*s.B.h
    def add(s, sdf, tris, slot, surf='cloth', bones=None, rigid=None, tone=.5, col=None, gloss=.15, em=0.0, step=.0075, power=5, it=5, skirt=0.0, shade=None, bb=None, ao=.9, custom=None):
        s.P.append(dict(sdf=sdf, tris=int(tris*s.detail), slot=SL.get(slot, slot) if slot else 0, surf=SF[surf], bones=bones, rigid=rigid, tone=tone, col=col, gloss=gloss, em=em, step=step, power=power, it=it, skirt=skirt, shade=shade, bb=bb, ao=ao, custom=custom)); return sdf
    # ---- 服の部品(距離関数を返す) ----
    def torso(s, off, y0=0, y1=1.40, k=.004): return I(k, s.B.torso.off(off), slab(1, s.Y(y0), s.Y(y1)))
    def armt(s, p): a = s.B.J['armL']; return (np.stack([np.abs(p[:, 0]), p[:, 1], p[:, 2]], 1) - a) @ A3(s.B.ad)/(.498*s.B.h)   # 0=肩 .53=肘 1=手首
    def sleeve(s, off, t1, flare=0.0, t0=-.15, puff=0.0, droop=0.0, k=.004, th=None):
        B = s.B
        def f(p):
            t = s.armt(p); o = off + flare*np.clip(t, 0, 1.2)**2 + puff*np.exp(-((t-.12)/.16)**2); q = p.copy(); q[:, 0] = np.abs(q[:, 0])
            if droop: q[:, 1] += droop*np.clip((t-.35)/.65, 0, 1)**2*np.clip((B.J['handL'][1] + (1-t)*.34*B.h - q[:, 1])/.12 + .5, 0, 1)
            d = B.armL(q) - o; d = d if th is None else np.maximum(d, -(d + th)); return np.maximum(d, np.maximum(t-t1, t0-t)*.498*B.h)
        return S(f)
    def leg(s, off, y0, y1, flare=0.0, bag=0.0):
        def f(p): t = np.clip((s.Y(y1)-p[:, 1])/max(s.Y(y1-y0), .01), 0, 1); return np.maximum(s.B.leg(p) - off - flare*t - bag*np.sin(t*np.pi), np.maximum(s.Y(y0)-p[:, 1], p[:, 1]-s.Y(y1)))
        return S(f)
    def skirt(s, y0, y1, r0, r1, **k): b = s.B.bk; return flare(s.Y(y0), s.Y(y1), (r0[0]*b, r0[1]*b), (r1[0]*b, r1[1]*b), **k)
    def boots(s, y=.36, off=.009, cuff=.012, tris=1500, sole=True, **k):
        B = s.B; a = U(.02, s.leg(off, .03, y), I(.006, B.foot.off(off), slab(1, .0, s.Y(.16)))); s.add(I(.004, a, slab(1, .001, 9)), tris, 'leather', 'leather', bones=LEGS+['footL', 'toeL', 'footR', 'toeR'], gloss=.35, tone=k.get('tone', .46))
        if cuff: s.add(s.leg(off+cuff, y-.045, y+.004), 420, 'leather', 'leather', bones=LEGS, gloss=.35, tone=.60)
        if sole: s.add(I(.003, B.foot.off(off+.004), slab(1, 0.0, .016)), 300, 'leather', 'leather', bones=['footL', 'toeL', 'footR', 'toeR'], tone=.26)
    def gloves(s, t0=.70, off=.004, slot='leather', surf='leather', cuff=.010, tone=.5):
        B = s.B; s.add(U(.01, B.hand.off(off*.6), I(.004, s.sleeve(off+.003, 1.06, t0=t0), slab(0, -9, 9))), 1700, slot, surf, bones=['foreL', 'handL', 'fingL', 'foreR', 'handR', 'fingR'], tone=tone, gloss=.3, step=.0055)
        if cuff: s.add(s.sleeve(off+cuff, t0+.10, t0=t0-.02), 380, slot, surf, bones=['foreL', 'foreR'], tone=tone+.12, gloss=.3)
    def hands(s): s.add(s.B.hand, 1500, 'skin', 'none', bones=['foreL', 'handL', 'fingL', 'foreR', 'handR', 'fingR'], step=.005, gloss=.12)
    def arms(s, t0=.2): s.add(s.sleeve(0, 1.03, t0=t0), 900, 'skin', 'none', bones=ARM_L+ARM_R, gloss=.12)
    def legs(s, y0=.05, y1=.8): s.add(s.leg(0, y0, y1), 900, 'skin', 'none', bones=LEGS, gloss=.12)
    def neck(s): s.add(I(.004, U(.05, s.B.torso, s.B.neck), slab(1, s.Y(1.30), s.Y(1.50))), 700, 'skin', 'none', bones=['chest', 'neck', 'head', 'clavL', 'clavR'], gloss=.1)
    def belt(s, y=1.0, off=.016, w=.022, slot='leather', buckle=True, pouch=(), tilt=0.0):
        B = s.B; R = rotm((0, 0, 1), tilt); c = A3((0, s.Y(y), 0)); band = I(.003, B.torso.off(off), slab(1, s.Y(y)-w, s.Y(y)+w)) if not tilt else I(.003, B.torso.off(off), S(lambda p: np.abs(((p-c) @ R)[:, 1]) - w)); s.add(band, 620, slot, 'leather', bones=['hips', 'spine'], gloss=.4, tone=.42)
        z = .100*B.bk+off
        if buckle: s.add(D(.002, box((0, s.Y(y), z+.004), (.026, w*1.22, .007), .005), box((0, s.Y(y), z+.008), (.015, w*.66, .03), .003)), 260, 'trim', 'metal', rigid='hips', gloss=.8)
        for a, sc in pouch:
            r = np.radians(a); R2 = rotm((0, 1, 0), a); q = (np.sin(r)*(.150*B.bk+off), s.Y(y)-.050*sc, np.cos(r)*(.108*B.bk+off)); s.add(U(.006, box(q, (.036*sc, .038*sc, .020*sc), .012, R2), box(A3(q)+A3([0, .024*sc, 0]), (.039*sc, .018*sc, .024*sc), .010, R2)), 300, 'leather', 'leather', rigid='hips', gloss=.3, tone=.55)
    def hem(s, y0, y1, r0, r1, w=.02, off=.007, slot='trim', surf='cloth', t=1.0, **k):   # すその縁飾り。flare と同じ形の下端だけ
        f = lambda e: s.skirt(y0, y1, r0, r1, **{**k, 'th': k.get('th', .008)+off}); s.add(I(.002, f(0), slab(1, s.Y(y1)-.002, s.Y(y1)+w)), 700, slot, surf, skirt=1, bones=['hips'], gloss=.4)
    # ---- 布(肩から垂れる外套など) ----
    def cape(s, y0=1.40, y1=.42, w0=.17, w1=.34, slot='main', slot2='sub', nu=12, nv=14, trim=.03, z0=-.11, split=0, wrap=1.0, scallop=0.0, off=0.0):
        B = s.B; b = B.bk; vs = []; W = np.zeros(((nu+1)*(nv+1), len(BONES))); Y0, Y1 = s.Y(y0), s.Y(y1)
        for j in range(nv+1):
            v = j/nv; hw = (w0 + (w1-w0)*v**.8)*b
            for i in range(nu+1):
                u = i/nu*2-1; a = u*wrap*(1.25-.45*v); x = np.sin(a)/np.sin(max(wrap*(1.25-.45*v), .01))*hw if wrap else u*hw; z = z0*b - off - .14*b*v**1.3 + (1-np.cos(a))*(.13*b)*(1-.35*v) + .018*np.sin(u*7+v*2)*v; y = Y0 + (Y1-Y0)*v - (1-np.cos(a))*.02*(1-v) + (scallop*np.abs(np.sin(u*np.pi*2.5)) if j == nv else 0); vs.append((x, y, z))
                k = j*(nu+1)+i; cu = np.array([max(0, -u), 1-abs(u), max(0, u)]); q = v*3; lv = np.array([max(0, 1-abs(q-m)) for m in range(4)]); names = ['cpR', 'cpM', 'cpL']; W[k, IX['chest']] += lv[0]
                for c in range(3):
                    for m in range(3): W[k, IX[names[c]+str(m+1)]] += cu[c]*lv[m+1]
        s.sheets.append(dict(v=A3(vs), nu=nu, nv=nv, W=W, slot=SL[slot], slot2=SL[slot2], trim=trim, th=.006))
    # ---- 組み立て ----
    def head(s, style=None, skin=True, elf=False, beard=None, ornament=None, hair_tris=3200, neck=True):
        B = s.B; H = B.H; s.add(B.headn, 2400, 'skin', 'face', bones=['neck', 'head'], step=.0045, gloss=.12, it=2, ao=.55, custom='face'); s.add(B.elf if elf else B.ear, 420, 'skin', 'none', rigid='head', step=.0032, gloss=.1)
        if style: s.hair(style, hair_tris)
        if beard is not None: s.add(HR.beard(B, *beard), 1100, 'hair', 'hair', rigid='head', step=.0042, gloss=.35, custom='hair')
    def hair(s, fn, tris=3200):
        h = fn(s.B); extra = None
        if isinstance(h, tuple): h, extra = h
        s.add(h, tris, 'hair', 'hair', step=.0042, gloss=.5, custom='hair', ao=.8)
        if extra is not None: s.add(extra, 240, 'trim', 'cloth', rigid='head', step=.004)
    def build(s):
        B = s.B; M = Model(); allp = [q['sdf'] for q in s.P]; H = B.H
        def scene(p):
            d = np.full(len(p), 9., F)
            for q in s.P: 
                lo, hi = q['_bb']; m = ((p > lo-.17) & (p < hi+.17)).all(1)
                if m.any(): d[m] = np.minimum(d[m], q['sdf'](p[m]))
            return d
        g = np.stack(np.meshgrid(np.arange(-1.0, 1.01, .05), np.arange(-.04, 2.35, .05), np.arange(-.75, .76, .05), indexing='ij'), -1).reshape(-1, 3).astype(F)
        for q in s.P:
            if q['bb']: q['_bb'] = (A3(q['bb'][0]), A3(q['bb'][1])); continue
            d = q['sdf'](g); m = np.abs(d) < .062 if (d < 0).any() else d < d.min()+.05; k = g[m]; q['_bb'] = (k.min(0)-.05, k.max(0)+.05)
        out = []
        for q in s.P:
            v, f, n = mesh(q['sdf'], *q['_bb'], q['step'], q['tris']); out.append((q, v, f, n))
        for q, v, f, n in out:
            a = sao(scene, v, n); a = 1 - (1-a)*q['ao']; k = len(v)
            if q['rigid']: bi = np.zeros((k, 4), np.uint8); bw = np.zeros((k, 4), np.uint8); bi[:, 0] = IX[q['rigid']]; bw[:, 0] = 255
            elif q['custom'] == 'hair': bi, bw = s.hairw(v)
            elif q['skirt']: bi, bw = s.skirtw(v, f, q['skirt'], q['bones'])
            else: bi, bw = skin(v, f, B.segs(q['bones']), q['power'], q['it'])
            if q['custom'] == 'face':   # 顔の影を単純に: 面の向きを卵形へ寄せる
                e = v - A3(H+[0, -.012, .012]); e = e/A3([.82, 1.12, 1.0]); e /= np.linalg.norm(e, axis=1, keepdims=True); w = (np.clip((v[:, 2]-H[2]-.03)/.05, 0, 1)*np.clip((v[:, 1]-H[1]+.115)/.03, 0, 1)*.80)[:, None]; n = n*(1-w)+e*w; n /= np.linalg.norm(n, axis=1, keepdims=True)
            if q['custom'] == 'hair': e = v - A3(H+[0, .01, -.01]); e /= np.linalg.norm(e, axis=1, keepdims=True); w = .38*np.clip((v[:, 1]-H[1]+.12)/.1, 0, 1)[:, None]; n = n*(1-w)+e*w; n /= np.linalg.norm(n, axis=1, keepdims=True)
            c = np.array(hexc(q['col']) if q['col'] else [q['tone']]*3); c = np.tile(c, (k, 1))
            if q['shade'] is not None: c = c*q['shade'](v, n)[:, None]
            M.raw(v, f, n, c, [q['surf'], q['em']*255, q['gloss']*255, q['slot']], bi, bw, a)
        for sh in s.sheets: s.sheet(M, sh, scene)
        return M
    def hairw(s, v):
        H = s.B.H; W = np.zeros((len(v), len(BONES))); y = H[1]-v[:, 1]; J = s.B.J; side = np.clip((np.abs(v[:, 0])-.045)/.03, 0, 1)*np.clip((v[:, 2]-H[2]+.075)/.05, 0, 1); d = np.clip((y-.05)/.13, 0, 1)
        L = v[:, 0] > 0; b2 = np.clip((y-.14)/.14, 0, 1); b3 = np.clip((y-.30)/.16, 0, 1); back = (1-side)*d; W[:, IX['hrB1']] = back*(1-b2); W[:, IX['hrB2']] = back*b2*(1-b3); W[:, IX['hrB3']] = back*b2*b3
        for m, t in ((L, 'L'), (~L, 'R')): W[:, IX['hr'+t+'1']] += m*side*d*(1-b2); W[:, IX['hr'+t+'2']] += m*side*d*b2
        tail = (v[:, 2] < H[2]-.150) & (y < .05); W[tail] = 0; W[tail, IX['hrB1']] = 1; W[:, IX['head']] = np.maximum(0, 1-W.sum(1)); return top4(W)
    def skirtw(s, v, f, k, bones):
        B = s.B; W = np.zeros((len(v), len(BONES))); a = np.arctan2(v[:, 0], v[:, 2]); t = np.clip((s.Y(.93)-v[:, 1])/s.Y(.52), 0, 1)*k; cs, sn = np.cos(a), np.sin(a); w = dict(F=np.maximum(cs, 0)**2, B=np.maximum(-cs, 0)**2, L=np.maximum(sn, 0)**2, R=np.maximum(-sn, 0)**2); up = np.clip(t*2.6, 0, 1); lo = np.clip((t-.45)/.45, 0, 1)
        for q in w: W[:, IX['sk'+q+'1']] = w[q]*up*(1-lo); W[:, IX['sk'+q+'2']] = w[q]*up*lo
        r = 1-W.sum(1); b0, w0 = skin(v, f, B.segs(['hips', 'spine', 'chest'] if len(bones) < 2 else bones), 5, 4); Z = np.zeros_like(W); np.put_along_axis(Z, b0.astype(int), 0, 1)
        for i in range(4): np.add.at(Z, (np.arange(len(v)), b0[:, i]), w0[:, i]/255)
        return top4(W + Z*r[:, None])
    def sheet(s, M, q, scene):
        nu, nv = q['nu'], q['nv']; P = q['v'].reshape(nv+1, nu+1, 3); du = np.gradient(P, axis=1); dv = np.gradient(P, axis=0); N = np.cross(dv, du); N /= np.maximum(np.linalg.norm(N, axis=-1, keepdims=True), 1e-6)
        if N[:, :, 2].mean() > 0: N = -N
        W = q['W']; bi, bw = top4(W); idx = []; 
        for j in range(nv):
            for i in range(nu): a = j*(nu+1)+i; idx += [(a, a+1, a+nu+1), (a+1, a+nu+2, a+nu+1)]
        idx = np.array(idx); tri = P.reshape(-1, 3)[idx[0]]; 
        if np.dot(np.cross(tri[1]-tri[0], tri[2]-tri[0]), N.reshape(-1, 3)[idx[0][0]]) < 0: idx = idx[:, ::-1]
        v = P.reshape(-1, 3).astype(F); n = N.reshape(-1, 3).astype(F); sh = .5+.0*v[:, 0]; ao = np.linspace(.75, 1, nv+1).repeat(nu+1).astype(F)
        M.raw(v + n*q['th'], idx, n, np.stack([sh]*3, 1), [SF['cloth'], 0, 30, q['slot']], bi, bw, ao); M.raw(v - n*q['th'], idx[:, ::-1], -n, np.full((len(v), 3), .46), [SF['cloth'], 0, 30, q['slot2']], bi, bw, ao*.8)
        ed = [j*(nu+1) for j in range(nv+1)] + [nv*(nu+1)+i for i in range(1, nu+1)] + [j*(nu+1)+nu for j in range(nv-1, -1, -1)]; m = len(ed)   # ふち(縁飾りをかねる帯)
        o, i_ = v[ed]+n[ed]*q['th'], v[ed]-n[ed]*q['th']; c = v.mean(0); en = o - c; en /= np.linalg.norm(en, axis=1, keepdims=True); vv = np.concatenate([o, i_]); ff = []
        for k in range(m-1): ff += [(k, k+1, m+k), (k+1, m+k+1, m+k)]
        ff = np.array(ff); t = vv[ff[0]]; 
        if np.dot(np.cross(t[1]-t[0], t[2]-t[0]), en[0]) < 0: ff = ff[:, ::-1]
        M.raw(vv, ff, np.concatenate([en, en]), [.5]*3, [SF['cloth'], 0, 60, 3], np.concatenate([bi[ed]]*2), np.concatenate([bw[ed]]*2), None)
        if q['trim']:
            tr = q['trim']; ins = P + (c - P)*0; R = P.copy(); # 内側へ寄せた帯を表に重ねる
            uu = np.linspace(-1, 1, nu+1); vv2 = np.linspace(0, 1, nv+1); st = []; 
            def at(u, w): x = (u+1)/2*nu; y = w*nv; i = min(int(x), nu-1); j = min(int(y), nv-1); a, b = x-i, y-j; f = lambda A: (A[j, i]*(1-a)+A[j, i+1]*a)*(1-b)+(A[j+1, i]*(1-a)+A[j+1, i+1]*a)*b; WW = W.reshape(nv+1, nu+1, -1); return f(P)+f(N)*(q['th']+.004), f(N), f(WW)
            path = [(-1, w) for w in vv2] + [(u, 1) for u in uu[1:]] + [(1, w) for w in vv2[::-1][1:]]; hw = np.linalg.norm(P[-1, -1]-P[-1, 0])/2; hh = abs(P[0, 0, 1]-P[-1, 0, 1]); vo = []; nn = []; ww = []
            for (u, w) in path: 
                iu = u*(1-tr/hw) if abs(u) > 1-tr/hw else u; iw = min(w, 1-tr/hh)
                for a, b in ((u, w), (iu, iw)): x, y, z = at(a, b); vo.append(x); nn.append(y); ww.append(z)
            ff = []; 
            for k in range(len(path)-1): a = 2*k; ff += [(a, a+2, a+1), (a+2, a+3, a+1)]
            ff = np.array(ff); vo = A3(vo); nn = A3(nn); t = vo[ff[4]]; 
            if np.dot(np.cross(t[1]-t[0], t[2]-t[0]), nn[ff[4][0]]) < 0: ff = ff[:, ::-1]
            b2, w2 = top4(np.array(ww)); M.raw(vo, ff, nn, [.5]*3, [SF['cloth'], 0, 90, 3], b2, w2, None)
