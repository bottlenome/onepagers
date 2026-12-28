"""内部(ダンジョン・玉座の間)の土台: 間取り→洞窟の面、光の焼き込み、歩ける地図(.nav)、書き出し"""
import os, sys, json, time, gzip
import numpy as np
from scipy import ndimage as ndi
from arch import *
from arch_ray import Rays
from arch_rock import fbm, ridged, iso, tri_uv, field
from arch_site import OUT, r2, r3

def slin(c): c = np.asarray(c, float); return c*(c*(c*.305306011+.682171111)+.012522878)
def smax(a, b, k): h = np.clip(.5+.5*(a-b)/k, 0, 1); return b+(a-b)*h+k*h*(1-h)
def smin(a, b, k): return -smax(-a, -b, k)

def _unslot(C, M, pal):
    """配色枠 1〜4 をその場で塗りつぶす"""
    for k, v in pal.items(): t = np.round(M[:, 3]) == int(k); C[t] = C[t]*2*hexc(v); M[t, 3] = np.where((int(k) == 4) & (M[t, 1] > 0), FLAP, 0)

def facet(V, F, N, ang=26., soft=.35):
    """角の立った面にする。隣の面との折れが ang 度より小さい所だけなめらかにつなぐ。soft: もとの法線を残す割合"""
    fn = np.cross(V[F[:, 1]]-V[F[:, 0]], V[F[:, 2]]-V[F[:, 0]]); r = (fn*N[F].sum(1)).sum(1) < 0; F = np.where(r[:, None], F[:, ::-1], F); fn = np.where(r[:, None], -fn, fn); A_ = np.linalg.norm(fn, axis=1)[:, None]+1e-12; u = fn/A_; m = len(F); c = np.cos(np.radians(ang)); vi = F.T.ravel(); fi = np.tile(np.arange(m), 3); o = np.argsort(vi, kind='stable'); vs, fs_ = vi[o], fi[o]; st = np.searchsorted(vs, np.arange(len(V))); en = np.searchsorted(vs, np.arange(len(V)), 'right'); k = int((en-st).max()); acc = np.zeros((len(vi), 3))
    for j in range(k):
        q = st[vi]+j; ok = q < en[vi]; g = fs_[np.minimum(q, len(fs_)-1)]; ok &= (u[g]*u[fi]).sum(1) > c; acc[ok] += fn[g[ok]]
    n = acc/(np.linalg.norm(acc, axis=1)[:, None]+1e-12); n = n*(1-soft)+N[vi]*soft; n /= np.linalg.norm(n, axis=1)[:, None]+1e-12
    key = np.concatenate([vi[:, None], np.round(n*24).astype(int)], 1); _, a, inv = np.unique(key, axis=0, return_index=True, return_inverse=True); return V[vi[a]], inv.ravel().reshape(3, m).T, n[a], vi[a]

class Plan:
    """平面の間取り。部屋と通路をなめらかにつなぎ、壁までの距離・床の高さ・天井の高さを返す"""
    def __init__(s, k=2.2, hard=False): s.R = []; s.T = []; s.k = k; s.hard = hard
    def room(s, x, z, r, y=0., H=8., rz=None, a=0., sq=0.): s.R.append((x, z, r, rz or r, np.radians(a), y, H, sq)); return s
    def hall(s, P, w, H=5.2): s.T.append((A(P), w, H)); return s                       # P: [(x,z,y),…]
    def parts(s, x, z):
        D = []; Y = []; H = []
        for cx, cz, rx, rz, a, y, h, sq in s.R:
            c, n = np.cos(a), np.sin(a); dx, dz = x-cx, z-cz; lx, lz = dx*c-dz*n, dx*n+dz*c
            if sq: qx, qz = np.abs(lx)-rx+sq, np.abs(lz)-rz+sq; d = sq-np.hypot(np.maximum(qx, 0), np.maximum(qz, 0))-np.minimum(np.maximum(qx, qz), 0)
            else: k0 = np.sqrt((lx/rx)**2+(lz/rz)**2); d = (1-k0)*min(rx, rz) if rx == rz else (1-k0)*k0/np.maximum(np.sqrt((lx/rx**2)**2+(lz/rz**2)**2), 1e-6)
            D.append(d); Y.append(np.full(np.shape(x), float(y))); H.append(np.full(np.shape(x), float(h)))
        for P, w, h in s.T:
            b = np.full(np.shape(x), 1e9); yy = np.zeros(np.shape(x))
            for i in range(len(P)-1):
                d = P[i+1][:2]-P[i][:2]; t = np.clip(((x-P[i][0])*d[0]+(z-P[i][1])*d[1])/(d @ d), 0, 1); q = np.hypot(x-P[i][0]-d[0]*t, z-P[i][1]-d[1]*t); m = q < b; b = np.where(m, q, b); yy = np.where(m, P[i][2]+(P[i+1][2]-P[i][2])*t, yy)
            D.append(w-b); Y.append(yy); H.append(np.full(np.shape(x), float(h)))
        return D, Y, H
    def __call__(s, x, z):
        D, Y, H = s.parts(np.asarray(x, float), np.asarray(z, float)); d = D[0]
        for q in D[1:]: d = np.maximum(d, q) if s.hard else smax(d, q, s.k)
        w = [np.exp(np.clip(q, -12, 5 if not s.hard else 2)*(1.5 if not s.hard else 6)) for q in D]; t = sum(w)+1e-12; return d, sum(a*b for a, b in zip(w, Y))/t, sum(a*b for a, b in zip(w, H))/t

class Inner:
    """一つの内部。b(K)に世界座標で物を置いていく"""
    def __init__(s, id, plan, seed=3, cell=.3, margin=.0, wall_noise=0., open=False):
        s.id = id; s.plan = plan; s.b = K(seed); s.b.ground = -1e9; s.b.low = None; s.b.aod = 3.; s.cell = cell; s.wn = wall_noise; s.margin = margin; s.open = open; s.spots = {}; s.rooms = []; s.chests = []; s.ores = []; s.flowers = []; s.air = {}; s.shafts = []; s.lakes = []; s.mirror = None; s.area = []; s.zones = []; s.sun = None; s.sky = (0, 0, 0); s.block = []; s.holes = []; s.tops = []; s.r = np.random.default_rng(seed+1); s.rays = 40; s.extra = {}; s.bounce = 1.; s.pal = {1: '#e8dcc2', 2: '#6a6f7c', 3: '#7a5640', 4: '#c9553d'}
        s.fl = lambda x, z: s.floor(np.asarray(x, float), np.asarray(z, float))
    # ---- 間取り ----
    def dist(s, x, z):
        d, y, h = s.plan(x, z)
        if s.wn: P = np.stack([np.ravel(x), np.zeros(np.size(x)), np.ravel(z)], 1); d = d+s.wn*(fbm(P, .13, 3, seed=5)*.8+ridged(P, .22, 2, seed=8)*.35).reshape(np.shape(x))
        return d, y, h
    bump = 0.
    def floor(s, x, z):
        _, y, _ = s.plan(x, z)
        if s.bump: P = np.stack([np.ravel(x), np.zeros(np.size(x)), np.ravel(z)], 1); y = y+s.bump*fbm(P, .22, 3, seed=21).reshape(np.shape(y))
        for f in s.tops: y = f(x, z, y)
        return y
    def y(s, x, z): return float(s.floor(np.array([float(x)]), np.array([float(z)]))[0])
    def spot(s, name, x, z, yaw=0., y=None): a = (np.radians(yaw)+np.pi) % TAU-np.pi; s.spots[name] = [r3(x), r3(s.y(x, z) if y is None else y), r3(z), round(float(a), 3)]
    def room(s, id, x, z, r, lv, foe=True, **k): s.rooms.append(dict(id=id, x=r2(x), z=r2(z), r=r2(r), lv=lv, **({'foe': True} if foe else {}), **k))
    def chest(s, x, z, yaw=0., y=None): s.chests.append([r2(x), r3(s.y(x, z) if y is None else y), r2(z), round(float(np.radians(yaw)), 3)])
    def ore(s, x, z, y=None): s.ores.append([r2(x), r3(s.y(x, z) if y is None else y), r2(z)])
    def flower(s, x, z, y=None): s.flowers.append([r2(x), r3(s.y(x, z) if y is None else y), r2(z)])
    def on(s, x, z, yaw, f, *a, dy=0., **k): s.b.on((x, s.y(x, z)+dy, z, np.radians(yaw)), f, *a, **k)
    def put(s, name, x, z, yaw=0., sc=1., dy=0., y=None):
        """屋外用に作った形をここへも置く"""
        from arch_site import MESH
        fn, o = MESH[name]; b = s.b; old = b.pal if hasattr(b, 'pal') else None; m = dict(b.marks); n = len(b.buf); b.palnow = o['pal']
        with b.at(x, (s.y(x, z) if y is None else y)+dy, z, np.radians(yaw), sc=sc): fn(b)
        for i in range(n, len(b.buf)):                              # 配色枠をその場で塗る
            P, N, C, M, U, F, E = b.buf[i]; q = M[:, 3]
            _unslot(C, M, o['pal'])
        mk = {k: v for k, v in b.marks.items() if k not in m or b.marks[k] != m.get(k)}; return mk
    def light(s, x, y, z, col='#ffb765', k=2., rng=12., flick=0, size=.15, bake=1., dyn=True):
        s.area.append((x, y, z, *(slin(hexc(col))*k*bake), rng, size)); dyn and s.b.lights.append([x, y, z, col, k, rng, flick, 0])
    # ---- 洞窟の面 ----
    def cave(s, box, paint, fpaint, step=.62, tris=42000, amp=1., fgrid=1., low=.42, seed=2, cell=24., tint=None, ftint=None, ylo=-3, yhi=3, extra=None, skipfloor=None, ang=26.):
        """box=(x0,z0,x1,z1)。壁と天井は距離の場から、床は細かい格子で作る"""
        x0, z0, x1, z1 = box; X = np.arange(x0, x1+step, step); Z = np.arange(z0, z1+step, step); XX, ZZ = np.meshgrid(X, Z, indexing='ij'); D, Y0, H = s.dist(XX, ZZ); fl = s.floor(XX, ZZ); u = np.clip(D/(H*.85), 0, 1); ce = Y0+H*(low+(1-low)*np.sin(u*np.pi/2))
        near = D > -3.5; ya = float((fl-1.4)[near].min()); yb = float(ce[near].max()+yhi); Yv = np.arange(ya, yb+step, step); n = (len(X), len(Yv), len(Z)); vol = np.full(n, 9., np.float32); t0 = time.time(); ii, jj = np.where(near); m = len(Yv)
        for a in range(0, len(ii), 6000):
            i, j = ii[a:a+6000], jj[a:a+6000]; d = D[i, j][:, None]; f = fl[i, j][:, None]; c = ce[i, j][:, None]; h = H[i, j][:, None]; yy = Yv[None]; P = np.stack([np.repeat(X[i], m), np.tile(Yv, len(i)), np.repeat(Z[j], m)], 1); n3 = (.6*ridged(P, .17, 3, seed=seed)+.4*fbm(P, .55, 3, seed=seed+4)).reshape(len(i), m); st = P[:, 1]*.5+fbm(P*[1, .2, 1], .10, 2, seed=seed+9)*1.6; st = (np.minimum((st-np.floor(st))*1.7, (1-st+np.floor(st))*3).clip(0, 1)-.5).reshape(len(i), m)
            up = np.clip((yy-f)/2.2, 0, 1); air = smin(yy-(f-.7), d+amp*(n3*(.18+.95*up)+st*.35*up)-.10*np.maximum(0, yy-f-h*.3), .3); air = smin(air, c-yy+amp*n3*1.1, 1.4)
            if extra is not None: air = extra(P, air.ravel()).reshape(air.shape)
            vol[i, :, j] = -air
        V, F, N, cav = s._mc(vol, (x0, ya, z0), step, tris); top = vol[:, -1] < 0; s.lid = (X, Z, float(Yv[-1])+.05, top)
        ctr = V[F].mean(1); gy = N[F].mean(1)[:, 1]; keep = ~((gy > .45) & (ctr[:, 1] < s.floor(ctr[:, 0], ctr[:, 2])-.1)); F = F[keep]; V, F, N, vi = facet(V, F, N, ang, .3); cav = cav[vi]
        s.emit(V, F, N, paint, cell, tint, cav=cav); print(f'  洞窟 {len(F)}面 {time.time()-t0:.1f}s', flush=True)
        # 床
        gx = np.arange(x0, x1+fgrid, fgrid); gz = np.arange(z0, z1+fgrid, fgrid); g = s.r; JX, JZ = np.meshgrid(gx, gz, indexing='ij'); JX = JX+g.uniform(-.22, .22, JX.shape)*fgrid; JZ = JZ+g.uniform(-.22, .22, JZ.shape)*fgrid; d, _, _ = s.dist(JX, JZ); y = s.floor(JX, JZ); c = np.max([d[:-1, :-1], d[1:, :-1], d[:-1, 1:], d[1:, 1:]], 0) > -2.
        if skipfloor is not None: c &= ~skipfloor((JX[:-1, :-1]+JX[1:, 1:])/2, (JZ[:-1, :-1]+JZ[1:, 1:])/2)
        id = np.arange(JX.size).reshape(JX.shape); a, b_, e, f = id[:-1, :-1][c], id[1:, :-1][c], id[:-1, 1:][c], id[1:, 1:][c]; F2 = np.concatenate([np.stack([a, e, b_], 1), np.stack([b_, e, f], 1)]); V2 = np.stack([JX.ravel(), y.ravel(), JZ.ravel()], 1); q = .35; N2 = unit(np.stack([s.floor(JX-q, JZ)-s.floor(JX+q, JZ), np.full(JX.shape, 2*q), s.floor(JX, JZ-q)-s.floor(JX, JZ+q)], -1).reshape(-1, 3)); s.emit(V2, F2, N2, fpaint, cell, ftint, wall=d.ravel()); print(f'  床 {len(F2)}面', flush=True)
    def _mc(s, vol, o, step, tris):
        from skimage.measure import marching_cubes
        import fast_simplification as fs
        V, F, _, _ = marching_cubes(vol, 0.); F = F.astype(np.int64); P = V*step+A(o)
        if tris and len(F) > tris: P, F = fs.simplify(P.astype(np.float32), F.astype(np.int32), target_reduction=float(1-tris/len(F)), agg=4); P = P.astype(float); F = F.astype(np.int64)
        q = (P-A(o))/step; g = np.gradient(ndi.gaussian_filter(vol, .7)); N = -np.stack([ndi.map_coordinates(a, q.T, order=1) for a in g], 1); N = N/(np.linalg.norm(N, axis=1)[:, None]+1e-9); b1 = ndi.gaussian_filter(np.clip(vol, -2.2, 2.2), 2.2/step); return P, F, N, ndi.map_coordinates(b1, q.T, order=1)          # 法線は空気のある側を向く。最後はくぼみの深さ(+=奥まった所)
    def emit(s, V, F, N, paint, cell=24., tint=None, wall=None, cav=None):
        """大きな面を区画ごとに分けて足す(uv の桁あふれを防ぐ)"""
        c = V[F].mean(1); k = np.floor(c[:, 0]/cell).astype(int)*4096+np.floor(c[:, 2]/cell).astype(int)
        for q in np.unique(k):
            f = F[k == q]; u, inv = np.unique(f, return_inverse=True); f = inv.reshape(f.shape); P, f, n, U, vi = tri_uv(V[u], f, N[u], paint.us or .4); U = U-np.round(U.mean(0)); sh = None if tint is None else tint(P, n, *((wall[u][vi],) if wall is not None else (cav[u][vi],) if cav is not None else ())); s.b.emit(P, n, U, f, paint, shade=sh, raw=True, var=0)
    # ---- 仕上げ ----
    def nav(s, box):
        x0, z0, x1, z1 = box; c = s.cell; w, h = int(np.ceil((x1-x0)/c)), int(np.ceil((z1-z0)/c)); X = x0+(np.arange(w)+.5)*c; Z = z0+(np.arange(h)+.5)*c; XX, ZZ = np.meshgrid(X, Z); D, Y0, H = s.dist(XX, ZZ); Y = s.floor(XX, ZZ); C = Y0+H*(.42+.58*np.sin(np.clip(D/(H*.85), 0, 1)*np.pi/2))-.5 if s.ceilf is None else s.ceilf(XX, ZZ, D, Y, H); ok = D > s.margin
        for f in s.block: ok &= ~f(XX, ZZ)
        for a in s.b.floors:                                          # 橋や台
            dx, dz = XX-a[0], ZZ-a[1]; cs, sn = np.cos(a[4]), np.sin(a[4]); lx, lz = dx*cs-dz*sn, dx*sn+dz*cs; m = (np.abs(lx) <= a[2]) & (np.abs(lz) <= a[3]); y = a[5]+((a[6] if len(a) > 6 and a[6] is not None else a[5])-a[5])*(lz+a[3])/(2*a[3]); ok |= m & (D > -50); Y = np.where(m & ((y > Y) | getattr(s, 'floor_force', False)), y, Y)
        for a in s.b.walls:
            dx, dz = XX-a[0], ZZ-a[1]; cs, sn = np.cos(a[4]), np.sin(a[4]); m = (np.abs(dx*cs-dz*sn) <= a[2]) & (np.abs(dx*sn+dz*cs) <= a[3]) & (a[6] > Y+.45) & (a[5] < Y+1.6); ok &= ~m
        for a in s.b.posts: ok &= ~((np.hypot(XX-a[0], ZZ-a[1]) <= a[2]) & (a[4] > Y+.45) & (a[3] < Y+1.6))
        void = (D <= s.margin) if s.voidy else None
        sx, sz = s.spots['entry'][0], s.spots['entry'][2]; lab, _ = ndi.label(ok, structure=np.ones((3, 3))); L = lab[int((sz-z0)/c), int((sx-x0)/c)]; assert L > 0, '入口が壁の中'; ok = lab == L                   # 入口から行ける所だけ残す
        d = ndi.distance_transform_edt(np.pad(ok, 1))[1:-1, 1:-1]*c; d = np.where(ok, np.maximum(d-c*.5, .01), 0); dist = np.clip(np.round(d/.05), 0, 255).astype(np.uint8); dist[ok & (dist == 0)] = 1
        # 壁の中の床の高さは、いちばん近い歩ける所の高さで埋める(補間が縁で沈まないように)
        ix = ndi.distance_transform_edt(~ok, return_distances=False, return_indices=True); Y = Y[tuple(ix)]; C = np.where(ok, C, C[tuple(ix)]); C = C if void is None else np.where(void & ~ok, -999., C); s.grid = (x0, z0, c, w, h, ok, Y, d); head = json.dumps(dict(x0=x0, z0=z0, cell=c, w=w, h=h), separators=(',', ':')).encode(); head += b' '*(-len(head) % 4)
        data = len(head).to_bytes(4, 'little')+head+dist.tobytes()+np.clip(np.round(Y*100), -32000, 32000).astype('<i2').tobytes()+np.where(C > 300, 32767, np.where(C < -900, -32768, np.clip(np.round(C*100), -32000, 32000))).astype('<i2').tobytes(); p = os.path.join(OUT, s.id+'.nav'); open(p+'.tmp', 'wb').write(gzip.compress(data, 9, mtime=0)); os.replace(p+'.tmp', p); print(f'  {s.id}.nav {os.path.getsize(p)//1024} KB {w}x{h} 歩ける {ok.sum()*c*c:.0f}m2', flush=True)
    ceilf = None
    def finish(s, box, cell=24.):
        t0 = time.time(); s.nav(box); b = s.b; [_unslot(q[2], q[3], s.pal) for q in b.buf]; body, leaf = b.pack(rays=s.rays); n0 = len(body['F']); LP, LF = s.cover(box); glow = np.isin(np.round(body['M'][body['F'][:, 0], 3]), [GLOW]) if s.clear else np.zeros(n0, bool); BF = body['F'].copy(); BF[glow] = 0; R = Rays(np.concatenate([body['P'], LP]), np.concatenate([BF, LF+len(body['P'])])); print(f'  遮蔽 {time.time()-t0:.1f}s 面 {n0}+{len(leaf["F"]) if leaf else 0}', flush=True)
        Lt = [(l[0], l[1], l[2], *(slin(hexc(l[3]))*l[4]), l[5]*1.15, .12) for l in b.lights if not any(abs(l[0]-a[0])+abs(l[1]-a[1])+abs(l[2]-a[2]) < .01 for a in s.area)]+list(s.area)
        nb = len(body['F'])
        def direct(P, N, smp=4):
            L = R.light(P, N, Lt, smp, wrap=.12)*1.6 if Lt else np.zeros((len(P), 3), np.float32)
            for d, c, sp in (s.sun or []): L = L+R.sun(P, N, d, spread=sp, samples=8)[:, None]*(c(P) if callable(c) else A(c))
            return L
        T = body['P'][body['F']]; ctr = T.mean(1); fn = np.cross(T[:, 1]-T[:, 0], T[:, 2]-T[:, 0]); fn = fn/(np.linalg.norm(fn, axis=1)[:, None]+1e-9); alb = slin(np.clip(body['C'][body['F']].mean(1), 0, 1)); em = (body['M'][body['F'][:, 0], 1]/255)[:, None]*(np.isin(body['M'][body['F'][:, 0], 3], [FIRE, GLOW])[:, None])
        FC = alb*(direct(ctr, fn, 2)+0)+alb*em*1.2; ze = np.zeros((len(LF), 3)); B = R.gather(ctr, fn, np.concatenate([FC, ze]), rays=24, dist=400., sky=s.sky); FC2 = np.concatenate([FC+alb*B*s.bounce, ze])
        def shade(P, N): return direct(P, N)+R.gather(P+N*.02, N, FC2, rays=56, dist=400., sky=s.sky)*s.bounce
        def inset(m):
            P, F = m['P'], m['F']; c = P[F].mean(1); v = np.zeros_like(P, float); w = np.zeros(len(P)); [(np.add.at(v, F[:, i], c), np.add.at(w, F[:, i], 1)) for i in range(3)]; v = v/np.maximum(w, 1)[:, None]-P; l = np.linalg.norm(v, axis=1)[:, None]+1e-9; return P+v/l*np.minimum(.09, l*.45)
        body['L'] = shade(inset(body), body['N'])
        def hush(m):
            """壁の外へ突き出た頂点は日や空に照らされ、その明るさが壁ぎわの縁ににじむ。内側のどの隣からも壁でさえぎられていたら、隣の明るさまで下げる"""
            P, F, N, L = m['P'], m['F'], m['N'], m['L']; d = s.dist(P[:, 0], P[:, 2])[0]; E = np.concatenate([F[:, [0, 1]], F[:, [1, 2]], F[:, [2, 0]]]); E = np.concatenate([E, E[:, ::-1]]); i, o = E.T; k = (d[o] < -.01) & (d[i] > d[o]+.01); i, o = i[k], o[k]
            if not len(i): return 0
            O = P[i]+N[i]*.012; D = P[o]+N[o]*.012-O; l = np.linalg.norm(D, axis=1)+1e-9; T, _ = R.cast(O, D/l[:, None]); k = T < l-.015; seen = np.zeros(len(P), bool); seen[o[~k]] = True; k &= ~seen[o]; i, o = i[k], o[k]; best = np.zeros_like(L); np.maximum.at(best, o, L[i]); v = np.unique(o); v = v[L[v].mean(1) > best[v].mean(1)*1.25+.02]; L[v] = np.minimum(L[v], best[v]*1.1+.005); return len(v)
        print(f'  壁の外の頂点 {hush(body)} を内側の明るさに')
        if leaf: leaf['L'] = shade(leaf['P']+leaf['N']*.05, leaf['N'])
        print(f'  光 {time.time()-t0:.1f}s 平均 {body["L"].mean():.3f} 最大 {body["L"].max():.2f}', flush=True)
        M = {}
        s.split(M, 'c', body, cell)
        if leaf: s.split(M, 'c', leaf, cell, '_leaf')
        for i, (nm, f, fade) in enumerate(s.shafts):
            k = K(7); k.low = None; k.fade = fade; f(k); q = k.pack(rays=0)[0]; q['L'] = np.zeros((len(q['P']), 3)); M[f'shaft{i}_{nm}'] = q
        for nm, f in s.states: k = K(9); k.low = None; f(k); q = k.pack(rays=0)[0]; q['L'] = shade(q['P'], q['N']); q['A'] = np.ones(len(q['P'])); M[nm] = q          # on_… は portrait(1) で現れ、off_… はその時に縮んで消える
        for i, f in enumerate(s.lakes): k = K(8); k.low = None; f(k); q = k.pack(rays=0)[0]; q['L'] = shade(q['P']+[0, .05, 0], np.tile([0, 1., 0], (len(q['P']), 1))); q['A'] = np.ones(len(q['P'])); M[f'lake{i}'] = q
        kb = write(os.path.join(OUT, s.id+'.bin'), M)//1024; tr = sum(len(m['F']) for m in M.values()); Q = [[r2(l[0]), r2(l[1]), r2(l[2]), l[3], r2(l[4]), r2(l[5]), l[6], 0] for l in b.lights if l[7] != 2]; pv = s.pvs(M)
        j = dict(lights=Q, spots=s.spots, rooms=s.rooms, chests=s.chests, ores=s.ores, flowers=s.flowers, air=s.air, **({'zones': s.zones} if s.zones else {}), pvs=pv, **({'lake': s.mirror} if s.mirror else {}), **({'open': 1} if s.open else {}), **({'void': 1} if s.voidy else {}), **s.extra); p = os.path.join(OUT, s.id+'.json'); open(p+'.tmp', 'w').write(json.dumps(j, ensure_ascii=False, separators=(',', ':'))); os.replace(p+'.tmp', p); print(f'{s.id}.bin {kb} KB {tr} 面 {len(M)} 区画 灯り {len(Q)}  {time.time()-t0:.1f}s', flush=True); return s
    lid = None; voidy = False; clear = False; bare = False; under = None; states = ()
    def cover(s, box):
        """光を焼く時だけ使う外箱。空の見える穴のほかは閉じておく"""
        x0, z0, x1, z1 = box; P = []; F = []
        def quad(a, b, c, d): F.append((len(P), len(P)+1, len(P)+2)); F.append((len(P), len(P)+2, len(P)+3)); P.extend([a, b, c, d])
        if s.bare:                                                  # 床の下からの光だけは止める
            if s.under is None: return np.zeros((0, 3)), np.zeros((0, 3), int)
            quad((x0-60, s.under, z0-60), (x1+60, s.under, z0-60), (x1+60, s.under, z1+60), (x0-60, s.under, z1+60)); return A(P), np.array(F)
        if s.lid is None:
            if not s.open: quad((x0-9, 90, z0-9), (x1+9, 90, z0-9), (x1+9, 90, z1+9), (x0-9, 90, z1+9)); quad((x0-9, -60, z0-9), (x1+9, -60, z0-9), (x1+9, -60, z1+9), (x0-9, -60, z1+9))
            else: return np.zeros((0, 3)), np.zeros((0, 3), int)
            y = 90
        else:
            X, Z, y, top = s.lid; k = 3; h = np.array([[top[i:i+k+1, j:j+k+1].any() for j in range(0, len(Z)-1, k)] for i in range(0, len(X)-1, k)])
            for i in range(h.shape[0]):
                for j in range(h.shape[1]):
                    if not h[i, j]: a, b, c, d = X[i*k], X[min(i*k+k, len(X)-1)], Z[j*k], Z[min(j*k+k, len(Z)-1)]; quad((a, y, c), (b, y, c), (b, y, d), (a, y, d))
        quad((x0-9, -60, z0-9), (x1+9, -60, z0-9), (x1+9, -60, z1+9), (x0-9, -60, z1+9))
        for a, b in (((x0, z0), (x1, z0)), ((x1, z0), (x1, z1)), ((x1, z1), (x0, z1)), ((x0, z1), (x0, z0))): quad((a[0], -60, a[1]), (b[0], -60, b[1]), (b[0], y, b[1]), (a[0], y, a[1]))
        return A(P), np.array(F)
    def pvs(s, M, c=6., n=10, rays=560):
        """どの場所からどの区画が見えるかを、光線を飛ばして先に調べておく"""
        names = [k for k in M if not k.startswith(('shaft', 'on_', 'off_'))]; base = [('lake' if k.startswith(('m', 'lake')) else k.split('_')[0]) for k in names]; ids = sorted(set(base)); P = []; F = []; I = []; v = 0
        for k, b in zip(names, base):
            if k.startswith('m'): continue
            P.append(M[k]['P']); F.append(M[k]['F']+v); I.append(np.full(len(M[k]['F']), ids.index(b))); v += len(M[k]['P'])
        P = np.concatenate(P); F = np.concatenate(F); I = np.concatenate(I); R = Rays(P, F); fn = np.cross(P[F[:, 1]]-P[F[:, 0]], P[F[:, 2]]-P[F[:, 0]]); x0, z0, cs, w, h, ok, Y, _ = s.grid; W, H = int(np.ceil(w*cs/c)), int(np.ceil(h*cs/c)); g = np.random.default_rng(5); jj, ii = np.where(ok); cx, cz = (ii*cs/c).astype(int), (jj*cs/c).astype(int); S = np.zeros((H, W, len(ids)), bool); has = np.zeros((H, W), bool); i_ = np.arange(rays)+.5; ph = np.arccos(1-2*i_/rays); th = i_*2.399963; D = np.stack([np.cos(th)*np.sin(ph), np.cos(ph), np.sin(th)*np.sin(ph)], 1)
        for q in np.unique(cz*W+cx):
            e = np.where(cz*W+cx == q)[0]; e = e[g.integers(0, len(e), n)]; o = np.stack([x0+(ii[e]+.5)*cs, Y[jj[e], ii[e]]+g.uniform(.5, 4.6, n), z0+(jj[e]+.5)*cs], 1); t, up = R.cast(o, np.tile([0, 1., 0], (n, 1)), 60.); o[:, 1] = np.where(up >= 0, np.minimum(o[:, 1], o[:, 1]), o[:, 1]); O = np.repeat(o, rays, 0); d = np.tile(D, (n, 1)); T, Hh = R.cast(O, d, 400.); hit = Hh >= 0; front = hit & ((fn[np.maximum(Hh, 0)]*d).sum(1) < 0); fr = front.reshape(n, rays).sum(1); bk = (hit & ~front).reshape(n, rays).sum(1); good = np.repeat(bk < fr*.35+8, rays) & hit; S[q//W, q % W, np.unique(I[Hh[good]])] = True; has[q//W, q % W] = True
        T = ndi.binary_dilation(S, np.ones((3, 3, 1), bool)); far = ndi.distance_transform_edt(~has, return_distances=False, return_indices=True); T = T[tuple(far)]; T[~ndi.binary_dilation(has, np.ones((3, 3), bool), 2)] = True; masks = {}; idx = []
        for row in T.reshape(-1, len(ids)): idx.append(masks.setdefault(tuple(np.where(row)[0].tolist()), len(masks)))
        vis = T[has].sum(1); print(f'  見える区画 平均 {vis.mean():.1f}/{len(ids)} 最大 {vis.max()}', flush=True); return dict(c=c, w=W, h=H, x0=r2(x0), z0=r2(z0), n=ids, m=[list(k) for k in masks], i=idx)
    def split(s, M, pre, m, cell, suf=''):
        c = m['P'][m['F']].mean(1); k = np.floor(c[:, 0]/cell).astype(int)*4096+np.floor(c[:, 2]/cell).astype(int)
        for q in np.unique(k):
            F = m['F'][k == q]; u, inv = np.unique(F, return_inverse=True); o = {a: m[a][u] for a in 'PNCMUAGL' if a in m and m[a] is not None}; o['F'] = inv.reshape(F.shape); M[f'{pre}{q}{suf}'] = o
