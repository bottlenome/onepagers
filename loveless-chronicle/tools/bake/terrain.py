"""地形の焼き込み。高さ・道・木の密度・遮蔽・地域の重みを assets/world/ に書く。
使い方: python tools/bake/terrain.py [--preview out.png]"""
import sys, os, json, gzip
import numpy as np
from numba import njit, prange
sys.path.insert(0, os.path.dirname(__file__))
from noise import fbm, ridged, perlin, sstep
from worlddata import *

OUT = os.path.join(os.path.dirname(__file__), '../../assets/world')

def catmull(pts, step=1.5):
    P = [np.array(p, float) for p in pts]
    P = [2 * P[0] - P[1]] + P + [2 * P[-1] - P[-2]]
    out = []
    for i in range(1, len(P) - 2):
        p0, p1, p2, p3 = P[i-1], P[i], P[i+1], P[i+2]
        n = max(2, int(np.linalg.norm(p2 - p1) / step))
        for k in range(n):
            t = k / n
            out.append(0.5 * ((2*p1) + (-p0+p2)*t + (2*p0-5*p1+4*p2-p3)*t*t + (-p0+3*p1-3*p2+p3)*t*t*t))
    out.append(P[-2])
    return np.array(out)

@njit(parallel=True, cache=True)
def nearest(X, Z, line, maxd):
    """各格子点から折れ線までの距離と、もっとも近い点の番号"""
    h, w = X.shape
    D = np.full((h, w), 1e9); I = np.zeros((h, w), np.int32)
    for j in prange(h):
        for i in range(w):
            x, z = X[j, i], Z[j, i]
            best = 1e18; bi = 0
            k = 0
            while k < line.shape[0]:
                dx = x - line[k, 0]; dz = z - line[k, 1]
                d = dx*dx + dz*dz
                if d < best: best = d; bi = k
                # 遠いときは飛ばす
                k += 1 if d < maxd*maxd else max(1, int((np.sqrt(d) - maxd) / 2.2))
            D[j, i] = np.sqrt(best); I[j, i] = bi
    return D, I

@njit(cache=True)
def erode(H, W, drops, seed, radius=2):
    """水滴による侵食。Wは削れやすさ(0〜1)"""
    np.random.seed(seed)
    n = H.shape[0]
    for _ in range(drops):
        x = np.random.random() * (n - 3) + 1; y = np.random.random() * (n - 3) + 1
        if W[int(y), int(x)] < 0.02: continue
        dx = dy = 0.0; v = 1.0; water = 1.0; sed = 0.0
        for life in range(42):
            ix, iy = int(x), int(y); fx, fy = x - ix, y - iy
            h00 = H[iy, ix]; h10 = H[iy, ix+1]; h01 = H[iy+1, ix]; h11 = H[iy+1, ix+1]
            gx = (h10-h00)*(1-fy) + (h11-h01)*fy; gy = (h01-h00)*(1-fx) + (h11-h10)*fx
            h = h00*(1-fx)*(1-fy)+h10*fx*(1-fy)+h01*(1-fx)*fy+h11*fx*fy
            dx = dx*0.35 - gx*0.65; dy = dy*0.35 - gy*0.65
            l = np.sqrt(dx*dx+dy*dy)
            if l < 1e-7: break
            dx /= l; dy /= l
            nx, ny = x+dx, y+dy
            if nx < 2 or ny < 2 or nx > n-4 or ny > n-4: break
            jx, jy = int(nx), int(ny); ffx, ffy = nx-jx, ny-jy
            nh = H[jy,jx]*(1-ffx)*(1-ffy)+H[jy,jx+1]*ffx*(1-ffy)+H[jy+1,jx]*(1-ffx)*ffy+H[jy+1,jx+1]*ffx*ffy
            dh = nh - h
            cap = max(-dh, 0.02) * v * water * 5.0
            if sed > cap or dh > 0:
                dep = min(dh, sed) if dh > 0 else (sed-cap)*0.3
                sed -= dep
                H[iy,ix]+=dep*(1-fx)*(1-fy); H[iy,ix+1]+=dep*fx*(1-fy); H[iy+1,ix]+=dep*(1-fx)*fy; H[iy+1,ix+1]+=dep*fx*fy
            else:
                er = min((cap-sed)*0.3, -dh) * W[iy, ix]
                tot = 0.0
                for oy in range(-radius, radius+1):
                    for ox in range(-radius, radius+1):
                        w = max(0.0, radius+0.5-np.sqrt((ox-fx)**2+(oy-fy)**2)); tot += w
                for oy in range(-radius, radius+1):
                    for ox in range(-radius, radius+1):
                        w = max(0.0, radius+0.5-np.sqrt((ox-fx)**2+(oy-fy)**2))
                        yy, xx = iy+oy, ix+ox
                        if 0 <= yy < n and 0 <= xx < n: H[yy, xx] -= er*w/tot
                sed += er
            v = np.sqrt(max(0.01, v*v - dh*4)); v = min(v, 6.0); water *= 0.985
            x, y = nx, ny
    return H

@njit(parallel=True, cache=True)
def sky_ao(H, step):
    n = H.shape[0]; A = np.zeros((n, n), np.float32)
    dirs = 12
    for j in prange(n):
        for i in range(n):
            s = 0.0
            for d in range(dirs):
                a = d * 2*np.pi/dirs; cx, cy = np.cos(a), np.sin(a)
                m = 0.0; r = 1.0
                while r < 44:
                    x = i + cx*r; y = j + cy*r
                    if x < 0 or y < 0 or x >= n-1 or y >= n-1: break
                    t = (H[int(y), int(x)] - H[j, i]) / (r*step)
                    if t > m: m = t
                    r *= 1.32
                s += 1 - m/np.sqrt(1+m*m)
            A[j, i] = s/dirs
    return A

@njit(parallel=True, cache=True)
def poly_sd(X, Z, P):
    """多角形の符号つき距離(内側が正)"""
    h, w = X.shape; n = P.shape[0]; out = np.zeros((h, w))
    for j in prange(h):
        for i in range(w):
            x, z = X[j, i], Z[j, i]; best = 1e18; ins = False
            for k in range(n):
                ax, az = P[k, 0], P[k, 1]; bx, bz = P[(k+1) % n, 0], P[(k+1) % n, 1]
                ex, ez = bx-ax, bz-az
                t = ((x-ax)*ex + (z-az)*ez) / (ex*ex+ez*ez); t = min(1.0, max(0.0, t))
                d = (x-ax-t*ex)**2 + (z-az-t*ez)**2
                if d < best: best = d
                if (az > z) != (bz > z) and x < (bx-ax)*(z-az)/(bz-az)+ax: ins = not ins
            out[j, i] = np.sqrt(best) * (1 if ins else -1)
    return out

COAST = np.array([(-900,-540),(-735,-520),(-668,-430),(-640,-330),(-585,-235),(-598,-120),(-655,-20),(-628,70),(-590,140),(-640,205),
    (-668,268),(-628,335),(-560,398),(-520,470),(-430,505),(-352,478),(-300,530),(-232,592),(-150,600),(-95,566),(-52,585),(-18,592),(22,562),
    (118,560),(168,585),(215,560),(262,600),(330,655),(402,628),(455,668),(520,650),(600,720),(700,900),(900,900),(900,-900),(-900,-900)], float)
ISLES = [(-735,455,34,16),(178,668,30,13),(-420,640,26,9),(-742,110,24,12),(300,735,40,18)]

def blur(a, k):
    from scipy.ndimage import gaussian_filter
    return gaussian_filter(a, k)

def main():
    c = -SIZE/2 + (np.arange(RES) + 0.5) * STEP
    X, Z = np.meshgrid(c, c)
    nx, nz = X/100, Z/100
    warp = fbm(nx*0.8, nz*0.8, 3, 5)*40
    def near(x, z, r0, r1, jitter=1.0):
        d = np.hypot(X - x + warp*jitter, Z - z + np.roll(warp, 90, 0)*jitter)
        return 1 - sstep(r0, r1, d)
    # --- 地域の重み ---
    forest = np.maximum(near(-250, -260, 170, 280), near(-400, -390, 130, 230))
    demon = near(-590, -600, 120, 215)
    waste = np.maximum.reduce([near(330, -260, 170, 260), near(440, -440, 150, 240), near(545, -170, 120, 210), near(610, -610, 150, 230)])
    mount = np.maximum.reduce([near(330, 370, 120, 230), near(500, 320, 170, 270), near(620, 420, 170, 260)])
    forest = np.clip(forest - demon*0.9, 0, 1); mount = np.clip(mount - waste*0.8, 0, 1)
    plain = np.clip(1 - forest - demon - waste - mount, 0, 1)
    # --- 高さ ---
    H = 11 + fbm(nx*0.55, nz*0.55, 5, 1)*15 + fbm(nx*2.1, nz*2.1, 4, 2)*3.0
    H += near(20, -40, 60, 330, 0.5)*13
    H += near(-300, 120, 40, 210, 0.7)*14 + near(-545, 262, 0, 80, 0.15)*22
    H += forest*(22 + fbm(nx*1.3, nz*1.3, 4, 8)*20)
    H += demon*(30 + ridged(nx*1.6, nz*1.6, 4, 12)*26 - 8)
    r = ridged(nx*0.58 + warp/900, nz*0.58 + warp/900, 4, 21)
    H += mount*(26 + r*132)
    mesa = fbm(nx*0.9, nz*0.9, 4, 33)*0.5 + 0.5
    steps = 5.0; q = np.floor(mesa*steps)/steps; fr = mesa*steps - np.floor(mesa*steps)
    terr = q + sstep(0.62, 0.95, fr)/steps
    H += waste*(30 + terr*54 + fbm(nx*3, nz*3, 3, 35)*3)
    # --- 縁の山と海 ---
    edgeN = 1 - sstep(-752, -622, Z + warp*1.2 + fbm(nx*0.9, 7.3 + nz*0.2, 3, 44)*95)
    edgeE = sstep(640, 765, X + warp*1.2 + fbm(3.1 + nx*0.2, nz*0.9, 3, 45)*80)
    H += edgeN*(70 + ridged(nx*0.40 + warp/500, nz*0.46 + warp/500, 4, 41)*190) * (1 - near(-615, -640, 40, 90, 0.2)) * (1 - near(610, -610, 70, 150, 0.2)*0.85)
    H += edgeE*(60 + ridged(nx*0.46 + warp/500, nz*0.42 + warp/500, 4, 43)*165) * (1 - near(610, -610, 70, 150, 0.2)*0.85)
    sd = poly_sd(X, Z, COAST) + fbm(nx*1.9, nz*1.9, 4, 48)*34 + fbm(nx*7, nz*7, 3, 49)*7
    for (ix, iz, ir, ih) in ISLES: sd = np.maximum(sd, (ir - np.hypot(X-ix, Z-iz))*1.0 + fbm(nx*5, nz*5, 3, 51)*14)
    # 岸の形: 崖と砂浜が場所で入れ替わる
    cliff = sstep(-0.1, 0.35, fbm(nx*0.7+5, nz*0.7, 3, 52)) * (1 - near(70, 540, 90, 190, 0.3))
    shore = sstep(-2, 5 + 52*(1-cliff), sd)
    beach = np.clip(sd, -40, 60)*0.075
    H = np.where(sd > 0, beach*(1-shore) + H*shore, np.maximum(-15, sd*0.24) + fbm(nx*2, nz*2, 3, 50)*np.clip(-sd/20, 0, 1)*2)
    sea = 1 - sstep(-6, 10, sd)
    # --- 侵食 ---
    W = np.clip(0.18 + mount*0.9 + waste*0.42 + forest*0.4 + demon*0.5 + edgeN + edgeE, 0, 1) * (1 - sea)
    H = erode(H.astype(np.float64), W, 260000, 7)
    high = np.clip(edgeN + edgeE + mount*0.8, 0, 1)
    H = H*(0.72 - 0.42*high) + blur(H, 0.8 )*0.28*(1-high) + blur(H, 1.7)*(0.28*high + 0.42*high)
    # --- 川 ---
    line = catmull(RIVER); D, I = nearest(X, Z, line, 60)
    seg = catmull([(i*10, h) for i, h in enumerate(RIVER_H)], 0.5)
    from numpy import interp
    # 川の各点の水面の高さを、折れ線の番号から求める
    arc = np.linspace(0, len(RIVER)-1, len(line)); 
    # 節の位置で正しく割り当てる
    knots = [0]; P = np.array(RIVER, float)
    for i in range(len(P)-1): knots.append(int(np.argmin(np.hypot(line[:,0]-P[i+1,0], line[:,1]-P[i+1,1]))))
    wl = interp(np.arange(len(line)), knots, RIVER_H)
    wh = wl[I]
    vw = (1 - sstep(9, 74, D + fbm(nx*3, nz*3, 3, 58)*12)) * sstep(-4, 14, sd + 10)
    side = wh + 1.0 + np.clip(D-7, 0, None)*0.10 + fbm(nx*5, nz*5, 3, 59)*np.clip(D-8, 0, 20)*0.09
    H = H*(1-vw) + side*vw
    cut = np.where(D < 7.5, wh - 2.0*np.cos(np.clip(D/7.5, 0, 1)*np.pi/2)**0.6, 1e9)
    H = np.minimum(H, cut)
    river = 1 - sstep(5.5, 9.5, D)
    # --- 平場 ---
    flat = np.zeros_like(H)
    for d in (TOWNS, SPOTS):
        for k, (x, z, r0, bl, h) in d.items():
            dist = np.hypot(X-x, Z-z) + fbm(nx*4, nz*4, 2, 61)*7
            w = 1 - sstep(r0, r0+bl, dist)
            tgt = h + fbm(nx*2.4, nz*2.4, 2, 62)*0.35
            if k == 'porttown': tgt = np.where(Z > 520, h - sstep(520, 552, Z)*2.2, tgt) + np.clip(470-Z, 0, 60)*0.05
            if k == 'castle': tgt = tgt + (1 - sstep(16, 46, np.hypot(X-20, Z+98)))*7
            H = H*(1-w) + tgt*w
            flat = np.maximum(flat, w)
    # --- 道 ---
    road = np.zeros_like(H)
    for k, pts in ROADS.items():
        ln = catmull(pts); D2, I2 = nearest(X, Z, ln, 40)
        gi = np.clip(((ln[:,0]+SIZE/2)/STEP-0.5).astype(int), 0, RES-1); gj = np.clip(((ln[:,1]+SIZE/2)/STEP-0.5).astype(int), 0, RES-1)
        prof = H[gj, gi].copy()
        # 橋の区間は川面より高く
        rd = np.min(np.hypot(ln[:,None,0]-line[None,::4,0], ln[:,None,1]-line[None,::4,1]), axis=1)
        ri = np.argmin(np.hypot(ln[:,None,0]-line[None,::4,0], ln[:,None,1]-line[None,::4,1]), axis=1)*4
        prof = np.where(rd < 20, np.maximum(prof, wl[np.clip(ri,0,len(wl)-1)] + 2.0), prof)
        K = 23; pad = np.pad(prof, K, mode='edge'); ker = np.hanning(2*K+1); ker /= ker.sum()
        for _ in range(3): pad = np.pad(np.convolve(pad, ker, 'valid'), K, mode='edge')
        prof = pad[K:-K]
        # 険しい土地では道の両側を谷のように広げる
        rug = np.clip(mount + waste*0.9 + demon + forest*0.5 + edgeN + edgeE, 0, 1)
        wv = (1 - sstep(9, 54, D2 + fbm(nx*3.1, nz*3.1, 3, 73)*16)) * rug * (1 - river) * 0.9
        H = H*(1-wv) + (prof[np.clip(I2, 0, len(prof)-1)] + np.clip(D2-8, 0, None)*0.16 + fbm(nx*5, nz*5, 3, 74)*np.clip(D2-6, 0, 20)*0.10)*wv
        w = (1 - sstep(3.2, 13.0, D2)) * (1 - river)
        H = H*(1-w) + prof[np.clip(I2, 0, len(prof)-1)]*w
        wob = fbm(nx*9, nz*9, 2, 71)*1.6
        rw = 1.5 if k in ('R10', 'R6', 'R5') else 2.3
        road = np.maximum(road, 1 - sstep(rw, rw+1.7, D2 + wob))
    # --- 補助の地図 ---
    gy, gx = np.gradient(H, STEP); slope = np.hypot(gx, gy)
    ao = np.clip(sky_ao(H, STEP), 0, 1)
    wet = np.clip(1 - sstep(0.6, 3.6, H) + (1 - sstep(7, 17, D))*0.8, 0, 1)
    clump = sstep(-0.12, 0.42, fbm(nx*1.7, nz*1.7, 4, 81)); fine = sstep(-0.3, 0.5, fbm(nx*6, nz*6, 3, 82))
    dens = plain*clump*0.42*fine + forest*(0.55 + 0.45*fine) + demon*(0.42*fine + 0.2) + mount*clump*0.5*fine + waste*0.05*fine
    dens *= (1 - sstep(0.62, 0.95, slope)) * (1 - np.clip(flat*1.25, 0, 1)) * (1 - sstep(2.4, 0.8, H)*1.0)
    # 道・川・広場のまわりはあける
    near_road = blur(road, 2.6)*3.2
    dens *= np.clip(1 - near_road, 0, 1) * (1 - np.clip(1 - sstep(8, 13, D), 0, 1))
    dens = np.where(H < 1.6, 0, dens)
    os.makedirs(OUT, exist_ok=True)
    lo, hi = float(H.min())-0.01, float(H.max())+0.01
    h16 = np.round((H - lo)/(hi - lo)*65535).astype(np.uint16)
    dl = h16.copy(); dl[:, 1:] = (h16[:, 1:].astype(np.int32) - h16[:, :-1].astype(np.int32)).astype(np.uint16)
    planes = np.concatenate([(dl & 255).astype(np.uint8).ravel(), (dl >> 8).astype(np.uint8).ravel()])
    u8 = lambda a: np.clip(np.round(a*255), 0, 255).astype(np.uint8)
    ctrlA = [u8(road), u8(dens), u8(ao), u8(wet)]
    ds = lambda a: a.reshape(256, 4, 256, 4).mean((1, 3))
    ctrlB = [u8(ds(forest)), u8(ds(waste)), u8(ds(demon)), u8(ds(mount))]
    def enc(p):  # 横の差分にして縮みやすく
        d = p.copy(); d[:, 1:] = p[:, 1:] - p[:, :-1]; return d.tobytes()
    head = json.dumps({'res': RES, 'size': SIZE, 'lo': lo, 'hi': hi, 'resB': 256,
                       'river': [[round(float(a), 1), round(float(b), 1), round(float(h), 2)] for (a, b), h in zip(line[::4], wl[::4])]}).encode()
    head += b' ' * (-len(head) % 4)
    body = len(head).to_bytes(4, 'little') + head + planes.tobytes() + b''.join(enc(p) for p in ctrlA) + b''.join(enc(p) for p in ctrlB)
    with open(os.path.join(OUT, 'terrain.bin'), 'wb') as f: f.write(gzip.compress(body, 9, mtime=0))
    print('terrain.bin', os.path.getsize(os.path.join(OUT, 'terrain.bin'))//1024, 'KB  height', round(lo, 1), round(hi, 1))
    if '--preview' in sys.argv:
        from PIL import Image
        L = np.array([-0.55, 0.62, -0.56]); L /= np.linalg.norm(L)
        N = np.stack([-gx, np.ones_like(H), -gy], -1); N /= np.linalg.norm(N, axis=-1, keepdims=True)
        sh = np.clip((N*L).sum(-1), 0, 1)*0.8 + 0.25
        col = np.array([0.47,0.62,0.30])*plain[...,None] + np.array([0.20,0.42,0.28])*forest[...,None] + np.array([0.72,0.52,0.36])*waste[...,None] + np.array([0.34,0.28,0.42])*demon[...,None] + np.array([0.56,0.54,0.48])*mount[...,None]
        rk = sstep(0.55, 0.95, slope)[...,None]; col = col*(1-rk) + np.array([0.5,0.47,0.45])*rk
        col = col*(1-dens[...,None]*0.45); rr = road[...,None]; col = col*(1-rr) + np.array([0.80,0.70,0.50])*rr
        s = (H < 0)[...,None]; col = np.where(s, np.array([0.20,0.42,0.56]) + np.clip(H,-14,0)[...,None]*0.012, col)
        rv = river[...,None]*(1-s); col = col*(1-rv) + np.array([0.30,0.55,0.68])*rv
        im = np.clip(col*sh[...,None]*(0.55+0.45*ao[...,None]), 0, 1)**(1/1.25)
        Image.fromarray((im*255).astype(np.uint8)).save(sys.argv[sys.argv.index('--preview')+1])
if __name__ == '__main__': main()
