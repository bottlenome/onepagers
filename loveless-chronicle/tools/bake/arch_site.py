"""形の登録・焼き込み・配置・書き出し。towns.py が使う"""
import os, sys, json, hashlib, pickle, time, inspect
from arch import *
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, '../../assets/world/sites'); CACHE = os.environ.get('ARCH_CACHE') or os.path.join(HERE, '__pycache__', 'arch')
MESH = {}                                  # 名前 → (関数, 設定)
SITES = {}
LOCAL = {}                                 # 町ごとに作る形(敷石など) 名前 → (近景, 遠景)
G = Ground()
r3 = lambda v: round(float(v), 3)
r2 = lambda v: round(float(v), 2)

def mesh(name, seed=None, pal=None, warp=None, rays=44, lm=0, lo=True, aod=2.4, leaf_lo=True, **meta):
    """形を登録する。warp: story() の引数(辞書) lm: 遠くの目印(切替距離 m) lo: 遠景用の形も作る"""
    def d(fn): MESH[name] = (fn, dict(seed=seed if seed is not None else sum(map(ord, name)) % 9973, pal=pal or {}, warp=warp, rays=rays, lm=lm, lo=lo, aod=aod, leaf_lo=leaf_lo, meta=meta)); return fn
    return d

def _hash():
    h = hashlib.sha1()
    for f in sorted(os.listdir(HERE)):
        if f in ('arch.py', 'arch_ray.py', 'arch_house.py', 'arch_props.py', 'arch_shop.py'): h.update(open(os.path.join(HERE, f), 'rb').read())
    return h.hexdigest()[:10]
def bake(name, lod):
    fn, o = MESH[name]; b = K(o['seed'], lo=lod); b.pal = {str(k): v for k, v in o['pal'].items()}; b.aod = o['aod']
    if o['warp']: b.warps.append(story(**{'seed': o['seed'], **o['warp']}))
    fn(b); t = [w for w in b.warps]; body, lf = b.pack(rays=o['rays']); P = np.concatenate([d['P'] for d in (body, lf) if d] or [np.zeros((1, 3))]); info = dict(pal=b.pal, walls=b.walls, posts=b.posts, floors=b.floors, lights=b.lights, smoke=b.smoke, marks=b.marks, lo=P.min(0).tolist(), hi=P.max(0).tolist(), lm=o['lm'], meta={**o['meta'], **b.meta}); return body, lf, info
def path(name, lod): return os.path.join(CACHE, f'{name}.{lod}.pkl')
def get(name, lod=0, force=False):
    """焼いた形。キャッシュがあればそれを返す"""
    if name in LOCAL: b = LOCAL[name][lod]; P = LOCAL[name][0]['P']; return b, None, dict(pal={}, walls=[], posts=[], floors=[], lights=[], smoke=[], marks={}, lo=P.min(0).tolist(), hi=P.max(0).tolist(), lm=0, meta={})
    fn, o = MESH[name]; p = path(name, lod); key = hashlib.sha1((inspect.getsource(fn)+repr(o)).encode()).hexdigest()[:12]; kit = _KIT+_modhash(fn)
    if not force and os.path.exists(p):
        try:
            d = pickle.load(open(p, 'rb'))
            if d['key'] == key and (d['kit'] == kit or os.environ.get('ARCH_KEEP')): return d['v']
        except Exception: pass
    v = bake(name, lod); os.makedirs(CACHE, exist_ok=True); tmp = p+f'.{os.getpid()}'; pickle.dump(dict(key=key, kit=kit, v=v), open(tmp, 'wb'), 4); os.replace(tmp, p); return v
_KIT = _hash(); _MOD = {}
def _modhash(fn):
    f = inspect.getsourcefile(fn)
    if f not in _MOD: _MOD[f] = hashlib.sha1(open(f, 'rb').read()).hexdigest()[:8]
    return _MOD[f]
def _job(a):
    t = time.time(); v = get(a[0], a[1], a[2]); return a[0], a[1], len(v[0]['F']) if v[0] else 0, len(v[1]['F']) if v[1] else 0, time.time()-t
def bake_all(names, force=(), procs=2, lods=(0, 1, 2)):
    jobs = [(n, l, n in force) for n in names for l in lods if l == 0 or (MESH[n][1]['lo'] and (l == 1 or not MESH[n][1]['lm']))]
    from multiprocessing import get_context
    with get_context('fork').Pool(procs) as pool:
        for n, l, a, b, t in pool.imap_unordered(_job, jobs):
            if t > .5 and l == 0: print(f'  {n} {a}+{b} 面 {t:.1f}s', flush=True)

STAND = lambda k: k in ('inn', 'smith', 'synth', 'enhance', 'bank', 'warehouse', 'library', 'tavern', 'guild', 'shadow', 'job', 'mina', 'toma', 'mayor') or k.startswith('shop_')
class Site:
    def __init__(s, id, x, z, r): s.id = id; s.c = (x, z); s.r = r; s.place = []; s.spots = {}; s.flora = []; s.walk = []; s.paint = []; s.moves = []; s.keep = []; s.smoke = []; s.local = []; s.near = 1; SITES[id] = s; s.rng = np.random.default_rng(sum(map(ord, id)))
    def h(s, x, z): return G(x, z)
    def base(s, name, x, z, yaw, sc=1.):
        """建物の足もとの高さ。四隅の低いほうに寄せる"""
        i = info(name); lo, hi = i['lo'], i['hi']; c, q = np.cos(yaw), np.sin(yaw); e = .7; P = [(lo[0]*e, lo[2]*e), (hi[0]*e, lo[2]*e), (lo[0]*e, hi[2]*e), (hi[0]*e, hi[2]*e), (0, 0), (0, hi[2]*e)]; H = [G(x+(a*c+b*q)*sc, z+(b*c-a*q)*sc) for a, b in P]; return float(min(H)*.6+np.mean(H)*.4)
    def put(s, name, x, z, yaw=0., y=None, sc=1., pal=None, dy=0., ghost=False, world=True):
        """世界座標に置く。yaw は度"""
        a = np.radians(yaw); X, Z = (x, z) if world else (s.c[0]+x, s.c[1]+z); big = max(info(name)['hi'][0]-info(name)['lo'][0], info(name)['hi'][2]-info(name)['lo'][2]) > 3.2 if name in MESH else False
        cu = info(name)['marks'].get('cust') if name in MESH and big else None          # 店は、客の立つ通りの高さに合わせる
        Y = y if y is not None else (G(X+(cu[0]*np.cos(a)+cu[2]*np.sin(a))*sc, Z+(cu[2]*np.cos(a)-cu[0]*np.sin(a))*sc) if cu is not None else s.base(name, X, Z, a, sc) if big else G(X, Z))+dy; q = dict(m=name, p=[r3(X), r3(Y), r3(Z)], r=round(float(a), 4));
        if sc != 1: q['s'] = r3(sc)
        if pal: q['pal'] = {str(k): v for k, v in pal.items()}
        if ghost: q['ghost'] = 1
        s.place.append(q); i = info(name) if name in MESH else None
        if i:
            for m in i['smoke']: s.smoke.append(s.at(q, m)+[1.])
        return q
    def at(s, q, p):
        """置いた物の局所座標 → 世界座標"""
        a = q['r']; k = q.get('s', 1); c, n = np.cos(a), np.sin(a); return [r3(q['p'][0]+(p[0]*c+p[2]*n)*k), r3(q['p'][1]+p[1]*k), r3(q['p'][2]+(p[2]*c-p[0]*n)*k)]
    def spot(s, name, x, z, yaw=0., y=None, q=None, floor=False):
        """立ち位置。q を渡すと、その建物の局所座標。yaw は度"""
        if q is not None: X, Y, Z = s.at(q, (x, y or 0., z)); a = np.radians(yaw)+q['r']; Y = Y if y is not None else r3(G(X, Z))
        else: X, Z = x, z; a = np.radians(yaw); Y = r3(y if y is not None else G(x, z))
        a = (a+np.pi) % TAU-np.pi; s.spots[name] = [r3(X), Y, r3(Z), round(float(a), 3)]
    def marks(s, q, **names):
        """形の中で mark() した位置を立ち位置として登録。names: 立ち位置名=印の名"""
        i = info(q['m'])['marks']; ground = ()
        for k, m in names.items(): p = i[m]; X, Y, Z = s.at(q, p[:3]); a = (p[3]+q['r']+np.pi) % TAU-np.pi; s.spots[k] = [X, Y if p[1] > .12 else r3(G(X, Z)), Z, round(float(a), 3)]
    def floors(s):
        """置いた物の歩ける台を世界座標で [cx,cz,hx,hz,角度,y,y2]"""
        o = []
        for q in s.place:
            if q.get('ghost'): continue
            k = q.get('s', 1)
            for f in info(q['m'])['floors']: x, y, z = s.at(q, (f[0], f[5], f[1])); o.append((x, z, f[2]*k, f[3]*k, f[4]+q['r'], y, q['p'][1]+(f[6] if len(f) > 6 else f[5])*k))
        return o
    def settle(s):
        """立ち位置の高さを、足もとの床(なければ地面)にぴったり合わせる"""
        F = s.floors()
        for k, p in s.spots.items():
            best = float(G(p[0], p[2])); lim = max(p[1], best)+.62
            for x, z, hx, hz, a, y, y2 in F:
                dx, dz = p[0]-x, p[2]-z; c, n = np.cos(a), np.sin(a); lx, lz = dx*c-dz*n, dx*n+dz*c
                if abs(lx) <= hx and abs(lz) <= hz: h = y+(y2-y)*(lz+hz)/(2*hz); best = h if best < h <= lim else best
            p[1] = r3(best)
        for k, p in s.spots.items():             # 店の人の足もとが客より低ければ、見えない台を敷いてそろえる
            c = s.spots.get(k+'_c')
            if c and STAND(k) and .03 < c[1]-p[1] < .8 and np.hypot(c[0]-p[0], c[2]-p[2]) < 4: s.place.append(dict(m='stand', p=[p[0], c[1], p[2]], r=p[3])); p[1] = c[1]
    def tree(s, kind, x, z, sc=1., seed=None, tint=0): s.flora.append([kind, r2(x), r2(z), r2(sc), r3(s.rng.uniform() if seed is None else seed), tint])
    def road(s, *pts, k=1.): s.paint.append(dict(p=[[r2(a) for a in p] for p in pts], **({} if k == 1 else {'k': k})))
    def json(s):
        o = dict(c=[s.c[0], s.c[1]], r=s.r, place=s.place, spots=s.spots, flora=s.flora, walk=[[[r2(a) for a in p] for p in l] for l in s.walk])
        if s.moves: o['move'] = s.moves
        if s.paint: o['paint'] = s.paint
        if s.smoke: o['smoke'] = s.smoke
        if s.keep: o['keep'] = s.keep
        if s.near != 1: o['near'] = s.near              # 近景に切り替える距離の倍率(建てこんだ所は近くする)
        return o
def info(name): return get(name, 0)[2]
def used(s): return sorted({q['m'] for q in s.place} | {m['m'] for m in s.moves})
def tris(names, lod=0): return sum(sum(len(d['F']) for d in get(n, lod)[:2] if d) for n in names)
def write_sites(names=None):
    """sites.json・far.bin・<町>.bin を書く。names: 書き直す町"""
    allm = sorted({m for s in SITES.values() for m in used(s)}); jm = {}
    for n in allm:
        i = info(n); o = {}; rd = float(np.hypot(max(abs(i['lo'][0]), abs(i['hi'][0])), max(abs(i['lo'][2]), abs(i['hi'][2]))))
        for k in ('walls', 'posts', 'floors'):
            if i[k]: o[k] = [[r3(v) for v in w] for w in i[k]]
        if i['lights']: o['lights'] = [[r2(l[0]), r2(l[1]), r2(l[2]), l[3], r2(l[4]), r2(l[5]), l[6], l[7]] for l in i['lights']]
        o['rad'] = r2(rd); o['top'] = r2(i['hi'][1])
        if i['pal']: o['pal'] = i['pal']
        if i['lm']: o['lm'] = i['lm']
        if MESH[n][1].get('flat'): o['flat'] = MESH[n][1]['flat']          # 敷物: 1=中景でも近景の形 2=中景は遠景の形
        jm[n] = o
    os.makedirs(OUT, exist_ok=True); p = os.path.join(OUT, 'sites.json'); js = json.dumps(dict(mesh=jm, sites={k: s.json() for k, s in SITES.items()}), ensure_ascii=False, separators=(',', ':')); open(p+'.tmp', 'w').write(js); os.replace(p+'.tmp', p); print('sites.json', len(js)//1024, 'KB', len(allm), '形', sum(len(s.place) for s in SITES.values()), '配置')
    far = {}                                 # 遠景: 目印(lm)は粗い形をいつも、ほかは大きな物だけをごく粗く
    for n in allm:
        o = MESH[n][1]
        if not o['lo']: continue
        if n in LOCAL: b, l = LOCAL[n][1], None
        elif o['lm']: b, l, _ = get(n, 1)
        else:
            i = info(n)
            if max(i['hi'][0]-i['lo'][0], i['hi'][2]-i['lo'][2], i['hi'][1]) < 4.2: continue
            b, l, _ = get(n, 2)
        if b: far[n+'__far'] = b
        if l and o['leaf_lo']: far[n+'__far_leaf'] = l
    print('far.bin', write(os.path.join(OUT, 'far.bin'), far, coarse=True)//1024, 'KB', sum(len(d['F']) for d in far.values()), '面')
    for k, s in SITES.items():
        if names is not None and k not in names: continue
        out = {}
        for n in used(s):
            b, l, _ = get(n, 0)
            if b: out[n] = b
            if l: out[n+'_leaf'] = l
            o = MESH[n][1]
            if o['lo'] and not o['lm'] and n not in LOCAL:               # 中景(50m より先)
                b, l, _ = get(n, 1)
                if b: out[n+'__lo'] = b
                if l and o['leaf_lo']: out[n+'__lo_leaf'] = l
        if not out: continue
        cnt = sum(sum(len(d['F']) for d in get(q['m'], 0)[:2] if d) for q in s.place); print(f'{k}.bin', write(os.path.join(OUT, k+'.bin'), out)//1024, 'KB', 'のべ', cnt, '面', len(s.place), '配置')
