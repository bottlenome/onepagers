"""町と屋外の建物を並べて assets/world/sites/ に書き出す。

  python tools/bake/towns.py                 すべて
  python tools/bake/towns.py town1 porttown  その町の .bin だけ書き直す(sites.json と far.bin は常に全体)
  python tools/bake/towns.py --test 形の名…   形を一列に並べた見本を ARCH_TEST の場所へ書く

造形は arch_*.py、焼いた形は ARCH_CACHE(既定は __pycache__/arch)に残り、変わったものだけ焼き直す。"""
import sys, importlib
from arch_site import *
from arch_pave import *
import arch_site as AS
MODS = ['arch_props', 'arch_t1', 'arch_mark']
for _m in MODS: importlib.import_module(_m)
SITE = {}
def site(f): SITE[f.__name__] = f; return f

class Loc:
    """町の中心を原点にした置き方"""
    def __init__(s, id, x, z, r): s.s = Site(id, x, z, r); s.x, s.z = x, z; s.busy = []
    def put(s, name, x, z, yaw=0., r=None, **k):
        q = s.s.put(name, s.x+x, s.z+z, yaw, **k); i = info(name); s.busy.append((x, z, r if r is not None else max(np.hypot(*np.abs(np.array([i['lo'], i['hi']])[:, [0, 2]]).max(0))*.78*k.get('sc', 1), .6))); return q
    def spot(s, name, x, z, yaw=0., **k): s.s.spot(name, s.x+x, s.z+z, yaw, **k)
    def at(s, q, name, x, z, yaw=0., y=None): s.s.spot(name, x, z, yaw, y=y, q=q)
    def marks(s, q, **k): s.s.marks(q, **k)
    def tree(s, kind, x, z, sc=1., tint=0, seed=None): s.s.tree(kind, s.x+x, s.z+z, sc, seed, tint); s.busy.append((x, z, 1.6 if kind not in ('bush', 'shrub', 'fern', 'tuft', 'rock') else .8))
    def walk(s, *P): s.s.walk.append([[s.x+a, s.z+b] for a, b in P])
    def road(s, *P, k=1.): s.s.road(*[(s.x+p[0], s.z+p[1], p[2]) for p in P], k=k)
    def L(s, *P): return [(s.x+a, s.z+b) for a, b in P]
    def free(s, x, z, r): return all(np.hypot(x-a, z-b) > r+c for a, b, c in s.busy)
    def scatter(s, kinds, n, r0, r1, sc=(.8, 1.2), gap=2.2, avoid=None, tint=0, tries=60, sec=None):
        """空いた所に木や草を散らす。avoid(x,z)=1 の所は避ける(世界座標)"""
        g = s.s.rng
        for _ in range(n):
            for _ in range(tries):
                a = g.uniform(0, TAU) if sec is None else g.uniform(np.radians(sec[0]), np.radians(sec[1])); d = np.sqrt(g.uniform(r0*r0, r1*r1)); x, z = d*np.sin(a), d*np.cos(a)
                if s.free(x, z, gap) and (avoid is None or float(avoid(s.x+x, s.z+z)) < .05): s.tree(kinds[int(g.integers(len(kinds)))], x, z, g.uniform(*sc), tint if np.isscalar(tint) else tint[int(g.integers(len(tint)))]); break
    def pads(s, k=.36, grow=.4):
        """建物の足もとの草を消す"""
        for q in s.s.place:
            if q['m'] in AS.LOCAL: continue
            I = info(q['m'])
            for w in I['walls']+[f for f in I['floors'] if f[5] < 1.2]:
                if w[2] < .9 or w[3] < .9 or w[5] > 1.2: continue
                x, _, z = s.s.at(q, (w[0], 0, w[1])); a = w[4]+q['r']; hx, hz = w[2]*q.get('s', 1)+grow, w[3]*q.get('s', 1)+grow; r = min(hx, hz); L = max(hx, hz)-r; d = (np.cos(a), -np.sin(a)) if hx > hz else (np.sin(a), np.cos(a)); s.s.road((x-d[0]*L, z-d[1]*L, r), (x+d[0]*L, z+d[1]*L, r), k=k)
    def fence(s, name, P, L=3., yaw_off=0., gaps=(), **k):
        """折れ線に沿って柵や石垣を並べる(長さ L の形、左端が原点)"""
        for (x0, z0), (x1, z1) in zip(P[:-1], P[1:]):
            D = np.hypot(x1-x0, z1-z0); n = max(1, int(round(D/L))); a = np.degrees(np.arctan2(-(z1-z0), x1-x0)); sc = D/n/L
            for i in range(n):
                x, z = x0+(x1-x0)*i/n, z0+(z1-z0)*i/n; mx, mz = x+(x1-x0)/n/2, z+(z1-z0)/n/2
                if any(np.hypot(mx-g[0], mz-g[1]) < g[2] for g in gaps): continue
                s.s.put(name, s.x+x, s.z+z, a+yaw_off, y=min(G(s.x+x, s.z+z), G(s.x+x+(x1-x0)/n, s.z+z+(z1-z0)/n)), sc=sc, **k); s.busy.append((mx, mz, 1.2))

@site
def town1():
    t = Loc('town1', -470, 330, 58)
    inn = t.put('t1_inn', 2, -21.5, 0); t.marks(inn, inn='keep', inn_c='cust', inn_door='door', seat1='s1', seat2='s2', seat3='s3', seat4='s4', seat5='s5', seat6='s6', marta_night='night')
    guild = t.put('t1_guild', -21.5, 3, 90); t.marks(guild, guild='keep', guild_c='cust')
    job = t.put('t1_job', 1, 25, 180); t.marks(job, job='job', job_c='job_c', job_ring='ring')
    shop = t.put('t1_shop', 24, -10.4, 0); t.marks(shop, shop_town1_general='keep', shop_town1_general_c='cust')
    mayor = t.put('t1_mayor', -24.5, -32, -28.6); t.marks(mayor, mayor='mayor', mayor_c='mayor_c')
    toma = t.put('t1_toma', 41, -11, 4)
    tt = t.put('teatable', 45.6, -7.0, 20); t.marks(tt, toma='sit'); t.at(tt, 'toma_table', 0, 0, 0); t.at(tt, 'toma_c', .55, 1.75, 198)
    t.put('cot_a', 25.5, 13.5, 186); t.put('cot_b', 41, 14.5, 172); t.put('cot_c', -39, -9, 118); t.put('cot_d', -18, 24, 136)
    t.put('cot_a', -39.5, 14, 96, pal={1: '#e9d2bd', 3: '#7a5a48'}); t.put('cot_b', 23, -31, -14, pal={1: '#dfe0c8', 2: '#8f5a48', 3: '#6e6656'}); t.put('cot_c', -3, -42, 8, pal={1: '#f0dcb4', 2: '#b8613f', 3: '#75604f'}); t.put('cot_d', 43, -31, -24, pal={1: '#f1e4c9', 2: '#a8533a', 3: '#8a6448'})
    mill = t.put('t1_mill', 33, 33, -130); hub = t.s.at(mill, (0, 9.15, 2.35)); t.s.moves.append(dict(m='t1_sail', p=hub, r=mill['r'], axis=[0, 0, 1], speed=.32)); 
    ge = t.put('t1_gate', 55.5, 0, 90, r=1.5); gn = t.put('t1_gate', -45.5, -31, 46, r=1.5)
    # 広場
    t.put('well', -4.2, 1.8, 25); st = t.put('standing', -8.6, -8.8, 40); t.at(st, 'stone', 0, 1.55, 180)
    t.tree('oak', 6.6, 6.2, 1.5, 0, .37); t.put('ringbench', 6.6, 6.2, 10, sc=1.12)
    t.put('questboard', -15.6, 10.2, 98); t.spot('board', -14.0, 10.0, -82)
    for x, z, a in ((9.5, -10.8, 0), (-13.6, -5.0, 90), (-9.8, 11.2, 135), (13.4, 2.6, -90), (10.2, 13.6, -135)): t.put('lamppost', x, z, a)
    for x, z, a in ((18.5, -4.6, 0), (33, 4.7, 180), (34, -4.6, 0), (49, 4.4, 180), (-24, -14.2, 150), (-36, -21.0, 150)): t.put('lamppost', x, z, a)
    t.put('pole_bed', 10.6, -14.6, 90); t.put('pole_swords', -15.2, -2.0, 180); t.put('pole_bottle', 17.6, -6.2, 90)
    # 暮らしの道具
    for n, x, z, a in (('barrels', 31.0, -8.4, 30), ('crates', 19.0, -7.0, 200), ('cartload', 14.6, -9.0, 60), ('cart', 20.5, 6.6, 100), ('laundry', 33.6, -17.5, 80), ('laundry', -29, 21, 40), ('woodpile', 29.8, 9.9, 90), ('woodpile', -34.0, 9.8, 5), ('haystack', 24.4, 36.4, 0), ('haystack', 27.6, 39.6, 70), ('sacks', 28.6, 28.6, 0), ('trough', 15.6, 8.2, 20), ('barrels', -16.6, 12.4, 0), ('crates', -16.4, -4.6, 90), ('benchback', -3.2, -11.0, 180), ('bench', 11.4, -2.0, -90), ('benchback', -10.5, 5.2, 90),
                       ('swing', -11.8, 18.8, 20), ('pots', -13.6, -9.4, 0), ('signpost', 50.6, 4.6, 0), ('signpost', -39.2, -24.4, 0), ('barrel', 46.6, 10.2, 0), ('flowerbed', 12.6, -7.0, 20), ('flowerbed', -2.0, 12.6, 0), ('flowerbed', -12.4, 1.2, 90), ('pots', 38.0, -7.4, 0), ('stool', 12.0, 11.2, 0)): t.put(n, x, z, a)
    # 庭と村はずれの囲い
    t.fence('picket', [(20.2, 6.6), (20.2, 9.0)]); t.fence('picket', [(23.6, 6.2), (31.0, 6.2), (31.0, 13.0)]); t.fence('picket', [(36.6, 7.2), (39.2, 7.2)]); t.fence('picket', [(42.6, 7.2), (47.2, 7.2), (47.2, 16.0)])
    t.fence('picket', [(36.0, -5.4), (38.6, -5.4)]); t.fence('picket', [(41.8, -4.6), (49.4, -4.6), (49.4, -13.0)]); t.fence('hedgeflower', [(-33.0, -29.4), (-29.2, -22.0)], yaw_off=0) if False else None
    t.fence('lowwall', [(54.4, 4.6), (53.0, 13.4), (49.0, 24.0), (43.0, 33.6)]); t.fence('lowwall', [(54.4, -4.6), (53.2, -13.0), (50.6, -21.5), (50.4, -27)]); t.fence('lowwall', [(-48.2, -27.2), (-51.0, -17.0), (-52.0, -6.0), (-50.6, 6.0), (-47.6, 17.4), (-42, 28)]); t.fence('lowwall', [(-42.8, -34.6), (-36.0, -42.0), (-26.0, -48.0)])
    t.fence('fence', [(17.0, 40.0), (24.0, 45.4), (33.0, 44.6), (40.6, 38.0)]); t.fence('fence', [(-31.0, 30.0), (-23.0, 38.0), (-12.0, 43.0)])
    # 人
    t.spot('gate_e', 51.5, 0, -90); t.spot('gate_nw', -42.4, -27.6, 128); t.spot('square', 1.0, -3.0, 0); t.spot('well', -2.4, .6, -56); t.spot('pino', -10.4, 15.8, 60); t.spot('nono', -8.6, 16.8, -110)
    t.spot('npc1', 16.8, -4.4, -150); t.spot('npc2', 28.6, 3.6, 140); t.spot('npc3', -5.6, 4.6, 150); t.spot('npc4', 32.6, -15.2, 200); t.spot('npc5', -15.8, -11.6, 60); t.spot('npc6', 9.0, 1.4, 45); t.spot('npc7', 30.4, 25.4, -40); t.spot('npc8', -31.2, -18.0, 110)
    # 道と石畳
    main = lane(t.L((57, 0), (30, .3), (12, 0)), 3.3); nw = lane(t.L((-9, -7.4), (-16, -14), (-30, -21.4), (-45, -30)), [3.4, 3.0, 2.8, 2.8]); sq = disc(t.x, t.z, 12.6, 2.2); yard = union(rect(t.x+2, t.z-14.6, 6.4, 1.7), rect(t.x-15.4, t.z+3, 2.0, 5.0), lane(t.L((1, 10), (1, 18.6)), 2.0), lane(t.L((24, 0), (22.6, -6.2)), 3.6)); block = lambda x, z: np.hypot(x-t.x-6.6, z-t.z-6.2) < 1.7 or np.hypot(x-t.x+4.2, z-t.z-1.8) < 1.15 or np.hypot(x-t.x-1, z-t.z-25) < 6.5
    flags(t.s, union(sq, yard, lambda X, Z: main(X, Z)*.62, lambda X, Z: nw(X, Z)*.5), (t.x-48, t.z-33, t.x+58, t.z+20), size=1.02, block=block, seed=4)
    t.road((57, 0, 3.6), (30, .3, 3.4), (12, 0, 4.0)); t.road((0, 0, 13.2)); t.road((-9, -7.4, 3.6), (-16, -14, 3.2), (-30, -21.4, 3.0), (-45, -30, 3.0)); t.road((1, 12, 2.4), (1, 19, 2.6)); t.road((24, 0, 4), (23, -6, 4.4)); t.road((-3, -15.0, 1.6), (8, -15.0, 1.6)); t.road((-15.6, -1, 1.8), (-15.6, 7.4, 1.8)); t.road((25.5, 3, 1.0), (25.8, 10, 1.0)); t.road((41, 3, 1.0), (41.5, 10.6, 1.0)); t.road((40, -3, 1.0), (40, -8, 1.2)); t.road((-9, 9, 1.4), (-14.5, 19.5, 1.2)); t.road((-11, 17, 2.6), k=.8); t.road((-27, -21, 1.6), (-26.4, -26.6, 1.8)); t.road((30, 4, 1.3), (32, 22, 1.2), (30.5, 28, 1.6)); t.road((-30, -20, 1.2), (-34, -13, 1.3)); t.road((-14, 14, 1.0), (-30, 14, 1.0), (-34, 13.8, 1.2))
    t.pads(); t.walk((57, 0), (30, .3), (12, 0), (0, 3)); t.walk((0, -6), (-9, -7.4), (-16, -14), (-30, -21.4), (-45, -30)); t.walk((1, 8), (1, 18)); t.walk((-4, -8), (0, 9), (8, 1))
    lanes = union(main, nw, disc(t.x, t.z, 15), lane(t.L((25.5, 3), (25.8, 10)), 1.5), lane(t.L((30, 4), (32, 22), (30.5, 28)), 1.6), lane(t.L((1, 10), (1, 18)), 3))
    for k, x, z, sc in (('birch', 15.6, -19.5, 1.1), ('oak', -13.4, -22.0, 1.15), ('lilac', 13.2, 20.6, .62), ('oak', -8.6, 33.6, 1.2), ('birch', 14.0, 30.6, 1.1), ('oak', 47.0, 24.0, 1.1), ('oak', -30.6, -3.2, 1.0), ('birch', -33.6, 23.4, 1.15), ('pine', -14.0, -48.0, 1.1), ('oak', 13.4, -45.0, 1.15), ('pine', 32.0, -44.0, 1.0), ('birch', 50.6, -17.4, 1.0), ('oak', -46.6, -18.6, 1.1)): t.tree(k, x, z, sc)
    t.scatter(['oak', 'birch', 'oak', 'pine'], 16, 38, 56, (.85, 1.25), 3.2, lanes); t.scatter(['bush', 'shrub', 'bush'], 46, 15, 56, (.7, 1.2), .5, lanes); t.scatter(['tuft', 'fern', 'tuft'], 30, 14, 56, (.7, 1.2), .3, lanes)
    return t

@site
def towergate():
    t = Loc('towergate', 610, -610, 62); q = t.put('tw_tower', 6, -8, -53, y=76.0)
    for k, (y, sp) in enumerate(((96, .012), (168, -.016), (246, .02))): t.s.moves.append(dict(m='tw_orbit', p=[616, 76+y, -618], r=k*1.9, axis=[0, 1, 0], speed=sp))
    return t
@site
def castle():
    t = Loc('castle', 20, -40, 104); t.put('ca_keep', 0, -60, 0, y=41.0); return t
@site
def elfvillage():
    t = Loc('elfvillage', -400, -390, 62); t.put('el_tree', -4, -22, 10, y=48.2); return t
@site
def porttown():
    t = Loc('porttown', 70, 500, 78); q = t.put('pt_light', 66, 122, 200, y=2.2); t.s.moves.append(dict(m='shaft_beam', p=t.s.at(q, (0, 23.8, 0)), r=0, axis=[0, 1, 0], speed=.35)); return t

def build(names=None):
    mods = sorted({fn.__module__ for fn, _ in MESH.values()}); ns = [n for n in MESH if n not in AS.LOCAL]; force = set(os.environ.get('ARCH_FORCE', '').split(',')); bake_all(ns, force)
    for k, f in SITE.items(): t = f(); bake_glow(t.s)
    write_sites(names or None)

def test(names):
    """形の見本: 始まりの町の平地に一列に並べる"""
    AS.OUT = os.environ['ARCH_TEST']; x = 0; s = Site('test', -470, 330, 400); row = []
    bake_all(names)
    for n in names: i = info(n); w = i['hi'][0]-i['lo'][0]; row.append((n, x-i['lo'][0])); x += w+1.2
    for n, a in row: s.put(n, -470+a-x/2, 330, 0, y=14.)
    print({n: round(a-x/2, 1) for n, a in row}); write_sites()
if __name__ == '__main__':
    a = sys.argv[1:]
    if a and a[0] == '--test': test(a[1:])
    else: build(a)
