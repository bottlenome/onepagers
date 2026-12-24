"""町と屋外の建物を並べて assets/world/sites/ に書き出す。

  python tools/bake/towns.py                 すべて
  python tools/bake/towns.py town1 porttown  その町の .bin だけ書き直す(sites.json と far.bin は常に全体)
  python tools/bake/towns.py --test 形の名…   形を一列に並べた見本を ARCH_TEST の場所へ書く

造形は arch_*.py、焼いた形は ARCH_CACHE(既定は __pycache__/arch)に残り、変わったものだけ焼き直す。"""
import sys, importlib
from arch_site import *
from arch_pave import *
import arch_site as AS
MODS = ['arch_props', 'arch_t1', 'arch_mark', 'arch_land', 'arch_port', 'arch_mine', 'arch_castle', 'arch_paper', 'arch_last', 'arch_ruin', 'arch_root', 'arch_elf']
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
def farm():
    t = Loc('farm', -396, 268, 26); C = t.L; f = lambda x, z: (x+396, z-268)
    t.put('fm_barn', *f(-411, 254), 42)
    W = [(i, j) for i in range(5) for j in range(6) if not (i in (0,) and j in (0,)) and not (i == 4 and j == 5)]
    for i, j in W: t.put('fm_wheat', *f(-393.6+i*4.05, 252+j*4.05), 90*((i*3+j) % 4), r=1.)
    for i, (x, z, a) in enumerate(((-409, 274, 5), (-408.6, 278.8, 5), (-402.4, 274.6, 5))): t.put('fm_rows', *f(x, z), a, r=1.5)
    t.put('fm_scare', *f(-386.4, 270.2), 210); t.put('fm_scare', *f(-405.6, 281.6), 20, pal={4: '#c9705c'}); t.put('fm_hive', *f(-415, 266), 70)
    for n, x, z, a in (('haystack', -405.2, 249, 0), ('haystack', -402.4, 251.4, 50), ('haystack', -416.8, 262.4, 20), ('cart', -400.6, 262.6, 150), ('trough', -403.4, 266.8, 40), ('sacks', -406.8, 259.6, 10), ('barrels', -414.4, 258.8, 30), ('signpost', -399.6, 290.6, 0), ('crates', -412.6, 271.2, 80)): t.put(n, *f(x, z), a)
    P = [f(*p) for p in ((-396.6, 249.0), (-396, 247.4), (-384, 246.4), (-373, 247.4), (-371.4, 256), (-371.6, 268), (-373.2, 277.6), (-384, 278.6), (-393, 278.4))]; t.fence('fence', P); t.fence('fence', [f(*p) for p in ((-416, 282.8), (-408, 284.2), (-401.6, 284))]); t.fence('fence', [f(*p) for p in ((-417.2, 281), (-418.6, 270))])
    t.spot('farmer', *f(-398.6, 271.4), 132); t.spot('blank_c', *f(-385.6, 262.4), 0); t.spot('barn', *f(-405.6, 260.4), 222); t.spot('npc1', *f(-405.6, 271.2), 200); t.spot('npc2', *f(-399.8, 266.0), 20)
    t.road((*f(-404, 330), 1.8), (*f(-401, 306), 1.7), (*f(-398.6, 288), 1.8), (*f(-398.8, 272), 2.6), (*f(-404, 262), 3.0)); t.road((*f(-393, 268), 1.2), (*f(-385.6, 262.4), 1.6), k=.5)
    t.pads(); t.walk(f(-401, 306), f(-398.6, 288), f(-398.8, 272), f(-404, 262)); t.walk(f(-398.8, 270), f(-385.6, 262.4)); av = union(lane([(-404, 330), (-401, 306), (-398.6, 288), (-398.8, 272), (-404, 262)], 2.6), rect(-383, 263, 13.5, 16.5))
    for k, x, z, sc in (('oak', -415, 246, 1.1), ('birch', -418.6, 276, 1.), ('oak', -374, 283, 1.05)): t.tree(k, *f(x, z), sc)
    t.scatter(['bush', 'shrub'], 16, 12, 27, (.7, 1.1), .6, av); t.scatter(['tuft', 'fern'], 14, 8, 27, (.7, 1.1), .3, av); return t
@site
def camp():
    t = Loc('camp', -118, 388, 20); f = lambda x, z: (x+118, z-388)
    t.put('cp_wagon', *f(-125.6, 384.4), 62); t.put('cp_wagon2', *f(-118.6, 377.8), 100); t.put('cp_wagon_down', *f(-108.6, 383.4), 24)
    t.put('campfire', *f(-117, 387.4)); t.spot('fire', *f(-117, 389.4), 180)
    for i, (x, z, a) in enumerate(((-119.7, 385.6, 54), (-119.0, 389.8, 142), (-114.2, 388.7, 246))):
        q = t.put('logseat', *f(x, z), a); t.at(q, f'seat{i+1}', -.42 if i < 2 else 0, .10, 0)
        if i < 2: t.at(q, f'seat{i+4}', .42, .10, 0)
    t.put('cp_tent', *f(-113.2, 379.8), -14); t.put('cp_tent', *f(-126.8, 390.6), 88, pal={4: '#5f7f92'})
    for n, x, z, a in (('crates', -122.8, 380.6, 30), ('barrels', -115.4, 382.6, 0), ('sacks', -121.4, 387.6, 0), ('cartload', -110.8, 391.0, 160), ('woodpile', -120.6, 392.4, 20), ('lamppost', -112.4, 393.8, 200), ('barrel', -111.4, 381.0, 0), ('signpost', -122.8, 395.4, 0)): t.put(n, *f(x, z), a)
    t.spot('wagon1', *f(-122.4, 383.0), 60); t.spot('wagon2', *f(-118.4, 380.6), 0)
    for i, (x, z) in enumerate(((-127.8, 379.4), (-121.8, 373.6), (-111.6, 375.4), (-104.0, 387.6), (-108.0, 396.4), (-128.0, 396.0))): t.spot(f'ambush{i+1}', *f(x, z), np.degrees(np.arctan2(-117-x, 387-z)))
    t.spot('boss', *f(-104.6, 392.4), -62)
    t.road((*f(-117, 387.4), 5.2)); t.road((*f(-112, 396), 3.0), (*f(-113, 390), 3.0)); t.road((*f(-125.6, 384.4), 2.0), (*f(-118.6, 378), 2.0), (*f(-108.6, 383), 2.2), k=.5); t.walk(f(-112, 396), f(-116.4, 390)); av = disc(-117, 387, 9)
    for k, x, z, sc in (('oak', -128.6, 373.6, 1.1), ('birch', -104.8, 377.2, 1.), ('oak', -106.4, 399.0, .9)): t.tree(k, *f(x, z), sc)
    t.scatter(['bush', 'shrub', 'rock'], 12, 9, 19, (.7, 1.1), .8, av); t.scatter(['tuft', 'fern'], 12, 6, 19, (.7, 1.1), .3, av); return t
@site
def lilac():
    t = Loc('lilac', -545, 262, 24); f = lambda x, z: (x+545, z-262)
    t.s.flora.append(['lilac', -545, 262, 1, .3, 0]); t.busy.append((0, 0, 2.))
    p = t.put('li_pedestal', *f(-541.4, 256.6), 60); t.at(p, 'statue', 0, 0, 0, y=.62); t.at(p, 'statue_c', 0, 2.7, 180)
    q = t.put('benchback', *f(-549.6, 267.4), 215); t.at(q, 'bench', 0, .28, 0)
    t.fence('lowwall', [f(*a) for a in ((-558, 253), (-556.4, 262), (-556, 271), (-551.6, 277.4))]); t.fence('lowwall', [f(*a) for a in ((-552.6, 246.4), (-546, 244.6))]); t.fence('lowwall', [f(*a) for a in ((-539.4, 245.6), (-534.4, 248.6))])
    t.spot('view', *f(-534.2, 251.8), 127); t.spot('path', *f(-534.8, 271.4), -52); t.put('signpost', *f(-531.2, 272.8), 30)
    for i, (x, z) in enumerate(((-533, 272), (-534.8, 270.4), (-536.4, 268.4), (-537.6, 266.2), (-538.6, 263.8), (-538.8, 261.2), (-538.6, 258.6))): t.put('li_step', *f(x, z), i*70, sc=.8+.1*(i % 3))
    t.road((*f(-528, 276), 1.7), (*f(-534.6, 270.6), 1.5), (*f(-538.2, 264), 1.5), (*f(-538.4, 258), 1.9), k=.42); t.road((*f(-538.4, 258), 1.6), (*f(-534.6, 252.4), 1.6), k=.36); t.walk(f(-528, 276), f(-534.6, 270.6), f(-538.2, 264), f(-538.4, 258), f(-534.6, 252.4)); av = union(lane([(-528, 276), (-534.6, 270.6), (-538.2, 264), (-538.4, 258), (-534.6, 252.4)], 2.2), disc(-541, 268, 1.5))
    t.scatter(['bush', 'shrub', 'rock'], 14, 10, 22, (.6, 1.), .8, av); t.scatter(['tuft', 'fern'], 14, 5, 22, (.6, 1.), .3, av); return t
def _bridge(id, m, x, z, y, yaw, L):
    t = Loc(id, x, z, L*.62); t.put(m, 0, 0, yaw, y=y); a = np.radians(yaw); d = (np.sin(a), np.cos(a)); t.s.keep = [[r2(x+d[0]*k*L/3), r2(z+d[1]*k*L/3), 7] for k in (-2, -1, 0, 1, 2)]; t.walk((-d[0]*L*.55, -d[1]*L*.55), (d[0]*L*.55, d[1]*L*.55)); t.spot('mid', 0, 0, yaw, y=y+3.); return t
@site
def bridge1(): return _bridge('bridge1', 'br_1', -57.7-2.2*.894, 426.2-2.2*.447, 5., 63.4, 40)
@site
def bridge3(): return _bridge('bridge3', 'br_3', -137.8, 105.3, 17., 103.9, 27)
@site
def bridge5(): return _bridge('bridge5', 'br_5', -118.7-.555*4, -100.5-.832*4, 32., -146.3, 62)
def fbm2_(x, z):
    """0..1 のゆるいむら"""
    return float(np.clip(.5+.5*(np.sin(x*2.1+1.3)*np.cos(z*1.7-.4)*.6+np.sin(x*4.3-z*3.1+2.)*.3+np.cos(x*7.7+z*6.1)*.18), 0, 1))
def along(p, q, side=1):
    """道の上の点を返す関数。s=進んだ距離 o=横への離れ(side=1 なら進む向きの右手が+)。→ (x, z)。.yaw 進む向き .R +側の家の向き .L -側の家の向き(どちらも道を向く)"""
    p, q = np.array(p, float), np.array(q, float); u = (q-p)/np.hypot(*(q-p)); n = np.array([-u[1], u[0]])*side; f = lambda s, o=0.: tuple(np.round(p+u*s+n*o, 3)); f.yaw = np.degrees(np.arctan2(*u)); f.R = np.degrees(np.arctan2(*-n)); f.L = np.degrees(np.arctan2(*n)); f.len = np.hypot(*(q-p)); return f
@site
def lasttown():
    t = Loc('lasttown', 430, -440, 60); S = along((-20, 48), (1.1, 24), -1); N = along((12.4, -12.2), (35, -39.7)); C = (4., -2.); ang = lambda a, r: (C[0]+r*np.sin(np.radians(a)), C[1]+r*np.cos(np.radians(a)))
    # 南の通り(+側が西の高台、-側が東の家並み)
    t.put('ls_gate', *S(-3), S.yaw, r=1.5); t.put('ls_gate', *N(38.4), N.yaw, r=1.5)
    t.put('ls_half_a', *S(8, -8.2), S.L); t.put('ls_house_b', *S(18.6, -8.1), S.L); t.put('ls_blank_a', *S(28, -8.3), S.L); t.put('ls_house_d', *S(6.6, 7.6), S.R)
    # 広場
    inn = t.put('ls_inn', *ang(-108, 17.7), 72); t.marks(inn, inn='keep', inn_c='cust')
    w = t.put('ls_weapon', *ang(-165, 17.1), 15); t.marks(w, shop_last_weapon='keep', shop_last_weapon_c='cust'); w = t.put('ls_armor', *ang(102, 17.1), -78); t.marks(w, shop_last_armor='keep', shop_last_armor_c='cust'); w = t.put('ls_item', *ang(60, 17.0), -120); t.marks(w, shop_last_item='keep', shop_last_item_c='cust')
    t.put('ls_blank_d', *ang(27, 17.0), -153); t.put('ls_fountain', *C, 38)
    te = t.put('ls_terrace', -10.4, 11.8, 133.7, y=float(G(430-7.1, -440+8.7))-.25, r=9.5); t.at(te, 'balcony', 1.6, 3.35, 0, y=6.2); t.at(te, 'balcony_c', .9, .85, 14, y=6.2)
    bl = t.put('ls_bell', -21.4, 22.2, 62); t.at(bl, 'bell', 1.9, 5.0, 30); t.put('ls_colon', -14.2, 2.6, 106)
    st = t.put('standing', *ang(-20, 11.2), 160); t.at(st, 'stone', 0, 1.55, 180)
    # 北東の通り
    t.put('ls_house_c', *N(10, -8.4), N.L); t.put('ls_blank_b', *N(21.6, -8.0), N.L); t.put('ls_house_a', *N(31.2, -8.3), N.L, pal={1: '#d3c8c2', 2: '#7f7390'})
    t.put('ls_house_b', *N(10.6, 8.1), N.R, pal={1: '#dacfbd', 2: '#87707a'}); t.put('ls_half_c', *N(21.8, 8.4), N.R); t.put('ls_blank_d', *N(33.4, 7.7), N.R)
    # うしろの、まだ描かれていない家なみ
    for n, x, z, a in (('ls_blank_c', -31, -14, 62), ('ls_blank_a', -12, -33, 30), ('ls_blank_b', 4, -37, 12), ('ls_blank_c', 36, 4, -80), ('ls_blank_a', 27, 21, -112), ('ls_blank_b', 13, 36, -100), ('ls_blank_d', -36, 6, 80), ('ls_blank_b', 47, -13, -70), ('ls_blank_a', -34, 27, 74), ('ls_blank_d', -33, -30, 50), ('ls_blank_c', 13, -50, 10), ('ls_blank_d', 5, 48, -140)): t.put(n, x, z, a)
    # 待つ人の腰かけ(街道を向く)
    W = [(S, 13.6, 4.5), (S, 16.7, 4.5), (S, 19.8, 4.5), (S, 25.4, -3.2), (S, 30.4, -3.2), (N, 6.6, -3.4), (N, 15.9, 3.9), (N, 28.6, 3.9)]
    for i, (f, s_, o) in enumerate(W): q = t.put('ls_bench', *f(s_, o), f.R if o > 0 else f.L, r=1.3); t.at(q, f'wait{i+1}', -.25, .14, 0)
    t.put('ls_colon', *S(17.4, 7.6), S.R); t.put('ls_colon', *ang(166, 15.6), -14); t.put('ls_colon', 27, -44, -40)
    # 灯
    for x, z in (S(2, 3.9), S(11, 4.3), S(22.6, 4.4), S(13.4, -4.4), S(23.4, -4.2), S(33.5, 4.0), ang(-62, 12.2), ang(-140, 12.6), ang(125, 12.4), ang(80, 12.4), ang(12, 12.8), N(3.6, 4.0), N(16.8, -4.0), N(26.4, -4.0), N(35, 4.0), N(35, -4.0)): t.put('ls_lamp', x, z)
    for x, z, a in ((*ang(-30, 9.4), 0), (*ang(150, 9.8), 90), (*S(21, 5.6), 30), (*N(19.4, 4.2), 0), (*ang(38, 11.2), 60), (-15.4, 25.4, 0), (*S(5, -3.8), 0), (*N(24.8, 4.3), 50)): t.put('ls_candles', x, z, a)
    for n, x, z, a in (('barrels', *ang(120, 14.6), 0), ('crates', *S(11.8, 6.0), 60), ('pots', *ang(48, 13.4), 0), ('benchback', *ang(-88, 9.6), 92), ('well', *N(27.2, 9.2), 20), ('sacks', *ang(143, 16.8), 0), ('cart', *S(23.2, -7.6), 30), ('woodpile', -24, 9, 105), ('signpost', *S(-6.4, 4.6), 20), ('signpost', *N(41, -4.6), 0), ('tableset', *ang(-128, 11.3), 40), ('cartload', *S(1.6, -5.2), 150)): t.put(n, x, z, a)
    # 街はずれの石垣。途中から線だけになる
    t.fence('ls_wall', [S(-3, -6.2), (-6, 56), (8, 55.5)]); t.fence('ls_wallb', [(8, 55.5), (22, 50), (34, 40), (44, 27), (50, 12)]); t.fence('ls_wall', [S(-3, 6.2), (-36, 42), (-43, 30)]); t.fence('ls_wallb', [(-43, 30), (-46, 14), (-46, -4), (-44, -20), (-41, -36)]); t.fence('ls_wall', [N(38.4, 6.2), (47, -36), (53, -26), (56, -14)]); t.fence('ls_wallb', [N(38.4, -6.2), (24, -52), (10, -58), (-8, -56), (-22, -50)])
    # 人
    t.spot('gate_s', *S(1.4), S.yaw); t.spot('gate_ne', *N(34), N.yaw-180); g = lambda n, x, z, x1, z1: t.spot(n, x, z, np.degrees(np.arctan2(x1-x, z1-z)))
    g('npc1', -14.6, 28.4, -10, 34); g('npc2', *ang(-35, 10.2), *C); g('npc3', *N(32.4, -2.6), *N(24, 0)); g('npc4', *S(24.4, 2.6), *S(18, 0)); g('npc5', *ang(84, 9.6), *C); g('npc6', *N(13, -2.4), *N(6, 1)); g('npc7', *S(9, 3.6), *S(14, 0)); g('npc8', *ang(170, 8.6), *C)
    # 道と石畳
    road = [S(-8), S(0), S(14), S(26), (2.6, 17), (4.4, 10)]; nroad = [(7, -6), N(0), N(12), N(24), N(40)]; up = [S(23.4, 1), (-9.4, 30.2), (-13.6, 27.6)]; sq = disc(t.x+C[0], t.z+C[1], 13.6, 1.6); m1 = lane(t.L(*road), 3.9); m2 = lane(t.L(*nroad), 3.9); m3 = lane(t.L(*up), 1.7)
    block = lambda x, z: np.hypot(x-t.x-C[0], z-t.z-C[1]) < 4.1
    flags(t.s, union(sq, m1, m2, m3), (t.x-32, t.z-50, t.x+44, t.z+58), size=1.12, block=block, seed=8, paint=Paint(ROC, '#b3a89c', var=.12, hue=.02, us=.5))
    t.road(*[(x, z, 4.3) for x, z in road], k=.42); t.road(*[(x, z, 4.3) for x, z in nroad], k=.42); t.road((*C, 14.4), k=.42); t.road(*[(x, z, 2.) for x, z in up], k=.5)
    t.pads(); t.walk(*road, C); t.walk(C, *nroad); t.walk(*up); lanes = union(sq, m1, m2, lane(t.L(*up), 3), disc(t.x-26, t.z-30, 3.5), disc(t.x+22, t.z+38, 3.5))
    for k, x, z, sc in (('dead', *ang(156, 17.5), 1.1), ('dead', -21, 5, 1.2), ('dead', *S(33, 8.4), .9), ('dead', 30, -6, 1.0), ('dead', *N(16.4, 10.5), .9), ('dead', -20, -20, 1.1)): t.tree(k, x, z, sc)
    t.scatter(['dead'], 15, 30, 58, (.8, 1.25), 3.4, lanes); t.scatter(['shrub', 'bush'], 26, 18, 57, (.6, 1.0), .8, lanes); t.scatter(['tuft', 'tuft', 'fern'], 40, 14, 57, (.7, 1.1), .4, lanes); return t
@site
def castlegate():
    """崩れた古城。正面は西。谷の道をのぼり、石の道と跳ね橋で門へ"""
    t = Loc('castlegate', 545, -170, 46); O = (-9, -8); Y = 69.4; T = lambda x, z: (O[0]-z, O[1]+x)                                # 城から見た位置(+z が正面=西、+x が南)
    for n in ('cg_gate', 'cg_wing_r', 'cg_wing_l', 'cg_hall', 'cg_tower', 'cg_keep', 'cg_way'): q = t.put(n, *O, -90, y=Y, r=0)
    t.at(q, 'door', 0, .55, 0, y=0); t.at(q, 'door_c', 0, 3.1, 180, y=0); t.busy += [(*T(x, z), r) for x, z, r in ((0, 0, 14), (22, -1, 13), (-22, -1, 13), (0, -30, 13), (-15.6, -23.5, 7), (17.6, -21, 8), (0, 12, 6), (0, 24, 5), (0, 36, 5), (36, -2, 6), (-34, -2, 6))]
    way = [T(0, 36), T(0, 42.5), (-58, -11.5), (-70, -17.5)]; av = union(lane(t.L(*way), 4.2), lane(t.L(T(0, 0), T(0, 42)), 5.2))
    P = lambda n, x, z, a=0., **k: t.put(n, *T(x, z), -90+a, **k)
    P('cg_knight', 5.4, 43.6, 6); P('cg_stump', -5.4, 43.2, -10)
    for x, z, a, sc in ((9.5, 15, 0, 1.), (-13, 9, 60, 1.2), (-25.5, 7, 20, 1.1), (-20, 14, 140, .8), (26, 7, 200, .8), (6.4, 30, 30, .7), (-5.2, 27, 0, .6), (13, -12, 0, 1.), (-6, -16, 80, 1.1), (24, -12, 30, .9)): P('cg_rubble', x, z, a, sc=sc, dy=-.1)
    for x, z, a, sc in ((-19.5, 8.5, 30, 1.), (17.5, 10.5, -50, .9), (-29.5, 12.5, 100, 1.15), (4.6, -11, 160, .9), (30, 9.5, 20, .8), (-10.5, 21.5, 200, .8)): P('cg_block', x, z, a, sc=sc)
    # ヒース。城の外にだけ、いっぱい
    g = np.random.default_rng(5); keep = [(-27, -26, 1.7), (17, 30, 1.7), (*T(18.5, 30.5), 1.5), (*T(-3.4, 47.5), 2.4)]; n = 0
    for i in range(900):
        x, z = g.uniform(-52, 46), g.uniform(5, 47)
        if n >= 140: break
        X, Z = T(x, z); d = np.hypot(X, Z); w = fbm2_(x*.09, z*.09)
        if d > 57 or w < .36 or float(av(t.x+X, t.z+Z)) > .02 or any(np.hypot(X-a, Z-c) < r for a, c, r in keep) or not t.free(X, Z, 1.25): continue
        t.put('cg_heath' if g.uniform() < .55 else 'cg_heath2', X, Z, g.uniform(0, 360), sc=float(g.uniform(.8, 1.3)), r=1.05, dy=-.04); n += 1
    t.at(t.put('cg_heath', *T(20.5, 31.5), 40, r=1.2), 'heather', -.3, 2.3, 180)
    for i, (a, d) in enumerate(((25, 41), (60, 44), (100, 47), (140, 45), (-150, 47), (-110, 46), (-70, 44))): x, z = d*np.sin(np.radians(a)), d*np.cos(np.radians(a)); t.free(x, z, 1.4) and t.put('cg_heath2', x, z, a, r=1.2)
    x, z = T(-3.4, 47.5); t.spot('view', x, z, 88)
    t.road(*[(x, z, 3.0) for x, z in way], k=.7); t.walk(*way[::-1], T(0, 30), T(0, 14), T(0, 4)); t.walk(way[1], (-46, 0), T(18.5, 33))
    for k, x, z, sc in (('dead', *T(12.5, 24), 1.25), ('dead', *T(-14, 28), 1.1), ('dead', *T(-33, 14), 1.3), ('dead', *T(33, 20), 1.0), ('dead', *T(3, -8), 1.0), ('dead', *T(-6, 52), .9), ('dead', *T(7, -46), 1.2)): t.tree(k, x, z, sc)
    t.scatter(['dead', 'dead', 'twist'], 12, 34, 56, (.8, 1.25), 3.2, av); t.scatter(['rock'], 12, 22, 56, (.5, 1.2), 1.2, av); t.scatter(['tuft', 'fern', 'tuft'], 34, 14, 56, (.7, 1.2), .5, av, tint=1); return t
@site
def demon():
    """魔の森の奥。南東の道から入る。まん中が戦いの場、西に根の玉座、北に妃の木"""
    t = Loc('demon', -615, -640, 40); g = lambda n, x, z, x1, z1: t.spot(n, x, z, np.degrees(np.arctan2(x1-x, z1-z))); M = (-.6, -9.8); K = (-18.4, 5.0)
    th = t.put('dm_throne', *K, 84, r=6); t.at(th, 'throne', 0, 3.9, 0); g('entry', 12.4, 17.2, 0, 1); g('arena_mid', -.2, -.6, M[0]-1.2, M[1]+3.8)
    my = t.put('dm_myrtle', *M, 0, r=2.6); t.at(my, 'myrtle', -.25, 1.15, -19.7); t.at(my, 'myrtle_c', -1.2, 3.8, 160.3); g('laurel_tree', M[0]-4.2, M[1]-1.0, *M); x, y, z, _ = t.s.spots['laurel_tree']; t.s.grow.append(dict(n='laurel', m='dm_laurel', p=[x, y, z], r=0))      # 王の木は、物語の中で育つ
    t.put('dm_gate', 16.6, 22.4, 40, r=3)
    S = [(24, 'b'), (52, 'a'), (74, 'd'), (97, 'c'), (118, 'a'), (140, 'b'), (160, 'd'), (180, 'a'), (199, 'b'), (218, 'c'), (238, 'a'), (258, 'd'), (311, 'b'), (330, 'a'), (347, 'd'), (4, 'c')]; tabs = iter((52, 118, 160, 199, 330))
    want = next(tabs)
    for i, (a, k) in enumerate(sorted(S)):
        r = 22.6+1.1*np.sin(i*2.4); x, z = r*np.sin(np.radians(a)), r*np.cos(np.radians(a))
        if np.hypot(x-K[0], z-K[1]) < 9.5 or np.hypot(x-14.5, z-20) < 6: continue
        q = t.put(f'dm_slab_{k}', x, z, a+180+5*np.sin(i*3), r=1.5)
        if k != 'c' and sum(n.startswith('tab') for n in t.s.spots) < 5: t.at(q, f"tab{sum(n.startswith('tab') for n in t.s.spots)+1}", 0, 1.7, 180)
    for n, a, r, y, sc in (('dm_arch', 78, 33, 10, 1.05), ('dm_claw', 104, 32, 200, .9), ('dm_arch', 138, 32, 60, .9), ('dm_claw', 168, 33, 100, 1.05), ('dm_arch', 200, 33, 25, 1.15), ('dm_claw', 232, 33, -20, 1.), ('dm_arch', 300, 34, -40, 1.1), ('dm_claw', 326, 32, 20, .85), ('dm_arch', 352, 33, 0, .95), ('dm_claw', 20, 31, 130, .8), ('dm_claw', 60, 33, 300, .9)): t.put(n, r*np.sin(np.radians(a)), r*np.cos(np.radians(a)), a+y, sc=sc, r=3, dy=-.2)
    for a in (12, 62, 88, 108, 128, 150, 172, 190, 210, 228, 246, 290, 318, 338): r = 27.4+1.2*np.sin(a); x, z = r*np.sin(np.radians(a)), r*np.cos(np.radians(a)); t.free(x, z, 2.) and t.put('dm_knot', x, z, a+90*0+8*np.sin(a*3), r=2.4, sc=float(.9+.25*np.sin(a*5)))
    way = [(4, 7), (12.4, 17.2), (16.6, 22.4), (22, 28)]; t.road(*[(x, z, 2.4) for x, z in way], k=.55); t.road((0, -1.2, 9.6), k=.62); t.walk(*way[::-1], (0, 0), M)
    flags(t.s, disc(t.x, t.z-1.2, 8.8, 1.4), (t.x-11, t.z-12, t.x+11, t.z+10), size=1.18, fade=1.5, block=lambda x, z: np.hypot(x-t.x-M[0], z-t.z-M[1]) < 1.5, seed=4, paint=Paint(ROC, '#7d7a86', var=.12, hue=.02, us=.5), h=.035)
    av = union(lane(t.L(*way), 4.2), disc(t.x, t.z, 25.5, 1.)); t.scatter(['twist', 'twist', 'dead'], 26, 27, 40, (.8, 1.3), 3., av, tint=3); t.scatter(['mush', 'fern', 'fern', 'rock'], 34, 23, 39, (.7, 1.3), .8, lane(t.L(*way), 4.2), tint=3); t.scatter(['fern', 'tuft'], 22, 12, 24, (.5, .9), 1., lane(t.L(*way), 4.2), tint=3); return t
@site
def towergate():
    t = Loc('towergate', 610, -610, 62); q = t.put('tw_tower', 6, -8, -53, y=76.0, r=26); fx, fz = np.sin(np.radians(-53)), np.cos(np.radians(-53)); T = lambda x, z: (6+x*fz+z*fx, -8-x*fx+z*fz)          # 塔から見た位置(+z が正面)
    for k, (y, sp) in enumerate(((96, .012), (168, -.016), (246, .02))): t.s.moves.append(dict(m='tw_orbit', p=[616, 76+y, -618], r=k*1.9, axis=[0, 1, 0], speed=sp))
    t.at(q, 'door', 0, 22.2, 0, y=5.6); t.at(q, 'door_c', 0, 25.2, 180, y=5.6); t.busy += [(*T(0, z), 11) for z in (22, 32, 42, 50)]
    # 参道: 南西の道から階段へ。両わきに大きな頁が立つ
    way = [T(0, 53), T(0, 60), (-52, 36), (-66, 50)]; P = lambda n, x, z, a=0., **k: t.put(n, *T(x, z), -53+a, **k)
    for i, (x, z, a, s) in enumerate(((-11.5, 60, 14, .82), (11.8, 58.5, -12, .86), (-16.5, 49, 20, 1.02), (17.2, 47, -20, 1.0), (-22, 37, 28, 1.2), (22.6, 35, -28, 1.24), (-28, 22, 40, 1.34), (28.4, 20, -38, 1.3), (-31, 4, 62, 1.1), (31.5, 1, -66, 1.16), (-22, -25, 140, 1.2), (20, -29, 205, 1.3), (0, -33, 180, 1.4))): P('pp_page', x, z, a, sc=s)
    for x, z in ((-6.0, 58.0), (6.0, 57.4), (-10.6, 50.6), (10.6, 50.2), (-15.4, 41.5), (15.4, 41.5)): P('pp_lamp', x, z)
    for x, z, a in ((-19, 57, 0), (18.6, 60, 40)): P('pp_quill', x, z, a)
    for x, z, a, s in ((-20, 43, 20, 1.), (21, 41, -30, 1.1), (-26.5, 30, 70, 1.2), (26, 27, 10, 1.), (-30, 12, 0, .9), (28, -14, 50, 1.2), (-12.5, 64.5, 100, .9), (12.6, 65, 10, 1.)): P('pp_books', x, z, a, sc=s)
    for x, z, a in ((-27, -14, 0), (29.5, 9.5, 120)): P('tw_books', x, z, a)
    for x, z, a in ((-36, 32, 30), (36, 26, 200)): P('tw_page', x, z, a)
    for x, z, a, s in ((-14.4, 54.6, 0, .7), (22.4, 52.5, 60, .9), (-25.4, 45, 120, 1.1), (26, -4, 200, 1.3), (-34, 20, 20, 1.2), (8, -31, 0, 1.2)): P('pp_ink', x, z, a, sc=s, dy=.03)
    for x, z, a, s in ((-13.5, 33.5, 0, 1.), (13.6, 31, 40, 1.1), (-23.6, 9, 90, 1.2), (24.4, 13, 80, 1.1), (15.0, 55.5, 20, .7)): P('pp_heap', x, z, a, sc=s)
    for i, (x, z, s) in enumerate(((-24, 53, 1.), (25, 48, .9), (-33, 40, 1.15), (33, 38, 1.1), (-38, 24, 1.), (39, 16, 1.2), (-38, 6, 1.1), (37.5, -8, 1.), (-34, -10, 1.2), (31, -26, 1.15), (-8, -38, 1.), (12, -41, 1.2), (-26, 64, .85), (27, 60, 1.), (-18, 70, 1.05))): P('pp_tree_a' if i % 3 else 'pp_tree_b', x, z, i*50, sc=s)
    t.spot('view', *T(-3.4, 65), -53+176)
    t.road(*[(x, z, 4.2) for x, z in way], k=.8); t.road((*T(0, 47), 9.0), k=.6); t.walk(*way[::-1], T(0, 45), T(0, 30)); av = union(lane(t.L(*way), 5), lane(t.L(T(0, 22), T(0, 56)), 12))
    t.scatter(['dead'], 12, 40, 60, (.8, 1.3), 3.5, av, tint=2); t.scatter(['rock'], 9, 30, 58, (.6, 1.1), 1.5, av); return t
@site
def castle():
    t = Loc('castle', 20, -40, 104); f = lambda x, z: (x-20, z+40); P = lambda n, x, z, a=0., **k: t.put(n, *f(x, z), a, **k); S = lambda n, x, z, a=0., **k: t.spot(n, *f(x, z), a, **k)
    P('ca_keep', 20, -100, 0, y=41.0)
    # 城壁(反時計回り。壁の +z が外)と塔と門
    P('cs_gate', 20, 62, 0, r=3); P('cs_gate', 125, -50, 90, r=3); P('cs_gate', -85, -50, -90, r=3)
    WA = [[(29.6, 62), (58, 60), (84, 46), (104, 24), (118, -6), (125, -40.4)], [(125, -59.6), (120, -92), (100, -122), (66, -141), (20, -150), (-26, -141), (-60, -124), (-80, -92), (-85, -59.6)], [(-85, -40.4), (-80, -4), (-62, 28), (-30, 52), (10.4, 62)]]
    for L in WA: t.fence('cs_wall', [f(*p) for p in L], L=12.); [P('cs_wtower', x, z, i*40, y=float(G(x, z))) for i, (x, z) in enumerate(L[1:-1])]
    # 大通り
    AV = [('cs_house_a', 10.0, 50.6, 90, {}), ('cs_house_d', 10.2, 44.5, 90, {1: '#f1e2c8'}), ('cs_house_b', 10.3, 22.9, 90, {1: '#e3d0ae'}), ('cs_house_a', 10.0, 14.8, 90, {1: '#ecd9c6', 2: '#66789a'}), ('cs_house_c', 10.1, 7.2, 90, {}),
          ('cs_house_c', 29.9, 50.2, -90, {1: '#e3d0ae'}), ('cs_house_d', 29.8, 34.7, -90, {2: '#66789a'}), ('cs_house_b', 29.7, 27.1, -90, {}), ('cs_house_a', 30.0, 19.0, -90, {1: '#ecdcc4', 2: '#50688c'}), ('cs_house_d', 29.8, 12.7, -90, {1: '#e9d6c0'}),
          ('cs_house_b', -72, -41.1, 180, {1: '#e3d0ae'}), ('cs_house_c', -60, -40.9, 180, {}), ('cs_house_a', -48, -40.8, 180, {1: '#ecd9c6'}), ('cs_house_d', -36, -41, 180, {}), ('cs_house_a', -70, -59.4, 0, {}), ('cs_house_b', -58, -59.1, 0, {2: '#66789a'}), ('cs_house_c', -44, -59.3, 0, {1: '#ecdcc4'}), ('cs_house_a', -31, -59.6, 0, {1: '#e3d0ae'}),
          ('cs_house_b', 60, -41.1, 180, {}), ('cs_house_a', 74, -40.8, 180, {1: '#e3d0ae', 2: '#66789a'}), ('cs_house_c', 88, -40.9, 180, {}), ('cs_house_b', 104, -41.1, 180, {1: '#ecd9c6'}), ('cs_house_a', 66, -59.6, 0, {1: '#ecdcc4'}), ('cs_house_d', 78, -59.2, 0, {}), ('cs_house_b', 92, -59.1, 0, {1: '#e3d0ae'}), ('cs_house_c', 107, -59.3, 0, {2: '#66789a'}),
          ('cs_house_b', 57.4, 26.4, 215, {1: '#ecdcc4'}), ('cs_house_a', 74.0, 20.6, 190, {}), ('cs_house_b', -40.0, 14.6, 118, {1: '#e3d0ae'}), ('cs_house_a', -36.6, -11.6, 62, {})]
    for n, x, z, a, pal in AV: P(n, x, z, a, pal=pal or None)
    q = P('cs_inn', 9.8, 34.6, 90); t.marks(q, inn='keep', inn_c='cust'); q = P('cs_shop', 29.8, 42.0, -90); t.marks(q, shop_castle_item='keep', shop_castle_item_c='cust')
    q = P('cs_tavern', 38.6, 3.8, 204); t.marks(q, tavern='keep', tavern_c='cust'); q = P('cs_bank', -4.8, -5.4, 115); t.marks(q, bank='door', bank_c='door_c')
    q = P('cs_ware', 49.6, -21.4, -90); t.marks(q, warehouse='door', warehouse_c='door_c'); q = P('cs_library', -13.4, -28.6, 78, y=float(G(-13.4, -28.6))); t.marks(q, library='door', library_c='door_c')
    P('cs_mirror', 80, -8, 0, y=top(80, -8, 13)-.02, r=14.5); q = P('cs_shadow', 63.0, -13.4, -112); t.marks(q, shadow='keep', shadow_c='cust'); S('shadow_mid', 80, -8, -90)
    # 噴水の広場
    P('cs_fountain', 20, -18, 0); st = P('standing', 32.0, -27.4, -42); t.at(st, 'stone', 0, 1.55, 180)
    for i, (x, z, a) in enumerate(((31.4, -7.6, 20), (36.8, -8.0, -30))): q = P('tableset', x, z, a); [t.at(q, f'seat{i*4+j+1}', u*.42, v*.70, 0 if v < 0 else 180) for j, (u, v) in enumerate(((-1, 1), (1, 1), (-1, -1), (1, -1)))]
    P('cs_arcade', -20.4, 4.4, 148); P('pt_stall_fruit', -27.4, -2.4, 110, pal={3: '#7a5a48', 4: '#9a7fc8'}); P('pt_stall_pot', -30.4, 4.0, 100, pal={3: '#7a5a48', 4: '#6f8f7a'})
    for z in (54, 46.4, 25, 10.6): [P('cs_banner', 20+q*5.5, z, 0, pal={4: '#9a7fc8' if (z//14) % 2 else '#35507a'}) for q in (-1, 1)]
    for z in (45, 31, 17, 3): [P('cs_lamp', 20+q*5.3, z, 90) for q in (-1, 1)]
    for i in (0, 1, 2, 3, 4, 5, 7): a = np.radians(22.5+45*i); P('cs_lamp', 20+15.4*np.sin(a), -18+15.4*np.cos(a), 22.5+45*i+90)
    for x in (-76, -62, -48, -34, -20, -6, 46, 60, 74, 88, 102, 116): P('cs_lamp', x, -50+4.7*(1 if (x//14) % 2 else -1), 0)
    for x, z, a in ((11.4, -61.6, 0), (28.6, -61.6, 0)): P('cs_banner', x, z, a, sc=1.25)
    for x, z in ((14.6, 42.6), (25.4, 30.6), (14.4, 18.6), (25.4, 23.0), (9.4, -39.6), (30.6, -39.6), (4.6, -17.6), (6.6, -31.4), (35.8, -14.6), (43.0, -28.4), (43.2, -15.0), (-23.4, -44.4), (-66, -55.4), (-52, -45.2), (68, -45.2), (81, -45.0), (99, -55.2)): P('cs_planter', x, z, 0)
    for n, x, z, a in (('benchback', 14.2, 4.6-1.2, 60), ('benchback', 12.4, -30.4, 32), ('benchback', 27.6, -31.6, -28), ('benchback', 9.2, -8.2, 118), ('barrels', 45.0, -12.4, 0), ('crates', 44.2, -30.4, 30), ('cart', 41.6, -29.6, 200), ('cartload', -66.0, -45.6, 85), ('barrels', -52.6, -45.0, 0), ('crates', 97.4, -45.4, 0), ('pots', 66.6, -45.4, 0), ('well', -46.0, -4.6, 0), ('laundry', -48.0, 6.4, 30), ('laundry', 66.0, 26.8, 10), ('well', 66.4, 12.6, 0), ('questboard', 6.4, -22.2, 82), ('signpost', 26.2, -42.6, 0), ('trough', 44.8, 2.6, 30), ('barrel', 46.4, 1.6, 0), ('woodpile', 79.4, 24.6, 20), ('haystack', 88.6, 22.6, 0), ('sacks', -24.6, 1.4, 0), ('flowerbed', 14.7, 27.6, 90), ('flowerbed', 25.3, 13.0, 90), ('flowerbed', 14.6, 51.0, 90)): P(n, x, z, a, **({'pal': {2: '#5b7396', 3: '#6b4a3a'}} if n in ('well', 'questboard') else {}))
    for x, z, a in ((8.2, -47.4, 0),): P('signpost', x, z, a)
    P('pole_bed', 15.0, 30.6, 90); P('pole_bottle', 24.8, 46.6, 90); P('pole_mug', 32.4, -1.4, 20) if 'pole_mug' in MESH else None; P('pole_book', -.8, -31.4, 90) if 'pole_book' in MESH else None
    HE = ([(-16, -44.6), (-28, -44.8)], [(-28, -55.4), (-20, -55.6), (-14, -58.0)], [(56, -55.6), (48, -56.4)], [(48, -45.0), (54, -45.0)], [(-2, 10.0), (-2, 26.0)], [(-2, 26), (-2, 42)], [(41, 14), (41, 28)], [(41, 28), (41, 44)], [(60, -30), (70, -30)])
    for L in HE: t.fence('hedge', [f(*p) for p in L])
    # 人と番兵
    S('gate_s', 20, 55.4, 180); S('gate_w', -78.6, -50, 90); S('gate_e', 118.6, -50, -90); S('plaza', 20, -7.6, 180); S('keep_door', 20, -86.7, 0, y=42.); S('keep_door_c', 20, -84.0, 180, y=42.)
    for i, (x, z, a) in enumerate(((15.6, 56.2, 8), (24.4, 56.2, -8), (10.6, -64.6, 0), (29.4, -64.6, 0), (16.4, -85.2, 0), (23.6, -85.2, 0))): S(f'guard{i+1}', x, z, a, **({'y': 42.} if i > 3 else {}))
    for i, (x, z, a) in enumerate(((16.2, 28.6, 70), (23.4, 38.4, -120), (12.4, -20.6, 90), (26.8, -25.6, -150), (31.8, -14.8, 40), (-19.0, -47.4, 70), (52.0, -47.6, -100), (-24.2, -6.2, 150), (64.0, 7.4, 60), (-55.0, -52.0, 90))): S(f'npc{i+1}', x, z, a)
    # 道と石畳
    main = lane([(20, 66), (20, -4)], 4.5); nor = lane([(20, -30), (20, -67)], 5.2); ew = lane([(-91, -50), (131, -50)], 3.9); sq = disc(20, -18, 17.4, .8); fore = union(disc(20, -60, 11.5), lane([(20, -60), (20, -77.6)], 8.3)); yards = union(rect(11.8, 34.6, 3.6, 6.6), rect(27.6, 42, 3.4, 4.4), disc(35.0, -5.6, 7.6), rect(3.4, -9.4, 5.6, 5.0, -25), rect(-2.2, -26.2, 6.0, 4.6, -12), rect(41.6, -21.4, 4.2, 6.6), lane([(-4, -14), (-14, -4), (-26, 1)], 2.6), disc(-22, -1.6, 6.4), lane([(38, -14), (58, -11), (66, -9)], 2.6), disc(62, -10.6, 4.6), disc(80, -8, 15.2), lane([(44, -2), (56, 10), (68, 15), (80, 14)], 1.9), lane([(-26, 0), (-36, 2), (-44, 0)], 1.8))
    hole = lambda x, z: np.hypot(x-20, z+18) < 4.7 or np.hypot(x-80, z+8) < 13.2
    flags(t.s, sq, (1, -37, 39, 1), size=1.35, paint=Paint(ROC, '#cbbca4', var=.09, hue=.03, us=.5), block=hole, seed=33, h=.05, low=.9); flags(t.s, fore, (7, -79, 33, -47), size=1.5, paint=Paint(ROC, '#d3c5ae', var=.08, hue=.03, us=.5), seed=35, h=.05, low=.9, name='pf')
    allp = union(main, nor, ew, yards); drape(t.s, minus(allp, disc(20, -18, 17.0, .4), disc(20, -60, 11.1, .4), lane([(20, -60), (20, -78)], 8.0), disc(80, -8, 13.0, .3)), (-92, -68, 132, 67), Paint(STN, '#b9ac98', var=.02, us=.42), low=.9)
    RD = [([(20, 70), (20, -4)], 5.2), ([(20, -18), (20, -18.5)], 18.2), ([(20, -34), (20, -68)], 6.2), ([(20, -60), (20, -60.5)], 12.6), ([(-94, -50), (134, -50)], 4.7), ([(11.8, 29), (11.8, 40)], 3.8), ([(27.6, 38.6), (27.6, 45.4)], 3.8), ([(35, -5.6), (35, -5)], 8.4), ([(1, -12), (7, -8)], 5.4), ([(-7, -28), (3, -25)], 5.0), ([(41.6, -26), (41.6, -17)], 4.8), ([(-4, -14), (-14, -4), (-26, 1)], 3.2), ([(-22, -1.6), (-22, -1)], 7.2), ([(38, -14), (58, -11), (66, -9)], 3.2), ([(62, -10.6), (62, -10)], 5.2), ([(80, -8), (80, -8.5)], 15.8), ([(44, -2), (56, 10), (68, 15), (80, 14)], 2.4), ([(-26, 0), (-36, 2), (-44, 0)], 2.3)]
    for L, w in RD: t.road(*[(*f(*p), w) for p in L], k=.42)
    t.road((*f(20, -66), 9.4), (*f(20, -79), 9.4), k=.42); t.pads(k=.42); t.walk(f(20, 58), f(20, 0)); t.walk(f(13, -4), f(8, -20), f(16, -33), f(20, -46), f(20, -62)); t.walk(f(-78, -50), f(-30, -50), f(20, -50), f(70, -50), f(116, -50)); t.walk(f(28, -5), f(33, -20), f(26, -32)); t.walk(f(38, -14), f(58, -11)); t.walk(f(0, -13), f(-14, -4), f(-24, 0))
    av = union(main, nor, ew, sq, yards, fore, disc(20, -98, 34), disc(80, -8, 17)); wl = lambda x, z: (np.hypot(x-20, z+40) > 90)*1.
    for k, x, z, sc in (('oak', -8.6, 16.6, 1.1), ('oak', -10.6, 34.6, 1.2), ('oak', 47.6, 34.0, 1.15), ('oak', 45.6, 17.0, .9), ('birch', -23.0, 20.6, 1.), ('birch', -28.6, 26.6, 1.1), ('oak', -54.6, -17.6, 1.2), ('oak', -66.6, -22.6, 1.), ('birch', 54.6, -32.4, .9), ('oak', 100.6, -22.6, 1.2), ('oak', 104.0, 2.6, 1.1), ('birch', 86.6, 32.0, 1.), ('pine', -30.0, -84.0, 1.3), ('pine', -40.6, -96.0, 1.4), ('pine', 72.0, -88.0, 1.3), ('pine', 82.6, -98.0, 1.4), ('pine', -26.0, -110.6, 1.4), ('pine', 66.0, -112.6, 1.4), ('lilac', 6.4, -44.0, .8), ('lilac', 33.6, -44.0, .8), ('lilac', 36.8, -34.6, .7), ('birch', -20.8, -14.6, .9), ('oak', -42.6, -24.6, 1.)): t.tree(k, *f(x, z), sc)
    t.scatter(['oak', 'birch', 'oak', 'pine'], 30, 30, 88, (.85, 1.25), 3.4, av); t.scatter(['bush', 'shrub', 'bush'], 70, 20, 90, (.6, 1.1), .7, av); t.scatter(['tuft', 'fern', 'tuft'], 34, 20, 90, (.7, 1.1), .3, av); return t
@site
def elfvillage():
    """大樹の南に広場。南東の門から広場へ、北西の門(gate_sw)から泉のわきを通って広場へ"""
    t = Loc('elfvillage', -400, -390, 62); t.s.near = .77; Y = 48.2; TR = (-4., -22.); to = lambda x, z, x1, z1: float(np.degrees(np.arctan2(x1-x, z1-z))); g = lambda n, x, z, x1, z1: t.spot(n, x, z, to(x, z, x1, z1))
    t.put('el_tree', *TR, 10, y=Y, r=9.5)
    # 店と宿。口はみな広場へ向く
    q = t.put('ev_inn', -21.5, 9.0, 84, r=6.5); t.marks(q, inn='keep', inn_c='cust')
    for m, n, x, z, a in (('ev_weapon', 'weapon', 18.0, -5.0, -74), ('ev_armor', 'armor', 21.0, 9.4, -98), ('ev_item', 'item', 3.6, 21.6, 182)): q = t.put(m, x, z, a, r=5); t.marks(q, **{f'shop_elf_{n}': 'keep', f'shop_elf_{n}_c': 'cust'})
    q = t.put('ev_synth', -12.6, 21.4, 152, r=4.6); t.marks(q, synth='keep', synth_c='cust'); q = t.put('ev_altar', 15.2, -21.4, -44, r=4.6); t.marks(q, enhance='keep', enhance_c='cust')
    # 根もとの席・名の柱・泉・記録の石
    q = t.put('ev_seat', -1.6, -11.4, 8, r=2.2); t.at(q, 'sequoia', 0, .85, 0); t.at(q, 'sequoia_c', .1, 3.35, 180); g('tree', 1.2, -8.4, *TR)
    t.put('ev_names', 8.4, -8.6, 20, r=2.6); g('names', 7.2, -5.6, 8.4, -8.6); t.put('ev_table', 12.0, -12.2, 0, r=1.8); q = t.put('ev_spring', -17.6, -13.2, 52, r=4.2); t.at(q, 'spring', .2, 3.75, 180); st = t.put('standing', -9.4, -4.6, 62); t.at(st, 'stone', 0, 1.55, 180)
    # 住まい
    for m, x, z, x1, z1, pal in (('ev_nut_b', -37.5, 3.0, -20, -4, {}), ('ev_nut_a', -30.0, 24.6, -14, 12, {2: '#4f7f78'}), ('ev_nut_c', -4.6, 37.0, 2, 24, {}), ('ev_nut_a', 11.4, 37.0, 19, 22, {1: '#dcb888', 2: '#a5603f'}), ('ev_nut_b', 40.2, 13.0, 27, 20, {1: '#d0a068', 2: '#7a5a78'}), ('ev_nut_c', 35.4, -4.0, 20, 2, {2: '#7f8a4c'}), ('ev_nut_a', 29.6, -19.4, 17, -14, {1: '#d8b07a', 2: '#8a6a4a'}), ('ev_nut_a', 5.6, -46.0, 2, -30, {2: '#7a5a78'}), ('ev_nut_c', -20.6, -44.6, -30, -34, {}), ('ev_nut_b', -40.4, -22.6, -28, -20, {1: '#dcb888', 2: '#4f7f78'})): t.put(m, x, z, to(x, z, x1, z1), pal=pal or None, r=5)
    for x, z, a in ((29.6, 2.6, -70), (-30.6, 14.4, 70), (-22.4, 32.6, 140), (-33.6, -10.2, 80)): t.put('ev_pod', x, z, a, r=2.6)
    # 見張りの木と吊り橋(歩けない飾り)
    P = [(-23.8, -27.6), (17.6, -31.0), (20.6, 32.0), (33.6, 18.4)]; H = [t.put('ev_perch', x, z, a, r=3.2)['p'][1]+5.6 for (x, z), a in zip(P, (200, 150, 210, 20))]; t.put('ev_ledge', *TR, 10, y=Y, r=.1)
    def bridge(p, q, r0, r1, y0, y1):
        d = np.hypot(q[0]-p[0], q[1]-p[1]); u = ((q[0]-p[0])/d, (q[1]-p[1])/d); L = d-r0-r1; t.put('ev_bridge', p[0]+u[0]*r0, p[1]+u[1]*r0, to(*p, *q), y=(y0+y1)/2-.02, sc=L/14, r=.1)
    bridge(TR, P[0], 6.7, 2.55, Y+5.6, H[0]); bridge(TR, P[1], 6.7, 2.55, Y+5.6, H[1]); bridge(P[2], P[3], 2.55, 2.55, H[2], H[3])
    # 門と道
    A1 = [(50, 45), (41.6, 38.2), (33, 31), (24, 22.4), (13.4, 12.8), (3, 5)]; B1 = [(-40, -50), (-37, -44.4), (-31.4, -33), (-28, -20), (-21.4, -6.4), (-9, 1)]
    a = to(*A1[1], *A1[2]); t.put('ev_gate', *A1[1], a, r=3); t.spot('gate_se', 36.0, 33.6, a); a = to(*B1[1], *B1[2]); t.put('ev_gate', *B1[1], a, r=3); t.spot('gate_sw', -34.2, -38.8, a)
    sq = disc(t.x, t.z+3, 9.2, 1.2); fr = [t.s.spots[k][:3:2] for k in ('inn_c', 'shop_elf_weapon_c', 'shop_elf_armor_c', 'shop_elf_item_c')]; W = union(sq, *[disc(x, z, 2.3, .5) for x, z in fr], lane(t.L(*A1), 2.3), lane(t.L(*B1), 2.0), lane(t.L((0, 0), (-1.2, -8.6)), 2.6), lane(t.L((-6, 7), (-16.6, 9.2)), 2.2), lane(t.L((5, 1), (13.0, -3.8)), 2.0), lane(t.L((7, 7), (16.4, 9.4)), 2.0), lane(t.L((1.5, 10), (3.4, 17.4)), 2.0), lane(t.L((-5, 9.6), (-11.2, 18.6)), 1.7), lane(t.L((9.6, -2), (9.4, -11), (12.6, -17.6)), 1.5), lane(t.L((-22, -8), (-15.4, -9.4), (-8, -7)), 1.3))
    body = [(q['p'][0], q['p'][2], r) for q in t.s.place for m, r in (('ev_inn', 4.0), ('ev_weapon', 3.35), ('ev_armor', 3.35), ('ev_item', 3.35), ('ev_synth', 3.5), ('ev_altar', 3.4)) if q['m'] == m]; hole = lambda x, z: any(np.hypot(x-a, z-c) < r for a, c, r in body) or np.hypot(x-t.x+9.4, z-t.z+4.6) < .85 or np.hypot(x-t.x-8.4, z-t.z+8.6) < 1. or np.hypot(x-t.x-12, z-t.z+12.2) < 1.6
    flags(t.s, W, (t.x-42, t.z-52, t.x+52, t.z+47), size=1.42, paint=Paint(ROC, '#a3a892', var=.12, hue=.04, us=.5), block=hole, seed=31, h=.05, fade=1.3, low=.9)
    for P_, w in ((A1, 2.9), (B1, 2.5), ([(0, 0), (-1.4, -8.8)], 3.4), ([(-6, 7), (-16.6, 9.2)], 3.), ([(5, 1), (13.4, -3.8)], 2.8), ([(7, 7), (16.4, 9.4)], 2.8), ([(1.5, 10), (3.4, 17.6)], 2.8), ([(-5, 9.6), (-11, 18.4)], 2.4), ([(9.6, -2), (9.4, -11), (12.6, -17.6)], 2.1), ([(-22, -8), (-15.4, -9.4), (-8, -7)], 1.9)): t.road(*[(x, z, w) for x, z in P_], k=.5); t.walk(*P_)
    t.road((0, 3, 10), k=.5); t.pads(k=.5)
    # 灯りと小物
    SA, SB = along(A1[1], A1[4], 1), along(B1[1], B1[4], 1)
    for x, z in ((37.6, 38.6), (30.6, 24.6), (24.4, 27.4), (15.6, 19.2), (10.6, 6.4), (-9.6, 5.4), (6.4, 12.0), (-6.0, 13.2), (-33.0, -44.0), (-33.6, -27.4), (-23.6, -17.4), (-15.8, -3.6), (5.6, -12.6), (13.6, .9)): t.put('ev_lamp', x, z, to(x, z, 0, 0)-90, r=.8)
    for x, z, k in ((-9.6, -15.6, 1.), (6.6, -16.2, 1.2), (-26.4, -1.6, 1.), (26.4, 14.6, 1.1), (-7.6, 27.6, 1.), (15.4, 27.4, 1.2), (22.0, -14.0, 1.)): t.put('ev_mush', x, z, x*20, sc=k, r=.9)
    for m, x, z, a in (('logseat', 4.6, -11.0, 200), ('logseat', -4.4, 11.6, 170), ('barrels', -16.6, 15.4, 20), ('pots', 9.4, 19.2, 10), ('rocks', -13.4, -7.4, 0), ('rocks', 27.2, 27.6, 40), ('rocks', 12.6, -27.4, 90), ('rocks', -27.4, -36.4, 0), ('crates', 24.4, 3.4, 20), ('sacks', -6.6, 19.6, 0), ('basket' if 'basket' in MESH else 'pots', 13.8, 4.8, 0)): t.put(m, x, z, a)
    g('npc1', -14.6, -9.6, -17.6, -13.2); g('npc2', 10.4, -11.2, 12.0, -12.2); g('npc3', 38.6, 33.6, 50, 45); g('npc4', 3.8, -9.6, 0, 0); g('npc5', -8.2, -11.6, -8.6, -16); g('npc6', -3.4, 6.6, 3, -4); g('npc7', 14.4, .8, 6, 3); g('npc8', -20.6, -2.6, -10, 2)
    av = union(W, disc(t.x-28, t.z+38, 4.5), lane(t.L((44, -64), (10, -30)), 9), disc(t.x-4, t.z-22, 13)); t.scatter(['giant'], 9, 50, 60, (.75, 1.05), 5., av); t.scatter(['oak', 'birch', 'oak'], 20, 40, 60, (.8, 1.25), 3., av); t.scatter(['lilac'], 7, 38, 56, (.8, 1.1), 3.5, av); t.scatter(['bush', 'fern', 'fern', 'shrub'], 40, 13, 56, (.7, 1.2), 1.2, av); t.scatter(['mush', 'tuft', 'fern', 'rock'], 60, 10, 56, (.6, 1.1), .5, av); return t
def top(x, z, r):
    """半径 r の中でいちばん高い地面"""
    a = np.linspace(0, TAU, 25); return max(float(G(x+q*r*np.cos(t), z+q*r*np.sin(t))) for q in (0, .33, .66, 1) for t in a)
@site
def porttown():
    t = Loc('porttown', 70, 500, 78); f = lambda x, z: (x-70, z-500); P = lambda n, x, z, a=0., **k: t.put(n, *f(x, z), a, **k); S = lambda n, x, z, a=0., **k: t.spot(n, *f(x, z), a, **k); QY = 1.55
    # 店と宿
    inn = P('pt_inn', 50.5, 492, 90); t.marks(inn, inn='keep', inn_c='cust', seat1='s1', seat2='s2', seat3='s3', seat4='s4', seat5='s5', seat6='s6')
    q = P('pt_weapon', 97, 482.6, -90); t.marks(q, shop_port_weapon='keep', shop_port_weapon_c='cust'); q = P('pt_armor', 98, 504.6, -90); t.marks(q, shop_port_armor='keep', shop_port_armor_c='cust'); q = P('pt_item', 60.5, 468.6, 90); t.marks(q, shop_port_item='keep', shop_port_item_c='cust')
    job = P('pt_job', 105, 531, -90, y=top(105, 531, 6.4)); t.marks(job, job='job', job_c='job_c', job_ring='ring')
    ar = P('pt_arena', 9, 508, 0, y=top(9, 508, 10)); S('arena_in', 21.4, 508, -90); S('arena_mid', 9, 508, -90); S('arena_foe', 2.4, 508, 90)
    q = P('pt_desk', 29.6, 500.6, 62); t.marks(q, arena='keep', arena_c='cust')
    # 家並み
    A1 = {1: '#fbf5ea', 2: '#c0704f'}; HS = [('pt_house_a', 62.4, 455.4, 96, {}), ('pt_house_b', 47.5, 466.2, 8, {}), ('pt_house_d', 34, 465.6, 14, {}), ('pt_house_a', 22.0, 459.6, 10, {2: '#c0704f'}), ('pt_house_b', 94.6, 459.0, -98, {1: '#fdf0dc', 2: '#4a80b0'}), ('pt_house_a', 95.4, 470.4, -92, {2: '#c0704f', 1: '#fdf3e0'}), ('pt_house_d', 111.4, 474.6, 4, {2: '#4a80b0'}), ('pt_house_b', 113.4, 505.6, 176, {}), ('pt_house_a', 122.8, 503.6, 168, {}),
          ('pt_house_a', 53.4, 511.6, 90, {2: '#c0704f'}), ('pt_house_b', 51.6, 521.6, 92, {2: '#4a80b0'}), ('pt_house_d', 52.6, 533.0, 88, {}), ('pt_house_a', 51.8, 544.6, 90, {}), ('pt_house_a', 86.8, 516.8, -88, {}), ('pt_house_b', 87.0, 544.2, -92, {1: '#fdf0dc'}), ('pt_house_d', 38.6, 519.4, 96, {2: '#c0704f'}), ('pt_house_b', 37.4, 487.0, -84, {}),
          ('pt_house_c', 41.4, 560.6, 2, {}), ('pt_house_a', 53.8, 560.0, 0, {1: '#fdf0dc'}), ('pt_house_d', 80.6, 559.8, 0, {}), ('pt_house_a', 90.4, 560.2, -2, {2: '#c0704f'}), ('pt_house_b', 101.6, 559.4, -4, {1: '#fbf5ea', 2: '#4a80b0'}), ('pt_house_b', 118.6, 549.4, -28, {}), ('pt_house_c', 24.2, 560.8, 3, {2: '#4a80b0', 1: '#fbf5ea'})]
    for n, x, z, a, pal in HS: P(n, x, z, a, pal=pal or None)
    P('pt_gate', 80.2, 447.6, 7, r=2.5); P('pt_gate', 9.6, 472.4, 100, r=2.5); P('pt_gate', 126.4, 485.6, 82, r=2.5)
    # 広場と市場
    P('pt_fountain', 74, 497.6); st = P('standing', 84.4, 488.6, -128); t.at(st, 'stone', 0, 1.55, 180)
    for n, x, z, a, pal in (('pt_stall_fish', 64.2, 522.4, 92, {}), ('pt_stall_fruit', 63.8, 528.6, 90, {}), ('pt_stall_pot', 63.4, 534.8, 88, {}), ('pt_stall_fruit', 77.4, 525.6, -90, {4: '#d8764f'}), ('pt_stall_fish', 77.0, 532.0, -88, {4: '#c99a3f'}), ('pt_stall_pot', 76.6, 538.4, -90, {4: '#6fa79b'}), ('pt_stall_fish', 62.8, 541.4, 90, {4: '#d8764f'})): P(n, x, z, a, pal=pal or None)
    P('questboard', 86.0, 496.4, -90); S('board', 84.2, 496.2, 90); S('market', 70.6, 530, 180)
    # 波止場
    for i in range(8): P('pt_quay', 16+i*12, 580, 0, y=QY, r=0)
    for x in (28, 64, 100): P('pt_pier', x, 584.4, 0, y=QY-.05, r=1)
    a = 32.3; d = (np.sin(np.radians(a)), np.cos(np.radians(a)))
    for i in range(-1, 3): P('pt_mole', 109.2+d[0]*12.2*i, 582.8+d[1]*12.2*i, a, y=QY+.012*(i+2), sc=.813, r=0)          # 一つめは広場の地面から始まる
    P('pt_molehead', 136, 622, a, y=QY+.05, r=0); li = P('pt_light', 136, 622, 206, y=1.3); t.s.moves.append(dict(m='shaft_beam', p=t.s.at(li, (0, 23.8, 0)), r=0, axis=[0, 1, 0], speed=.35))
    t.at(li, 'lighthouse', 0, 6.4, 180, y=.3); t.at(li, 'edda', 2.6, 5.2, 20, y=.3)
    for i, x in enumerate((36, 41.5, 47, 52.5, 58, 70, 75.5, 81)): S(f'quay{i+1}', x, 583.7, 0, y=QY)
    S('pier_end', 64, 609.4, 0, y=QY); P('pt_crane', 89.4, 578.4, 40, y=QY)
    for n, x, z, r, pal in (('pt_boat', 24.6, 592, 8, {}), ('pt_boat', 31.8, 600, 170, {4: '#d8764f'}), ('pt_boat2', 23.0, 604.6, 12, {}), ('pt_boat', 60.6, 590, -5, {4: '#c99a3f'}), ('pt_boat2', 69.0, 597, 184, {4: '#4a80b0', 1: '#f0dcb4'}), ('pt_boat', 67.6, 607.4, 0, {4: '#6fa79b'}), ('pt_boat', 96.4, 593, 6, {4: '#d8764f'}), ('pt_boat2', 105.0, 603, 176, {4: '#6fa79b'}), ('pt_boat', 45, 588.4, 84, {4: '#f4efe4'})): P(n, x, z, r, y=0., pal=pal or None, r=0) if False else t.s.moves.append(dict(m=n, p=[x, .02, z], r=round(np.radians(r), 3), axis=[0, 0, 1], speed=.9+.1*(x % 3), sway=.045, **({'pal': {str(k): v for k, v in pal.items()}} if pal else {})))
    sh = P('pt_ship', -12, 564.6, 0, y=1.75, r=9); S('ship', -5.4, 571, -120); S('shipwright', -5.6, 560.4, 40)
    P('pt_boat', 131.8, 568.6, 70, y=1.35, pal={4: '#4a80b0'}); P('pt_nets', 124.4, 566.4, 20); P('pt_nets', 14.8, 570.8, 80); P('pt_nets', 128.6, 561.4, 100); S('beach', 150, 571, 20)
    # 暮らしの道具
    for n, x, z, a in (('barrels', 33.4, 572.6, 0), ('crates', 58.0, 571.4, 20), ('crates', 72.4, 572.6, 200), ('barrels', 86.0, 575.0, 40), ('sacks', 91.4, 573.6, 0), ('cart', 47.6, 570.4, 80), ('barrel', 13.0, 578.4, 0), ('crates', 104.0, 576.6, 90), ('barrels', 5.4, 560.6, 0), ('crate', 60.6, 536.8, 0), ('sacks', 79.8, 528.8, 0), ('barrels', 62.6, 518.6, 0), ('cartload', 84.0, 524.8, 100), ('pots', 60.0, 481.0, 0), ('pots', 92.0, 499.0, 90), ('pots', 91.8, 510.0, 90), ('pots', 57.4, 505.4, 90), ('benchback', 66.6, 505.8, 150), ('benchback', 80.0, 506.4, 210), ('bench', 66.8, 489.8, 50),
                       ('flowerbed', 88.6, 453.6, 90), ('flowerbed', 69.4, 463.4, 80), ('laundry', 42.6, 476.0, 85), ('laundry', 104.6, 488.8, 95), ('laundry', 44.6, 528.6, 5), ('signpost', 73.6, 451.6, 0), ('well', 27.0, 474.6, 30), ('trough', 86.4, 466.6, 0), ('rocks', 141, 549, 0), ('rocks', 143.6, 584, 60), ('bench', 60.0, 577.0, 0), ('bench', 78.4, 576.8, 0), ('crates', 36.6, 498.2, 0), ('barrels', 29.4, 514.6, 0)): P(n, x, z, a)
    for x, z, a in ((66.6, 509.6, 130), (82.2, 509.8, -130), (66.4, 484.8, 60), (81.6, 484.4, -60), (73.4, 460.4, 90), (84.6, 469.4, -90), (64.6, 516.6, 90), (76.6, 519.6, -90), (62.0, 547.6, 90), (75.2, 548.6, -90), (40.0, 476.2, 0), (24.6, 478.6, 180), (111, 482.4, 0), (110.6, 494.2, 180), (45.6, 506.6, 180), (33.0, 503.6, 0), (38.6, 573.6, 0), (65.6, 573.6, 0), (95.4, 573.6, 0), (97.4, 527, -90), (97.4, 535, -90), (20.4, 573.4, 0)): P('lamppost2', x, z, a)
    P('pole_bed', 60.6, 484.6, 90); P('pole_swords', 90.6, 478.2, 90); P('pole_shield', 91.2, 508.6, 90); P('pole_bottle', 67.4, 474.2, 90)
    for L in ([(118.6, 480.6), (106.4, 480.4)], [(104.6, 494.6), (117.4, 494.6)], [(57.4, 477.2), (45.0, 477.0)], [(30.6, 471.4), (16.4, 470.6)], [(44.8, 499.4), (44.8, 484.2)], [(123, 543), (132, 551)], [(75.2, 457.8), (74.4, 463.6)], [(86.0, 463.4), (86.6, 456.6)], [(45.0, 551.6), (60.4, 551.6)], [(79.6, 551.8), (108.6, 551.8)], [(30, 566.6), (19.0, 566.6)]): t.fence('pt_wall', [f(*p) for p in L], L=4.)
    # 人
    S('gate_n', 79.6, 453.6, 185); S('gate_w', 15.0, 474.2, 100); S('gate_e', 121.0, 486.8, -95)
    for i, (x, z, a) in enumerate(((68.6, 491.6, 130), (71.0, 518.4, 20), (66.6, 531.0, -70), (74.6, 536.0, 80), (82.0, 501.6, -140), (34.0, 480.0, 100), (55.0, 569.8, 30), (88.0, 570.4, -20), (110.4, 489.0, -70), (29.6, 505.4, -140))): S(f'npc{i+1}', x, z, a)
    # 道と石畳
    main = lane([(80.6, 440), (78.6, 470), (74, 498), (70, 530), (67.4, 576)], 3.9); west = lane([(4, 471.6), (30, 476.6), (56, 480.6), (76, 482)], 2.7); east = lane([(76, 492), (100, 492.6), (131, 486)], 3.0); are = lane([(70, 502.6), (50, 503.2), (36, 505), (22, 508)], 2.5); har = rect(60, 570.6, 50, 5.6, soft=.8); jobp = lane([(70, 531), (98, 531)], 2.6); bea = lane([(104, 570), (126, 562)], 2.2); shp = lane([(12, 570), (0, 562)], 2.4)
    sq = disc(74, 497.6, 11.6, .8); yard = union(rect(66.5, 531, 4.5, 14), rect(74.0, 531, 4.4, 13.4), rect(86.4, 482.4, 7.6, 3.2), rect(89, 504.4, 6.4, 3.2), rect(70.6, 468.8, 6.4, 3.4), rect(59, 492, 4, 7.6), disc(105, 531, 7.6), disc(29.5, 503, 3.4)); hole = lambda x, z: np.hypot(x-74, z-497.6) < 2.3 or np.hypot(x-105, z-531) < 6.6
    flags(t.s, sq, (62, 485, 87, 511), size=1.05, paint=Paint(ROC, '#d3c4ab', var=.09, hue=.03, us=.55), block=hole, seed=14, h=.05, low=.9); allp = union(main, west, east, are, har, jobp, bea, shp, yard); drape(t.s, minus(allp, disc(74, 497.6, 11.2, .4)), (2, 438, 134, 579), Paint(STN, '#c6b8a2', var=.02, us=.42), low=.9)
    for L, w in (([(80.6, 436), (78.6, 470), (74, 498), (70, 530), (67.4, 574)], 4.4), ([(4, 471.6), (30, 476.6), (56, 480.6), (76, 482)], 3.2), ([(76, 492), (100, 492.6), (131, 486)], 3.4), ([(70, 502.6), (50, 503.2), (36, 505), (22, 508)], 3.0), ([(14, 571), (108, 571)], 6.0), ([(70, 531), (98, 531)], 3.0), ([(104, 570), (126, 562)], 2.7), ([(12, 570), (0, 562)], 3.0), ([(74, 497.6), (74, 498)], 12), ([(66, 520), (66, 543)], 4), ([(75, 520), (75, 543)], 4), ([(105, 531), (105, 531.5)], 8.0), ([(9, 508), (9, 508.5)], 15.2), ([(80, 482.4), (92, 482.4)], 3.4), ([(83, 504.4), (93, 504.4)], 3.3), ([(66, 468.8), (77, 468.8)], 3.6), ([(59, 486), (59, 498)], 3.6)): t.road(*[(*f(*p), w+.5) for p in L], k=.42)
    t.pads(); t.walk(f(80, 450), f(78.6, 470), f(74, 489)); t.walk(f(74, 506), f(70, 530), f(67.4, 572)); t.walk(f(10, 472.6), f(30, 476.6), f(56, 480.6), f(76, 482)); t.walk(f(80, 492), f(100, 492.6), f(126, 486)); t.walk(f(68, 502.6), f(50, 503.2), f(36, 505), f(24, 508)); t.walk(f(18, 572), f(60, 571.4), f(104, 571)); t.walk(f(70, 531), f(97, 531)); t.walk(f(104, 570), f(126, 562), f(148, 570))
    av = union(main, west, east, are, har, jobp, bea, shp, disc(74, 498, 13), disc(9, 508, 17), disc(105, 531, 9), rect(60, 580, 60, 8), disc(-4, 541, 3), disc(148, 540, 3), disc(-12, 566, 11), rect(66.5, 531, 7, 15), rect(74, 531, 7, 15), rect(60, 600, 90, 20), disc(150, 571, 6))
    for k, x, z, sc in (('pine', 70.4, 452.4, 1.), ('pine', 89.6, 465.2, .9), ('oak', 41.6, 512.0, .8), ('oak', 96.6, 517.0, .85), ('pine', 121.4, 494.0, 1.), ('oak', 30.0, 488.6, .85), ('pine', 24.6, 470.0, .9), ('oak', 100.6, 545.0, .9), ('pine', 116.6, 517.6, 1.), ('pine', 121.6, 531.0, 1.1), ('oak', 36.0, 546.0, 1.), ('pine', 24.6, 540.0, 1.1), ('oak', 13.0, 536.0, 1.), ('pine', 0, 482, 1.1), ('oak', -8.6, 494, 1.), ('pine', 60.6, 505.6, .55), ('lilac', 104.6, 512.4, .5)): t.tree(k, *f(x, z), sc)
    t.scatter(['pine', 'oak', 'oak'], 18, 48, 76, (.8, 1.15), 3.2, av); t.scatter(['bush', 'shrub', 'bush'], 60, 14, 74, (.6, 1.05), .6, av); t.scatter(['tuft', 'fern', 'tuft'], 34, 14, 74, (.7, 1.1), .3, av); return t

@site
def minetown():
    t = Loc('minetown', 520, 300, 52); f = lambda x, z: (x-520, z-300); P = lambda n, x, z, a=0., **k: t.put(n, *f(x, z), a, **k); S = lambda n, x, z, a=0., **k: t.spot(n, *f(x, z), a, **k)
    q = P('mn_inn', 508.6, 283.6, 5); t.marks(q, inn='keep', inn_c='cust'); q = P('mn_shop', 528.6, 283.8, -6); t.marks(q, shop_mine_general='keep', shop_mine_general_c='cust')
    q = P('mn_forge', 549.4, 291.6, -62, y=top(546, 294, 6)-.15); t.marks(q, smith='smith', smith_c='smith_c', anvil='anvil')
    q = P('mn_mina', 495.6, 319.6, 84); t.marks(q, mina_door='door'); S('mina', 502.6, 317.0, 100); S('elza', 502.2, 321.6, 70); q = P('mn_perch', 507.6, 313.4, 60); t.marks(q, perch='top')
    P('mn_head', 565.4, 298.8, 188, r=5)
    for n, x, z, a, pal in (('mn_house_a', 493.8, 293.4, 88, {}), ('mn_house_b', 491.6, 311.8, 96, {}), ('mn_house_a', 541.4, 277.4, -20, {1: '#cbb18a', 2: '#59647a'}), ('mn_house_b', 519.6, 268.4, 4, {1: '#d9c9ab'}), ('mn_house_a', 505.0, 267.6, 12, {1: '#d2bf9d'}), ('mn_house_a', 493.0, 275.6, 62, {1: '#c9b08c', 2: '#5b6472'}), ('mn_house_b', 514.0, 331.6, 172, {}), ('mn_house_a', 527.6, 333.4, 186, {1: '#d9c9ab', 2: '#59647a'}), ('mn_house_b', 543.6, 331.6, 202, {2: '#66718a'}), ('mn_house_a', 502.4, 335.0, 150, {})): P(n, x, z, a, pal=pal or None)
    P('mn_gate', 487.8, 303.6, 88, r=2); P('mn_gate', 552.8, 316.6, 51, r=2); S('gate_w', 491.6, 303.4, -90); S('gate_mine', 549.0, 313.6, 52)
    st = P('standing', 517.6, 293.6, 12); t.at(st, 'stone', 0, 1.55, 180)
    # 仕事のない鉱夫たちの火鉢
    P('mn_brazier', 531.4, 318.4)
    for i, (x, z, a) in enumerate(((528.4, 319.6, 112), (532.4, 321.6, 198), (534.2, 317.0, -66))): q = P('logseat', x, z, a); t.at(q, f'seat{i*2+1}', -.42, .10, 0); t.at(q, f'seat{i*2+2}', .42, .10, 0)
    S('miner_boss', 528.6, 315.6, -30)
    # 軌道と鉱石
    RL = [(541.6, 301.6), (546.6, 306.0), (553.8, 314.8), (562.6, 323.2), (571.8, 330.4), (581.4, 337.6), (593.4, 345.85), (597.4, 348.2)]; track(t.s, [p for p in RL[:5]]+[(577, 334.2)]); t.busy += [(*f(*p), 1.2) for p in curve(RL, 2.)]
    P('mn_cart', 549.9, 309.8, 40, y=G(549.9, 309.8)+.18); P('mn_cart2', 543.2, 303.0, 47, y=G(543.2, 303.0)+.18); P('mn_ore', 556.6, 306.2, 20); P('mn_ore', 571.0, 318.4, 0, sc=1.2)
    for n, x, z, a in (('barrels', 517.2, 290.0, 20), ('crates', 535.4, 289.8, 0), ('woodpile', 499.4, 290.6, 90), ('woodpile', 497.2, 309.0, 90), ('woodpile', 522.4, 273.6, 0), ('cartload', 503.4, 296.6, 80), ('sacks', 534.0, 287.4, 0), ('barrel', 541.0, 287.0, 0), ('trough', 512.2, 308.6, 60), ('laundry', 505.6, 327.0, 60), ('crates', 556.4, 312.0, 0), ('barrels', 560.6, 303.4, 0), ('signpost', 541.6, 315.8, 0), ('signpost', 495.6, 299.4, 0), ('well', 522.6, 308.4, 20), ('bench', 512.6, 290.6, 0), ('rocks', 511.6, 324.6, 0), ('rocks', 549.6, 324.6, 40), ('rocks', 534.6, 340.6, 0), ('pots', 501.6, 314.6, 90), ('flowerbed', 499.0, 324.6, 84), ('haystack', 536.4, 270.4, 0)): P(n, x, z, a)
    for x, z, a in ((499.6, 299.6, 0), (510.6, 298.2, 40), (526.6, 294.6, -30), (536.6, 300.6, -90), (524.6, 312.8, 180), (510.8, 310.6, 130), (502.6, 311.4, 60), (560.0, 322.8, 230)): P('lamppost', x, z, a)
    P('pole_bed', 513.0, 291.6, 90); P('pole_bottle', 523.0, 290.8, 90); P('pole_hammer' if 'pole_hammer' in MESH else 'pole_gear', 539.4, 294.4, 20)
    for L in ([(497.6, 323.6), (503.6, 325.6), (507.6, 323.0)], [(500.6, 311.8), (505.0, 310.8)], [(490.6, 299.0), (498.6, 298.4)], [(490.6, 308.4), (496.0, 307.6)], [(533.6, 275.4), (524.0, 277.2)], [(536.0, 327.2), (546.6, 325.0)], [(480.6, 281.0), (482.4, 292.0), (485.6, 298.8)], [(485.6, 308.6), (483.6, 318.6), (486.0, 328.0)], [(558.0, 284.0), (561.6, 276.6), (556.0, 268.0)]): t.fence('lowwall', [f(*p) for p in L])
    for i, (x, z, a) in enumerate(((522.6, 291.2, 150), (505.8, 304.6, 70), (537.6, 309.2, -110), (514.2, 312.6, 40), (555.0, 303.8, 140), (531.0, 298.6, -60))): S(f'npc{i+1}', x, z, a)
    M = [(478, 304.4), (490, 303.6), (503, 302.4), (517, 301.6), (533, 306), (546, 311.6), (558, 321), (571, 332.6), (583, 340)]; main = lane(M, 3.1); sq = disc(520, 301, 9.4, 1.); yard = union(rect(508.4, 290.6, 6, 3.2, 5), rect(528.4, 290.4, 5, 3.4, -6), lane([(533, 303), (543.6, 296.2)], 3.6), disc(531.4, 318.4, 4.2), lane([(529, 309), (531, 317)], 1.7), lane([(505, 304), (502.6, 318.6)], 1.6), rect(508.6, 295.6, 4, 4), rect(527, 295.6, 4, 4))
    hole = lambda x, z: np.hypot(x-522.6, z-308.4) < 1.2 or np.hypot(x-517.6, z-293.6) < .8
    flags(t.s, minus(union(sq, main, yard), lambda X, Z: 1.*(X > 556)), (484, 284, 560, 326), size=1.15, paint=Paint(ROC, '#a29b93', var=.10, hue=.03, us=.55), block=hole, seed=23, h=.05, fade=.9, low=.9)
    t.road(*[(*f(*p), 3.5) for p in M]); t.road((*f(520, 301), 10)); [t.road(*[(*f(*p), w) for p in L]) for L, w in (([(504, 291), (513, 290.4)], 3.2), ([(524, 290.4), (533, 289.8)], 3.4), ([(533, 303), (543.6, 296.2)], 4.), ([(531.4, 318.4), (531.4, 318)], 4.8), ([(529, 309), (531, 317)], 1.9), ([(505, 304), (502.6, 318.6)], 1.9), ([(553, 306), (560, 308)], 4.4), ([(566, 300), (567, 304)], 5.))]
    t.pads(k=.5); t.walk(*[f(*p) for p in M]); t.walk(f(517, 301), f(510, 292)); t.walk(f(520, 301), f(528, 292)); t.walk(f(533, 304), f(543, 296.6)); t.walk(f(529, 309), f(531, 316)); t.walk(f(505, 303), f(502.6, 318))
    av = union(main, sq, yard, lane(RL, 2.4), disc(566, 304, 7), disc(502, 318, 4)); 
    for k, x, z, sc in (('pine', 486.6, 286.6, 1.1), ('pine', 499.6, 257.6, 1.2), ('pine', 533.6, 262.6, 1.1), ('pine', 551.6, 270.6, 1.2), ('pine', 508.6, 340.6, 1.2), ('pine', 536.6, 338.6, 1.), ('pine', 487.6, 324.6, 1.1), ('birch', 510.4, 320.4, .9), ('pine', 556.6, 332.6, 1.1), ('pine', 484.6, 268.6, 1.2)): t.tree(k, *f(x, z), sc)
    t.scatter(['pine', 'pine', 'birch'], 16, 34, 51, (.85, 1.3), 3., av); t.scatter(['rock', 'shrub', 'rock', 'bush'], 34, 14, 51, (.6, 1.2), .6, av); t.scatter(['tuft', 'fern', 'tuft'], 26, 13, 51, (.7, 1.1), .3, av); return t
@site
def minegate():
    t = Loc('minegate', 592, 345, 17); f = lambda x, z: (x-592, z-345); P = lambda n, x, z, a=0., **k: t.put(n, *f(x, z), a, **k); Y = 76.72
    q = P('mg_portal', 593.6, 345.9, -120.6, y=Y, r=11); t.marks(q, door='door', door_c='door_c'); t.at(q, 'npc1', -4.6, 4.6, 150)
    track(t.s, [(577, 334.2), (585, 340.2), (594.6, 346.6), (600.4, 349.9)], y=lambda x, z: max(float(G(x, z)), Y+.02 if (x-593.6)*.861+(z-345.9)*.509 > -1.2 else 0))
    c = P('mn_cart', 584.2, 339.7, 54, y=G(584.2, 339.7)+.2); P('mn_ore', 582.6, 347.6, 30); P('mn_ore', 591.0, 334.6, 70, sc=.8); P('mn_cart2', 588.6, 351.2, 20)
    for n, x, z, a in (('barrels', 594.0, 338.4, 0), ('crates', 587.4, 347.8, 60), ('lamppost2', 581.0, 342.6, 60), ('lamppost', 588.6, 336.4, -120), ('signpost', 579.6, 333.6, 0), ('rocks', 578.4, 346.6, 0), ('woodpile', 584.6, 351.8, 60), ('bench', 589.6, 348.8, -120)): P(n, x, z, a)
    t.road((*f(571, 332.6), 3.6), (*f(583, 340), 4.4), (*f(593, 345.6), 3.6)); t.road((*f(586, 344), 6.)); t.walk(f(571, 332.6), f(583, 340), f(591, 344.4)); av = union(lane([(571, 332.6), (583, 340), (594, 346)], 4), disc(586, 343, 6.5)); t.pads(k=.6)
    t.scatter(['pine'], 5, 9, 16, (.8, 1.1), 2.5, av, sec=(150, 330)); t.scatter(['rock', 'shrub', 'tuft'], 14, 6, 16, (.6, 1.1), .5, av); return t

def build(names=None):
    mods = sorted({fn.__module__ for fn, _ in MESH.values()}); ns = [n for n in MESH if n not in AS.LOCAL]; force = set(os.environ.get('ARCH_FORCE', '').split(',')); bake_all(ns, force)
    M = AS.Meadow()
    for k, f in SITE.items(): t = f(); t.s.settle(); bake_glow(t.s); n = AS.dry(t.s, M); n and print(f'  {k}: 草よけを {n} か所塗り足し')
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
