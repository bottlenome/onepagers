"""登場人物と衣装。python people.py <名前…> で一部だけ作れる。結果は部品ごとに __pycache__/people に置く"""
import sys, time, json, os
from wear import *
from wear import OUT
from gear import GEAR
HAIR = dict(short=(HR.short, 'ABC'), swept=(HR.swept, 'ABC'), bob=(HR.bob, 'AB'), wolf=(HR.wolf, 'AB'), pony=(HR.pony, 'AB'), long=(HR.long, 'AB'), bun=(HR.bun, 'B'), twin=(HR.twin, 'B'), spiky=(HR.spiky, 'AB'), mane=(HR.mane, 'A'), bald=(HR.bald, 'AC'),
    lila=(lambda B: HR.long(B, wave=.010, L0=.56, seed=43, bang=.150, side=.46), 'B'), nerine=(lambda B: HR.long(B, wave=.0, L0=.66, seed=47, bang=.140, side=.52), 'B'), laurel=(lambda B: HR.long(B, wave=.006, L0=.60, seed=49, bang=.20, side=.5), 'A'))
BEARD = dict(full=((.10, True), 'AC'), long=((.22, True), 'A'), goat=((.055, False), 'AC'))

def make(job):
    fn, name, kind = job[0], job[1], job[2]; t = time.time(); f = Fig2(kind, OUT[name][3] if fn == 'outfit' else 1.0)
    
    if fn == 'outfit': OUT[name][0](f); p = OUT[name][1]
    elif fn == 'head': f.head(None, elf=name == 'elf'); p = {}
    elif fn == 'hair': f.hair(HAIR[name][0]); p = {}
    elif fn == 'beard': f.add(HR.beard(f.B, *BEARD[name][0]), 1100, 'hair', 'hair', rigid='head', step=.0042, gloss=.35); p = {}
    elif fn == 'gear': GEAR[name][0](f); p = {}
    m = f.build().pack(); m['meta'] = dict(pal=p); m['skel'] = kind; print(f'{fn}_{name}_{kind}', len(m['v']), 'v', len(m['f']), 'f', round(time.time()-t, 1), 's', flush=True); return f'{fn}_{name}_{kind}', m

def JOBS(): return [('outfit', o, k) for o in OUT for k in OUT[o][2]] + [('head', 'n', k) for k in 'ABC'] + [('head', 'elf', k) for k in 'AB'] + [('hair', h, k) for h in HAIR for k in HAIR[h][1]] + [('beard', h, k) for h in BEARD for k in BEARD[h][1]] + [('gear', h, k) for h in GEAR for k in GEAR[h][1]]
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../assets/models/people')   # 手もとに保存がない部品は、ここにある前の形をそのまま使う
CACHE = os.environ.get('LC_CACHE', os.path.join(os.path.dirname(os.path.abspath(__file__)), '__pycache__', 'people'))
def cached(job):           # 1部品ごとに保存しておき、直した分だけ作り直せるようにする
    import pickle
    r = make(job); os.makedirs(CACHE, exist_ok=True); pickle.dump(r, open(os.path.join(CACHE, '_'.join(job)+'.pkl'), 'wb')); return '_'.join(job)
if __name__ == '__main__':
    import pickle
    from multiprocessing import Pool
    jobs = JOBS(); sel = sys.argv[1:]; todo = [j for j in jobs if any(x in '_'.join(j) for x in sel)] if sel else jobs
    if todo and sel != ['pack']:
        with Pool(3) as p: list(p.imap_unordered(cached, sorted(todo, key=lambda j: j[0] != 'outfit'), chunksize=1))
    r = {}
    for j in jobs:
        f = os.path.join(CACHE, '_'.join(j)+'.pkl')
        if os.path.exists(f): k, m = pickle.load(open(f, 'rb')); r[k] = m
        elif not os.path.exists(os.path.join(ROOT, '_'.join(j)+'.bin')): print('まだない:', '_'.join(j))
    root = ROOT; os.makedirs(root, exist_ok=True); tot = 0
    for k, m in r.items(): tot += write_bin(os.path.join(root, k + '.bin'), {k: m}, {})
    B = {k: Body(k) for k in 'ABC'}; L = lambda v: [round(float(x), 5) for x in v]
    json.dump({'skels': {k: b.skel() for k, b in B.items()}, 'H': {k: L(b.H) for k, b in B.items()}, 'grip': {k: [L(b.grip), L(b.gD), L(b.gN)] for k, b in B.items()}, 'parts': sorted(n for n in map('_'.join, jobs) if os.path.exists(os.path.join(root, n+'.bin')))}, open(os.path.join(root, 'people.json'), 'w'), separators=(',', ':'))
    print(tot//1024, 'KB', len(r), '部品')
