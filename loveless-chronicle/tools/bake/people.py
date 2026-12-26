"""登場人物の部品を作る。結果は部品ごとに assets/models/people/ へ置く。

    python people.py                すべて(顔・髪・ひげ・かぶりもの・衣装 → 遠目の形 → 一覧)
    python people.py mage_B hat_    名前の一部が合う部品だけ
    python people.py list           一覧(people.json)だけを作り直す

顔は faces.py、髪とひげは hairs.py、かぶりものと背の飾りは hats.py、衣装は outfits.py、人の姿の魔物の衣装は foes.py にある。
骨と背丈は body.py が決める。衣装は体型ごと(A・B・C)に一つずつ、顔・髪・飾りは頭にのせるので全員で共用する。"""
import glob, json, os, sys, time
import body as BD
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../assets/models/people')

def jobs():
    import faces, hairs, hats, outfits, foes          # foes は、衣装とかぶりものの表に魔物の分を足す
    elf = ('girl', 'lady', 'prince', 'boy', 'oldm', 'oldf')
    return ([f'wear_{n}_{k}' for n in outfits.OUT for k in outfits.OUT[n][2]] + [f'face_{t}_{e}' for t in faces.TYPES for e in 'he' if e == 'h' or t in elf]
            + ['hair_'+k for k in hairs.STY] + ['beard_'+k.strip('_') for k in hairs.BRD] + ['gear_'+n for n in hats.GEAR])

def make(name):
    t = time.time(); kind, rest = name.split('_', 1); path = os.path.join(ROOT, name+'.bin')
    if kind == 'wear':
        import outfits, foes; from sdf import write_bin
        m, _ = outfits.bake(*rest.rsplit('_', 1)); write_bin(path, {name: m}, {})
    elif kind == 'face':
        import faces; m = faces.build(*rest.split('_')); faces.write(path, m)
    elif kind == 'gear':
        import hats, foes; from sdf import write_bin
        m = hats.bake(rest); write_bin(path, {name: m}, {})
    else:
        import hairs; m = hairs.bake(name); hairs.save(name, m)
    import lods; (lods.add_face if kind == 'face' else lambda p: lods.add(p, 1.))(path)          # 遠目の形も、ここで足す
    return f'{name:22} 点 {len(m["v"]):6} 面 {len(m["f"]):6} {os.path.getsize(path)//1024:4} KB {time.time()-t:5.1f} 秒'

def table():              # 骨・背丈・握りの位置と、部品の一覧。ゲームはこれを見て読みに行く
    B = {k: BD.Body(k) for k in 'ABC'}; L = lambda v: [round(float(x), 5) for x in v]; P = sorted(n for n in (os.path.basename(p)[:-4] for p in glob.glob(os.path.join(ROOT, '*.bin'))) if not n.startswith('mon_'))
    json.dump({'skels': {k: b.skel() for k, b in B.items()}, 'H': {k: L(b.H) for k, b in B.items()}, 'grip': {k: [L(b.grip), L(b.gD), L(b.gN)] for k, b in B.items()}, 'parts': P}, open(os.path.join(ROOT, 'people.json'), 'w'), separators=(',', ':')); print('一覧', len(P), '個')

if __name__ == '__main__':
    from multiprocessing import Pool
    sel = sys.argv[1:]
    if sel != ['list']:
        todo = [j for j in jobs() if not sel or any(s in j for s in sel)]
        with Pool(max((os.cpu_count() or 2)-1, 1)) as p:
            for line in p.imap_unordered(make, todo, chunksize=1): print(line, flush=True)
    table()
