"""作中で使う字だけを集めた書体を作る。
使い方: python tools/fonts.py <@fontsource の親フォルダ>
元の書体(どちらも SIL Open Font License 1.1): Shippori Mincho / Zen Kaku Gothic New (npm の @fontsource から取得)"""
import sys, re, io, glob, pathlib
from fontTools.ttLib import TTFont
from fontTools import subset, merge
ROOT = pathlib.Path(__file__).resolve().parent.parent; SRC = pathlib.Path(sys.argv[1]); OUT = ROOT / 'assets/fonts'; OUT.mkdir(parents=True, exist_ok=True)
text = ''.join(p.read_text('utf8') for p in [*ROOT.glob('src/**/*.js'), *ROOT.glob('src/**/*.css'), *ROOT.glob('index.html')])
ruby = ''.join(chr(c) for c in range(0x3041, 0x3100)) + ''.join(chr(c) for c in range(0x20, 0x7f)) + 'ーー、。・「」『』()〈〉【】〜…―—!?:;+−×÷=%&/|→←↑↓◆◇○●◎△▲▽▼□■☆★♪〆々〇零一二三四五六七八九十百千万億上中下左右大小年月日時分秒0123456789'
need = {c for c in text + ruby if ord(c) >= 0x20}
FONTS = [('shippori-mincho', 500, 'LC Mincho'), ('shippori-mincho', 700, 'LC Mincho'), ('zen-kaku-gothic-new', 500, 'LC Gothic'), ('zen-kaku-gothic-new', 700, 'LC Gothic')]
miss = set(need)
for fam, w, name in FONTS:
    parts, got = [], set(); files = sorted(glob.glob(str(SRC / fam / 'files' / f'{fam}-*-{w}-normal.woff2')), key=lambda f: ('latin' not in f, f))
    for f in files:
        if 'cyrillic' in f or 'greek' in f: continue
        T = TTFont(f); cm = set(T.getBestCmap() or {}); u = {ord(c) for c in need if ord(c) in cm and ord(c) not in got}
        if not u: continue
        got |= u; o = subset.Options(); o.layout_features = []; o.hinting = False; o.notdef_outline = True; o.name_IDs = [0, 1, 2, 13, 14]; o.drop_tables += ['GSUB', 'GPOS', 'GDEF', 'vhea', 'vmtx', 'VORG', 'BASE', 'DSIG', 'gasp']; s = subset.Subsetter(o); s.populate(unicodes=u); s.subset(T); b = io.BytesIO(); T.flavor = None; T.save(b); p = OUT / f'.t{len(parts)}.ttf'; p.write_bytes(b.getvalue()); parts.append(str(p))
    M = merge.Merger().merge(parts)
    for r in M['name'].names:
        if r.nameID == 1: r.string = name
    M.flavor = 'woff2'; dst = OUT / f"{'mincho' if 'mincho' in fam else 'gothic'}-{w}.woff2"; M.save(dst)
    for p in parts: pathlib.Path(p).unlink()
    miss -= {chr(c) for c in got}; print(dst.name, len(got), '字', round(dst.stat().st_size / 1024), 'KB')
print('どの書体にもない字:', ''.join(sorted(miss))[:80])
