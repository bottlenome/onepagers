#!/usr/bin/env python3
"""LOVELESS CHRONICLE の音をすべてつくる。

    python tools/audio/build.py                    全部
    python tools/audio/build.py music              曲ぜんぶ
    python tools/audio/build.py music title deep   曲をえらんで
    python tools/audio/build.py sfx                効果音のパック
    python tools/audio/build.py sfx crit bell      パックを作りなおし、えらんだ音を out/ に wav でも書く
    python tools/audio/build.py amb [ids...]       環境音

    -j N     同時に使うプロセスの数(既定 3)
    --midi   曲の MIDI ファイルも out/ に書く

出力は assets/audio/(曲・効果音・環境音・manifest.json)。
必要なもの: fluidsynth と FluidR3_GM.sf2、ffmpeg(libmp3lame)、Python の numpy scipy numba mido。

中身の地図
    lc/      作曲用の小さな言語(score)、和声、音色表、fluidsynth の呼び出し、ミックス、検査
    music/   曲。1曲1ファイル。theme.py の「空白の主題」をどの曲も変奏する
    fx/      numpy による効果音(sfx)と環境音(amb)
    check.py 出来上がった MP3 の検査
"""
import argparse
import fcntl
import json
import multiprocessing as mp
import os
import sys
import time

for k in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMBA_NUM_THREADS"):
    os.environ.setdefault(k, "1")
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
ROOT = os.path.dirname(os.path.dirname(HERE))
DEST = os.path.join(ROOT, "assets", "audio")
OUT = os.path.join(HERE, "out")                   # 試し書きの置き場(成果物ではない)


def one_music(job):
    id, midi = job
    from lc import dsp, mix
    from music import compose
    t = time.time()
    song = compose(id)
    if midi:
        from lc import midifile
        midifile.write(song, os.path.join(OUT, id + ".mid"))
    x, a, b, _ = mix.render(song)
    path = os.path.join(DEST, "music", id + ".mp3")
    x = mix.encode_true(x, path, song.kbps)
    e = {"file": f"music/{id}.mp3"}
    if a is not None:
        e["loopStart"], e["loopEnd"] = round(a, 6), round(b, 6)
    e["gain"], e["title"] = 1.0, song.title
    return id, e, f"{id:12s} {x.shape[1] / dsp.SR:6.1f}秒 {dsp.lufs(x):6.1f} LUFS {os.path.getsize(path) / 1e3:6.0f} KB  ({time.time() - t:.0f}秒)"


def one_amb(id):
    from fx import amb
    return amb.build(id, DEST)


def update(kind, entries, order=None, replace=False):
    """manifest.json の一部だけを書きかえる(同時に走っても壊れないよう鍵をかける)"""
    os.makedirs(DEST, exist_ok=True)
    path = os.path.join(DEST, "manifest.json")
    with open(os.path.join(DEST, ".lock"), "w") as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        m = {"music": {}, "sfx": {}, "amb": {}}
        if os.path.exists(path):
            with open(path, encoding="utf-8") as f:
                m.update(json.load(f))
        cur = dict(entries) if replace else {**m[kind], **entries}
        if order:
            cur = {k: cur[k] for k in order if k in cur}
        m[kind] = cur
        tmp = path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            f.write(dumps(m))
        os.replace(tmp, path)
    os.remove(os.path.join(DEST, ".lock"))


def dumps(m):
    """1項目1行の、差分の見やすい JSON"""
    one = lambda v: json.dumps(v, ensure_ascii=False)
    out = ["{"]
    out.append('  "music": {\n' + ",\n".join(f"    {one(k)}: {one(v)}" for k, v in m["music"].items()) + "\n  },")
    s = dict(m["sfx"])
    lst = s.pop("list", {})
    out.append('  "sfx": {\n' + "".join(f"    {one(k)}: {one(v)},\n" for k, v in s.items()) + '    "list": {\n'
               + ",\n".join(f"      {one(k)}: {one(v)}" for k, v in lst.items()) + "\n    }\n  },")
    out.append('  "amb": {\n' + ",\n".join(f"    {one(k)}: {one(v)}" for k, v in m["amb"].items()) + "\n  }")
    return "\n".join(out) + "\n}\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("kind", nargs="?", choices=["music", "sfx", "amb"])
    ap.add_argument("ids", nargs="*")
    ap.add_argument("-j", type=int, default=3)
    ap.add_argument("--midi", action="store_true")
    a = ap.parse_args()
    t = time.time()
    with mp.get_context("spawn").Pool(max(1, a.j), maxtasksperchild=6) as pool:
        if a.kind in (None, "music"):
            from music import ALL, compose
            ids = a.ids or ALL
            for i in ids:
                compose(i)                         # 書きまちがいは、描き出す前に知らせる
            got = {}
            for id, e, line in pool.imap_unordered(one_music, [(i, a.midi) for i in ids]):
                got[id] = e
                print(line, flush=True)
            update("music", got, ALL)
        if a.kind in (None, "sfx"):
            from fx import pack
            update("sfx", pack.build(DEST, pool, a.ids if a.kind else [], OUT), replace=True)
        if a.kind in (None, "amb"):
            from fx.amb import ALL as AMB
            got = {}
            for id, e, line in pool.imap_unordered(one_amb, (a.ids if a.kind and a.ids else AMB)):
                got[id] = e
                print(line, flush=True)
            update("amb", got, AMB)
    print(f"できあがり {time.time() - t:.0f}秒 → {DEST}")


if __name__ == "__main__":
    main()
