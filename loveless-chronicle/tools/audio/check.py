#!/usr/bin/env python3
"""出来上がった音の検査。配るファイル(MP3)そのものを復号して測る。

    python tools/audio/check.py                 全部
    python tools/audio/check.py music|sfx|amb|harmony|mix [曲の id...]

music    長さ、ループの長さ、統合ラウドネス、真のピーク、音割れ、継ぎ目、帯域のつりあい、かけ離れた曲
harmony  強拍の旋律が和音の音と短2度・長7度でぶつかる所(種別つき)、楽器の音域
mix      楽器ごとの音から: 残響の量、節ごとに旋律が伴奏より前に出ているか(描きなおすので全曲で3分ほど。全部のときは省く)
sfx      位置合わせの一打、すき間、頭の遅れ、ピーク、聞こえの大きさの順序、足りない音
amb      長さ、継ぎ目、音量、大きさ
どれか一つでも外れたら ✗ を付けて、終了コード 1 で終わる。
"""
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from lc import dsp, mix                              # noqa: E402
from lc.dsp import SR                                # noqa: E402

BASE = os.path.join(os.path.dirname(os.path.dirname(HERE)), "assets", "audio")
BAD = []                                             # 見つかった問題

# 依頼された効果音(×は変種の数)
WANT = """ui_move ui_ok ui_cancel ui_open ui_close ui_error ui_tab page×3 pen×3 type×3 quest map
step_grass×4 step_dirt×4 step_stone×4 step_wood×4 step_water×3 step_sand×3 step_paper×3 jump land dodge×2 cloth
swing_l×3 swing_h×2 swing_dagger×2 bow_draw bow_shot×2 staff_shot×2
hit_flesh×3 hit_hard×3 hit_heavy×2 crit break guard perfect hurt×2 down weak
cast fire×2 fire_big ice×2 ice_big thunder×2 thunder_big light×2 light_big dark×2 dark_big rune×2 meteor_fall meteor_hit
heal buff debuff barrier smoke
res_ready res_fury res_surge res_counter res_chain sp_ready sp_cut sp_hit stance_a stance_b stance_c lockon auto_on auto_off
item_use item_get gold chest door gather×2 mine×2 forge×2 craft_ok craft_ng enh_ok enh_break equip warp
mon_small×2 mon_beast×2 mon_brute×2 mon_ghost×2 mon_bird×2 mon_insect×2 mon_undead×2 mon_slime×2 mon_die×2
dragon_roar×2 dragon_breath wing×2 quake charge
ink×2 blank restore stone_crack fragment bell heartbeat wind_gust tear brush×4
baa×2 cluck×3 gull×2 meow×2 purr"""
QUIET = {"title", "forest", "elf", "waste", "last", "cave", "oldcastle", "deep", "sad", "warm", "ending"}      # −17 より静かでよい曲


def flag(where, what):
    BAD.append(f"{where}: {what}")
    return "✗"


def db(x):
    return 20 * np.log10(max(float(x), 1e-9))


def load(path, ch=2):
    return mix.decode(os.path.join(BASE, path), ch)


def seam(x, a, b):
    """継ぎ目の検査。
    差    b の直後 0.35 秒と a の直後 0.35 秒の食いちがい(信号との比 dB)
    前差  b の直前 60 ミリ秒と a の直前の食いちがい(復号の遅れが残る環境でも合うか)
    はね  つないだために増えた段差が、まわりの波の動きの何倍か(1 以下なら波に埋もれる。継ぎ目に楽器の頭が
          重なっていても、もともと曲にある段差は数えない)"""
    i, j = int(round(a * SR)), int(round(b * SR))
    n, m = int(.35 * SR), int(.06 * SR)
    p, q = x[:, i:i + n], x[:, j:j + n]
    if q.shape[1] < n:
        return 0, 0, 99, q.shape[1] / SR
    e = lambda u, v: 10 * np.log10(((u - v) ** 2).mean() / ((u ** 2).mean() + 1e-12) + 1e-12)
    w = np.concatenate([x[:, j - 2048:j], x[:, i:i + 2048]], 1)
    d = np.abs(np.diff(w, axis=1))
    step = max(abs(x[c, i] - x[c, j]) / (np.percentile(d[c], 99) + 1e-9) for c in range(len(d)))
    return e(p, q), e(x[:, i - m:i], x[:, j - m:j]), step, x.shape[1] / SR - b


def stereo(x):
    """左右の似かた(1=同じ、0=無関係、負=打ち消しあう)と、頭の無音(秒)"""
    m = np.abs(x).max(0)
    return float(np.corrcoef(x)[0, 1]), float(np.flatnonzero(m > .004)[0] / SR)


def bands(x):
    """低(〜200Hz) 中(200〜2k) 高(2k〜) のエネルギーの割合 dB"""
    X = np.zeros(4097)
    m = x.mean(0)
    w = np.hanning(8192)
    for k in range(0, len(m) - 8192, 8192 * 2):
        X += np.abs(np.fft.rfft(m[k:k + 8192] * w)) ** 2
    f = np.fft.rfftfreq(8192, 1 / SR)
    t = X.sum() + 1e-20
    return [10 * np.log10(X[(f >= lo) & (f < hi)].sum() / t + 1e-9) for lo, hi in ((0, 200), (200, 2000), (2000, SR))]


def music(man):
    from music import ALL, JINGLES
    print("\n== 曲 ==")
    print(f"{'id':12s}{'長さ':>7s}{'ループ':>6s}{'KB':>7s}{'LUFS':>7s}{'dBTP':>7s}{'割れ':>4s}{'継ぎ目差':>7s}{'前差':>5s}{'はね':>5s}   低   中   高   左右   頭")
    rows, total = [], 0
    for id in ALL:
        e = man.get(id)
        if not e:
            flag(id, "manifest にない")
            continue
        path = os.path.join(BASE, e["file"])
        size = os.path.getsize(path)
        total += size
        x = load(e["file"])
        L, tp, clip = dsp.lufs(x), dsp.true_peak(x), int((np.abs(x) >= .999).sum())
        b = bands(x)
        rows.append((id, b, L))
        ng = ""
        lp = s = None
        if id in JINGLES or id == "ending":
            if "loopStart" in e:
                ng += flag(id, "一度きりの曲なのにループの印がある")
            if id in JINGLES and not 1.5 <= x.shape[1] / SR <= 6.05:
                ng += flag(id, f"短い曲の長さ {x.shape[1] / SR:.1f} 秒")
            if id == "ending" and not 150 <= x.shape[1] / SR <= 210:
                ng += flag(id, "終章の長さ")
            if np.abs(x[:, -int(.02 * SR):]).max() > .01:
                ng += flag(id, "終わりが切れている")
        else:
            lp = e["loopEnd"] - e["loopStart"]
            s = seam(x, e["loopStart"], e["loopEnd"])
            if not (69 if id in ("battle", "boss", "dragon", "final1", "final2") else 74.9) <= lp <= 131:
                ng += flag(id, f"ループの長さ {lp:.1f} 秒")
            if s[0] > -15:
                ng += flag(id, f"継ぎ目の差 {s[0]:.1f} dB")
            if s[1] > -12:
                ng += flag(id, f"継ぎ目の手前の差 {s[1]:.1f} dB")
            if s[2] > 1:
                ng += flag(id, f"継ぎ目のはね {s[2]:.2f}")
            if s[3] < .2:
                ng += flag(id, "loopEnd のあとの音が足りない")
        lo, hi = (-21.6, -16.0) if id in QUIET or id in JINGLES else (-18.2, -16.0)
        if not lo <= L <= hi:
            ng += flag(id, f"音量 {L:.1f} LUFS")
        if tp > -1.0:
            ng += flag(id, f"真のピーク {tp:.2f} dBTP")
        if clip:
            ng += flag(id, f"音割れ {clip}")
        co, head = stereo(x)
        if co < .15 or co > .985:
            ng += flag(id, f"左右の似かた {co:.2f}")
        if head > .45:
            ng += flag(id, f"頭の無音 {head:.2f} 秒")
        if not e.get("title") or "gain" not in e:
            ng += flag(id, "曲名か gain がない")
        m = f"{lp:7.1f}" if lp else "      -"
        q = f"{s[0]:8.1f}{s[1]:7.1f}{s[2]:7.2f}" if s else "       -      -      -"
        print(f"{id:12s}{x.shape[1] / SR:8.1f}{m}{size / 1e3:8.0f}{L:7.1f}{tp:7.1f}{clip:5d}{q}  {b[0]:5.1f}{b[1]:5.1f}{b[2]:6.1f}{co:6.2f}{head:5.2f} {ng}")
    B = np.array([r[1] for r in rows])
    med = np.median(B, 0)
    mad = np.median(np.abs(B - med), 0) * 1.4826 + .5
    print(f"{'(中央値)':10s}{'':54s}{med[0]:9.1f}{med[1]:5.1f}{med[2]:6.1f}")
    for (id, b, _) in rows:
        z = (np.array(b) - med) / mad
        far = [f"{n}{v - c:+.0f}dB" for n, v, c, zz in zip("低中高", b, med, z) if abs(zz) > 3 and abs(v - c) > 6]
        if far:
            print(f"   かけ離れた帯域: {id} {' '.join(far)}")
    print(f"曲の合計 {total / 1e6:.2f} MB / 24 MB {'' if total <= 24e6 else flag('music', '合計が 24 MB を超える')}")


def harmony(show=False):
    from lc import analyze as an
    from music import ALL, compose
    print("\n== 和声(強拍の旋律と、鳴っている和音の音の、短2度・長7度) ==")
    print("  解決=隣の音へ動く倚音  和音の中=maj7 など記号どおり  注記=楽譜で ! を付けた意図的なもの  未解決=要確認")
    for id in ALL:
        s = compose(id)
        c = an.clashes(s)
        k = {n: sum(r[-1] == n for r in c) for n in ("解決", "和音の中", "注記", "未解決")}
        rg = an.ranges(s)
        ng = ""
        if k["未解決"]:
            ng += flag(id, f"未解決のぶつかり {k['未解決']}")
        if rg:
            ng += flag(id, "音域の外: " + "; ".join(rg))
        print(f"{id:12s} " + "  ".join(f"{n} {v:3d}" for n, v in k.items()) + f"   1拍目の和音外の音 {an.nonchord(s)[0] * 100:3.0f}%  {ng}")
        for r in c:
            if r[-1] == "未解決" or show:
                print("     ", *r)


def _mix_one(id):
    from music import compose
    s, st = compose(id), {}
    plan = mix.Plan(s)
    mix.render(s, stems_out=st)
    wet = st.pop("(残響)")
    dry = sum(st.values())
    mel = [st[p.name] for p in s.parts if p.role == "mel" and p.name in st]
    ctr = [st[p.name] for p in s.parts if p.role == "ctr" and p.name in st]   # 対旋律は敵にも味方にも数えない
    bp = lambda x: dsp.eq(x, [("hp", 300, 0, .7), ("lp", 5000, 0, .7)])       # 旋律を聞き取る帯域
    a = bp(sum(mel)) if mel else None
    b = bp(dry - sum(mel + ctr) + wet) if mel else None
    out = []
    for q in s.secs:
        i, j = int(plan.t(q.start) * SR), int(plan.t(q.end) * SR)
        n = {x.t for p in s.parts if p.role == "mel" for x in p.notes if q.start <= x.t < q.end}
        if a is None or j - i < SR or len(n) < 4:                              # 終わりの和音だけの節は見ない
            continue
        u, v = dsp.block_loudness(a[:, i:j]), dsp.block_loudness(b[:, i:j])
        on = u > max(dsp.lufs(a) - 14, u.max() - 9)                            # 旋律が鳴っている所だけ
        if on.mean() > .15:
            out.append((q.name, float(np.median((u - v)[on]))))
    return id, dsp.lufs(dry) - dsp.lufs(wet), out


def mixing(ids):
    from multiprocessing import get_context
    from music import ALL
    print("\n== 混ぜぐあい(直接音−残響 dB / 節ごとの、旋律−それ以外 dB) ==")
    with get_context("spawn").Pool(3) as pool:
        for id, dw, sec in pool.imap(_mix_one, ids or list(ALL)):
            ng = ""
            if not 4.5 <= dw <= 15:
                ng += flag(id, f"残響の量 {dw:.1f} dB")
            for n, d in sec:
                if d < -4:
                    ng += flag(id, f"旋律が埋もれている: {n} {d:.1f} dB")
            print(f"{id:12s}{dw:5.1f}   " + "  ".join(f"{n} {d:+.0f}" for n, d in sec), ng, flush=True)


def sfx(man):
    from fx.pack import loud
    print("\n== 効果音 ==")
    path = os.path.join(BASE, man["pack"])
    size = os.path.getsize(path)
    x = load(man["pack"], 1)[0]
    i = int(np.argmax(np.abs(x[:int(.4 * SR)])))
    off = (i / SR - man["sync"]) * 1000
    around = max(np.abs(x[:i - 40]).max(), np.abs(x[i + 40:i + int(.3 * SR)]).max())
    print(f"大きさ {size / 1e6:.2f} MB  長さ {len(x) / SR:.1f} 秒  位置合わせ {man['sync']} 秒: ずれ {off:+.3f} ms, 高さ {abs(x[i]):.2f}, まわり {db(around):.0f} dB")
    if size > 2.0e6:                                 # はじめの目あては 1.8。動物の声(10 個)を足したので 2.0 に広げた
        flag("sfx", "2.0 MB を超える")
    if abs(off) > .05 or abs(x[i]) < .9 or db(around) > -20:
        flag("sfx", "位置合わせの一打")
    want = {}
    for w in WANT.split():
        n, _, k = w.partition("×")
        want[n] = int(k or 1)
    lst = man["list"]
    for id, n in want.items():
        if len(lst.get(id, [])) != n:
            flag(id, f"変種が {len(lst.get(id, []))} 個({n} 個のはず)")
    for id in set(lst) - set(want):
        flag(id, "一覧にない音")
    ent = sorted((t, d, id) for id, v in lst.items() for t, d in v)
    if ent[0][0] - man["sync"] < .3:
        flag("sfx", "一打のあとの無音が短い")
    worst = -99
    for (t, d, a), (t2, _, b) in zip(ent, ent[1:]):
        if t2 - t - d < .06:
            flag(a, f"次の音とのすき間が {1000 * (t2 - t - d):.0f} ms")
        mid = x[int((t + d + .02) * SR):int((t2 - .015) * SR)]
        if len(mid):
            worst = max(worst, db(np.abs(mid).max()))
    print(f"音 {len(ent)} 個 / {len(lst)} 種   いちばん狭いすき間 {min(b[0] - a[0] - a[1] for a, b in zip(ent, ent[1:])) * 1000:.0f} ms, すき間に残る音の最大 {worst:.0f} dBFS")
    if worst > -45:
        flag("sfx", f"すき間に {worst:.0f} dB の音が残る")
    late, peaks, vol = [], [], {}
    for t, d, id in ent:
        y = x[int(t * SR):int((t + d) * SR)]
        pk = np.abs(y).max()
        tp = dsp.true_peak(y[None])
        peaks.append((tp, id))
        if tp > -1.0:
            flag(id, f"ピーク {tp:.2f} dBTP")
        first = np.flatnonzero(np.abs(y) > pk * 10 ** (-50 / 20))[0] / SR * 1000        # 無音が続いていないか
        if first > 3:
            flag(id, f"頭の無音 {first:.1f} ms")
        if np.argmax(np.abs(y)) < .03 * SR:                                                # 打つ音は、立ち上がりも速いか
            on = np.flatnonzero(np.abs(y) > pk * .1)[0] / SR * 1000
            late.append((on, id))
            if on > 3:
                flag(id, f"立ち上がり {on:.1f} ms")
        if abs(y[-1]) > .02:
            flag(id, "終わりが切れている")
        vol.setdefault(id, []).append(loud(y.astype(float)))
    print(f"ピークの最大 {max(peaks)[0]:.2f} dBTP ({max(peaks)[1]})   打つ音 {len(late)} 個の立ち上がりの遅れ 最大 {max(late)[0]:.2f} ms ({max(late)[1]})")
    v = {k: float(np.mean(a)) for k, a in vol.items()}
    g = lambda *p: np.mean([v[k] for k in v if k.startswith(p)])
    order = [("文字送り", g("type")), ("足音", g("step_")), ("画面", g("ui_")), ("素振り", g("swing_")), ("当たり", g("hit_flesh", "hit_hard")),
             ("重い当たり", g("hit_heavy", "break")), ("会心と爆発", g("crit", "fire_big", "thunder_big", "meteor_hit", "sp_hit"))]
    print("聞こえの大きさ(50ms の最大, dB): " + " < ".join(f"{n} {a:.0f}" for n, a in order))
    if [a for _, a in order] != sorted(a for _, a in order):
        flag("sfx", "大きさの順序がおかしい")


def amb(man):
    from fx.amb import ALL
    print("\n== 環境音 ==")
    total = 0
    for id in ALL:
        e = man.get(id)
        if not e:
            flag(id, "manifest にない")
            continue
        size = os.path.getsize(os.path.join(BASE, e["file"]))
        total += size
        x = load(e["file"])
        s = seam(x, e["loopStart"], e["loopEnd"])
        L, tp, lp = dsp.lufs(x), dsp.true_peak(x), e["loopEnd"] - e["loopStart"]
        ng = ""
        if not 16 <= lp <= 24.1:
            ng += flag(id, "長さ")
        if s[0] > -9 or s[2] > 1 or s[3] < .2:                 # 雑音は圧縮で細部が変わるので、差そのものは大きめに出る
            ng += flag(id, f"継ぎ目 {s[0]:.1f} dB はね {s[2]:.2f}")
        if tp > -1:
            ng += flag(id, "ピーク")
        b = bands(x)
        print(f"{id:12s}{lp:6.1f}秒{size / 1e3:6.0f} KB{L:7.1f} LUFS{tp:7.1f} dBTP  継ぎ目差{s[0]:6.1f} はね{s[2]:5.2f}   {b[0]:5.1f}{b[1]:6.1f}{b[2]:6.1f} {ng}")
    print(f"環境音の合計 {total / 1e6:.2f} MB / 2.5 MB {'' if total <= 2.5e6 else flag('amb', '合計が 2.5 MB を超える')}")


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("-")]
    kinds = ["music", "harmony", "mix", "sfx", "amb"]
    what = [a for a in args if a in kinds] or [k for k in kinds if k != "mix"]
    with open(os.path.join(BASE, "manifest.json"), encoding="utf-8") as f:
        man = json.load(f)
    for w in what:
        if w == "harmony":
            harmony("-v" in sys.argv)
        elif w == "mix":
            mixing([a for a in args if a not in kinds])
        else:
            {"music": music, "sfx": sfx, "amb": amb}[w](man[w])
    print(f"\n{'問題なし ✓' if not BAD else f'問題 {len(BAD)} 件'}")
    for b in BAD:
        print("  ✗", b)
    sys.exit(bool(BAD))


if __name__ == "__main__":
    main()
