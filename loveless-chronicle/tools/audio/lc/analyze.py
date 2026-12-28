"""耳の代わりに使う検査。和声のぶつかり、音域、並行、旋律の聞こえやすさを数える。"""
import numpy as np

from . import dsp
from .dsp import SR
from .theory import name as nm

TONAL = ("sus", "pluck")


def _sounding(song):
    """(開始, 終了, 音, パート) 拍。ペダルを踏むパートは次の和音まで鳴るとみなす"""
    marks = sorted({a for a, b, c in song.chords()} | {song.pos})
    out = []
    for p in song.parts:
        if p.i["kind"] == "drum" or p.inst in ("taiko", "bd", "mtom", "revcym"):
            continue
        for n in p.notes:
            e = n.t + n.d
            if p.pedal:
                e = max(e, next((m for m in marks if m > n.t + 1e-3), e))
            elif p.i["kind"] == "pluck":
                e = max(e, min(n.t + .75, e + .5))
            out.append((n.t, e, n.p, p, n))
    return out


def chord_at(song, t):
    for a, b, c in song.chords():
        if a - 1e-6 <= t < b - 1e-6:
            return c
    return None


def sec_at(song, t):
    for s in song.secs:
        if s.start - 1e-6 <= t < s.end - 1e-6:
            return s
    return song.secs[-1]


def where(song, t):
    s = sec_at(song, t)
    b = (t - s.start) / s.meter
    return f"{s.name}{int(b + 1e-6) + 1}.{(t - s.start) % s.meter + 1:g}"


def clashes(song):
    """強拍の旋律音が、鳴っている和音の音と短2度・長7度・短9度でぶつかる所。
    種別: 記号に含まれる(maj7 など) / 解決する(隣の音へ動く) / 注記あり(!) / 未解決"""
    snd = _sounding(song)
    res = []
    for p in song.parts:
        if p.role not in ("mel", "ctr") or p.layered:
            continue
        ns = sorted(p.notes, key=lambda n: (n.t, -n.p))
        for i, n in enumerate(ns):
            if "g" in n.flags or n.d < .4:
                continue
            s = sec_at(song, n.t)
            pos = (n.t - s.start) % s.meter
            strong = abs(pos - round(pos)) < 1e-3 and (round(pos) % 2 == 0 or n.d >= 1 or s.meter == 3)
            if not strong:
                continue
            t = n.t + min(.12, n.d * .3)
            hit = []
            for a, e, q, op, on in snd:
                if op is p and on is n:
                    continue
                if a > t or e <= t + .2 or op.role == "mel" or abs(q - n.p) % 12 not in (1, 11):
                    continue
                # 前の和音からの撥弦の余韻は、すぐ消えるので数えない
                if op.i["kind"] == "pluck" and not op.pedal and a < n.t - .05:
                    continue
                if on.d >= .2:
                    hit.append((op.name, nm(q)))
            if not hit:
                continue
            c = chord_at(song, n.t)
            cls = "未解決"
            nxt = next((m for m in ns[i + 1:] if m.t > n.t + 1e-6), None)
            if c and n.p % 12 in c.all:
                inchord = [h for h in hit if any(abs(((n.p % 12) - x) % 12) in (1, 11) for x in c.all)]
                if inchord:
                    cls = "和音の中"
            if cls == "未解決" and nxt and abs(nxt.p - n.p) <= 2 and nxt.t - (n.t + n.d) < .6:
                cls = "解決"
            if "!" in n.flags:
                cls = "注記"
            res.append((where(song, n.t), p.name, nm(n.p), n.d, str(c), sorted(set(hit))[:3], cls))
    return res


def nonchord(song):
    """旋律の強拍のうち和音外の音の割合"""
    tot = bad = 0
    for p in song.parts:
        if p.role != "mel":
            continue
        for n in p.notes:
            c = chord_at(song, n.t)
            s = sec_at(song, n.t)
            if c is None or n.d < .9 or ((n.t - s.start) % s.meter) > 1e-3:
                continue
            tot += 1
            bad += n.p % 12 not in c.all
    return bad / max(1, tot), tot


def ranges(song):
    out = []
    for p in song.parts:
        if p.i["kind"] == "drum" or not p.notes:
            continue
        lo, hi = min(n.p for n in p.notes), max(n.p for n in p.notes)
        if lo < p.i["lo"] or hi > p.i["hi"]:
            out.append(f"{p.name}({p.inst}): {nm(lo)}〜{nm(hi)} は音域 {nm(p.i['lo'])}〜{nm(p.i['hi'])} の外")
    return out


def parallels(song):
    """旋律と低音の並行8度・5度"""
    bass = sorted((n for p in song.parts if p.role == "bass" for n in p.notes), key=lambda n: n.t)
    if not bass:
        return []
    bt = np.array([n.t for n in bass])
    out = []
    for p in song.parts:
        if p.role != "mel" or p.layered:
            continue
        ns = sorted(p.notes, key=lambda n: n.t)
        prev = None
        for n in ns:
            if n.d < .9:
                continue
            k = int(np.searchsorted(bt, n.t + .02)) - 1
            if k < 0:
                continue
            b = bass[k]
            iv = (n.p - b.p) % 12
            if prev and iv in (0, 7) and prev[2] == iv and prev[0] != n.p and prev[1] != b.p and \
                    (n.p - prev[0]) * (b.p - prev[1]) > 0:
                out.append((where(song, n.t), p.name, "8度" if iv == 0 else "5度"))
            prev = (n.p, b.p, iv)
    return out


def audibility(song, stems, plan):
    """旋律の成分のうち、他の音に埋もれず最大になっている割合(0〜1)と音量差(LU)"""
    names = [p.name for p in song.parts if p.role == "mel" and p.name in stems]
    if not names:
        return {}
    tot = sum(v for k, v in stems.items())
    res = {}
    n, h = 4096, 2048
    w = np.hanning(n)
    for nme in names:
        m = stems[nme]
        r = tot - m
        # 同時に鳴る別の旋律は味方とみなす
        for o in names:
            if o != nme:
                r = r - stems[o] * .7
        mm, rr = m.mean(0), r.mean(0)
        act = dsp.block_loudness(m)
        rest = dsp.block_loudness(r)
        on = act > dsp.lufs(m) - 9
        diff = np.median((act - rest)[on]) if on.any() else -99
        low = np.percentile((act - rest)[on], 10) if on.any() else -99
        vis = []
        for i in range(0, (len(mm) - n) // h, 3):
            k = int(i * h / (SR * .1))
            if k >= len(on) or not on[k]:
                continue
            A = np.abs(np.fft.rfft(mm[i * h:i * h + n] * w)) ** 2
            B = np.abs(np.fft.rfft(rr[i * h:i * h + n] * w)) ** 2
            vis.append((A * (A > B)).sum() / (A.sum() + 1e-20))
        res[nme] = (float(np.median(vis)) if vis else 0.0, float(np.percentile(vis, 15)) if vis else 0.0, float(diff), float(low))
    return res


def outline(song):
    """曲の骨組み(セクションと小節数、秒)"""
    ck = song.clock()
    return " ".join(f"{s.name}:{s.bars}({float(ck(s.end) - ck(s.start)):.0f}s)" for s in song.secs)
