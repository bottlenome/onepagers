"""音名・和音記号・声部連結。音の番号は MIDI(C4 = 60)。"""
import itertools
import re
from functools import lru_cache

PC = {"C": 0, "D": 2, "E": 4, "F": 5, "G": 7, "A": 9, "B": 11}
NAMES = ["C", "C#", "D", "Eb", "E", "F", "F#", "G", "G#", "A", "Bb", "B"]


def pc(name):
    """'F#' -> 6"""
    v = PC[name[0]]
    for c in name[1:]:
        v += {"#": 1, "b": -1}[c]
    return v % 12


_NOTE = re.compile(r"^([A-G])([#b]*)(-?\d)$")


def midi(name):
    """'F#5' -> 78"""
    if isinstance(name, (int, float)):
        return int(name)
    m = _NOTE.match(name)
    if not m:
        raise ValueError(f"音名が読めません: {name!r}")
    v = PC[m[1]] + sum({"#": 1, "b": -1}[c] for c in m[2])
    return v + 12 * (int(m[3]) + 1)


def name(m):
    return f"{NAMES[m % 12]}{m // 12 - 1}"


QUAL = {
    "": (0, 4, 7), "m": (0, 3, 7), "5": (0, 7), "6": (0, 4, 7, 9), "m6": (0, 3, 7, 9),
    "69": (0, 4, 7, 9, 14), "m69": (0, 3, 7, 9, 14),
    "7": (0, 4, 7, 10), "maj7": (0, 4, 7, 11), "m7": (0, 3, 7, 10), "mM7": (0, 3, 7, 11),
    "9": (0, 4, 7, 10, 14), "maj9": (0, 4, 7, 11, 14), "m9": (0, 3, 7, 10, 14),
    "add9": (0, 4, 7, 14), "madd9": (0, 3, 7, 14), "m11": (0, 3, 7, 10, 17), "madd11": (0, 3, 7, 17),
    "sus4": (0, 5, 7), "sus2": (0, 2, 7), "7sus4": (0, 5, 7, 10), "9sus4": (0, 5, 7, 10, 14),
    "dim": (0, 3, 6), "dim7": (0, 3, 6, 9), "m7b5": (0, 3, 6, 10), "aug": (0, 4, 8),
    "7#5": (0, 4, 8, 10), "7b5": (0, 4, 6, 10), "7b9": (0, 4, 7, 10, 13), "7#9": (0, 4, 7, 10, 15),
    "7b13": (0, 4, 7, 10, 20), "7#11": (0, 4, 7, 10, 18), "13": (0, 4, 10, 14, 21),
    "maj7#11": (0, 4, 7, 11, 18), "add#11": (0, 4, 7, 18), "maj7#5": (0, 4, 8, 11),
    "maj13": (0, 4, 11, 14, 21), "mb6": (0, 3, 7, 8), "1": (0,),
}
_CH = re.compile(r"^([A-G][#b]?)([^/]*)(?:/([A-G][#b]?))?$")


class Chord:
    """'A7sus4/E' のような和音記号。"""

    def __init__(self, text):
        m = _CH.match(text)
        if not m or m[2] not in QUAL:
            raise ValueError(f"和音記号が読めません: {text!r}")
        self.text = text
        self.root = pc(m[1])
        self.ints = QUAL[m[2]]
        self.pcs = tuple(dict.fromkeys((self.root + i) % 12 for i in self.ints))
        self.bass = pc(m[3]) if m[3] else self.root
        self.all = set(self.pcs) | {self.bass}
        # 省けない音(3度・sus・7度・9度など、和音の性格を決めるもの)
        ess = [i for i in self.ints if i % 12 not in (0, 7)]
        self.essential = tuple((self.root + i) % 12 for i in ess)

    def __repr__(self):
        return self.text

    def degree(self, d):
        """'3','5','7','9' などの度数 -> 音高クラス(和音の中身に合わせる)"""
        want = {"1": (0,), "2": (2, 14), "3": (3, 4, 5, 2), "4": (5, 6, 17, 18), "5": (7, 6, 8),
                "6": (9, 8, 21), "7": (10, 11, 9), "9": (14, 13, 15, 2)}[d]
        for w in want:
            for i in self.ints:
                if i == w or i % 12 == w % 12:
                    return (self.root + i) % 12
        # 和音に無い度数は、性格に合わせて補う
        minor = 3 in self.ints
        fb = {"3": 3 if minor else 4, "5": 7, "7": 10, "9": 2, "2": 2, "4": 5, "6": 9}
        return (self.root + fb.get(d, 0)) % 12


def ladder(chord, lo, hi):
    """lo 以上 hi 以下の和音構成音を低い順に並べたもの(分散和音の踏み段)"""
    return [n for n in range(lo, hi + 1) if n % 12 in chord.pcs]


def near(pcv, ref, lo=None, hi=None):
    """ref にいちばん近い、音高クラス pcv の音"""
    base = ref + ((pcv - ref) % 12)
    best = base if base - ref <= 6 else base - 12
    if lo is not None:
        while best < lo:
            best += 12
    if hi is not None:
        while best > hi:
            best -= 12
    return best


@lru_cache(maxsize=4096)
def _voicings(pcs, essential, root, n, lo, hi, open_):
    notes = [m for m in range(lo, hi + 1) if m % 12 in pcs]
    out = []
    for c in itertools.combinations(notes, n):
        cost = 0.0
        ok = True
        for a, b in zip(c, c[1:]):
            gap = b - a
            if gap > 12:
                ok = False
                break
            if gap <= 2:
                cost += 2.5 if b >= 60 else 6
            if gap <= 4 and a < 52:
                cost += 5                      # 低い所の密集は濁る
            if open_ and gap < 5:
                cost += 1.2
            if not open_ and gap > 7:
                cost += 1.0
        if not ok:
            continue
        have = [m % 12 for m in c]
        for e in essential:
            if e not in have:
                cost += 9
            elif have.count(e) > 1:
                cost += 3
        if root not in have and n >= 4:
            cost += 1.5
        out.append((cost, c))
    out.sort()
    return tuple(out[:160])


def voice_lead(chords, n, lo, hi, avoid=None, basses=None, open_=False, center=None):
    """和音列に対し、なめらかにつながる n 声の配置を動的計画法で選ぶ。

    avoid[i]  その和音の間に鳴る旋律音の列(半音でぶつかる配置と、旋律を越える配置を避ける)
    basses[i] 低音(並行5度・8度を避けるため)"""
    if not chords:
        return []
    mid = center if center is not None else (lo + hi) / 2
    layers = []
    for i, ch in enumerate(chords):
        cand = _voicings(tuple(sorted(ch.pcs)), ch.essential, ch.root, n, lo, hi, open_)
        if not cand:
            raise ValueError(f"{ch} の配置が {name(lo)}〜{name(hi)} に作れません")
        lay = []
        for cost, c in cand:
            s = cost + abs(sum(c) / n - mid) * 0.35
            if avoid and avoid[i]:
                for m in avoid[i]:
                    if any(abs(m - v) == 1 for v in c):
                        s += 4
                    if c[-1] > m:
                        s += 1.5
            lay.append((s, c))
        layers.append(lay)

    def move(a, b, i):
        s = 0.0
        for x, y in zip(a, b):
            d = abs(x - y)
            s += d + (3 if d > 5 else 0)
        s += 0.5 * abs(a[-1] - b[-1])
        prev = ((basses[i - 1],) if basses else ()) + a
        cur = ((basses[i],) if basses else ()) + b
        for p in range(len(prev)):
            for q in range(p + 1, len(prev)):
                iv0, iv1 = (prev[q] - prev[p]) % 12, (cur[q] - cur[p]) % 12
                if iv0 == iv1 and iv0 in (0, 7) and prev[p] != cur[p] and prev[q] != cur[q]:
                    s += 5
        return s

    best = [s for s, _ in layers[0]]
    back = []
    for i in range(1, len(layers)):
        if chords[i].text == chords[i - 1].text and len(layers[i]) == len(layers[i - 1]) and not avoid:
            back.append(list(range(len(best))))
            best = [b + s for b, (s, _) in zip(best, layers[i])]
            continue
        nb, bk = [], []
        for s, c in layers[i]:
            k = min(range(len(best)), key=lambda j: best[j] + move(layers[i - 1][j][1], c, i))
            nb.append(best[k] + move(layers[i - 1][k][1], c, i) + s)
            bk.append(k)
        best = nb
        back.append(bk)
    k = min(range(len(best)), key=best.__getitem__)
    path = [k]
    for bk in reversed(back):
        k = bk[k]
        path.append(k)
    path.reverse()
    return [layers[i][k][1] for i, k in enumerate(path)]
