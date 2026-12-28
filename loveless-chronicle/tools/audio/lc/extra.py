"""サウンドフォントに無い音を numpy で足すための層(金床、時計、鉄の響き、低い鼓動)。

    tick = Strikes("clock")
    s.layer("時計", tick, level=-34, rev=.3)
    tick.grid(A, "x.x.x.x.", "e")
"""
import numpy as np

from .dsp import SR, eq
from .score import dur_of


def _modes(f, table, dur, seed=1):
    """減衰する正弦の足し合わせ。table = [(比, 大きさ, 減衰秒)]"""
    rng = np.random.default_rng(seed)
    t = np.arange(int(dur * SR)) / SR
    x = np.zeros(len(t))
    for r, a, d in table:
        if f * r < SR * .45:
            x += a * np.sin(2 * np.pi * f * r * t + rng.uniform(0, 6.28)) * np.exp(-t / d)
    return x


def anvil(f=1150):
    """金床: ふぞろいな倍音の、短く澄んだ響き"""
    x = _modes(f, [(1, 1, .42), (1.52, .7, .3), (2.11, .6, .26), (2.93, .5, .18), (3.62, .35, .14), (4.85, .3, .09)], .95, 3)
    x[:60] += np.random.default_rng(4).standard_normal(60) * .8 * np.linspace(1, 0, 60)
    return x * .3


def clock(f=2100):
    """柱時計の歯車: 乾いた短い音"""
    rng = np.random.default_rng(int(f))
    n = int(.09 * SR)
    t = np.arange(n) / SR
    x = rng.standard_normal(n) * np.exp(-t / .0022) * .8
    x = eq(x, [("bp", f, 0, 2.5)]) * 3
    x += _modes(f * .52, [(1, .5, .012), (1.83, .3, .008)], .09, 5)
    return x * .5


def metal(f=180, long=1.0):
    """坑道に反響する鉄の音(低い板を打つ)"""
    tb = [(1, 1, 1.9), (1.48, .55, 1.5), (2.09, .6, 1.2), (2.56, .4, 1.0), (3.39, .42, .8), (4.08, .3, .6), (5.27, .24, .42), (6.71, .16, .3), (8.3, .1, .2)]
    x = _modes(f, [(r, a, d * long) for r, a, d in tb], 3.4 * long, 7)
    n = int(.012 * SR)
    x[:n] += np.random.default_rng(8).standard_normal(n) * np.linspace(1, 0, n) ** 2 * 1.2
    a = int(.002 * SR)
    x[:a] *= np.linspace(0, 1, a)
    return x * .25


def pick(f=1700):
    """つるはしが岩に当たる音"""
    rng = np.random.default_rng(9)
    n = int(.3 * SR)
    t = np.arange(n) / SR
    x = eq(rng.standard_normal(n) * np.exp(-t / .012), [("bp", f, 0, 1.2)]) * 2
    x += np.pad(_modes(f * 1.31, [(1, .5, .07), (1.62, .35, .05), (2.4, .2, .03)], .3, 2), (0, 0))[:n]
    return x * .4


def heart(f=52):
    """大きな生き物の鼓動: 二つ一組の低い音"""
    n = int(.62 * SR)
    t = np.arange(n) / SR

    def th(t0, a, f0):
        u = np.maximum(t - t0, 0)
        ph = 2 * np.pi * (f0 * u + f0 * .55 * .03 * (1 - np.exp(-u / .03)))
        return a * np.sin(ph) * np.exp(-u / .085) * (t >= t0) * np.minimum(1, u / .004)
    x = th(0, 1, f) + th(.26, .7, f * .92)
    return x + .35 * np.tanh(3 * x) * .3


def sub(f=44, dur=1.6):
    """腹に響く低音の一撃(太鼓の下に重ねる)"""
    n = int(dur * SR)
    t = np.arange(n) / SR
    ph = 2 * np.pi * (f * t + f * 1.4 * .035 * (1 - np.exp(-t / .035)))
    x = np.sin(ph) * np.exp(-t / (dur * .28)) * np.minimum(1, t / .003)
    return np.tanh(x * 1.6) * .7


VOICES = dict(anvil=anvil, clock=clock, metal=metal, pick=pick, heart=heart, sub=sub)


class Strikes:
    """打点を並べて鳴らす層。Song.layer に渡す"""

    def __init__(self, voice, **kw):
        self.voice, self.kw, self.ev = voice, kw, []

    def at(self, sec, bar, beat=0.0, amp=1.0, pan=0.0, **kw):
        self.ev.append((sec.beat(bar) + beat, amp, pan, {**self.kw, **kw}))
        return self

    def grid(self, sec, pat, unit="e", bars=None, amp=1.0, pan=0.0, alt=None, **kw):
        """x 普通 / X 強く / o 弱く。alt は一打ごとに交互に使う別の設定(チクとタク)"""
        u = dur_of(unit)
        a, b = bars or (0, sec.bars)
        pats = [p.replace(" ", "") for p in pat.split("|")]
        n = int(round(sec.meter / u))
        k = 0
        for i in range(a, b):
            p = pats[(i - a) % len(pats)]
            for j in range(n):
                c = p[j % len(p)]
                if c in ".-":
                    continue
                self.at(sec, i, j * u, amp * {"x": 1, "X": 1.5, "o": .5}[c], pan if k % 2 == 0 else -pan,
                        **(kw if k % 2 == 0 or not alt else {**kw, **alt}))
                k += 1
        return self

    def __call__(self, song, plan, n):
        out = np.zeros((2, n), np.float32)
        cache = {}
        for b, amp, pan, kw in self.ev:
            key = tuple(sorted(kw.items()))
            if key not in cache:
                cache[key] = VOICES[self.voice](**kw).astype(np.float32)
            x = cache[key]
            a = (pan + 1) * np.pi / 4
            for c in ([0, plan.body] if song.loop and b >= song.loop_beat - 1e-6 else [0]):
                i = int(plan.t(b) * SR) + c
                if i >= n:
                    continue
                y = x[:n - i]
                out[0, i:i + len(y)] += y * (amp * np.cos(a) * 1.414)
                out[1, i:i + len(y)] += y * (amp * np.sin(a) * 1.414)
        return out


def poly(cell, per_bar, bars):
    """小節をまたいで回り続ける型(例: 5つ組を8分音符8つの小節に流す)を arp 用の文字列にする"""
    c = cell.split()
    seq = [c[i % len(c)] for i in range(per_bar * bars)]
    return "|".join(" ".join(seq[i * per_bar:(i + 1) * per_bar]) for i in range(bars))
