"""荒野の道 — 荒野。

動かない低音の上で、笛がひとり歩く。言葉の間が長い。中ほどで空白の主題が短調で通り、途中で風に消える。
"""
import numpy as np

from lc import dsp
from lc.dsp import SR
from lc.score import Song


def wind(song, plan, n):
    """ごく薄い風(ゆっくり動く帯域雑音)。ループ本体の長さで周期になるようにして継ぎ目をなくす"""
    rng = np.random.default_rng(11)
    b = plan.body
    a0 = int(plan.start * SR)
    x = rng.standard_normal((2, b)).astype(np.float32)
    X = np.fft.rfft(x, axis=1)
    f = np.fft.rfftfreq(b, 1 / SR)
    t = np.arange(b) / b
    out = np.zeros((2, b), np.float32)
    for k, (fc, bw) in enumerate([(320, 90), (520, 140), (840, 200)]):
        y = np.fft.irfft(X * np.exp(-((f - fc) / bw) ** 2), b, axis=1)
        env = .5 + .5 * np.sin(2 * np.pi * ((2 + k) * t + k * .31))
        out += (y * env ** 2 * (1 - .22 * k)).astype(np.float32)
    idx = (np.arange(n) - a0) % b
    y = out[:, idx]
    y[:, :a0] *= np.linspace(0, 1, a0) ** 2
    return y


def build():
    s = Song("waste", "荒野の道", bpm=72, room="void", lufs=-19, kbps=80, wet=.95, over=5.0)
    sh = s.part("笛", "shaku", level=-18, pan=.06, rev=.42, vib=12)
    eh = s.part("イングリッシュホルン", "ehorn", level=-19, pan=-.16, rev=.4, vib=6)
    vc = s.part("チェロ", "cello", level=-20.5, pan=.2, rev=.34, swell=3.2)
    lo = s.part("低い弦", "slowstr", level=-24, pan=0, rev=.3, role="pad", lp=1800, rel=.8)
    dr = s.part("持続低音", "cbass", level=-24, pan=-.04, rev=.2, role="bass")
    nyl = s.part("ギター", "nylon", level=-24.5, pan=-.3, rev=.36, role="acc", hum=9)
    tk = s.part("太鼓", "taiko", level=-24.5, pan=-.08, rev=.5, role="perc")
    pc = s.part("乾いた音", "orchkit", level=-34, pan=.34, rev=.5)
    s.layer("風", wind, level=-34, rev=0)

    I = s.sec("前奏", "Am9 | Am9")
    s.lift(I, 6)
    dr.play(I, "A1w | A1w", dyn="p")
    nyl.play(I, "A2e E3 B3 C4h+e | rh E3e B3 E4q", dyn="p")
    tk.hit(I, 0, "A1", "mp")

    s.loop_here()

    A = s.sec("A", "Am9 | Fmaj7/A | Bb/A | Am | Am9 | G/A | Dm/A | E7sus4")
    sh.play(A, "rh E5h | E5q. F5e E5q C5q | D5h. Bb4q | A4w | rq A4q C5q E5q | G5h. F5e E5e | F5q. E5e D5q A4q | B4h. rq",
            dyn="mf", shape=10)
    dr.play(A, "A1w | A1w | A1w | A1w | A1w | A1w | A1w | E1w", dyn="mp")
    lo.pad(A, 3, "A2", "E4", dyn="p")
    nyl.play(A, "A2e E3 B3 C4h+e | rh. E4q | A2e F3 Bb3 D4h+e | rh. C4e E4 | A2e E3 B3 C4h+e | rh. B3q | A2e F3 A3 D4h+e | E2e B2 E3 A3h+e",
             dyn="p")
    tk.hit(A, 0, "A1", "mf")
    tk.hit(A, 2, "A1", "mp")
    tk.hit(A, 3, "A1", "p", beat=2.5)
    tk.hit(A, 4, "A1", "mf")
    tk.hit(A, 6, "A1", "mp")
    tk.hit(A, 7, "A1", "p", beat=2)
    tk.hit(A, 7, "A1", "mp", beat=3)
    pc.hit(A, 1, "maracas", "p", beat=2)
    pc.hit(A, 5, "vibra", "pp", beat=3)

    # B: 足どりが生まれる。イングリッシュホルンが、短調になった空白の主題を思い出しかける
    B = s.sec("主題", "Am | E/G# | Fmaj7 | Dm G | Am | F Em7 | Dm7 Bm7b5 | E7sus4 N")
    eh.play(B, "rq E4q C5q. B4e | A4q G#4e A4e E4h | rq E4q D5q. C5e | B4q A4e B4e B4h |"
               "rq E4q C5q. B4e | A4q B4e C5e E5h | D5q C5q B4q A4q | B4h rh", dyn="mf", shape=8)
    vc.play(B, "A2h. E3q | G#2h. B2q | F2h A2h | D3h G2h | A2h. C3q | F3h G3h | D3h B2h | E3h rh", dyn="mf")
    lo.pad(B, 3, "A2", "E4", dyn="p")
    dr.play(B, "A1h. E1q | G#1h. E1q | F1w | F1h G1h | A1w | F1h E1h | F1h B1h | E1h rh", dyn="mp")
    nyl.arp(B, "b . 1 . 2 . 1 .", lo="A3", bass="E2", dyn="p", bars=(0, 7))
    tk.grid(B, {"A1": "X.....x.X...x...|X.....x.X......."}, unit="s", dyn="mp", bars=(0, 7))
    pc.grid(B, {"maracas": "....x.......x..."}, unit="s", dyn="p", bars=(0, 7))
    sh.play(B, "rw | rh. G#5q | rw | rw | rw | rh. B5q | A5h F5h | E5h rh", dyn="p", shape=4)

    # C: 二つの笛が離れて呼びあい、また一人になる
    C = s.sec("C", "Fmaj7 | Fmaj7 | Cmaj7/E | Cmaj7/E | Dm9 | Bbmaj7 | Bb/A | Am")
    sh.play(C, "rq C5q E5q G5q | A5h. G5e E5e | G5h. E5q | B4h. rq | rq A4q D5q F5q | A5h. F5q | D5q. Bb4e D5q F5q | E5h. rq",
            dyn="mf", shape=10)
    eh.play(C, "A3w | rq E4q C5h | B3w | rq E4q G4q B4q | F4w | rq D4q F4q A4q | F4h Bb4h | C5h. rq", dyn="p", shape=5)
    vc.play(C, "F2w | F2h C3h | E2w | E2h G2h | D2h A2h | Bb2h F2h | A2w | A2h E3h", dyn="mp")
    lo.pad(C, 4, "A2", "G4", dyn="p")
    dr.play(C, "F1w | F1w | E1w | E1w | D2w | Bb1w | A1w | A1w", dyn="mp")
    nyl.play(C, "F2e C3 A3 E4h+e | rh. C4e E4 | E2e B2 G3 C4h+e | rh. B3e E4 | D3e A3 E4 F4h+e | rh. D4q | A2e F3 Bb3 D4h+e | A2e E3 A3 C4h+e",
             dyn="p")
    tk.hit(C, 0, "A1", "mf")
    tk.hit(C, 2, "A1", "mp")
    tk.hit(C, 4, "A1", "mf")
    tk.hit(C, 5, "A1", "p", beat=2.5)
    tk.hit(C, 6, "A1", "mp")
    tk.hit(C, 7, "A1", "p", beat=2)
    pc.hit(C, 3, "maracas", "p", beat=2)
    return s
