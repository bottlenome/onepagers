"""鉱山の底 — 鉱山。

鉄の響きと、岩の奥の鼓動。中ほどでほんの少しだけ、卵を温める竜の子守唄が聞こえる。
"""
from lc.extra import Strikes
from lc.score import Song


def build():
    s = Song("cave", "鉱山の底", bpm=60, room="cave", lufs=-20, kbps=80, wet=1.0, over=5.5)
    cl = s.part("低いクラリネット", "clarinet", level=-20.5, pan=-.18, rev=.5, vib=4, lp=2600)
    hrn = s.part("ホルン", "horns", level=-18.5, pan=.12, rev=.5, lp=2600)
    vc = s.part("チェロ", "cello", level=-22.5, pan=.22, rev=.4, role="ctr", swell=3.2)
    vib = s.part("ヴィブラフォン", "vibes", level=-24, pan=-.36, rev=.6, role="acc", delay=(1.5, .55, .5))
    bow = s.part("鳴る硝子", "bowed", level=-27, pan=.3, rev=.6, role="pad")
    pad = s.part("暗い弦", "slowstr", level=-24.5, pan=0, rev=.4, role="pad", lp=1500, rel=.9)
    tr = s.part("さざめき", "trem", level=-30, pan=-.1, rev=.6, role="pad", rel=.9, lp=3500)
    warm = s.part("温かい声", "ooh", level=-26, pan=0, rev=.6, role="pad", lp=1700)
    bs = s.part("低音", "cbass", level=-23.5, pan=0, rev=.25, role="bass")
    org = s.part("深いオルガン", "organ2", level=-27, pan=0, rev=.4, role="bass", layered=True, lp=700)
    pc = s.part("擦る音", "orchkit", level=-36, pan=-.4, rev=.7)
    mt = Strikes("metal")
    pk = Strikes("pick")
    ht = Strikes("heart")
    s.layer("鉄", mt, level=-29, rev=.55)
    s.layer("つるはし", pk, level=-34, rev=.7)
    s.layer("鼓動", ht, level=-26, rev=.15)

    I = s.sec("前奏", "C#m9")
    s.lift(I, 6.5)
    bs.play(I, "C#2w", dyn="p")
    ht.at(I, 0, 0, .8)
    mt.at(I, 0, 2, .7, -.5, f=139)

    s.loop_here()

    A = s.sec("A", "C#m9 | % | Amaj7/C# | % | C#m9 | % | Dmaj7/C# | %")
    pad.pad(A, 3, "C#3", "E4", dyn="p")
    bow.pad(A, 2, "G#4", "F#5", dyn="p", bars=(0, 8))
    bs.play(A, "C#2w | C#2w | C#2w | C#2w | C#2w | C#2w | C#2w | C#2h G#1h", dyn="p")
    org.play(A, "C#2w | C#2w | C#2w | C#2w | C#2w | C#2w | C#2w | C#2w", dyn="p")
    cl.play(A, "rw | rq G#3q D#4h | rw | rq G#3q E4q. D#4e | rw | rq G#3q D#4q G#4q | F#4h. E4q | C#4h. rq", dyn="mp", shape=8)
    vib.play(A, "rh. G#5e D#5e | rw | rh. G#5e C#5e | rw | rh. B5e D#5e | rw | rh A5e F#5 C#5 A4 | rw", dyn="p")
    for bar in range(0, 8, 2):
        ht.at(A, bar, 0, 1.0)
        ht.at(A, bar, 3, .7)
    for bar, beat, f, a, p in ((0, 2.5, 139, .8, -.5), (2, 1, 208, .6, .6), (3, 3.5, 104, .8, -.2), (4, 2.5, 139, .8, .5),
                               (6, 0, 147, .8, -.6), (7, 2, 220, .5, .4)):
        mt.at(A, bar, beat, a, p, f=f)
    for bar in (1, 5):
        for beat, a in ((0, .9), (1, .7), (2, .85), (3, .6)):
            pk.at(A, bar, beat + .5, a, .7 if bar == 1 else -.7)
    tr.pad(A, 2, "G#4", "E5", dyn="pp", bars=(6, 8))
    pc.hit(A, 7, "ocym", "ppp", beat=2)

    # B: 冷たい卵を抱く歌
    B = s.sec("B 子守唄", "Emaj7 | B/D# | C#m7 | G#m7 | Amaj7 | E/G# | F#m9 | G#7sus4 G#7")
    hrn.play(B, "G#3q E4h D#4q | D#4q. C#4e B3h | G#3q E4h F#4q | F#4q. E4e D#4h | C#4q G#4h F#4q | E4q. F#4e B3h |"
                "C#4q. D#4e E4q G#3q | C#4h C4h", dyn="mp", shape=9)
    vc.play(B, "B2h E3h | F#3h D#3h | E3h G#2h | B2h D#3h | E3h C#3h | B2h E3h | A2h C#3h | G#2h G#2h", dyn="p")
    warm.pad(B, 3, "E3", "E4", dyn="p")
    pad.pad(B, 3, "B2", "B3", dyn="p")
    bs.play(B, "E1w | D#2w | C#2w | G#1w | A1w | G#1w | F#1w | G#1w", dyn="p")
    vib.arp(B, ". . 0 . 1 . 2 . | . . 2 . 1 . 0 .", lo="E5", dyn="p")
    for bar in range(8):
        ht.at(B, bar, 0, .75)
    mt.at(B, 3, 3, .4, .5, f=208)
    mt.at(B, 7, 2, .6, -.4, f=104)

    C = s.sec("C", "C#m9 | Amaj7#11/C# | C#m9 | Dmaj7/C#")
    cl.play(C, "rw | rq G#3q D#4h | E4q. D#4e G#3h | F#3h A3h", dyn="mp", shape=7)
    pad.pad(C, 3, "C#3", "E4", dyn="p")
    tr.pad(C, 3, "G#4", "F#5", dyn="pp")
    bow.pad(C, 2, "G#4", "F#5", dyn="p")
    bs.play(C, "C#2w | C#2w | C#2w | C#2w", dyn="p")
    org.play(C, "C#2w | C#2w | C#2w | C#2w", dyn="p")
    vib.play(C, "rh. G#5e D#5e | rw | rh. G#5e B5e | A5e F#5 D5 C#5 rh", dyn="pp")
    for bar in (0, 2):
        ht.at(C, bar, 0, 1.0)
        ht.at(C, bar, 3, .7)
    for bar, beat, f, a, p in ((0, 2.5, 139, .8, .5), (1, 2, 104, .8, -.5), (3, 1, 147, .8, .3)):
        mt.at(C, bar, beat, a, p, f=f)
    for beat, a in ((0, .9), (1, .7), (2, .85), (3, .6)):
        pk.at(C, 2, beat + .5, a, .7)
    return s
