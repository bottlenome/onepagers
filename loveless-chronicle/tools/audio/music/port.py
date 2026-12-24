"""港町の灯 — 灯流しの祭りの夜。

八分の六。手風琴とマンドリンが波のように揺れ、中ほどで灯が水に浮かぶ(空白の主題が短く通り過ぎる)。
"""
from lc.score import Song


def build():
    s = Song("port", "港町の灯", bpm=126, meter=3, room="chamber", lufs=-17, kbps=92, wet=.95)
    acc = s.part("手風琴", "accord", level=-18.5, pan=-.12, rev=.26, swell=1.6, eq=[("pk", 2600, -2.5, 1.0)])
    man = s.part("マンドリン", "mandolin", level=-19.5, pan=.3, rev=.26, comp=2.0)
    fl = s.part("フルート", "flute", level=-20.5, pan=.1, rev=.36, vib=9)
    cl = s.part("クラリネット", "clarinet", level=-24, pan=-.3, rev=.3, role="ctr")
    gt = s.part("ギター", "nylon", level=-23, pan=.2, rev=.16, role="acc", pedal=True, hum=6)
    gt2 = s.part("鉄弦ギター", "steel", level=-27, pan=-.34, rev=.16, role="acc", eq=[("hs", 5000, 2, .7)])
    bs = s.part("ベース", "abass", level=-23, pan=.03, rev=.08, role="bass", hum=4)
    hp = s.part("ハープ", "harp", level=-25, pan=-.36, rev=.4, role="acc")
    cel = s.part("チェレスタ", "celesta", level=-26, pan=.36, rev=.5, role="acc")
    st = s.part("弦", "slowstr", level=-27.5, pan=0, rev=.42, role="pad", rel=.6)
    vc = s.part("チェロ", "cello", level=-24.5, pan=.2, rev=.3, role="ctr")
    dr = s.part("枠太鼓", "mtom", level=-29, pan=-.08, rev=.2, role="perc", lp=1400)
    tb = s.part("鈴", "kit", level=-32, pan=.28, rev=.2)

    def beat(sec, bars=None, full=True):
        dr.grid(sec, {"D2": "X..x..", "A2": "..o..o"}, unit="e", dyn="mf", bars=bars)
        if full:
            tb.grid(sec, {"tamb": "..x..x|..x.xx", "shaker": "xooxoo"}, unit="e", dyn="mf", bars=bars)

    I = s.sec("前奏", "Am | Em/G | F | E7")
    s.lift(I, 4.5)
    gt.arp(I, "b . 1+2+3 B . 1+2+3", lo="G3", bass="E2", dyn="p")
    man.play(I, "rh. | rq. E5q. | F5q E5e C5q A4e | B4q. G#4q.", dyn="p", trem=8)
    s.loop_here()

    chA = ("Am | Em/G | F | C | Dm7 | C/E | F G | E7sus4 E7 |"
           "Am | Em/G | F | C | Dm7 | Am/C | Bm7b5 E7 | Am")
    melA = ("A4q B4e C5q D5e | E5q. B4q. | A4q B4e C5q E5e | G5q. E5q. | F5q E5e D5q F5e | E5q D5e C5q E5e |"
            "A4q C5e B4q D5e | B4q. G#4q. |"
            "A4q B4e C5q D5e | E5q. B5q. | A5q G5e F5q E5e | G5q E5e C5q. | F5q E5e D5q A4e | C5q D5e E5q. |"
            "D5q C5e B4q G#4e | A4q. rq.")
    A = s.sec("A", chA)
    acc.play(A, melA, dyn="mf")
    gt.arp(A, "b . 1+2+3 B . 1+2+3", lo="G3", bass="E2", dyn="mp")
    bs.bass(A, "R . . 5 . .", "e", lo="E1", dyn="mf", gate=2.2)
    man.play(A, "rh. | rq G5e F#5 E5 D5 | rh. | rq C6e B5 G5 E5 | rh. | rh. | rh. | rq E5e G#5 B5 E5 |"
                "rh. | rh. | rh. | rh. | rh. | rh. | rh. | rq E5e A5 C6 E6", dyn="mp")
    cl.play(A, "C4q. E4q. | G4q. E4q. | F4q. A4q. | G4q. C5q. | A4q. F4q. | G4q. E4q. | F4q. G4q. | A4q. G#4q. |"
               "E4q. A4q. | B4q. G4q. | C5q. A4q. | E4q. G4q. | A4q. F4q. | E4q. G4q. | F4q. E4q. | C4q. rq.", dyn="p")
    beat(A)

    # B: 屋台の明かり。マンドリンのさざめき
    chB = ("C | G/B | Am7 | Em7 | F | C/E | Dm7 | Gsus4 G |"
           "C | G/B | F/A | C/G | F | Dm7 | E7/G# | E7")
    melB = ("E5q G5e G5q A5e | G5q. D5q. | C5q E5e E5q G5e | D5q. B4q. | A4q C5e F5q A5e | G5q E5e C5q. |"
            "D5q E5e F5q A5e | G5q. D5q. |"
            "E5q G5e C6q B5e | B5q. G5q. | A5q C6e A5q F5e | G5q. E5q. | F5q E5e D5q C5e | D5q F5e A5q. |"
            "G#5q B5e E5q D5e | C5q. B4q.")
    B = s.sec("B", chB)
    man.play(B, melB, dyn="mf", trem=8)
    fl.play(B, "rh. | rq G5e A5 B5 D6 | rh. | rq B5e A5 G5 E5 | rh. | rq G5e A5 C6 E6 | rh. | rq D6e C6 B5 A5 |"
               "C5q E5e E5q D5e | D5q. B4q. | C5q F5e F5q A5e | E5q. C5q. | A5q G5e F5q E5e | F5q A5e D6q. | B5q. G#5q. | A5q. G#5q.",
            dyn="mp")
    gt.arp(B, "b 0 1 2 1 0", lo="G3", bass="E2", dyn="mp")
    gt2.hits(B, "..xo.x", "e", 3, "G3", "G4", dyn="mp", gate=.5, strum=14, updown=True)
    vc.play(B, "C3q. E3q. | D3q. G3q. | C4q. A3q. | G3q. E3q. | F3q. C4q. | G3q. E3q. | F3q. A3q. | C4q. B3q. |"
               "G3q. E3q. | D4q. B3q. | C4q. A3q. | C4q. G3q. | A3q. F3q. | A3q. D4q. | D4q. B3q. | A3q. G#3q.", dyn="mp")
    bs.bass(B, "R . . 5 . . | R . . 5 . 5 | R . . 8 . . | R . 5 8 . .", "e", lo="E1", dyn="mf", gate=2.0)
    st.pad(B, 3, "G3", "E5", dyn="p", bars=(8, 16))
    beat(B)

    # C: 灯が水に浮かぶ
    C = s.sec("灯流し", "Cadd9 | G/B | Am7 | F G | Cadd9 | Am Em | F Dm7 | G7sus4 N")
    fl.play(C, "rq G4e E5q D5e | C5q B4e C5e G4q | rq G4e F5q E5e | D5q C5e D5e E5q |"
               "rq G4e E5q D5e | C5q D5e E5e A5q | G5q F5e E5q D5e | D5q. rq.", dyn="mp", oct=0, shape=7)
    cel.play(C, "rh. | rq. G5e C6 E6 | rh. | rq. G5e B5 D6 | rh. | rq. G5e B5 E6 | rh. | G5q. rq.", dyn="p")
    hp.arp(C, "b B O 1 2 3 4 3 2 1 0 O", lo="E4", bass="G2", unit="s", dyn="p", bars=(0, 7))
    hp.play(C, "[G2 D3 G3 C4]q. rq.", at=7, dyn="p", strum=22)
    st.pad(C, 4, "G3", "E5", dyn="p", bars=(0, 7))
    st.pad(C, 4, "G3", "D5", dyn="p", bars=(7, 8))
    acc.play(C, "E4h. | D4h. | C4h. | A3q. B3q. | G4h. | E4q. G4q. | A4q. F4q. | C4q. rq.", dyn="pp", shape=1)
    bs.play(C, "C2h. | B1h. | A1h. | F1q. G1q. | C2h. | A1q. E1q. | F1q. D2q. | G1q. rq.", dyn="p")

    # A': 岸の全員で
    chD = ("Am | Em/G | F | C | Dm7 | C/E | F G | E7sus4 E7 |"
           "Am | Em/G | F | C | Dm7 | Am/C | Bm7b5 E7 | Am")
    D = s.sec("A'", chD)
    acc.play(D, melA, dyn="f")
    man.play(D, "C5q D5e E5q F5e | G5q. E5q. | F5q G5e A5q C6e | C6q. G5q. | A5q G5e F5q A5e | G5q F5e E5q G5e |"
                "C5q F5e D5q G5e | E5q. B4q. |"
                "C5q D5e E5q F5e | G5q. E5q. | C6q B5e A5q G5e | E6q C6e G5q. | A5q G5e F5q D5e | E5q F5e G5q. |"
                "F5q E5e D5q B4e | C5q. rq.", dyn="mf", trem=8)
    fl.play(D, "rh. | rq B5e C6 D6 E6 | rh. | rq G5e C6 E6 G6 | rh. | rh. | F6q E6e D6q B5e | A5q. G#5q. |"
               "C6q B5e A5q E5e | B5q. E6q. | F6q E6e! C6q A5e | G5q. E6q. | D6q C6e A5q F5e | A5q B5e C6q. | D6q C6e B5q G#5e | A5q. rq.",
            dyn="mf")
    cl.play(D, "E4q. A4q. | B4q. G4q. | C5q. A4q. | E5q. G4q. | A4q. D5q. | C5q. G4q. | A4q. B4q. | A4q. G#4q. |"
               "A4q. C5q. | B4q. G4q. | A4q. C5q. | C5q. E4q. | F4q. A4q. | G4q. E4q. | F4q. D4q. | E4q. rq.", dyn="mp")
    vc.play(D, "A3q. E3q. | G3q. B3q. | A3q. F3q. | G3q. E3q. | F3q. D3q. | E3q. G3q. | A3q. G3q. | E3q. D4q. |"
               "C4q. A3q. | G3q. E3q. | F3q. A3q. | G3q. C4q. | A3q. F3q. | E3q. C3q. | D3q. E3q. | A3q. rq.", dyn="mp")
    gt.arp(D, "b . 1+2+3 B . 1+2+3", lo="G3", bass="E2", dyn="mf")
    gt2.hits(D, "x.xo.x|x.xoxx", "e", 3, "G3", "G4", dyn="mp", gate=.45, strum=14, updown=True)
    st.pad(D, 3, "G3", "E5", dyn="p")
    bs.bass(D, "R . . 5 . . | R . 8 5 . .", "e", lo="E1", dyn="mf", gate=2.0)
    beat(D)
    return s
