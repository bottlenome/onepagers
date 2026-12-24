"""空白の年代記 — 題字。

ピアノが主題をそのまま弾き、弦が受け取る。どちらも最後の一音の手前で止まり、二拍の空白が残る。
"""
from lc.score import Song

from .theme import CHORDS, THEME


def build():
    s = Song("title", "空白の年代記", bpm=66, room="hall", lufs=-18, kbps=92, over=4.0)
    pno = s.part("ピアノ", "piano", level=-18.5, pan=0, rev=.28, pedal=True, hum=7)
    lh = s.part("ピアノ伴奏", "piano", level=-24.5, pan=-.08, rev=.24, pedal=True, role="acc", hum=7)
    vln = s.part("ヴァイオリン", "slowstr", level=-18.5, pan=-.18, rev=.38, lead=100, swell=2.6)
    vn2 = s.part("ヴァイオリン重ね", "strings", level=-22, pan=-.28, rev=.45, layered=True, lead=40)
    ten = s.part("チェロ", "cello", level=-23.5, pan=.24, rev=.34, role="ctr", swell=3)
    hrn = s.part("ホルン", "horns", level=-27, pan=.32, rev=.5, role="ctr")
    pad = s.part("弦", "slowstr", level=-28, pan=.12, rev=.42, role="pad", eq=[("pk", 350, -2, .8)], rel=.6)
    bs = s.part("コントラバス", "cbass", level=-27, pan=.12, rev=.22, role="bass")
    vc = s.part("チェロ低音", "cello", level=-28, pan=.15, rev=.28, role="bass", layered=True)
    hp = s.part("ハープ", "harp", level=-28, pan=-.38, rev=.42, role="acc")
    cel = s.part("チェレスタ", "celesta", level=-30, pan=.38, rev=.55, role="acc")

    # 前奏: 頁をひらく
    I = s.sec("前奏", "Dadd9 | G/D")
    s.lift(I, 2)
    lh.play(I, "D2e A2 E3 F#3 A3 E4 F#4 A4 | D2e B2 G3 B3 D4 G4 B4 F#5?", dyn="pp", shape=8)
    pno.play(I, "rh. A5q | G5q. F#5e D5h", dyn="p")

    s.loop_here()

    # A: ピアノだけで主題を
    A = s.sec("A", CHORDS)
    pno.play(A, THEME, dyn="mp", shape=9)
    lh.play(A, "rw | rh E4h | rw | rh [A4 C#5]h? | rw | rh D5h? | [D5 B4]q B4q A4q [G4 B4]q | [G4 D5]h rh",
            dyn="pp", shape=2)
    lh.play(A, "D2e A2 F#3 A3 D4 A3 F#3 A2 | C#2e A2 E3 A3 C#4 A3 E3 A2 | B1e F#2 D3 F#3 A3 F#3 D3 F#2 |"
               "G2e D3 G3 B3 A2 E3 A3 E3 | D2e A2 F#3 A3 D4 A3 F#3 A2 | B1e F#2 D3 F#3 F#2 C#3 A3 C#3 |"
               "G2e D3 B3 D3 E2 B2 G3 B3 | [A1 E2]h rh", dyn="p", shape=5)
    vc.play(A, "rw | rw | rw | rw | D3w | B2h F#2h | G2h E2h | A2h rh", dyn="pp")

    # B: 弦が入り、記憶をたどるように上っていく
    B = s.sec("B", "G | A/G | F#m7 | Bm | Em7 | F#7/A# | Bm7 E9/G# | A7sus4 A7")
    vln.play(B, "p B4q. A4e B4q D5q | C#5q. B4e A4h | A4q. C#5e E5q C#5q | D5h. , F#5q |"
                "< G5q. F#5e E5q D5q | C#5q D5e E5e F#5h | mf F#5q. E5e D5q E5q | D5h C#5h", shape=6)
    ten.play(B, "rw | rh. E3q | F#3h A3h | F#3q D3q F#3q B3q | B3h G3h | A#3h. C#4q | D4h B3h | G3h E3h", dyn="p")
    pad.pad(B, 3, "B2", "A4", dyn="p")
    bs.play(B, "G2w | G2w | F#2w | B1h F#2h | E2h G2h | A#1w | B1h G#1h | A1h A1h", dyn="p")
    lh.arp(B, "b 0 2 3 4 3 2 1", lo="D3", bass="E2", dyn="pp")
    hp.arp(B, ". . . . 2 3 4 5", unit="e", lo="A4", dyn="p", bars=(0, 4))
    hp.arp(B, "0 1 2 3 4 5 6 7", unit="e", lo="E4", dyn="p", bars=(4, 8))
    lh.play(B, "rw | rh. A5q | rw | rq B5e A5 F#5h | rw | rh. C#6q | rw | rw", dyn="p")

    # A': 弦の合奏で主題。もう一度、同じ所で黙る
    C = s.sec("A'", CHORDS)
    vln.play(C, THEME, dyn="f", shape=8)
    vn2.play(C, THEME, dyn="mf", shape=8)
    pno.play(C, THEME, dyn="p", oct=1, shape=8)
    ten.play(C, "F#3q D4h. | C#4h. E4q | D4h. C#4q | B3h C#4q A3q | D4h F#4q E4q | D4h C#4q A3q |"
                "B3q D4q E4q G4q | D4h rh", dyn="mf")
    hrn.play(C, "A3w | A3h C#4h | D4h. F#3q | G3h E3h | A3w | F#3h A3h | D4q B3q B3h | A3h rh", dyn="mp")
    pad.pad(C, 4, "D3", "D5", dyn="mp")
    bs.play(C, "D2w | C#2w | B1w | G1h A1h | D2w | B1h F#1h | G1h E1h | A1h rh", dyn="mf")
    vc.play(C, "D3w | C#3w | B2w | G2h A2h | D3w | B2h F#2h | G2h E2h | A2h rh", dyn="mf")
    lh.arp(C, "b B O 1 2 3 2 1", lo="F#3", bass="E2", dyn="p", bars=(0, 7))
    lh.play(C, "[A1 A2]h rh", at=7, dyn="mp")
    hp.arp(C, "0 1 2 3 4 5 6 7 6 5 4 3 2 1 0 1", lo="D4", unit="s", dyn="p", bars=(4, 7))
    cel.play(C, "rh A6e F#6 D6 A5 | rw | rh A6e F#6 D6 A5 | rw | rw | rw | rw | rw", dyn="p")
    s.rit(C.beat(6.5), C.beat(8), 56, back=66)
    return s
