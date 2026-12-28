"""思い出 — あたたかい場面。

オルゴールが空白の主題を切れぎれに弾く。ひとつの小節に一言ずつ。止まるたびにハープが続きを促すが、
最後の一音の所では、ハープも黙って待っている。
"""
from lc.score import Song


def build():
    s = Song("warm", "思い出", bpm=76, room="chamber", lufs=-20, kbps=80, wet=1.1, over=3.8)
    mb = s.part("オルゴール", "mbox", level=-18.5, pan=.05, rev=.42, hum=3, delay=(1.5, .4, .22))
    hp = s.part("ハープ", "harp", level=-22, pan=-.26, rev=.36, role="acc")
    cel = s.part("チェレスタ", "celesta", level=-26, pan=.34, rev=.46, role="acc")
    st = s.part("弦", "slowstr", level=-25.5, pan=0, rev=.46, role="pad", rel=.7, lp=5500)
    cl = s.part("クラリネット", "clarinet", level=-21, pan=.18, rev=.36, vib=4, lp=5000)
    vc = s.part("チェロ", "cello", level=-23.5, pan=.24, rev=.36, role="ctr", swell=3)
    bs = s.part("低音", "pizz", level=-28, pan=.04, rev=.24, role="bass")

    I = s.sec("前奏", "Dadd9 | Gadd9/D")
    hp.arp(I, "b B 0 1 2 3 2 1", lo="D4", bass="D2", dyn="p")

    s.loop_here()

    A = s.sec("A", "D | D | A/C# | A/C# | Bm7 | Bm7 | G A | A7sus4 A7")
    mb.play(A, "rq A5q F#6q. E6e | rw | D6q C#6e D6e A5h | rw | rq A5q G6q. F#6e | rw | E6q D6e E6e F#6h | rw", dyn="mf", shape=6)
    hp.arp(A, "b B 0 1 2 1 0 B | b B 0 1 2 3 4 5", lo="D4", bass="C#2", dyn="p")
    cel.play(A, "rw | rh F#5e A5 D6 F#6 | rw | rh E5e A5 C#6 E6 | rw | rh F#5e A5 B5 D6 | rw | rh D6q C#6q", dyn="p")
    st.pad(A, 3, "A3", "D5", dyn="pp", bars=(4, 8))
    bs.bass(A, "R . . . | . . . .", "q", lo="C2", dyn="p")

    # B: だれかの声(クラリネット)が、オルゴールの間を埋めはじめる
    B = s.sec("B", "Gmaj7 | F#m7 | Em9 | D/F# | Gmaj7 | Bm/A | Em7 | A7sus4 A7")
    cl.play(B, "B4q. A4e B4q D5q | C#5h. A4q | G4q. A4e B4q F#5q | A4h. rq | B4q. C#5e D5q F#5q | F#5q. E5e D5h | E5q G5q. F#5e D5q | E5h. C#5q",
            dyn="mp", shape=8)
    hp.arp(B, "b 0 1 2 3 2 1 0", lo="A3", bass="D2", dyn="p")
    st.pad(B, 3, "A3", "D5", dyn="p")
    vc.play(B, "D4h B3h | A3h E3h | B3h G3h | A3h F#3h | D3h G3h | F#3h D3h | G3h B3h | D3h E3h", dyn="p")
    bs.bass(B, "R . 5 .", "q", lo="C2", dyn="p")
    mb.play(B, "rw | rh. F#6e E6 | rw | rh. F#6e D6 | rw | rw | rw | rw", dyn="p")

    C = s.sec("A'", "D | A/C# | Bm7 | G A | D | Bm F#m | G Em7 | A7sus4 N")
    mb.play(C, "rq A5q F#6q. E6e | D6q C#6e D6e A5h | rq A5q G6q. F#6e | E6q D6e E6e F#6h | rq A5q F#6q. E6e | D6q E6e F#6e B6h |"
               "A6q G6q F#6q E6q | E6h rh", dyn="mf", shape=7)
    cl.play(C, "F#4h. A4q | E4h. F#4q | D4h F#4h | B4h C#5h | A4h. C#5q | B4h A4h | B4h G4q B4q | D5h rh", dyn="p", shape=4)
    hp.arp(C, "b B 0 1 2 3 2 1", lo="D4", bass="A1", dyn="mp", bars=(0, 7))
    hp.play(C, "[A2 E3 A3 D4 G4]h rh", at=7, dyn="p", strum=45)
    st.pad(C, 4, "F#3", "D5", dyn="p")
    vc.play(C, "D3w | C#3w | B2w | G2h A2h | D3w | B2h F#2h | G2h E3h | A2h rh", dyn="p")
    bs.bass(C, "R . . .", "q", lo="C2", dyn="p", bars=(0, 7))
    cel.play(C, "rw | rw | rw | rw | rh D6e F#6 A6 F#6 | rw | rw | rw", dyn="p")
    s.rit(C.beat(6), C.beat(8), 62, back=76)
    return s
