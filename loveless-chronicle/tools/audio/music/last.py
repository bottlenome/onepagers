"""最後の街 — 帰らない人を待つ街。

ピアノがほとんど独りで弾く。空白の主題を短調に置きかえ、左手は戸をたたくような同じ音をくり返す。
"""
from lc.score import Song


def build():
    s = Song("last", "最後の街", bpm=63, room="hall", lufs=-20, kbps=80, wet=1.15, over=4.2)
    p = s.part("ピアノ", "piano", level=-18, pan=.03, rev=.3, pedal=True, hum=9)
    l = s.part("左手", "piano", level=-23, pan=-.1, rev=.26, pedal=True, role="acc", hum=9)
    vc = s.part("チェロ", "cello", level=-22, pan=.2, rev=.4, role="ctr", swell=3.4)
    st = s.part("弦", "slowstr", level=-27.5, pan=-.05, rev=.5, role="pad", rel=.7, lp=5000)
    cel = s.part("チェレスタ", "celesta", level=-28, pan=.36, rev=.6, role="acc")

    I = s.sec("前奏", "Bm9")
    l.play(I, "B1e F#2 C#3 D3 F#3h", dyn="p")

    s.loop_here()

    # A: 短調の主題
    A = s.sec("A", "Bm | F#7/A# | Gmaj7 | Em D/F# | Bm | Gmaj7 A | Em7 C#m7b5 | F#7sus4 N")
    minor = ("rq F#4q D5q. C#5e | B4q A#4e B4e F#4h | rq F#4q E5q. D5e | C#5q B4e C#5e D5h |"
             "rq F#4q D5q. C#5e | B4q C#5e D5e E5h | F#5q E5q D5q C#5q | C#5h rh")
    p.play(A, minor, dyn="mp", shape=10)
    l.play(A, "B1e F#2 D3 F#3 B2 F#3 D3 F#3 | A#1e F#2 C#3 E3 A#2 F#3 E3 C#3 | G1e D2 B2 F#3 G2 D3 B2 F#3 |"
              "E2e B2 G3 B3 F#2 D3 A3 D3 | B1e F#2 D3 F#3 B2 F#3 D3 F#3 | G1e D2 B2 F#3 A1 E2 C#3 E3 |"
              "E2e B2 G3 D3 C#2 G2 E3 B2 | [F#1 C#2]h rh", dyn="p", shape=4)

    # B: 待つ人の窓。左手は同じ音をたたき続け、上の声だけが行き先を変える
    B = s.sec("B", "Bm9 | A/B | Gmaj7/B | F#m7/B | Em9 | Bm7/D | C#m7b5 | F#7sus4 F#7")
    p.play(B, "F#5q. E5e C#5h | E5q. D5e A4h | D5q. C#5e F#4h | A4h. C#5q | G5q. F#5e E5q B4q | D5q. E5e F#5q D5q |"
              "E5q. D5e C#5q G4q | B4h A#4h", dyn="p", shape=9)
    l.play(B, "[B1 F#2]q B3e? B3e? F#3q B3e? B3e? | [B1 E2]q B3e? B3e? E3q B3e? B3e? | [B1 D2]q B3e? B3e? D3q B3e? B3e? |"
              "[B1 C#2]q B3e? B3e? C#3q B3e? B3e? | [E2 B2]q B3e? B3e? G3q B3e? B3e? | [D2 A2]q B3e? B3e? F#3q B3e? B3e? |"
              "[C#2 G2]q B3e? B3e? E3q B3e? B3e? | [F#1 C#2]q B3e? B3e? [F#2 E3]q A#3e? A#3e?", dyn="p", shape=2)
    vc.play(B, "rw | rw | rh. B2q | A2h. C#3q | E3h. F#3q | D3h. A2q | G2h. B2q | C#3h C#3h", dyn="p")
    st.pad(B, 3, "D4", "D5", dyn="pp", bars=(4, 8))

    # A': チェロが歌い、ピアノは高い所で答える。二度目も、終わりは言えない
    C = s.sec("A'", "Bm | F#7/A# | Gmaj7 | Em D/F# | Em7 | Gmaj7 A")
    vc.play(C, "rq F#3q D4q. C#4e | B3q A#3e B3e F#3h | rq F#3q E4q. D4e | C#4q B3e C#4e D4h | E4q. F#4e G4q. E4e | D4h C#4h",
            dyn="mf", shape=8)
    p.play(C, "rw | rq F#5e E5e C#5h | rw | rh. A5q | G5q. F#5e E5h | F#5q. E5e E5h", dyn="p", shape=6)
    l.play(C, "B1e F#2 D3 F#3 B3 F#3 D3 F#3 | A#1e F#2 C#3 E3 A#3 F#3 E3 C#3 | G1e D2 B2 F#3 B3 F#3 D3 B2 |"
              "E2e B2 G3 B3 F#2 D3 A3 D3 | E2e B2 G3 B3 D4 B3 G3 D3 | G1e D2 B2 F#3 A1 E2 C#3 A3", dyn="p", shape=4)
    st.pad(C, 3, "D4", "F#5", dyn="p")
    cel.play(C, "rh F#6q E6q | rw | rh F#6q E6q | rw | rw | rw", dyn="pp")
    D = s.sec("結び", "Em7 C#m7b5 | F#7sus4 N")
    p.play(D, "F#5q E5q D5q C#5q | C#5h rh", dyn="mp", shape=6)
    vc.play(D, "G3h E3h | F#3h rh", dyn="mp")
    l.play(D, "E2e B2 G3 D3 C#2 G2 E3 B2 | [F#1 C#2 B2]h rh", dyn="p")
    st.pad(D, 3, "D4", "D5", dyn="p")
    s.rit(D.start, D.end, 52, back=63)
    return s
