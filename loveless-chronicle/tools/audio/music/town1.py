"""始まりの町 — ひなびた三拍子。

二拍目に重みのある、田舎の踊りの歩幅。縦笛がうたい、ギターがひざの上で刻む。
"""
from lc.score import Song


def build():
    s = Song("town1", "始まりの町", bpm=122, meter=3, room="chamber", lufs=-17.5, kbps=92, wet=.95)
    rec = s.part("縦笛", "recorder", level=-18.5, pan=.08, rev=.3, vib=10)
    fl = s.part("フルート", "flute", level=-19, pan=-.12, rev=.34, vib=8)
    cl = s.part("クラリネット", "clarinet", level=-24, pan=.3, rev=.3, role="ctr")
    gt = s.part("ギター", "nylon", level=-22.5, pan=-.22, rev=.2, role="acc", pedal=True, hum=6)
    hp = s.part("ハープ", "harp", level=-25.5, pan=.36, rev=.35, role="acc")
    bs = s.part("低音", "pizz", level=-25, pan=.04, rev=.18, role="bass")
    cb = s.part("コントラバス", "abass", level=-27, pan=.04, rev=.1, role="bass", layered=True)
    st = s.part("弦", "slowstr", level=-28, pan=.05, rev=.4, role="pad", rel=.6)
    vc = s.part("チェロ", "cello", level=-25, pan=.24, rev=.3, role="ctr")
    pc = s.part("小物", "kit", level=-33, pan=-.3, rev=.2)

    intro = s.sec("前奏", "F | Bb/F | F | C7")
    s.lift(intro, 5)
    gt.arp(intro, "b . 1+2+3 . 1+2+3 .", lo="A3", bass="F2", dyn="p")
    hp.play(intro, "rh. | rh A5e Bb5 | C6q A5q F5q | G5h.", dyn="p")

    s.loop_here()

    # A: 短い一拍目と、長い二拍目
    chA = ("F | F/A | Bb | C | Dm | Am | Gm7 | C7 |"
           "F | F/A | Bb | C/Bb | A7 | Dm | Gm7 C7 . | F")
    A = s.sec("A", chA)
    melA = ("C5q A5q. G5e | F5h C5q | D5q Bb5q. A5e | G5h. | F5q A5q. G5e | E5h C5q | D5q G5q. F5e | E5h rq |"
            "C5q A5q. G5e | F5h C5q | D5q Bb5q. A5e | G5q. A5e Bb5q | A5q. G5e E5q | F5q. E5e D5q | D5q G5q E5q | F5h rq")
    rec.play(A, melA, dyn="mf")
    gt.arp(A, "b . 1+2+3 . 1+2+3 .", lo="A3", bass="E2", dyn="mp")
    bs.bass(A, "R . . | 5 . .", "q", lo="C2", dyn="mp", bars=(0, 16))
    hp.play(A, "rh. | rh. | rh. | rq C6e G5 E5 C5 | rh. | rh. | rh. | rq G5e Bb5 C6 E6 |"
               "rh. | rh. | rh. | rh. | rh. | rh. | rh. | rq C6e A5 F5 C5", dyn="p")
    cl.play(A, "A4h. | A4h C5q | Bb4h. | Bb4h C5q | C#5h. | D5h A4q | G4h Bb4q | A4h rq", at=8, dyn="p")
    pc.grid(A, {"tri": "x..... | ......", "shaker": "..o.o."}, unit="e", dyn="mp", bars=(8, 16))

    # B: 夕方の色。笛が一段高い窓から
    chB = ("Dm | Dm/C | Bb | F/A | Gm | Gm/F | C7/E | F C7/E . |"
           "Dm | Am | Bb | F/A | Gm7 | F/A | Bbmaj7 | C7sus4 . C7")
    B = s.sec("B", chB)
    fl.play(B, "A5q. Bb5e A5q | F5h D5q | F5q. G5e F5q | C5h. | D5q. E5e F5q | G5h D5q | E5q. F5e G5q | A5h rq |"
               "D6q. C6e A5q | C6h A5q | Bb5q. A5e F5q | A5h F5q | G5q. F5e D5q | F5h C5q | D5q. E5e F5q | F5h E5q",
            dyn="mf")
    vc.play(B, "D4h. | C4h A3q | Bb3h. | A3h C4q | Bb3h A3q | G3h Bb3q | Bb3h. | A3h C4q |"
               "F4h D4q | E4h C4q | D4h Bb3q | C4h. | Bb3h D4q | C4h A3q | F3h Bb3q | Bb3h Bb3q", dyn="mp")
    gt.arp(B, "b 0 1 2 1 0", lo="F3", bass="E2", dyn="p")
    st.pad(B, 3, "A3", "D5", dyn="p")
    hp.arp(B, ". . 2 3 4 5 | . . . . . .", lo="C5", dyn="p")
    bs.play(B, "D3h. | C3h. | Bb2h. | A2h. | G2h. | F2h. | E2h. | F2h E2q |"
               "D2h. | A2h. | Bb2h. | A2h. | G2h. | A2h. | Bb2h. | C3h C2q", dyn="mp")
    cb.play(B, "D2h. | C2h. | Bb1h. | A1h. | G1h. | F1h. | E1h. | F1h E1q |"
               "D2h. | A1h. | Bb1h. | A1h. | G1h. | A1h. | Bb1h. | C2h C2q", dyn="p")

    # 寄り道: 笛が休み、クラリネットとハープが立ち話をする
    X = s.sec("寄り道", "F | Dm7 | Gm7 | C7sus4 C7 .")
    cl.play(X, "C5q A4e Bb4e G4q | A4q D4q F4q | D5q Bb4e C5e A4q | Bb4q G4q E4q", dyn="mp")
    hp.play(X, "rh. | rq A5e C6 D6q | rh. | rq G5e Bb5 C6 E6", dyn="p")
    gt.arp(X, "b . 1+2+3 . 1+2+3 .", lo="A3", bass="E2", dyn="mp")
    bs.bass(X, "R . . | 5 . .", "q", lo="C2", dyn="mp")
    cb.bass(X, "R - -", "q", lo="E1", dyn="p")
    vc.play(X, "A3h C4q | F3h A3q | Bb3h G3q | F3q E3h", dyn="p")
    pc.grid(X, {"tri": "x..... | ......", "shaker": "..o.o."}, unit="e", dyn="mp")

    # A': 二本の笛で。終わりに小さなおじぎ
    chC = ("F | F/A | Bb | C | Dm | Am | Gm7 | C7 |"
           "F | F7/Eb | Bb/D | Bbm/Db | F/C | D7 | Gm7 C7 . | F")
    C = s.sec("A'", chC)
    rec.play(C, "C5q A5q. G5e | F5h C5q | D5q Bb5q. A5e | G5h. | F5q A5q. G5e | E5h C5q | D5q G5q. F5e | E5h rq |"
                "C5q A5q. G5e | F5q. G5e A5q | Bb5q. A5e F5q | F5h Db5q | C5q A5q. G5e | F#5q. E5e D5q | G5q F5q E5q | F5h rq",
             dyn="mf")
    fl.play(C, "A4q F5q. E5e | C5h A4q | Bb4q D5q. F5e | E5h. | D5q F5q. E5e | C5h A4q | Bb4q D5q. D5e | Bb4h C5q |"
               "A5q C6q. Bb5e | A5q. Bb5e C6q | D6q. C6e Bb5q | Bb5h F5q | A5q C6q. Bb5e | A5q. G5e F#5q | Bb5q A5q G5q | A5h rq",
            dyn="mp")
    gt.arp(C, "b . 1+2+3 . 1+2+3 . | b 0 1+2+3 . 1+2+3 0", lo="A3", bass="E2", dyn="mp")
    bs.bass(C, "R . . | 5 . . | R . . | 5 . a", "q", lo="C2", dyn="mp", bars=(0, 8))
    bs.play(C, "F2h C3q | Eb2h. | D2h. | Db2h. | C2h. | D2h F#2q | G2q C3q C2q | F2h rq", at=8, dyn="mp")
    cb.play(C, "F1h. | A1h. | Bb1h. | C2h. | D2h. | A1h. | G1h. | C2h. | F1h. | Eb2h. | D2h. | Db2h. | C2h. | D2h. | G1q C2h | F1h rq",
            dyn="p")
    st.pad(C, 3, "A3", "D5", dyn="p", bars=(8, 16))
    cl.play(C, "C5h. | C5h. | Bb4h. | C5h Bb4q | A4h. | A4h C5q | D5h Bb4q | Bb4h G4q |"
               "F4h A4q | C5h Eb5q | D5h Bb4q | Bb4h. | A4h C5q | C5h A4q | Bb4h Bb4q | A4h rq", dyn="p")
    hp.arp(C, "0 1 2 3 4 5 | . . . . . .", lo="F4", dyn="p", bars=(8, 15))
    hp.play(C, "F4e A4 C5 F5 A5 C6", at=15, dyn="p")
    pc.grid(C, {"tri": "x..... | ......", "shaker": "..o.o.", "tamb": "......|..o.x."}, unit="e", dyn="mp")
    return s
