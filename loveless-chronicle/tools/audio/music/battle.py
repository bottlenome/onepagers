"""身体がおぼえている — 通常戦闘。

頭より先に手足が動く、止まらない八分音符。終わり近くで空白の主題が短調で走り抜け、
最後の一音の所だけ、全員が一瞬黙る。
"""
from lc.extra import Strikes
from lc.score import Song


def build():
    s = Song("battle", "身体がおぼえている", bpm=160, room="chamber", lufs=-16.5, kbps=104, wet=1.0,
             master=dict(comp=2.2))
    vln = s.part("ヴァイオリン", "strings", level=-17.5, pan=-.2, rev=.3, lead=26)
    vn2 = s.part("ヴァイオリン重ね", "violin", level=-23.5, pan=-.32, rev=.34, layered=True, lead=55)
    tpt = s.part("トランペット", "trumpet", level=-20.5, pan=.14, rev=.32, lp=6500)
    fl = s.part("フルート", "flute", level=-20.5, pan=.16, rev=.32, vib=8)
    ob = s.part("オーボエ", "oboe", level=-20.5, pan=-.1, rev=.3)
    hrn = s.part("ホルン", "horns", level=-22, pan=.28, rev=.34, role="ctr")
    osti = s.part("弦の刻み", "strings", level=-22.5, pan=.1, rev=.16, role="acc", rel=.2, lead=20, hum=3)
    low = s.part("低弦の刻み", "cello", level=-23, pan=.2, rev=.14, role="acc", rel=.6, lead=24, hum=3)
    br = s.part("金管の合いの手", "brass", level=-24, pan=.05, rev=.28, role="acc", lead=16)
    st = s.part("弦の和音", "slowstr", level=-27, pan=0, rev=.34, role="pad", rel=.5)
    pno = s.part("ピアノ", "piano", level=-25, pan=-.26, rev=.2, role="acc")
    bs = s.part("ベース", "fbass", level=-21, pan=0, rev=.04, role="bass", comp=2.5, hum=2, eq=[("pk", 900, 2.5, .8)])
    cb = s.part("コントラバス", "cbass", level=-24, pan=.04, rev=.1, role="bass", layered=True, rel=.6)
    kit = s.part("ドラム", "power", level=-21, pan=0, rev=.1, hum=2, comp=2)
    tk = s.part("太鼓", "taiko", level=-23.5, pan=-.06, rev=.2, role="perc")
    cy = s.part("シンバル", "orchkit", level=-28, pan=.08, rev=.24)
    sb = Strikes("sub", f=46, dur=.9)
    s.layer("低い一撃", sb, level=-29, rev=.05)

    def drums(sec, bars, kind="full"):
        a, b = bars
        if kind == "full":
            kit.grid(sec, {"bd": "X.....x.X.x.....|X.....x.X.x...x.", "sn": "....X..g.g..X..g|....X..g....X.gx",
                           "hh": "x.o.x.o.x.o.x.o."}, unit="s", dyn="mf", bars=bars)
        elif kind == "half":
            kit.grid(sec, {"bd": "X.......x.......", "sn": "........X......g", "hh": "x...o...x...o...", "ride": "..o...o...o...o."},
                     unit="s", dyn="mp", bars=bars)
        elif kind == "tom":
            kit.grid(sec, {"bd": "X.x...x.X.x...x.", "t5": "X..x..x...x.x...", "t3": "....x..x..x...x.", "sn": "....g.......g..."},
                     unit="s", dyn="mf", bars=bars)
        tk.grid(sec, {"C2": "X.....x.........|X.....x.....x..."}, unit="s", dyn="mf", bars=bars)

    def fill(sec, bar):
        kit.grid(sec, {"sn": "x.xxX.xxx.xxX.X.", "bd": "X...X...X...X...", "t3": "..............x."}, unit="s", dyn="mf", bars=(bar, bar + 1))

    def run(sec, bars=None, dyn="mp", pat="0 2 1 2 0 2 1 2"):
        osti.arp(sec, pat, unit="e", lo="C4", hi="C5", dyn=dyn, bars=bars, gate=.55, accent=9)

    riff = "C3e C3e Eb3e C3e F3e C3e Eb3e D3e"
    riff2 = "C3e C3e Ab2e C3e Bb2e C3e G2e B2e"

    I = s.sec("前奏", "Cm | Cm | Cm | G7")
    low.play(I, f"{riff} | {riff2} | {riff} | G2e G2 B2 G2 D3 G2 F3 D3", dyn="mf", gate=.7)
    bs.bass(I, "R R R R R R R R", "e", dyn="mf", gate=.8)
    br.play(I, "rw | rh. rq | [C4 G4 C5]e' rq. rh | [B3 F4 G4]e' rq. [B3 D4 G4]h", dyn="f")
    tk.grid(I, {"C2": "X.....x.X.....x."}, unit="s", dyn="mf")
    kit.grid(I, {"hh": "x.o.x.o.x.o.x.o."}, unit="s", dyn="mf", bars=(2, 4))
    fill(I, 3)

    s.loop_here()

    chA = "Cm | Ab | Bb | Gm | Cm | Ab | Fm7 | G7sus4 G7"
    A = s.sec("A", chA)
    melA = ("G4q Eb5q. D5e C5q | Eb5q. D5e C5h | F5q. Eb5e D5q Bb4q | D5h. rq | G4q Eb5q. F5e G5q | Ab5q. G5e Eb5h |"
            "F5q Ab5q. G5e F5q | G5h F5e Eb5e D5q")
    vln.play(A, melA, dyn="mf")
    vn2.play(A, melA, dyn="mf")
    run(A)
    low.arp(A, "b b O b b O b b", unit="e", lo="C3", bass="G2", dyn="mp", gate=.65)
    bs.bass(A, "R R R R R R 5 R | R R R R R R 5 a", "e", dyn="mf", gate=.8)
    cb.bass(A, "R - - . R - . .", "e", dyn="mf")
    br.hits(A, "................|..........x.x...|................|....x..x........", "s", 3, "G3", "G4", dyn="mf", gate=.9)
    hrn.play(A, "rw | rw | rw | rq G3q Bb3q D4q | Eb4w | C4w | Ab3h C4h | D4h B3h", dyn="mp")
    drums(A, (0, 7))
    fill(A, 7)
    cy.hit(A, 0, "crash", "mf")
    sb.at(A, 0, 0, 1)

    A2 = s.sec("A2", "Cm | Ab | Bb | Eb/G | Ab | Bb | Fm7 G7 | Cm")
    melA2 = ("G4q Eb5q. D5e C5q | Eb5q. D5e C5h | F5q. Eb5e D5q F5q | G5h. rq | C6q. Bb5e Ab5q Eb5q |"
             "Bb5q. Ab5e F5q D5q | Ab5q. G5e F5q D5q | C5h. rq")
    vln.play(A2, melA2, dyn="f")
    vn2.play(A2, melA2, dyn="f")
    tpt.play(A2, melA2, dyn="mf", oct=0)
    hrn.play(A2, "Eb4h G4h | C4h Eb4h | D4h F4h | rq Bb3q Eb4q G4q | Eb4h C4h | F4h D4h | C4h B3h | C4q D4q Eb4h", dyn="mf")
    run(A2, dyn="mf")
    low.arp(A2, "b b O b b O b b", unit="e", lo="C3", bass="G2", dyn="mp", gate=.65)
    bs.bass(A2, "R R R R R R 5 R | R R 8 R R R 5 a", "e", dyn="mf", gate=.8)
    cb.bass(A2, "R - - . R - . .", "e", dyn="mf")
    br.hits(A2, "x.....x.........|................|x.....x.........|....x.xx........", "s", 3, "G3", "G4", dyn="mf", gate=.9)
    st.pad(A2, 3, "G3", "Eb5", dyn="p")
    drums(A2, (0, 8))
    cy.hit(A2, 0, "crash2", "mf")

    # B: 息をつく。変ホ長調、木管とピアノ
    B = s.sec("B", "Eb | Bb/D | Cm7 | Gm7 | Ab | Eb/G | Fm7 | Bb7sus4 G7/B")
    fl.play(B, "Bb4e Eb5e G5q. F5e Eb5q | F5q. Eb5e D5q Bb4q | Eb5q. D5e C5q G4q | Bb4h. C5e D5e | Eb5q. F5e G5q Ab5q |"
               "G5q. F5e Eb5q Bb4q | C5q Eb5q Ab5q G5q | F5h G5h", dyn="mf")
    ob.play(B, "G4e Bb4e Eb5q. D5e Bb4q | D5q. C5e Bb4q F4q | C5q. Bb4e G4q Eb4q | D4h. G4e Bb4e | C5q. D5e Eb5q Eb5q |"
               "Eb5q. D5e Bb4q G4q | Ab4q C5q Eb5q Eb5q | Eb5h D5h", dyn="mp")
    pno.arp(B, "b 0 1 2 3 2 1 0 4 3 2 1 2 1 0 1", unit="s", lo="G4", bass="G3", dyn="mp")
    st.pad(B, 3, "G3", "D5", dyn="mp")
    bs.bass(B, "R - . 5 . . R . | R - . 8 . . 5 .", "e", dyn="mp", gate=.9)
    cb.bass(B, "R - - - 5 - - -", "e", dyn="mp")
    hrn.play(B, "rw | rw | rw | rw | C4h Eb4h | Bb3h Eb4h | C4h Ab3h | Bb3h D4h", dyn="p")
    drums(B, (0, 7), "half")
    fill(B, 7)

    # C: 追いあげる
    C = s.sec("C", "Ab | Bb | Cm | Eb/Bb | Ab | F/A | Dbmaj7 | G7")
    vln.play(C, "C5e Eb5e Ab5q. G5e Eb5q | D5e F5e Bb5q. Ab5e F5q | Eb5e G5e C6q. Bb5e G5q | Bb5h G5q Eb5q |"
                "C5e Eb5e Ab5q. G5e Eb5q | C5e F5e A5q. G5e F5q | F5q. Ab5e C6q Ab5q | B5h. rq", dyn="f")
    vn2.play(C, "C5e Eb5e Ab5q. G5e Eb5q | D5e F5e Bb5q. Ab5e F5q | Eb5e G5e C6q. Bb5e G5q | Bb5h G5q Eb5q |"
                "C5e Eb5e Ab5q. G5e Eb5q | C5e F5e A5q. G5e F5q | F5q. Ab5e C6q Ab5q | B5h. rq", dyn="mf")
    tpt.play(C, "rw | rw | rw | rq G4e Bb4e Eb5h | rw | rw | F4q. Ab4e C5q Ab4q | D5h. rq", dyn="mf")
    hrn.play(C, "Eb4h C4h | F4h D4h | G4h Eb4h | G4h Bb3h | C4h Eb4h | C4h F4h | Ab4h F4h | G4h D4h", dyn="mf")
    br.hits(C, "x..x..x.....x...", "s", 3, "G3", "G4", dyn="mf", gate=.9)
    run(C, dyn="mf", pat="0 1 2 1 0 1 2 1")
    low.arp(C, "b b b O b b O b", unit="e", lo="C3", bass="G2", dyn="mf", gate=.65)
    bs.bass(C, "R R R R R R R R | R R R R R R 5 a", "e", dyn="f", gate=.8)
    cb.bass(C, "R - - . R - . .", "e", dyn="mf")
    drums(C, (0, 7), "tom")
    fill(C, 7)
    cy.roll(C, "crash2", 6, 7, "ppp", "mf", rate=8)

    # D: 空白の主題(短調)。八小節目の後ろ半分は、だれも鳴らさない
    D = s.sec("主題", "Cm | G/B | Abmaj7 | Bb Cm | Cm | Ab Eb/G | Fm7 Bb7/D | G7sus4 N")
    th = ("rq G4q Eb5q. D5e | C5q B4e C5e G4h | rq G4q F5q. Eb5e | D5q C5e D5e Eb5h | rq G4q Eb5q. D5e |"
          "C5q D5e Eb5e Ab5h | G5q F5q Eb5q D5q | D5h rh")
    vln.play(D, th, dyn="f")
    vn2.play(D, th, dyn="f")
    tpt.play(D, th, dyn="f")
    fl.play(D, th, dyn="mf", oct=1)
    hrn.play(D, "G3q C4h Eb4q | D4h B3q D4q | Eb4h C4h | F4h G4h | Eb4h G4h | Eb4h Bb3h | C4h F4h | G4h rh", dyn="f")
    st.pad(D, 4, "G3", "Eb5", dyn="mp")
    osti.arp(D, "0 1 2 3 2 1 0 1 2 3 2 1 0 1 2 1", unit="s", lo="C4", hi="Eb5", dyn="mf", bars=(0, 7), gate=.5, accent=9)
    low.arp(D, "b b O b b O b b", unit="e", lo="C3", bass="G2", dyn="mf", bars=(0, 7), gate=.65)
    bs.bass(D, "R R R R R R 5 R", "e", dyn="f", gate=.8, bars=(0, 7))
    bs.play(D, "G1h rh", at=7, dyn="f")
    cb.play(D, "C2w | B1w | Ab1w | Bb1h C2h | C2w | Ab1h G1h | F1h D2h | G1h rh", dyn="mf")
    br.play(D, "rw | rw | rw | rw | rw | rw | rw | [F3 C4 D4]h rh", dyn="f")
    drums(D, (0, 7))
    kit.grid(D, {"bd": "X...X...........", "sn": "....X..........."}, unit="s", dyn="f", bars=(7, 8))
    cy.hit(D, 0, "crash", "f")
    cy.hit(D, 4, "crash2", "mf")
    sb.at(D, 0, 0, 1)

    # E: 体勢を立てなおして、また最初へ
    E = s.sec("E", "Cm | Cm | Fm/C | Cm | Ab | Bb | G7sus4 | G7")
    low.play(E, f"{riff} | {riff2} | F3e C3 Ab3 C3 G3 C3 F3 C3 | {riff2} | Ab2e Ab2 C3 Ab2 Eb3 Ab2 C3 Ab2 |"
                "Bb2e Bb2 D3 Bb2 F3 Bb2 D3 Bb2 | G2e G2 C3 G2 D3 G2 C3 G2 | G2e G2 B2 G2 D3 G2 F3 D3", dyn="f", gate=.7)
    bs.bass(E, "R R R R R R R R", "e", dyn="f", gate=.8)
    cb.bass(E, "R - - . R - . .", "e", dyn="mf")
    hrn.play(E, "G3h. C4q | Eb4h D4h | C4h Ab3h | G3h. rq | C4h. Eb4q | D4h F4h | G4h. F4q | D4h B3h", dyn="f")
    tpt.play(E, "rw | rh G4q C5q | Ab4h. G4e F4e | G4h. rq | rw | rh F4q Bb4q | C5h. D5q | B4h. rq", dyn="mf")
    osti.arp(E, "0 1 2 1 0 1 2 1 0 1 2 1 0 1 2 1", unit="s", lo="C4", hi="D5", dyn="mp", bars=(4, 8), gate=.5, accent=9)
    br.hits(E, "x.....x...x.....|....x.....x.x...", "s", 3, "G3", "G4", dyn="f", gate=.9)
    drums(E, (0, 4), "tom")
    drums(E, (4, 7))
    fill(E, 7)
    cy.hit(E, 0, "crash", "mf")
    cy.roll(E, "crash2", 6.5, 5.5, "ppp", "mf", rate=8)
    return s
