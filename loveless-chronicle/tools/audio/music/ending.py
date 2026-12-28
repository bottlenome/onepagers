"""LOVE CHRONICLE — 終章・スタッフロール。ループしない。

これまで何十回も黙ってきた所で、もう一度だけ全員が黙る。そのあとに、最後の一音(D5)が鳴る。
書かれたものは、在る。
"""
from lc.extra import Strikes
from lc.score import Song

from .theme import CHORDS, THEME


def build():
    s = Song("ending", "LOVE CHRONICLE", bpm=76, room="hall", lufs=-17.5, kbps=92, loop=False, wet=1.05)
    s.tail = 6.5
    pno = s.part("ピアノ", "piano", level=-18.5, pan=0, rev=.3, pedal=True, hum=8)
    lh = s.part("ピアノ伴奏", "piano", level=-24, pan=-.08, rev=.26, pedal=True, role="acc", hum=8)
    mb = s.part("オルゴール", "mbox", level=-21.5, pan=.16, rev=.46, hum=3)
    vln = s.part("ヴァイオリン", "slowstr", level=-17.5, pan=-.2, rev=.38, lead=100, swell=2.8)
    vn2 = s.part("ヴァイオリン重ね", "strings", level=-20, pan=-.3, rev=.42, layered=True, lead=40)
    vn8 = s.part("ヴァイオリン上", "strings", level=-25, pan=-.36, rev=.5, layered=True, lead=40)
    fl = s.part("フルート", "flute", level=-19.5, pan=.12, rev=.36, vib=9)
    ob = s.part("オーボエ", "oboe", level=-21.5, pan=-.14, rev=.34, vib=5)
    cl = s.part("クラリネット", "clarinet", level=-24, pan=.26, rev=.34, role="ctr")
    rec = s.part("縦笛", "recorder", level=-19.5, pan=.06, rev=.34, vib=10)
    sq = s.part("矩形波", "square", level=-24, pan=.1, rev=.34, lp=5000, hum=1, swell=0)
    vc = s.part("チェロ", "cello", level=-21.5, pan=.24, rev=.32, role="ctr", swell=3)
    hrn = s.part("ホルン", "horns", level=-21, pan=.28, rev=.42, role="ctr")
    tpt = s.part("トランペット", "trumpet", level=-21.5, pan=.14, rev=.4, lp=5500, role="ctr")
    tbn = s.part("トロンボーン", "trombone", level=-24.5, pan=.3, rev=.36, role="ctr", lp=4200)
    ch = s.part("合唱", "ahh", level=-23, pan=0, rev=.55, role="pad", lp=6000)
    chm = s.part("合唱の旋律", "ahh", level=-22, pan=.04, rev=.55, layered=True, lead=80)
    st = s.part("弦", "slowstr", level=-26, pan=.06, rev=.42, role="pad", rel=.65)
    hp = s.part("ハープ", "harp", level=-24.5, pan=-.4, rev=.42, role="acc")
    gt = s.part("ギター", "nylon", level=-23.5, pan=-.24, rev=.22, role="acc", pedal=True)
    cel = s.part("チェレスタ", "celesta", level=-26.5, pan=.38, rev=.5, role="acc")
    pz = s.part("ピチカート", "pizz", level=-25.5, pan=.1, rev=.3, role="acc")
    bs = s.part("低音", "cbass", level=-23.5, pan=.06, rev=.18, role="bass", rel=.8)
    tub = s.part("チューバ", "tuba", level=-27, pan=.06, rev=.2, role="bass", layered=True)
    tm = s.part("ティンパニ", "timp", level=-24, pan=.08, rev=.36, role="perc", evenness=.3)
    cy = s.part("シンバル", "orchkit", level=-28, pan=.05, rev=.4)
    bel = s.part("鐘", "chbell", level=-25, pan=-.16, rev=.55, role="perc", lp=6000)
    gl = s.part("鉄琴", "glock", level=-30, pan=.3, rev=.5, role="acc")
    sb = Strikes("sub", f=36.7, dur=2.2)
    s.layer("低い一撃", sb, level=-27, rev=.05)

    # ---- 白い頁 ----
    P = s.sec("白い頁", "Dadd9 | Dadd9 | Gadd9/D | A7sus4/D")
    mb.play(P, "rq A5q F#6h | rw | rq A5q G6h | F#6h E6h", dyn="p", shape=5)
    lh.play(P, "D2e A2 E3 A3h+e | rh D3e A3 D4q | D2e A2 G3 B3h+e | D2e A2 G3 D4 E4h", dyn="pp", shape=3)

    # ---- 主題を、ひとりで ----
    A = s.sec("主題", CHORDS)
    pno.play(A, THEME, dyn="mp", shape=9)
    lh.play(A, "D2e A2 F#3 A3 D4 A3 F#3 A2 | C#2e A2 E3 A3 C#4 A3 E3 A2 | B1e F#2 D3 F#3 A3 F#3 D3 F#2 |"
               "G2e D3 G3 B3 A2 E3 A3 E3 | D2e A2 F#3 A3 D4 A3 F#3 A2 | B1e F#2 D3 F#3 F#2 C#3 A3 C#3 |"
               "G2e D3 B3 D3 E2 B2 G3 B3 | [A1 E2 D3 G3]h rh", dyn="p", shape=5)
    st.pad(A, 3, "F#3", "C#5", dyn="p", bars=(4, 8))
    vc.play(A, "D3h F#3h | F#3h C#3h | D3h B2h | A2h rh", at=4, dyn="p")

    # ---- 弦が立ちあがる ----
    B = s.sec("B", "G | A/G | F#m7 | Bm | Em7 | F#7/A# | Bm7 E9/G# | A7sus4 A7")
    mB = ("p B4q. A4e B4q D5q | C#5q. B4e A4h | A4q. C#5e E5q C#5q | D5h. , F#5q |"
          "< G5q. F#5e E5q D5q | C#5q D5e E5e F#5h | mf F#5q. E5e D5q E5q | D5h C#5h")
    vln.play(B, mB, shape=6)
    vn2.play(B, mB, shape=6)
    pno.play(B, "rw | rh. A5q | rw | rq B5e A5 F#5h | rw | rh. C#6q | rw | rw", dyn="p", shape=2)
    vc.play(B, "D4h G3h | E3h. E3q | F#3h A3h | F#3q D3q F#3q B3q | B3h G3h | A#3h. C#4q | D4h B3h | G3h E3h", dyn="mp")
    hrn.play(B, "rw | rw | rw | rw | B3h D4h | C#4h A#3h | D4q F#4q E4q G#3q | A3h G3h", dyn="mp")
    lh.arp(B, "b 0 2 3 4 3 2 1", lo="D3", bass="E2", dyn="p")
    hp.arp(B, "0 1 2 3 4 5 6 7", unit="e", lo="E4", dyn="p")
    st.pad(B, 3, "B2", "A4", dyn="p")
    bs.play(B, "G2w | G2w | F#2w | B1h F#2h | E2h G2h | A#1w | B1h G#1h | A1h A1h", dyn="mp")

    # ---- 「また明日」と言って去った友が、ひと息だけ帰ってくる ----
    C = s.sec("また明日", "D | Bm7 | G | A7 | D/F# | Bm | G Em7 | A7sus4 A7", bpm=84)
    call = "A5e A5e B5e A5e F#5h | rq D5e E5e F#5q A5q"
    sq.play(C, call, dyn="mf", gate=.88, shape=2)
    fl.play(C, "B5e B5e C#6e B5e G5h | rq E5e F#5e G5q B5q | A5e A5e B5e A5e F#6h | E6q. D6e B5q F#5q |"
               "G5q. A5e B5q G5q | A5h. rq", at=2, dyn="mf", shape=5)
    ob.play(C, "G5e G5e A5e G5e D5h | rq C#5e D5e E5q G5q | F#5e F#5e G5e F#5e A5h | G5q. F#5e D5q D5q |"
               "B4q. D5e G5q E5q | D5h C#5q rq", at=2, dyn="mp", shape=4)
    cel.play(C, "rw | rw | B6e B6e C#7e B6e G6h | rw | A6e A6e B6e A6e F#7h | rw | rw | rw", dyn="p", shape=2)
    pz.arp(C, "b . 0 1 . 0 2 1", lo="A3", bass="E2", dyn="mp")
    hp.arp(C, "0 2 1 3 2 4 3 5", unit="e", lo="F#4", dyn="p")
    gt.arp(C, "b . 1 2 3 2 1 2", lo="A3", bass="E2", dyn="p")
    st.pad(C, 3, "F#3", "D5", dyn="p", bars=(2, 8))
    vc.play(C, "D4h B3h | C#4h E4h | F#4h D4h | D4h B3h | B3h G3h | D4h E4h", at=2, dyn="mp")
    hrn.play(C, "rw | rw | D4h F#4h | F#4h B3h | D4h E4h | G4h. G4q", at=2, dyn="p")
    bs.bass(C, "R - . 5 . . R .", "e", lo="E1", dyn="mp", bars=(0, 7))
    bs.play(C, "A1h A1h", at=7, dyn="mf")
    tm.roll(C, "A2", 7, 4, "pp", "f")
    cy.roll(C, "crash2", 7, 4, "ppp", "mf", rate=8)
    hp.play(C, "A3s C#4 E4 G4 A4 C#5 E5 G5 A5 C#6 E6 G6 A6e E6e", at=7, dyn="mp", shape=8)
    s.rit(C.beat(7), C.end, 72, back=74)

    # ---- 主題を、全員で ----
    D = s.sec("主題 全員", CHORDS)
    vln.play(D, THEME, dyn="ff", shape=8)
    vn2.play(D, THEME, dyn="ff", shape=8)
    vn8.play(D, THEME, dyn="f", oct=1, shape=8)
    chm.play(D, THEME, dyn="f", shape=6)
    pno.play(D, THEME, dyn="mf", oct=1, shape=8)
    tpt.play(D, "rw | rw | rw | rw | D4h A4h | F#4h F#4h | B4q D5q B4h | D5h rh", dyn="mf")
    hrn.play(D, "F#3q D4h. | C#4h. E4q | D4h. C#4q | B3h C#4q A3q | D4h F#4q E4q | D4h C#4q A3q | B3q D4q E4q G4q | D4h rh", dyn="f")
    tbn.play(D, "A3w | A3w | F#3h D4h | D4h C#4h | A3w | B3h A3h | D4h B3h | A3h rh", dyn="mp")
    vc.play(D, "D3h F#3h | E3h C#3h | D3h F#3h | G3h E3h | F#3h A3h | F#3h C#3h | D3h G3h | G3h rh", dyn="f")
    st.pad(D, 4, "D3", "D5", dyn="mp")
    ch.pad(D, 4, "A3", "F#5", dyn="mp")
    hp.arp(D, "0 1 2 3 4 5 6 7 6 5 4 3 2 1 0 1", lo="D4", unit="s", dyn="mp", bars=(0, 7))
    lh.arp(D, "b B O 1 2 3 2 1", lo="F#3", bass="E2", dyn="mf", bars=(0, 7))
    lh.play(D, "[A1 A2]h rh", at=7, dyn="mf")
    bs.play(D, "D2w | C#2w | B1w | G1h A1h | D2w | B1h F#1h | G1h E1h | A1h rh", dyn="f")
    tub.play(D, "D2w | C#2w | B1w | G1h A1h | D2w | B1h F#1h | G1h E1h | A1h rh", dyn="mf")
    tm.play(D, "D3h D3q A2q | A2h. rq | rh. F#2q | G2h A2h | D3h D3q A2q | rh F#2h | G2h rh | rw", dyn="mf")
    cy.hit(D, 0, "crash", "f")
    cy.hit(D, 4, "crash2", "mf")
    sb.at(D, 0, 0, .8)
    s.rit(D.beat(6), D.beat(7.5), 56, back=58)
    s.tempo(D.beat(8), 72)

    # ---- 手: 最後の一音 ----
    E = s.sec("手", "D | Gadd9/D | D | A/D | Bm7 | Gmaj7 | A7sus4 A7 | D")
    last = "D5w | rq D5q B5q. A5e | A5q. F#5e D5h | E5q. F#5e G5q E5q | F#5h D5q F#5q | B5h. A5q | G5q F#5q E5q. F#5e | D5h. rq"
    vln.play(E, last, dyn="f", shape=8)
    vn2.play(E, last, dyn="f", shape=8)
    vn8.play(E, last, dyn="mf", oct=1, shape=8)
    pno.play(E, "[D5 F#5 A5 D6]w | rw | rw | rw | rw | rw | rw | rw", dyn="f")
    chm.play(E, "D5w | rq D5q G5h | F#5h D5h | C#5h E5h | D5w | D5h F#5h | D5h C#5h | D5h. rq", dyn="f", shape=4)
    ch.pad(E, 4, "A3", "F#5", dyn="mf")
    tpt.play(E, "F#4q A4q D5h | rw | rw | rq E4q A4q C#5q | D5w | rw | rq D5q C#5q. C#5e | A4h. rq", dyn="f")
    hrn.play(E, "F#3q A3q D4q F#4q | G4h D4h | F#4q. E4e D4q A3q | C#4h E4h | D4h F#4h | G4h B3q D4q | E4h G4h | F#4h. rq", dyn="f")
    tbn.play(E, "D3h A3h | B3h G3h | A3w | A3w | F#3h A3h | B3h G3h | D4h C#4h | A3h. rq", dyn="mf")
    vc.play(E, "D3q F#3q A3q D4q | D4h B3h | A3h F#3h | E3h A3h | B3h F#3h | G3h B3h | A3h G3h | F#3h. rq", dyn="f")
    st.pad(E, 4, "D3", "D5", dyn="mf")
    hp.play(E, "D3s F#3 A3 D4 F#4 A4 D5 F#5 A5 D6 F#6 A6 D7e A6e", dyn="mf", shape=8)
    hp.arp(E, "0 1 2 3 4 5 6 7 6 5 4 3 2 1 0 1", lo="D4", unit="s", dyn="mp", bars=(1, 7))
    lh.arp(E, "b B O 1 2 3 2 1", lo="F#3", bass="D2", dyn="mf")
    bs.play(E, "D2w | D2w | D2w | D2w | B1w | G1w | A1h A1h | D2h. rq", dyn="f")
    tub.play(E, "D2w | D2w | D2w | D2w | B1w | G1w | A1h A1h | D2h. rq", dyn="mf")
    tm.play(E, "D3q. A2e D3h | rw | D3q. A2e D3h | rw | rw | G2h rh | A2h A2h | D3q A2q D3h", dyn="mf")
    tm.roll(E, "D3", 0.5, 2, "mf", "p")
    bel.play(E, "D5q A4q F#4q A4q | rw | D5q A4q F#4q A4q | rw | rw | rw | rw | D5h. rq", dyn="mf")
    gl.play(E, "D6q A6q F#6q D6q | rw | rw | rw | rw | rw | rw | rh A6q D7q", dyn="mp")
    cy.hit(E, 0, "crash", "f")
    cy.hit(E, 0, "crash2", "mf")
    cy.hit(E, 7, "crash2", "mp")
    sb.at(E, 0, 0, 1.1)
    s.rit(E.beat(7), E.end, 60, back=60)

    # ---- ただいま: 始まりの町の三拍子 ----
    F = s.sec("ただいま", "D | D/F# | G | A | Bm | F#m | Em7 | A7sus4 A7 .", meter=3, bpm=112)
    rec.play(F, "A4q F#5q. E5e | D5h A4q | B4q G5q. F#5e | E5h. | D5q F#5q. E5e | C#5h A4q | B4q E5q. D5e | D5q C#5h", dyn="mp", oct=1)
    cl.play(F, "F#4h. | F#4h A4q | G4h. | A4h C#5q | F#4h. | A4h F#4q | G4h B4q | G4h.", dyn="p")
    gt.arp(F, "b . 1+2+3 . 1+2+3 .", lo="A3", bass="E2", dyn="mp")
    pz.bass(F, "R . . | 5 . .", "q", lo="C2", dyn="mp")
    hp.arp(F, "0 1 2 3 4 5 | . . . . . .", lo="F#4", dyn="p")
    s.rit(F.beat(6), F.end, 84, back=64)

    # ---- おかえり: 主題の後ろ半分。空白だった所に、D5 がある ----
    G = s.sec("おかえり", "D | Bm F#m | G Em7 | A7sus4 D | Gadd9/D | D", meter=4, bpm=64)
    pno.play(G, "rq A4q F#5q. E5e | D5q E5e F#5e B5h | A5q G5q F#5q E5q | E5h D5h | rq D5q B5q. A5e | A5h. rq", dyn="mp", shape=8)
    lh.play(G, "D2e A2 F#3 A3 D4 A3 F#3 A2 | B1e F#2 D3 F#3 F#2 C#3 A3 C#3 | G2e D3 B3 D3 E2 B2 G3 B3 |"
               "A1e E2 D3 G3 D2 A2 F#3 A3 | D2e B2 G3 B3 D4 B3 G3 D3 | [D2 A2 F#3]w", dyn="p", shape=5)
    st.pad(G, 4, "F#3", "D5", dyn="p")
    mb.play(G, "rw | rw | rw | rh D6h | rw | rh F#6e A6 D7q", dyn="p", shape=3)
    vc.play(G, "D3h F#3h | F#3h C#3h | D3h G3h | G3h F#3h | G3h B3h | A3w", dyn="p")
    bs.play(G, "D2w | B1h F#1h | G1h E1h | A1h D2h | D2w | D2w", dyn="p")
    hp.play(G, "rw | rw | rw | rh D4e F#4 A4 D5 | rw | D3e A3 D4 F#4 A4 D5 F#5 A5", dyn="p")
    cel.play(G, "rw | rw | rw | rw | rh. D6e B6e | A6h rh", dyn="p")
    s.rit(G.beat(2.5), G.beat(3.5), 54, back=58)
    s.rit(G.beat(4.5), G.end, 46, back=46)
    return s
