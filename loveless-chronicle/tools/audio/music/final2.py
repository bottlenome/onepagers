"""シオン — 最終戦の後半。

悲しい決闘のワルツ。空白の主題の短調形がはじめから前に出る。十六小節目はまるごと無音。
守りたい人を忘れた騎士と、同じことをくり返してきた騎士が、同じ踊りの形で向かい合う。
"""
from lc.extra import Strikes
from lc.score import Song

THEME3 = ("rq A4h | F5h E5q | D5q C#5q D5q | A4h. | rq A4h | G5h F5q | E5q D5q E5q | F5h. |"
          "rq A4h | F5h E5q | D5q E5q F5q | Bb5h. | A5h G5q | F5h E5q | E5h. | rh.")
CH3 = "Dm | Dm/F | Dm/A | A/C# | Bbmaj7 | Gm/Bb | C | F | Dm | Dm/C | Bbmaj7 | F/A | Gm9 | C7/E | A7sus4 | N"


def build():
    s = Song("final2", "シオン", bpm=174, meter=3, room="hall", lufs=-17, kbps=104, wet=1.0, over=4.0, master=dict(comp=2.0))
    vln = s.part("ヴァイオリン", "slowstr", level=-17.5, pan=-.2, rev=.36, lead=95, swell=3)
    vn2 = s.part("ヴァイオリン重ね", "strings", level=-20, pan=-.3, rev=.36, layered=True)
    vcs = s.part("チェロ独唱", "cello", level=-18, pan=.16, rev=.32, swell=3.4)
    pno = s.part("ピアノ旋律", "piano", level=-18.5, pan=.05, rev=.28, pedal=True)
    fl = s.part("フルート", "flute", level=-19.5, pan=.14, rev=.36, vib=9)
    ob = s.part("オーボエ", "oboe", level=-20.5, pan=-.12, rev=.34, vib=5)
    hrn = s.part("ホルン", "horns", level=-20.5, pan=.26, rev=.36, role="ctr")
    tpt = s.part("トランペット", "trumpet", level=-20.5, pan=.14, rev=.34, lp=5500)
    ch = s.part("合唱", "ahh", level=-24, pan=0, rev=.5, role="pad", lp=5500)
    pw = s.part("ピアノ伴奏", "piano", level=-22.5, pan=-.1, rev=.22, role="acc", pedal=True)
    wz = s.part("弦のうらうち", "strings", level=-24.5, pan=.1, rev=.22, role="acc", rel=.3, lead=22)
    run = s.part("弦の走り", "strings", level=-22, pan=-.14, rev=.26, role="acc", rel=.25, lead=20, hum=3)
    hp = s.part("ハープ", "harp", level=-25.5, pan=-.4, rev=.36, role="acc")
    st = s.part("弦の和音", "slowstr", level=-26.5, pan=0, rev=.4, role="pad", rel=.6)
    vc = s.part("チェロ", "cello", level=-23, pan=.22, rev=.3, role="ctr", swell=3)
    bs = s.part("低音", "cbass", level=-22.5, pan=.04, rev=.14, role="bass", rel=.7)
    bp = s.part("低音のはじき", "pizz", level=-24, pan=.04, rev=.18, role="bass", layered=True)
    tk = s.part("太鼓", "taiko", level=-22.5, pan=-.05, rev=.28, role="perc")
    tm = s.part("ティンパニ", "timp", level=-24.5, pan=.1, rev=.3, role="perc", evenness=.3)
    cy = s.part("シンバル", "orchkit", level=-29, pan=.1, rev=.36)
    mb = s.part("オルゴール", "mbox", level=-22, pan=-.22, rev=.5, role="acc")
    sb = Strikes("sub", f=43, dur=1.2)
    s.layer("低い一撃", sb, level=-28, rev=.06)

    I = s.sec("前奏", "Dm | Dm/F | A7/C# | A7/C#")
    pw.arp(I, "b . 0+1+2 . 0+1+2 .", unit="e", lo="F3", bass="D2", dyn="mp")
    vc.play(I, "D3h. | F3h. | E3h. | G3h.", dyn="mf")
    bs.play(I, "D2h. | F1h. | E1h. | C#2h.", dyn="mf")
    run.arp(I, "0 1 2 1 0 1", unit="e", lo="F4", dyn="p", gate=.6)
    tk.grid(I, {"C2": "X.....|X...x."}, unit="e", dyn="mf")
    tm.roll(I, "A2", 2, 6, "pp", "f")

    s.loop_here()

    # A: 主題。チェロとピアノから
    A = s.sec("主題", CH3)
    vcs.play(A, THEME3, dyn="mf", oct=-1, shape=8)
    pno.play(A, THEME3, dyn="mp", shape=8)
    pw.arp(A, "b . 0+1+2 . 0+1+2 .", unit="e", lo="F3", bass="D2", dyn="p", bars=(0, 14))
    pw.play(A, "[A1 E2 D3 G3]h. | rh.", at=14, dyn="mp", strum=14)
    bs.bass(A, "R - -", "q", dyn="mp", bars=(0, 15), gate=.96)
    st.pad(A, 3, "A3", "D5", dyn="p", bars=(8, 15))
    hp.arp(A, "0 1 2 3 4 5", unit="e", lo="D5", dyn="p", bars=(8, 14))
    hrn.play(A, "D4h. | C4h E4q | D4h. | C4h. | Bb3h D4q | C4h. | D4h. | rh.", at=8, dyn="p")
    tk.grid(A, {"C2": "X.....|....o."}, unit="e", dyn="mp", bars=(0, 14))

    # B: リラの声。変ロ長調から光がさすが、また短調へ引き戻される
    B = s.sec("B リラ", "Bb | C/Bb | Am7 | Dm | Gm7 | C7 | Fmaj7 | F/A |"
                       "Bb | C | F/A | Bb | Gm7 | Em7b5 | A7sus4 | A7")
    fl.play(B, "D5h F5q | E5h. | C5h E5q | D5h. | Bb4h D5q | C5q Bb4q C5q | A4h C5q | A4h. |"
               "D5h F5q | G5h E5q | A5h F5q | D6h. | Bb5h A5q | G5h F5q | E5h D5q | C#5h.", dyn="mf", shape=8)
    ob.play(B, "Bb4h D5q | C5h. | A4h C5q | A4h. | G4h Bb4q | G4h. | F4h A4q | F4h. |"
               "Bb4h D5q | E5h C5q | F5h C5q | F5h. | D5h C5q | Bb4h Bb4q | A4h. | G4h.", dyn="p", shape=4)
    mb.arp(B, "0 1 2 3 2 1", unit="e", lo="F5", dyn="p")
    hp.arp(B, "b 0 1 2 1 0", unit="e", lo="A3", bass="D2", dyn="mp")
    st.pad(B, 3, "F3", "C5", dyn="p")
    vc.play(B, "D4h. | C4h. | C4h A3q | F3h A3q | D4h. | E4h C4q | A3h. | C4h F3q |"
               "F3h Bb3q | C4h G3q | A3h C4q | Bb3h D4q | D4h Bb3q | Bb3h D4q | D4h. | E4h.", dyn="mp")
    bs.bass(B, "R - - | R - 5", "q", dyn="mp", gate=.96)
    tk.grid(B, {"C2": "x.....|......"}, unit="e", dyn="mp", bars=(8, 16))
    tm.roll(B, "A2", 14, 6, "pp", "f")
    cy.roll(B, "crash2", 14, 6, "ppp", "mf", rate=6)

    # C: 剣。三拍子の中で足が速くなる
    C = s.sec("C 剣", "Dm | % | C | % | Bbmaj7 | % | A7 | % | Gm | % | Dm/F | % | Em7b5 | % | A7sus4 | A7")
    hrn.play(C, "A3q D4q F4q | A4h. | G4q. F4e E4q | G4h. | F4q. E4e D4q | F4h. | E4q. D4e C#4q | E4h. |"
                "D4q G4q Bb4q | D5h. | C5q. Bb4e A4q | F4h. | G4q Bb4q D5q | E5h. | D5h. | C#5h.", dyn="f")
    tpt.play(C, "rh. | rh. | rh. | rh. | rh. | rh. | rh. | rh. |"
                "D5q G5q Bb5q | A5h G5q | F5q. E5e D5q | F5h A5q | G5q. F5e E5q | G5h. | E5h D5q | C#5h E5q", dyn="f")
    run.play(C, "D5e E5 F5 E5 F5 A5 | D6e A5 F5 E5 F5 D5 | C5e D5 E5 D5 E5 G5 | C6e G5 E5 D5 E5 C5 |"
                "Bb4e C5 D5 C5 D5 F5 | A5e F5 D5 C5 D5 Bb4 | A4e B4 C#5 B4 C#5 E5 | A5e G5 E5 C#5 E5 G5 |"
                "G4e Bb4 D5 G5 D5 Bb4 | Bb4e D5 G5 Bb5 G5 D5 | A4e D5 F5 A5 F5 D5 | F5e A5 D6 A5 F5 D5 |"
                "E5e G5 Bb5 G5 E5 Bb4 | D5e E5 G5 Bb5 D6 Bb5 | A5e G5 E5 D5 E5 G5 | A5e G5 E5 C#5 B4 C#5", dyn="mp", gate=.8, shape=5)
    pw.arp(C, "b O 0+1+2 O 0+1+2 O", unit="e", lo="F3", bass="D2", dyn="mf")
    wz.hits(C, "..x.x.", "e", 3, "F3", "F4", dyn="mf", gate=.5)
    bs.bass(C, "R - 5", "q", dyn="f", gate=.8)
    bp.bass(C, "R 5 8 5 R 5", "e", dyn="mf", lo="D2")
    ch.pad(C, 4, "A3", "F5", dyn="mp", bars=(8, 16))
    tk.grid(C, {"C2": "X...x.|X..x.x", "G2": "..x..x|..x.x."}, unit="e", dyn="mf")
    tm.play(C, "D3q rq rq | D3q rq A2q | C3q rq rq | C3q rq G2q | Bb2q rq rq | Bb2q rq F2q | A2q rq rq | A2q A2q A2q |"
               "G2q rq rq | G2q rq D3q | F2q rq rq | A2q rq D3q | E3q rq rq | E3q rq Bb2q | A2q A2q A2q | A2e A2 A2 A2 A2 A2", dyn="mf")
    cy.hit(C, 0, "crash", "mf")
    cy.hit(C, 8, "crash2", "mf")
    sb.at(C, 0, 0, 1)
    sb.at(C, 8, 0, .9)

    # A': 弦の全員で主題。ここでも、最後の一小節は鳴らない
    D = s.sec("主題'", CH3)
    vln.play(D, THEME3, dyn="ff", shape=8)
    vn2.play(D, THEME3, dyn="ff", shape=8)
    vcs.play(D, THEME3, dyn="f", oct=-1, shape=8)
    tpt.play(D, "rh. | rh. | rh. | rh. | rh. | rh. | rh. | rh. |" + "|".join(THEME3.split("|")[8:]), dyn="mf")
    fl.play(D, "A5h. | D6h C6q | A5h. | E5h G5q | F5h A5q | Bb5h A5q | G5h C6q | A5h. | F5h A5q | D6h C6q | Bb5h A5q | D6h. | Bb5h D6q | C6h Bb5q | A5h. | rh.",
            dyn="mf", shape=4)
    hrn.play(D, "D4h F4q | A4h. | G4h E4q | E4h C#4q | D4h F4q | D4h. | C4h G4q | F4h A4q | A4h F4q | D4h E4q | F4h D4q | C4h F4q | D4h Bb3q | C4h G4q | D4h. | rh.",
             dyn="f")
    pw.arp(D, "b O 0+1+2 O 0+1+2 O", unit="e", lo="F3", bass="D2", dyn="mf", bars=(0, 14))
    pw.play(D, "[A1 E2 D3 G3]h. | rh.", at=14, dyn="f", strum=10)
    run.arp(D, "0 1 2 3 2 1", unit="e", lo="A4", dyn="mp", bars=(0, 14), gate=.7)
    wz.hits(D, "..x.x.", "e", 3, "F3", "F4", dyn="mf", gate=.5, bars=(0, 14))
    ch.pad(D, 4, "A3", "F5", dyn="mf", bars=(0, 15))
    st.pad(D, 3, "F3", "D5", dyn="mp", bars=(0, 15))
    bs.bass(D, "R - 5", "q", dyn="f", gate=.8, bars=(0, 14))
    bs.play(D, "A1h. | rh.", at=14, dyn="f")
    bp.bass(D, "R . 5 . 5 .", "e", dyn="mf", lo="D2", bars=(0, 14))
    tk.grid(D, {"C2": "X...x.|X..x.x", "G2": "..x..x|..x.x."}, unit="e", dyn="f", bars=(0, 14))
    tk.hit(D, 14, "C2", "f")
    tm.play(D, "D3q rq A2q | A2q rq rq | C#3q rq A2q | A2q rq rq | Bb2q rq F2q | Bb2q rq rq | C3q rq G2q | F2q rq C3q |"
               "D3q rq A2q | C3q rq rq | Bb2q rq F2q | A2q rq rq | G2q rq D3q | E3q rq C3q | A2h. | rh.", dyn="f")
    cy.hit(D, 0, "crash", "f")
    cy.hit(D, 8, "crash2", "f")
    sb.at(D, 0, 0, 1.1)
    sb.at(D, 8, 0, .9)
    sb.at(D, 14, 0, 1.1)

    # 残響: 踊りの輪が小さくなり、最初の構えに戻る
    E = s.sec("間", "Bbmaj7 | % | Gm9 | % | Dm/F | % | A7sus4 | A7")
    pno.play(E, "D5h. | rq C5q A4q | A4h. | rq Bb4q D5q | D5h. | rq C5q A4q | G4h. | G4h.", dyn="mp", shape=6)
    mb.play(E, "rh. | A5q. G5e F5q | rh. | A5q. G5e D5q | rh. | A5q. G5e F5q | rh. | E5q. C#5e A4q", dyn="p")
    pw.arp(E, "b 0 1 2 1 0", unit="e", lo="F3", bass="D2", dyn="p")
    st.pad(E, 3, "F3", "C5", dyn="p")
    vc.play(E, "F3h. | D3h. | Bb3h. | G3h. | A3h. | F3h. | D3h. | C#3h.", dyn="p")
    bs.bass(E, "R - -", "q", dyn="p", gate=.96)
    tk.grid(E, {"C2": "x.....|......"}, unit="e", dyn="p")
    return s
