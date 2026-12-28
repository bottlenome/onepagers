"""理由をなくしたもの — ボス戦。

八分の十二の重い足どり。敵は悪ではなく、理由を失っただけ。だから中ほどで、怒りの下から悲しい歌が出てくる。
"""
from lc.extra import Strikes
from lc.score import Song

# 1小節 = 四分音符6つぶん(八分の十二)。付点四分が拍になる


def build():
    s = Song("boss", "理由をなくしたもの", bpm=204, meter=6, room="hall", lufs=-16.5, kbps=104, wet=1.05, master=dict(comp=2.3))
    hrn = s.part("ホルン", "horns", level=-18, pan=-.18, rev=.32)
    tbn = s.part("トロンボーン", "trombone", level=-20.5, pan=.24, rev=.28, lp=4800)
    vln = s.part("ヴァイオリン", "strings", level=-17.5, pan=-.24, rev=.34)
    vn2 = s.part("ヴァイオリン重ね", "slowstr", level=-22, pan=-.34, rev=.4, layered=True, lead=95)
    tpt = s.part("トランペット", "trumpet", level=-20.5, pan=.12, rev=.32, lp=6000)
    chm = s.part("合唱の旋律", "ahh", level=-20, pan=.06, rev=.46, lead=80)
    ch = s.part("合唱", "ahh", level=-24, pan=0, rev=.5, role="pad", lp=5500)
    riff = s.part("低弦のうねり", "cello", level=-20, pan=.16, rev=.12, role="acc", rel=.6, lead=24, hum=3)
    rf2 = s.part("うねりの重ね", "strings", level=-23, pan=-.1, rev=.14, role="acc", rel=.22, lead=20, hum=3, layered=True)
    osti = s.part("弦の刻み", "strings", level=-24.5, pan=.26, rev=.18, role="acc", rel=.2, lead=20, hum=3)
    pno = s.part("低いピアノ", "piano", level=-24, pan=-.12, rev=.14, role="acc", hum=3)
    st = s.part("弦の和音", "slowstr", level=-27, pan=0, rev=.36, role="pad", rel=.5)
    vc = s.part("チェロ", "cello", level=-23, pan=.22, rev=.3, role="ctr", swell=3)
    bs = s.part("低音", "cbass", level=-21.5, pan=0, rev=.1, role="bass", rel=.6)
    tub = s.part("チューバ", "tuba", level=-23.5, pan=.05, rev=.14, role="bass", layered=True)
    tk = s.part("大太鼓", "taiko", level=-19, pan=-.05, rev=.24, role="perc", comp=2)
    kit = s.part("太鼓一式", "power", level=-23.5, pan=0, rev=.14, hum=2, comp=2)
    cy = s.part("シンバル", "orchkit", level=-28, pan=.12, rev=.28)
    bel = s.part("鐘", "chbell", level=-27, pan=-.3, rev=.5, role="perc", lp=4500)
    sb = Strikes("sub", f=40, dur=1.4)
    s.layer("低い一撃", sb, level=-26, rev=.06)

    # うねり: 3+3+3+3 の中に 2 がまじって、つんのめる
    R = {"Fm": "F2e F2 F2 Ab2q F2e Bb2q Ab2e G2q E2e", "Db": "Db3e Db3 Db3 F3q Db3e Ab3q F3e Eb3q C3e",
         "Eb": "Eb3e Eb3 Eb3 G3q Eb3e Bb3q G3e F3q D3e", "C": "C3e C3 C3 E3q C3e G3q E3e Db3q Bb2e",
         "Gb": "Gb2e Gb2 Gb2 Bb2q Gb2e Db3q Bb2e Ab2q F2e", "Bbm": "Bb2e Bb2 Bb2 Db3q Bb2e F3q Db3e C3q A2e",
         "Gm7b5": "G2e G2 G2 Bb2q G2e Db3q Bb2e F2q Db3e", "Ab": "Ab2e Ab2 Ab2 C3q Ab2e Eb3q C3e Bb2q G2e"}

    def wave(sec, keys, at=0, dyn="f"):
        t = " | ".join(R[k] for k in keys.split())
        riff.play(sec, t, at=at, dyn=dyn, gate=.72, shape=2)
        rf2.play(sec, t, at=at, dyn=dyn, gate=.6, shape=2)
        pno.play(sec, t, at=at, dyn=dyn, oct=-1, gate=.8, shape=2)

    def drums(sec, bars=None, kind="full"):
        if kind == "full":
            tk.grid(sec, {"C2": "X..x..x..x.x|X..x..X..xxx", "G2": "..o..o..x..o|..o..x..o..."}, unit="e", dyn="f", bars=bars)
            kit.grid(sec, {"bd": "X..x.xX..x..|X..x.xX.x..x", "sn": "...X..g..X.g|...X.gg..X.x", "hh": "xooxooxooxoo"}, unit="e", dyn="mf", bars=bars)
        elif kind == "half":
            tk.grid(sec, {"C2": "X.....o....."}, unit="e", dyn="f", bars=bars)
            kit.grid(sec, {"bd": "X.........x.", "sn": "......X.....", "ride": "x..o..x..o.."}, unit="e", dyn="mp", bars=bars)
        else:
            tk.grid(sec, {"C2": "X.x.x.X.x.x.|X.x.x.X.xxxx", "G2": ".o.o.o.o.o.o"}, unit="e", dyn="f", bars=bars)
            kit.grid(sec, {"bd": "X.x.x.X.x.x.", "t5": "x.x.x.x.x.x."}, unit="e", dyn="mf", bars=bars)

    I = s.sec("前奏", "Fm | C")
    wave(I, "Fm C")
    bs.play(I, "F1h. F1h. | C2h. C2h.", dyn="f")
    tk.grid(I, {"C2": "X.....x..x.x"}, unit="e", dyn="f")
    ch.pad(I, 4, "Ab3", "F5", dyn="mf")
    sb.at(I, 0, 0, 1)
    sb.at(I, 1, 0, 1)
    cy.hit(I, 0, "crash", "f")
    bel.hit(I, 0, "F4", "mf", d=4)

    s.loop_here()

    A = s.sec("A", "Fm | Db | Eb | C | Fm | Db | Gm7b5 | C7b9")
    melA = ("C4q. F4q. Ab4q. G4q F4e | Ab4q. F4q. Db4h. | Bb3q. Eb4q. G4q. F4q Eb4e | E4h. C4h. |"
            "C4q. F4q. Ab4q. Bb4q C5e | Db5h. C5q Bb4e Ab4q. | G4q. Bb4q. Db5q. C5q Bb4e | C5h. E4q. G4q.")
    hrn.play(A, melA, dyn="f")
    tbn.play(A, melA, dyn="f", oct=-1)
    wave(A, "Fm Db Eb C Fm Db Gm7b5 C")
    bs.bass(A, "R - . R - . R - . 5 - .", "e", dyn="f")
    tub.bass(A, "R - - - - - R - - - - .", "e", dyn="mf", lo="D1")
    osti.arp(A, "0 1 2 0 1 2 1 2 0 1 2 1", unit="e", lo="C5", dyn="mp", bars=(4, 8), gate=.5)
    ch.pad(A, 4, "Ab3", "F5", dyn="mp", bars=(4, 8))
    drums(A)
    cy.hit(A, 0, "crash", "f")
    sb.at(A, 0, 0, 1)
    sb.at(A, 4, 0, .8)

    # B: 怒りの下の歌。六度をのばした手が、どこにも届かない
    B = s.sec("B 歌", "Db | Ab/C | Bbm7 | Fm | Db | Eb | Bbm7 | C7sus4 C7")
    melB = ("Ab4q. F5h. Eb5q Db5e | Eb5q. C5q. Ab4h. | Bb4q. Ab5h. G5q F5e | C5h. Ab4h. |"
            "F5q. Ab5h. G5q Ab5e | Bb5q. G5q. Eb5h. | Db5q. F5q. Ab5q. F5q. | F5h. E5h.")
    vln.play(B, melB, dyn="mf", shape=8)
    vn2.play(B, melB, dyn="mf", shape=8)
    chm.play(B, melB, dyn="p", shape=5, at=0)
    vc.play(B, "F3h. Ab3h. | Eb3h. C4h. | Db4h. Bb3h. | Ab3h. F3h. | Ab3h. Db4h. | G3h. Bb3h. | F3h. Db4h. | Bb3h. Bb3h.", dyn="mf")
    st.pad(B, 4, "Ab3", "Eb5", dyn="p")
    pno.arp(B, "b 0 1 2 3 2 4 3 2 3 2 1", unit="e", lo="Ab3", bass="Ab2", dyn="mf")
    bs.bass(B, "R - - - - - 5 - - - - -", "e", dyn="mf")
    drums(B, kind="half")
    bel.hit(B, 0, "Db4", "p", d=4)
    bel.hit(B, 4, "Db4", "p", d=4)
    cy.roll(B, "crash2", 7, 6, "ppp", "mf", rate=6)

    # C: ふたたび牙。二つずつの金管が三つの拍に割り込む
    C = s.sec("C", "Fm | Gb/F | Fm | Gb/F | Ab | Bbm | Gm7b5 | C7")
    wave(C, "Fm Gb Fm Gb Ab Bbm Gm7b5 C")
    tpt.play(C, "C5q' C5q' Db5q' C5q' Ab4q' F4q' | Gb4q' Bb4q' Db5q' Bb4q' Gb4h | C5q' C5q' Db5q' C5q' Eb5q' C5q' |"
                "Db5q' Bb4q' Gb4q' Bb4q' Db5h | C5q. Eb5q. Ab5h. | F5q. Db5q. Bb4h. | Db5q' Bb4q' Db5q' G5q' F5q' Db5q' | E5h. C5h.", dyn="f")
    tbn.play(C, "Ab3q' Ab3q' Bb3q' Ab3q' F3q' C3q' | Db3q' Gb3q' Bb3q' Gb3q' Db3h | Ab3q' Ab3q' Bb3q' Ab3q' C4q' Ab3q' |"
                "Bb3q' Gb3q' Db3q' Gb3q' Bb3h | Eb3q. Ab3q. C4h. | Db4q. Bb3q. F3h. | Bb3q' G3q' Bb3q' Db4q' Bb3q' G3q' | G3h. E3h.", dyn="f")
    hrn.play(C, "rq rq rq rq rq rq | rh. Bb3h. | rq rq rq rq rq rq | rh. Db4h. | Ab3h. Eb4h. | F4h. Db4h. | Db4h. G4h. | G4h. Bb4h.", dyn="f")
    osti.arp(C, "0 1 2 1 2 0 1 2 1 0 2 1", unit="e", lo="C5", dyn="mp", gate=.5)
    bs.bass(C, "R - . R - . R - . R - .", "e", dyn="f")
    tub.bass(C, "R - - - - - R - - - - .", "e", dyn="f", lo="D1")
    ch.pad(C, 4, "Ab3", "F5", dyn="mf", bars=(4, 8))
    drums(C, kind="tom")
    cy.hit(C, 0, "crash", "f")
    for b in range(8):
        sb.at(C, b, 0, .7)
    cy.roll(C, "crash2", 7, 6, "pp", "f", rate=6)

    # D: うねりと歌が同時に鳴る
    D = s.sec("B'", "Db | Ab/C | Bbm7 | Fm | Db | Eb | Bbm7 | C7sus4 C7")
    vln.play(D, melB, dyn="ff", shape=8)
    vn2.play(D, melB, dyn="f", shape=8)
    chm.play(D, melB, dyn="f", shape=5)
    tpt.play(D, "rh. rh. | C5h. Eb5h. | F5h. Db5h. | F5h. C5h. | Ab4h. Db5h. | Eb5h. G5h. | F5h. Db5h. | Bb4h. C5h.", dyn="mf")
    hrn.play(D, "F4h. Ab4h. | C4h. Eb4h. | Db4h. F4h. | Ab4h. C4h. | Db4h. F4h. | G4h. Bb4h. | F4h. Db4h. | G4h. G4h.", dyn="f")
    tbn.play(D, "Ab3h. F3h. | Eb3h. Ab3h. | F3h. Bb3h. | C4h. Ab3h. | F3h. Ab3h. | Bb3h. Eb3h. | Db4h. Bb3h. | C4h. Bb3h.", dyn="mf")
    riff.arp(D, "b b b O . b B . O b . b", unit="e", lo="Ab3", bass="C3", dyn="f", gate=.72)
    rf2.arp(D, "b b b O . b B . O b . b", unit="e", lo="Ab3", bass="C3", dyn="f", gate=.6)
    pno.arp(D, "b 0 1 2 3 2 4 3 2 3 2 1", unit="e", lo="Ab3", bass="Ab2", dyn="f")
    ch.pad(D, 4, "Ab3", "Eb5", dyn="mf")
    bs.bass(D, "R - . R - . 5 - . R - .", "e", dyn="f")
    tub.bass(D, "R - - - - - 5 - - - - .", "e", dyn="mf", lo="D1")
    drums(D)
    cy.hit(D, 0, "crash", "f")
    cy.hit(D, 4, "crash2", "f")
    sb.at(D, 0, 0, 1)
    sb.at(D, 4, 0, .9)

    # E: うねりだけが残り、名を呼ぶような二音が遠くでくり返す
    E = s.sec("E", "Fm | Db | Bbm6 | C7sus4 C7 | Fm | Db | Gm7b5 | C7")
    wave(E, "Fm Db Bbm C", dyn="mp")
    wave(E, "Fm Db Gm7b5 C", at=4, dyn="mf")
    chm.play(E, "rh. C5q. Ab4q. | rh. Ab4q. F4q. | rh. G4q. Db4q. | rh. E4h. | rh. C5q. Ab4q. | rh. Db5q. Ab4q. | rh. Db5q. Bb4q. | C5h. E5h.",
             dyn="p", shape=2)
    st.pad(E, 3, "Ab3", "C5", dyn="mp")
    bs.bass(E, "R - - - - - R - - - - .", "e", dyn="mf")
    hrn.play(E, "rh. rh. | rh. rh. | rh. rh. | rh. rh. | F3h. Ab3h. | Db4h. Ab3h. | G3h. Db4h. | E4h. G4h.", dyn="mf")
    tk.grid(E, {"C2": "X.....x....."}, unit="e", dyn="f", bars=(0, 4))
    drums(E, (4, 8), "tom")
    cy.roll(E, "crash2", 7, 6, "pp", "f", rate=6)
    bel.hit(E, 0, "F4", "p", d=4)
    bel.hit(E, 2, "Bb3", "p", d=4)
    return s
