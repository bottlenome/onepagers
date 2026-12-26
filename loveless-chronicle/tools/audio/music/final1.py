"""魔神 — 最終戦の前半。

八分の七。合唱が一拍足りないまま唱えつづける。まん中で一度だけ四拍子になり、
リラの顔を見て手が止まる瞬間だけ、空白の主題がほころびのように見える。
"""
from lc.extra import Strikes
from lc.score import Song


def build():
    s = Song("final1", "魔神", bpm=152, meter=3.5, room="church", lufs=-16.5, kbps=104, wet=1.0, master=dict(comp=2.2), over=4.4)
    chm = s.part("合唱の旋律", "ahh", level=-17.5, pan=-.04, rev=.44, lead=75)
    ch = s.part("合唱", "ahh", level=-22.5, pan=.06, rev=.46, role="pad", lp=6000)
    chl = s.part("男声", "ooh", level=-23, pan=0, rev=.4, role="ctr", lp=2400)
    tpt = s.part("トランペット", "trumpet", level=-20, pan=.16, rev=.3, lp=6000)
    hrn = s.part("ホルン", "horns", level=-19.5, pan=-.22, rev=.32)
    tbn = s.part("トロンボーン", "trombone", level=-20.5, pan=.26, rev=.28, role="ctr", lp=4800)
    vln = s.part("ヴァイオリン", "strings", level=-19.5, pan=-.26, rev=.32)
    osti = s.part("弦の刻み", "strings", level=-22.5, pan=.18, rev=.14, role="acc", rel=.2, lead=20, hum=3)
    low = s.part("低弦の刻み", "cello", level=-21, pan=.12, rev=.12, role="acc", rel=.6, lead=24, hum=3)
    pno = s.part("低いピアノ", "piano", level=-23.5, pan=-.1, rev=.12, role="acc", hum=3)
    org = s.part("オルガン", "organ", level=-26, pan=0, rev=.4, role="pad", lp=4500)
    st = s.part("弦の和音", "slowstr", level=-26, pan=0, rev=.4, role="pad", rel=.5)
    mb = s.part("オルゴール", "mbox", level=-21, pan=.2, rev=.5)
    bs = s.part("低音", "cbass", level=-21.5, pan=0, rev=.08, role="bass", rel=.6)
    tub = s.part("チューバ", "tuba", level=-23.5, pan=.05, rev=.12, role="bass", layered=True)
    tk = s.part("大太鼓", "taiko", level=-19.5, pan=-.05, rev=.2, role="perc", comp=2)
    tm = s.part("ティンパニ", "timp", level=-24, pan=.1, rev=.24, role="perc", evenness=.3)
    kit = s.part("金物", "orchkit", level=-26.5, pan=.1, rev=.26)
    bel = s.part("鐘", "chbell", level=-26.5, pan=-.3, rev=.5, role="perc", lp=4500)
    sb = Strikes("sub", f=41, dur=1.3)
    s.layer("低い一撃", sb, level=-27, rev=.06)

    def engine(sec, bars=None, dyn="mf", drums="full"):
        low.arp(sec, "b b O b B b b", unit="e", lo="E3", bass="B2", dyn=dyn, bars=bars, gate=.65, accent=9)
        pno.arp(sec, "b . b . b . .", unit="e", lo="E3", bass="B1", dyn=dyn, bars=bars, gate=.9)
        osti.arp(sec, "0 1 2 1 0 2 1", unit="e", lo="C#4", dyn=dyn, bars=bars, gate=.5, accent=9)
        bs.bass(sec, "R . R . R - .", "e", dyn="f", bars=bars)
        tub.bass(sec, "R - R - R - .", "e", dyn="mf", bars=bars, lo="D1")
        if drums == "full":
            tk.grid(sec, {"C2": "X.x.X..|X.x.X.x", "G2": "...o..x|.o.o..x"}, unit="e", dyn="f", bars=bars)
            kit.grid(sec, {"sn": "..x.x.x|..x.xxx"}, unit="e", dyn="mp", bars=bars)
        elif drums == "low":
            tk.grid(sec, {"C2": "X...x.."}, unit="e", dyn="f", bars=bars)

    I = s.sec("前奏", "C#m | C#m | A/C# | G#7/C#")
    engine(I, dyn="mp", drums="low")
    bel.hit(I, 0, "C#4", "mf", d=3)
    sb.at(I, 0, 0, 1)
    ch.pad(I, 3, "G#3", "E5", dyn="p", bars=(2, 4))

    s.loop_here()

    # A: 唱える声
    chA = "C#m | A | C#m | F#m | D | F#m/C# | G#7sus4 | G#7"
    A = s.sec("A", chA)
    melA = ("G#4q C#5q E5q. | E5q C#5q A4q. | G#4q C#5q G#5q. | F#5q E5q C#5q. | A4q D5q F#5q. | A5q F#5q C#5q. |"
            "C#5q G#4h+e | D#5q B#4h+e")
    chm.play(A, melA, dyn="f", shape=6)
    ch.pad(A, 3, "G#3", "E5", dyn="p")
    chl.play(A, "C#3q C#3h+e | A3q A3h+e | G#3q G#3h+e | F#3q F#3h+e | F#3q F#3h+e | F#3q A3h+e | G#3q C#4h+e | G#3q F#3h+e", dyn="mf", shape=2)
    engine(A)
    tm.play(A, "C#3q C#3q C#3q. | A2q A2q A2q. | C#3q C#3q C#3q. | F#2q F#2q F#2q. | D3q D3q D3q. | C#3q C#3q C#3q. | G#2q G#2q G#2q. | G#2q G#2q G#2q.",
            dyn="mf")
    kit.hit(A, 0, "crash", "f")
    sb.at(A, 0, 0, 1)

    A2 = s.sec("A2", "C#m | A | C#m | F#m | D | B7/D# | E | G#7")
    melA2 = ("G#4q C#5q E5q. | E5q C#5q A4q. | G#4q C#5q G#5q. | A5q G#5q F#5q. | F#5q A5q D5q. | D#5q F#5q A5q. |"
             "G#5q E5h+e | F#5q D#5h+e")
    chm.play(A2, melA2, dyn="f", shape=6)
    tpt.play(A2, melA2, dyn="mf", shape=6)
    vln.play(A2, "E5q G#5q C#6q. | C#6q A5q E5q. | E5q G#5q C#6q. | C#6q A5q F#5q. | A5q D6q A5q. | A5q B5q D#6q. | B5q G#5h+e | D#5q B#5h+e", dyn="f")
    tbn.play(A2, "C#4q G#3h+e | C#4q E4h+e | C#4q E4h+e | C#4q A3h+e | A3q F#3h+e | A3q B3h+e | B3q G#3h+e | B#3q D#4h+e", dyn="f")
    ch.pad(A2, 4, "G#3", "G#5", dyn="mf")
    engine(A2, dyn="f")
    tm.play(A2, "C#3q C#3q C#3q. | A2q A2q A2q. | C#3q C#3q C#3q. | F#2q F#2q F#2q. | D3q D3q D3q. | D#3q D#3q D#3q. | E3q B2q E3q. | G#2q G#2q G#2q.",
            dyn="f")
    kit.hit(A2, 0, "crash2", "f")
    sb.at(A2, 0, 0, 1)

    # B: 金管が半音で迫る
    B = s.sec("B", "C#m | D/C# | C#m | D/C# | Em | F#m | G#dim7 | G#7 | C#m | D/C# | Em | G | A | B | G#7sus4 | G#7")
    hrn.play(B, "C#4h E4q. | D4q F#4h+e | C#4h G#4q. | F#4q D4h+e | E4h G4q. | F#4q A4h+e | G#4q B4h+e | G#4q F#4h+e |"
                "C#4h E4q. | D4q F#4h+e | G4h B4q. | B4q D5h+e | C#5q E5h+e | D#5q F#5h+e | C#5q G#4h+e | B#4q D#5h+e", dyn="f")
    tbn.play(B, "G#3h C#4q. | A3q D4h+e | G#3h C#4q. | D4q A3h+e | B3h E4q. | C#4q F#3h+e | B3q D4h+e | D#4q B#3h+e |"
                "G#3h C#4q. | A3q D4h+e | B3h E4q. | D4q G3h+e | A3q C#4h+e | B3q D#4h+e | G#3q C#4h+e | D#4q G#3h+e", dyn="f")
    tpt.play(B, "rq rh+e | rq rh+e | rq rh+e | rq rh+e | rq rh+e | rq rh+e | rq rh+e | rq rh+e |"
                "G#4q' C#5q' E5q. | F#5q' D5q' A4q. | B4q' E5q' G5q. | G5q' D5q' B4q. | E5q' A5h+e | F#5q' B5h+e | C#5q' G#5h+e | F#5q D#5h+e", dyn="f")
    vln.arp(B, "0 1 2 3 2 1 0 1 2 3 2 1 0 1", unit="s", lo="C#5", dyn="mp", gate=.6, bars=(8, 16))
    engine(B, dyn="f")
    st.pad(B, 3, "G#3", "E5", dyn="mp", bars=(8, 16))
    for b in (0, 2, 4, 6, 8, 10, 12, 14):
        sb.at(B, b, 0, .8)
    kit.hit(B, 0, "crash", "f")
    kit.hit(B, 8, "crash2", "f")
    kit.roll(B, "sn", 14, 7, "pp", "f", rate=8)

    # ほころび: 四拍子。手が止まる
    C = s.sec("ほころび", "Amaj7 | E/G# | F#m7 | D E | C#m7 | D6", meter=4)
    mb.play(C, "rq E4q C#5q. B4e | A4q G#4e A4e E4h | rq E4q D5q. C#5e | B4q A4e B4e B4h | rq E4q C#5q. B4e | A4q B4e C#5e F#5h",
            dyn="mf", oct=1, shape=6)
    vln.play(C, "rw | rh E5h | F#5w | F#5h E5h | G#5w | F#5w", dyn="p", shape=3)
    st.pad(C, 4, "E3", "E5", dyn="mp")
    ch.pad(C, 3, "A3", "E5", dyn="p", bars=(2, 6))
    bs.play(C, "A1w | G#1w | F#1w | D2h E2h | C#2w | D2w", dyn="p")
    tk.hit(C, 0, "C2", "mf")
    tk.hit(C, 2, "C2", "mp")
    tk.hit(C, 4, "C2", "mp")
    bel.hit(C, 0, "A3", "mp", d=4)
    kit.roll(C, "crash2", 5, 4, "ppp", "f", rate=8)
    tm.roll(C, "D3", 5, 4, "pp", "f")

    # D: 打ち消すように、いちばん激しく
    D = s.sec("A'", "C#m | A | C#m | F#m | D | F#m/C# | G#7sus4 | G#7 | C#m | A | F#m | D | Em | F#m | G#7sus4 | G#7")
    mD2 = ("G#5q E5q C#5q. | A5q E5q C#5q. | A5q F#5q C#5q. | F#5q D5q A4q. | G5q E5q B4q. | A5q F#5q C#5q. | G#5q C#5h+e | F#5q D#5h+e")
    chm.play(D, melA + " | " + mD2, dyn="ff", shape=6)
    tpt.play(D, melA + " | " + mD2, dyn="f", shape=6)
    hrn.play(D, "E4h G#4q. | C#4q E4h+e | E4h G#4q. | A4q F#4h+e | F#4h A4q. | C#4q F#4h+e | G#4q C#4h+e | G#4q F#4h+e |"
                "G#4h E4q. | E4q A4h+e | F#4h A4q. | A4q F#4h+e | G4h B4q. | A4q C#5h+e | C#5q G#4h+e | D#4q G#4h+e", dyn="f")
    tbn.play(D, "C#4q G#3h+e | C#4q E4h+e | C#4q E4h+e | C#4q A3h+e | A3q F#3h+e | A3q C#4h+e | C#4q G#3h+e | B#3q D#4h+e |"
                "C#4q G#3h+e | C#4q E4h+e | C#4q A3h+e | D4q A3h+e | B3q E3h+e | C#4q F#3h+e | G#3q C#4h+e | B#3q D#4h+e", dyn="f")
    vln.arp(D, "2 1 0 1 2 3 2 1 0 1 2 3 2 1", unit="s", lo="C#5", dyn="mf", gate=.6)
    ch.pad(D, 4, "G#3", "G#5", dyn="mf")
    org.pad(D, 4, "C#3", "E4", dyn="mf")
    engine(D, dyn="f")
    tm.play(D, "C#3q C#3q C#3q. | A2q A2q A2q. | C#3q C#3q C#3q. | F#2q F#2q F#2q. | D3q D3q D3q. | C#3q C#3q C#3q. | G#2q G#2q G#2q. | G#2q G#2q G#2q. |"
               "C#3q C#3q C#3q. | A2q A2q A2q. | F#2q F#2q F#2q. | D3q D3q D3q. | E3q B2q E3q. | F#2q F#2q F#2q. | G#2q G#2q G#2q. | G#2q G#2q G#2q.", dyn="f")
    for b in (0, 4, 8, 12):
        sb.at(D, b, 0, 1)
        kit.hit(D, b, "crash" if b % 8 == 0 else "crash2", "f")
    bel.hit(D, 0, "C#4", "mf", d=3)
    bel.hit(D, 8, "C#4", "mf", d=3)
    return s
