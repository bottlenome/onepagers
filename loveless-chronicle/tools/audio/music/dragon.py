"""遠い未来の記憶 — 序章、銀の騎士とドラゴン。

いちばん最初に鳴る、いちばん大きな曲。空白の主題の頭四音(短調)を、金管が名乗りのように吹く。
"""
from lc.extra import Strikes
from lc.score import Song


def build():
    s = Song("dragon", "遠い未来の記憶", bpm=128, room="hall", lufs=-16.5, kbps=104, wet=1.0, master=dict(comp=2.2))
    tpt = s.part("トランペット", "trumpet", level=-19, pan=.12, rev=.36, lp=6500)
    hrn = s.part("ホルン", "horns", level=-18, pan=-.2, rev=.38)
    tbn = s.part("トロンボーン", "trombone", level=-21.5, pan=.26, rev=.32, role="ctr", lp=5000)
    vln = s.part("ヴァイオリン", "strings", level=-18.5, pan=-.24, rev=.36)
    vn2 = s.part("ヴァイオリン重ね", "slowstr", level=-23, pan=-.32, rev=.4, layered=True, lead=95)
    ch = s.part("合唱", "ahh", level=-21, pan=0, rev=.5, role="pad", lp=6000)
    chm = s.part("合唱の旋律", "ahh", level=-19.5, pan=.05, rev=.5, lead=80)
    gal = s.part("弦の駆け足", "strings", level=-22, pan=.12, rev=.18, role="acc", rel=.2, lead=20, hum=3)
    low = s.part("低弦の駆け足", "cello", level=-22, pan=.2, rev=.14, role="acc", rel=.6, lead=24, hum=3)
    st = s.part("弦の和音", "slowstr", level=-27, pan=0, rev=.36, role="pad", rel=.5)
    bs = s.part("低音", "cbass", level=-22.5, pan=0, rev=.12, role="bass", rel=.7)
    tub = s.part("チューバ", "tuba", level=-23, pan=.06, rev=.16, role="bass", layered=True)
    tk = s.part("大太鼓", "taiko", level=-19.5, pan=-.05, rev=.26, role="perc", comp=2)
    tm = s.part("ティンパニ", "timp", level=-23.5, pan=.1, rev=.3, role="perc", evenness=.3)
    sn = s.part("小太鼓とシンバル", "orchkit", level=-26, pan=.1, rev=.3)
    bel = s.part("鐘", "chbell", level=-28, pan=.3, rev=.5, role="perc", lp=5000)
    sb = Strikes("sub", f=42, dur=1.5)
    s.layer("低い一撃", sb, level=-26, rev=.08)

    def war(sec, bars=None, big=True):
        tk.grid(sec, {"C2": "X...x.x.X.....x.|X...x.x.X...x.xx", "G2": "..x...o...x..x..|..x...o...x.x..x"} if big else
                {"C2": "X.......X.....x."}, unit="s", dyn="f" if big else "mf", bars=bars)
        sn.grid(sec, {"sn": "x.xxx.xxx.xxx.xx" if big else "x...o.xxx...o.xx"}, unit="s", dyn="mp" if big else "p", bars=bars)

    def gallop(sec, bars=None, dyn="mf"):
        gal.arp(sec, "0 . 0 1 2 . 2 1 0 . 0 1 2 . 1 2", unit="s", lo="D4", hi="E5", dyn=dyn, bars=bars, gate=.6, accent=9)
        low.arp(sec, "b . b b b . b b b . b b O . b b", unit="s", lo="D3", bass="A2", dyn=dyn, bars=bars, gate=.6, accent=9)

    I = s.sec("前奏", "Dm | Bb A")
    hrn.play(I, "A3h F4q. E4e | D4h C#4h", dyn="f")
    tbn.play(I, "[D3 A3]w | [Bb2 F3]h [A2 E3]h", dyn="f")
    ch.pad(I, 4, "A3", "F5", dyn="mf")
    tk.grid(I, {"C2": "X...x.x.X...x.xx"}, unit="s", dyn="f")
    tm.roll(I, "D3", 0, 4, "p", "mf")
    tm.play(I, "rw | Bb2q. F2e? rh", dyn="mf")
    tm.roll(I, "A2", 1.5, 2, "mp", "f")
    bs.play(I, "D2w | Bb1h A1h", dyn="f")
    tub.play(I, "D2w | Bb1h A1h", dyn="f")
    low.arp(I, "b . b b b . b b b . b b O . b b", unit="s", lo="D3", bass="A2", dyn="mf", gate=.6)
    for b in (0, 1):
        sb.at(I, b, 0, 1)
    sn.hit(I, 0, "crash", "f")

    s.loop_here()

    # A: 名乗り。ホルンとトロンボーン
    A = s.sec("A", "Dm | Bb | C | Am | Bb | F/A | Gm7 | Asus4 A")
    melA = ("A4h F5q. E5e | D5h. F5q | E5q. D5e C5q G4q | A4h. rq | D5h Bb5q. A5e | A5q. G5e F5q C5q |"
            "Bb4q D5q G5q F5q | E5h C#5h")
    hrn.play(A, melA, dyn="f", oct=-1)
    tpt.play(A, "|".join(["rw"] * 4) + "|" + "|".join(melA.split("|")[4:]), dyn="mf")
    tbn.play(A, "D4h A3h | Bb3h D4h | G3h E4h | C4h A3h | F3h D4h | C4h A3h | Bb3h D4h | D4h C#4h", dyn="mf")
    gallop(A, dyn="mp")
    bs.bass(A, "R . R R R . 5 .", "e", dyn="f")
    tub.bass(A, "R - - . R - 5 .", "e", dyn="mf", lo="D1")
    ch.pad(A, 3, "A3", "D5", dyn="mp", bars=(4, 8))
    war(A)
    tm.play(A, "D3q. A2e D3q rq | Bb2q. F3e Bb2q rq | C3q. G2e C3q rq | A2q. A2e A2q A2q |"
               "Bb2q. F3e Bb2q rq | A2q. A2e A2q rq | G2q. D3e G2q rq | A2q A2q A2q A2q", dyn="mf")
    sn.hit(A, 0, "crash", "f")
    sb.at(A, 0, 0, 1)
    sb.at(A, 4, 0, .8)

    # A2: 高く、全員で
    A2 = s.sec("A2", "Dm | Bb | C | F/A | Bb | C | Gm7 A7 | Dm")
    melA2 = ("A4h F5q. E5e | D5q. E5e F5q A5q | G5q. F5e E5q C5q | F5h. E5e F5e | G5q. F5e D5q Bb5q | A5q. G5e E5q G5q |"
             "F5q. D5e E5q C#5q | D5h. rq")
    vln.play(A2, melA2, dyn="f")
    vn2.play(A2, melA2, dyn="f")
    tpt.play(A2, melA2, dyn="f")
    hrn.play(A2, "D4h A4q. G4e | F4h D4h | E4h G4h | A4h. G4e A4e | Bb4h F4h | G4h E4h | F4h G4h | F4q E4q D4h", dyn="mf")
    tbn.play(A2, "F3h A3h | F3h Bb3h | G3h C4h | C4h A3h | D4h Bb3h | C4h G3h | Bb3h C#4h | A3h. rq", dyn="mf")
    gallop(A2)
    ch.pad(A2, 4, "A3", "F5", dyn="mf")
    bs.bass(A2, "R . R R R . 5 .", "e", dyn="f")
    tub.bass(A2, "R - - . R - 5 .", "e", dyn="mf", lo="D1")
    war(A2)
    tm.play(A2, "D3q. A2e D3q rq | Bb2q. F3e Bb2q rq | C3q. G2e C3q rq | A2q. A2e A2q A2q |"
                "Bb2q. F3e Bb2q rq | C3q. C3e C3q rq | G2q G2q A2q A2q | D3q A2q D3h", dyn="mf")
    sn.hit(A2, 0, "crash2", "f")
    sb.at(A2, 0, 0, 1)

    # B: 翼の上。太鼓が遠のき、合唱が空を渡る
    B = s.sec("B", "Bb | C/Bb | Am7 | Dm | Gm7 | C | Fmaj7 | A7sus4 A7")
    chm.play(B, "F4h D5q. C5e | C5h E5h | E5q. D5e C5q A4q | D5h. A4q | Bb4h G5q. F5e | E5h C5h | A5q. G5e F5q E5q | D5h C#5h",
             dyn="mf", shape=7)
    vln.play(B, "D5e F5 Bb5 F5 D5 F5 Bb5 F5 | E5e G5 C6 G5 E5 G5 C6 G5 | E5e G5 C6 G5 A5 G5 E5 C5 | D5e F5 A5 F5 D6 A5 F5 D5 |"
                "D5e G5 Bb5 G5 D6 Bb5 G5 D5 | E5e G5 C6 G5 E6 C6 G5 E5 | F5e A5 C6 A5 E6 C6 A5 F5 | E5e A5 D6 A5 E5 A5 C#6 A5",
             dyn="p", shape=2)
    st.pad(B, 4, "A3", "F5", dyn="mp")
    hrn.play(B, "Bb3h F4h | G4h E4h | G4h E4h | F4h A3q D4q | D4h Bb4h | G4h E4h | C4h A4h | G4h G4h", dyn="mp")
    bs.play(B, "Bb1w | Bb1w | A1w | D2w | G1w | C2w | F1w | A1w", dyn="mf")
    tub.play(B, "Bb1w | Bb1w | A1w | D2w | G1w | C2w | F1w | A1w", dyn="p")
    war(B, big=False)
    low.arp(B, "b . 0 . 1 . 0 . b . 0 . 1 . 0 .", unit="s", lo="D3", bass="A2", dyn="p", gate=.8)
    bel.hit(B, 0, "Bb4", "mp", d=4)
    bel.hit(B, 4, "G4", "mp", d=4)
    tm.roll(B, "A2", 7, 4, "p", "f")
    sn.roll(B, "sn", 7, 4, "pp", "mf", rate=8)

    # C: 炎と剣。低いところから半音ずつせり上がる
    C = s.sec("C", "Dm | Eb/D | Dm | Eb/D | Gm | Gm/Bb | A7 | A7b9")
    tbn.play(C, "D3q. D3e F3q. E3e | Eb3h. D3q | D3q. F3e A3q. G3e | Bb3h. A3q | Bb3q. A3e G3q D4q | D4h. Bb3q | C#4q. A3e E3q G3q | A3w", dyn="f")
    hrn.play(C, "rw | rq Bb3q. Eb4e G4q | rw | rq G4q. F4e Eb4q | D4q. G4e Bb4h | G4q. Bb4e D5h | E5q. C#5e A4q E4q | G4h E4h", dyn="f")
    tpt.play(C, "rw | rw | rw | rh Bb4q. A4e | Bb4h G4h | D5h Bb4h | C#5h E5h | G5h. rq", dyn="f")
    vln.play(C, "D5s E5 F5 E5 D5 E5 F5 G5 A5 G5 F5 E5 F5 E5 D5 C5 | Bb4s C5 D5 Eb5 F5 Eb5 D5 C5 Bb4 D5 Eb5 G5 Bb5 G5 Eb5 D5 |"
                "D5s E5 F5 E5 D5 E5 F5 G5 A5 G5 F5 E5 F5 G5 A5 F5 | G5s F5 Eb5 D5 Eb5 F5 G5 Ab5 Bb5 Ab5 G5 F5 Eb5 F5 G5 Eb5 |"
                "D5s G5 Bb5 G5 D5 G5 Bb5 G5 D6 Bb5 G5 D5 G5 Bb5 D6 Bb5 | D6s Bb5 G5 D5 G5 Bb5 D6 G6 F6 D6 Bb5 G5 D6 Bb5 G5 D5 |"
                "C#5s E5 G5 A5 G5 E5 C#5 E5 A5 G5 E5 C#5 E5 G5 A5 C#6 | E6s C#6 A5 G5 A5 C#6 E6 G6 Bb5 A5 G5 E5 rq", dyn="mf", shape=4)
    low.arp(C, "b . b b b . b b b . b b O . b b", unit="s", lo="D3", bass="A2", dyn="f", gate=.6, accent=9)
    ch.pad(C, 4, "A3", "E5", dyn="mf", bars=(4, 8))
    bs.bass(C, "R . R R R . R .", "e", dyn="f")
    tub.bass(C, "R - - . R - . .", "e", dyn="f", lo="D1")
    tk.grid(C, {"C2": "X..x..x.X..x..x.|X..x..x.X.x.X.xx", "G2": "..x..x....x..x.."}, unit="s", dyn="f")
    sn.grid(C, {"sn": "x..x..x.x..x..x."}, unit="s", dyn="mp")
    for b in (0, 1, 2, 3):
        sb.at(C, b, 0, .8)
    tm.roll(C, "A2", 6, 8, "mp", "ff")
    sn.roll(C, "crash2", 7, 4, "pp", "f", rate=8)

    # D: 主題の短調形を、金管と合唱の全員で。言い終わらないまま、また刃を交える
    D = s.sec("主題", "Dm | A/C# | Bbmaj7 | Gm Dm/F | Dm/F | Bb F/A | Gm7 C7/E | A7sus4 N")
    th = ("rq A4q F5q. E5e | D5q C#5e D5e A4h | rq A4q G5q. F5e | E5q D5e E5e F5h | rq A4q F5q. E5e |"
          "D5q E5e F5e Bb5h | A5q G5q F5q E5q | E5h rh")
    tpt.play(D, th, dyn="ff")
    hrn.play(D, th, dyn="f", oct=-1)
    vln.play(D, th, dyn="ff", oct=0)
    vn2.play(D, th, dyn="ff", oct=0)
    chm.play(D, th, dyn="f")
    tbn.play(D, "D4h A3h | E3h A3h | D4h F3h | Bb3h A3h | A3h D4h | F3h C4h | D4h Bb3h | D4h rh", dyn="f")
    ch.pad(D, 4, "A3", "F5", dyn="mf")
    gallop(D, bars=(0, 7))
    bs.play(D, "D2q. D2e D2q A1q | C#2q. C#2e A1h | Bb1q. Bb1e Bb1q F1q | G1h F1h | F1q. F1e F1q A1q | Bb1h A1h | G1h E1h | A1h rh", dyn="f")
    tub.play(D, "D2h. A1q | C#2h A1h | Bb1h. F1q | G1h F1h | F1h. A1q | Bb1h A1h | G1h E1h | A1h rh", dyn="f")
    war(D, bars=(0, 7))
    tk.grid(D, {"C2": "X...X..........."}, unit="s", dyn="ff", bars=(7, 8))
    tm.play(D, "D3q. A2e D3q A2q | A2q. A2e A2q rq | Bb2q. F3e Bb2q rq | G2q G2q A2q A2q | A2q. A2e D3q rq | Bb2q Bb2q A2q A2q |"
               "G2q G2q C3q C3q | A2h rh", dyn="f")
    sn.hit(D, 0, "crash", "ff")
    sn.hit(D, 4, "crash2", "f")
    bel.hit(D, 0, "D4", "mf", d=4)
    sb.at(D, 0, 0, 1.1)
    sb.at(D, 4, 0, .9)
    sb.at(D, 7, 0, 1.1)
    return s
