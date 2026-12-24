"""山道 — 山道と鉱山の町。

一歩ずつ踏みしめる太鼓と、谷を渡るホルン。遠くで金床が鳴る。中ほどで音が引き、山びこだけが残る。
"""
from lc.extra import Strikes
from lc.score import Song


def build():
    s = Song("mountain", "山道", bpm=104, room="hall", lufs=-17, kbps=92)
    hrn = s.part("ホルン", "horns", level=-18, pan=.16, rev=.4)
    tbn = s.part("トロンボーン", "trombone", level=-22.5, pan=-.24, rev=.34, role="ctr", lp=4200)
    tpt = s.part("トランペット", "trumpet", level=-20, pan=-.12, rev=.42, lp=5500)
    vln = s.part("ヴァイオリン", "strings", level=-20, pan=-.28, rev=.36)
    pan = s.part("パンフルート", "pan", level=-19.5, pan=-.3, rev=.5, vib=10, delay=(1.5, .5, .4))
    osti = s.part("低弦の刻み", "strings", level=-22.5, pan=.14, rev=.18, role="acc", rel=.25, lead=20, hum=4)
    vc = s.part("チェロ", "cello", level=-23, pan=.22, rev=.24, role="ctr")
    st = s.part("弦", "slowstr", level=-26.5, pan=0, rev=.4, role="pad", rel=.6)
    dul = s.part("ダルシマー", "dulcimer", level=-26, pan=.36, rev=.3, role="acc")
    bs = s.part("低音", "cbass", level=-22.5, pan=.05, rev=.12, role="bass", rel=.6)
    bn = s.part("ファゴット", "bassoon", level=-25, pan=.1, rev=.2, role="bass", layered=True)
    tk = s.part("大太鼓", "taiko", level=-22.5, pan=-.05, rev=.26, role="perc")
    ok = s.part("太鼓と小物", "orchkit", level=-28, pan=.1, rev=.3)
    anv = Strikes("anvil", f=1150)
    s.layer("金床", anv, level=-31, rev=.5)

    def march(sec, bars=None, big=False):
        tk.grid(sec, {"C2": "X...x...X.....x." if not big else "X...x.x.X...x.xx", "G2": "......o....o...." if not big else "..o...o...o..o.."},
                unit="s", dyn="mf", bars=bars)
        ok.grid(sec, {"sn": "....o..o....x..." if not big else "..o.x..o..o.x.oo", "shaker": "x.o.x.o.x.o.x.o."}, unit="s", dyn="mp", bars=bars)

    def riff(sec, bars=None, dyn="mp"):
        osti.arp(sec, "b . b 0 . b 1 0", lo="E3", bass="E2", hi="E4", unit="e", dyn=dyn, bars=bars, gate=.6, accent=8)

    I = s.sec("前奏", "Em | Em")
    tk.grid(I, {"C2": "X...x...X.....x.", "G2": "......o....o...."}, unit="s", dyn="mf")
    riff(I)
    bs.play(I, "E1q. E1e E1q E1q | E1q. E1e E1q E1q", dyn="mp")

    s.loop_here()

    A = s.sec("A", "Em | C | D | Bm | C | G | Am7 | Bsus4 B")
    hrn.play(A, "E4q. B4e A4q B4q | G4q. F#4e E4h | A4q. D5e C#5q A4q | B4h. rq | C5q. B4e G4q E4q | D5q. B4e G4h |"
                "A4q. B4e C5q E5q | E5h D#5h", dyn="mf")
    riff(A)
    vc.play(A, "E3h G3h | E3h G3h | F#3h A3h | F#3h D3h | G3h E3h | D3h B3h | C4h A3h | F#3h F#3q A3q", dyn="mp")
    bs.bass(A, "R . . R 5 . R .", "e", lo="E1", dyn="mf")
    bn.bass(A, "R . . R 5 . R .", "e", lo="C2", dyn="mp")
    st.pad(A, 3, "B3", "F#5", dyn="p", bars=(4, 8))
    dul.arp(A, ". . 1 . 2 . 1 . . . 1 . 2 . 3 .", unit="s", lo="E4", dyn="p", bars=(0, 4))
    dul.arp(A, "0 . 1 2 . 1 3 . 0 . 1 2 . 3 2 1", unit="s", lo="E4", dyn="p", bars=(4, 8))
    march(A)
    for bar in (3, 7,):
        anv.at(A, bar, 1, .8, .45)
        anv.at(A, bar, 1.75, .5, .45)
        anv.at(A, bar, 3, .7, .45)

    A2 = s.sec("A2", "Em | C | D | Bm | C | G/B | Am7 B7 | Em")
    m2 = ("E4q. B4e A4q B4q | G4q. B4e E5h | F#5q. E5e D5q A4q | D5q. C#5e B4h | E5q. D5e C5q G4q |"
          "D5q. C5e B4q G4q | C5q. A4e B4q F#4q | E4h. rq")
    hrn.play(A2, m2, dyn="f")
    vln.play(A2, "rq B5h A5q | G5h. E5q | A5q F#5q D5q F#5q | F#5h. D5q | G5h. E5q | G5h D5h | E5q G5q F#5q D#5q | E5h. rq", dyn="mf")
    tbn.play(A2, "B3h E4h | E4h C4h | D4h A3h | B3h D4h | C4h E4h | D4h B3h | A3h B3q A3q | G3h. rq", dyn="mf")
    riff(A2, dyn="mf")
    bs.bass(A2, "R . . R 5 . R . | R . . R 5 . 8 .", "e", lo="E1", dyn="mf")
    bn.bass(A2, "R . . R 5 . R .", "e", lo="C2", dyn="mp")
    st.pad(A2, 3, "B3", "F#5", dyn="p")
    march(A2, big=True)
    for bar in (1, 3, 5, 7,):
        anv.at(A2, bar, 1, .8, .45)
        anv.at(A2, bar, 1.75, .5, .45)
        anv.at(A2, bar, 3, .7, .45, f=1290)

    # B: 稜線に出る。高い声と低い声の掛け合い
    B = s.sec("B", "G | D/F# | Em7 | Bm | C | G/B | Am7 | Bsus4 B")
    tpt.play(B, "D5h. B4e D5e | A4h. rq | G5h. E5e G5e | D5h. rq | E5q. F#5e G5q E5q | D5q. E5e D5q B4q |"
                "C5q. D5e E5q G5q | F#5h. rq", dyn="f")
    vln.play(B, "D5h. B4e D5e | A4h. rq | G5h. E5e G5e | D5h. rq | E5q. F#5e G5q E5q | D5q. E5e D5q B4q |"
                "C5q. D5e E5q G5q | E5h D#5h", dyn="mf")
    tbn.play(B, "rw | rq A3e B3e D4q C4q | rw | rq B3e C#4e D4q F#4q | E4h C4h | D4h G3h | A3h C4h | B3h. A3q", dyn="f")
    hrn.play(B, "G4h B3h | rq D4e E4e F#4q A4q | B4h G4h | rq F#4e G4e A4q B4q | C5h G4h | B4h G4h | E4h A4h | B4h F#4h", dyn="mf")
    osti.arp(B, "b 0 1 b 0 1 b 1", lo="G3", bass="G2", hi="G4", dyn="mp", gate=.6)
    bs.play(B, "G1q. G1e D2q G1q | F#1q. F#1e A1q F#1q | E1q. E1e B1q E1q | B1q. B1e F#1q B1q | C2q. C2e G1q C2q |"
               "B1q. B1e G1q B1q | A1q. A1e E2q A1q | B1q. B1e F#1q B1q", dyn="mf")
    st.pad(B, 3, "B3", "G5", dyn="mp")
    march(B, big=True)
    ok.hit(B, 0, "crash", "mp")
    for bar in (1, 3,):
        anv.at(B, bar, 0, .7, .45)
        anv.at(B, bar, 3, .6, .45, f=1290)

    # C: 山びこ。太鼓がやみ、笛の声が谷を渡って返る
    C = s.sec("C", "Em9 | Em9 | Cmaj7 | B7sus4")
    pan.play(C, "rq B5q A5e F#5e E5q | B4h. rq | rq B5q A5e F#5e E5q | F#5h. rq", dyn="mf")
    st.pad(C, 4, "E3", "G4", dyn="p")
    bs.play(C, "E1w | E1w | C2w | B1w", dyn="p")
    vc.play(C, "rw | rh E3q G3q | rw | rh F#3q A3q", dyn="p")
    tk.grid(C, {"C2": "X.......o......."}, unit="s", dyn="mp")
    dul.arp(C, "0 . . 1 . . 2 . . 3 . . 2 . 1 .", unit="s", lo="E4", dyn="p")
    for bar in (0, 2,):
        anv.at(C, bar, 2, .35, .45)
    tk.roll(C, "C2", 3.5, 2, "p", "f", rate=8)

    D = s.sec("A'", "Em | C | D | Bm | C | G/B | Am7 B7 | Em")
    hrn.play(D, m2, dyn="f")
    tpt.play(D, "rw | rw | rw | rw | G4q. B4e E5q C5q | G5q. E5e D5q B4q | E5q. C5e D#5q B4q | B4h. rq", dyn="mf")
    vln.play(D, "B4q. E5e F#5q G5q | G5h C6h | A5q. G5e F#5q D5q | F#5q. E5e D5h | G5q. F#5e G5q E5q | G5q. A5e G5q D5q |"
                "A5q. E5e F#5q D#5q | E5h. rq", dyn="f")
    tbn.play(D, "B3h E4h | E4h C4h | D4h A3h | B3h D4h | C4h E4h | D4h B3h | A3h B3q A3q | G3h. rq", dyn="f")
    riff(D, dyn="mf")
    bs.bass(D, "R . . R 5 . R . | R . . R 5 . 8 .", "e", lo="E1", dyn="f")
    bn.bass(D, "R . . R 5 . R .", "e", lo="C2", dyn="mf")
    vc.play(D, "E3h G3h | E3h G3h | F#3h A3h | F#3h B3h | G3h C4h | G3h D3h | C4h D#4h | E4h. rq", dyn="mf")
    st.pad(D, 4, "B3", "G5", dyn="mp")
    march(D, big=True)
    ok.hit(D, 0, "crash", "mf")
    for bar in (1, 3, 5, 7,):
        anv.at(D, bar, 1, .8, .45)
        anv.at(D, bar, 1.75, .5, .45)
        anv.at(D, bar, 3, .7, .45, f=1290)
    return s
