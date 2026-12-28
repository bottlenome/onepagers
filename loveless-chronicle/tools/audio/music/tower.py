"""終頁の塔 — 塔。

時計の刻みの上を、空白の主題が後ろ向きに歩く(逆行形)。だから曲は、欠けた一音ぶんの沈黙から始まる。
「鏡」の節では、前向きの主題と後ろ向きの主題を同時に鳴らす。和音も前後対称に置いてある。
"""
from lc.extra import Strikes, poly
from lc.score import Song

from .theme import THEME

# 主題を終わりから始めへ
RETRO = ("rh E5h | E5q F#5q G5q A5q | B5h F#5e E5e D5q | E5e F#5q. A4q rq |"
         "F#5h E5e D5e E5q | F#5e G5q. A4q rq | A4h D5e C#5e D5q | E5e F#5q. A4q rq")
MIRROR = "Bm7 F#m7 | Dmaj9 Gadd9 | E7sus4 Em9 | Dadd9 D | D Dadd9 | Em9 E7sus4 | Gadd9 Dmaj9 | F#m7 Bm7"


def build():
    s = Song("tower", "終頁の塔", bpm=112, room="hall", lufs=-17.5, kbps=92, wet=1.0, over=4.2)
    vln = s.part("ヴァイオリン", "slowstr", level=-18.5, pan=.2, rev=.4, lead=95)
    vn2 = s.part("ヴァイオリン重ね", "strings", level=-22, pan=.3, rev=.42, layered=True)
    mb = s.part("オルゴール", "mbox", level=-19.5, pan=-.24, rev=.4)
    fl = s.part("フルート", "flute", level=-20.5, pan=-.18, rev=.4, vib=8)
    cel = s.part("歯車", "celesta", level=-24.5, pan=.34, rev=.34, role="acc", hum=2)
    mar = s.part("歯車2", "marimba", level=-25.5, pan=-.34, rev=.28, role="acc", hum=2)
    pz = s.part("ピチカート", "pizz", level=-25, pan=.1, rev=.28, role="acc", hum=3)
    ch = s.part("合唱", "ahh", level=-25.5, pan=0, rev=.55, role="pad", lp=5000)
    st = s.part("弦", "slowstr", level=-26.5, pan=-.1, rev=.42, role="pad", rel=.6)
    vc = s.part("チェロ", "cello", level=-23.5, pan=-.2, rev=.32, role="ctr", swell=3)
    hrn = s.part("ホルン", "horns", level=-23, pan=.26, rev=.42, role="ctr")
    bs = s.part("低音", "cbass", level=-24, pan=0, rev=.18, role="bass")
    ob = s.part("低い刻み", "strings", level=-24.5, pan=-.05, rev=.16, role="acc", rel=.25, lead=20, hum=3)
    tb = s.part("塔の鐘", "chbell", level=-28, pan=-.12, rev=.6, role="perc", lp=4500)
    tk = s.part("太鼓", "taiko", level=-24, pan=0, rev=.32, role="perc")
    pc = s.part("金物", "orchkit", level=-31, pan=.15, rev=.4)
    tick = Strikes("clock", f=2300)
    s.layer("時計", tick, level=-31, rev=.22)
    tock = dict(alt=dict(f=1750), pan=.35)

    I = s.sec("前奏", "Em9 | Em9")
    s.lift(I, 2)
    tick.grid(I, "x.x.x.x.", "e", **tock)
    cel.arp(I, poly("0 2 1 3 2", 8, 2), lo="E5", dyn="p")
    tb.hit(I, 0, "E3", "mp", d=4)

    s.loop_here()

    A = s.sec("逆行", "Em9 | Em7 A7/C# | Bm Bm/A | F#m7/A | Gmaj7 | Em9 A7sus4 | D/F# | F#m7")
    vln.play(A, RETRO, dyn="mf", shape=6)
    tick.grid(A, "x.x.x.x.", "e", **tock)
    cel.arp(A, poly("0 2 1 3 2", 8, 8), lo="E5", dyn="p")
    mar.arp(A, poly("0 1 2", 8, 8), lo="E4", dyn="p")
    pz.arp(A, "b . . . 1 . . . | b . . 0 . . 1 .", lo="E3", bass="E2", dyn="mp")
    bs.play(A, "E2w | E2h C#2h | B1h A1h | A1w | G1w | E1h A1h | F#1w | F#1w", dyn="p")
    vc.play(A, "B3h. G3q | G3h E3h | D3h F#3h | C#4h A3h | B3h. D4q | B3h G3h | F#3h A3h | C#4h. A3q", dyn="p")
    tb.hit(A, 0, "E3", "mp", d=4)
    tb.hit(A, 4, "G3", "p", d=4)

    # B: 階段の途中の部屋。オルゴールだけが、前を向いた主題を覚えている
    B = s.sec("部屋", "Bm7 | A/C# | Gmaj7/B | Em9 F#m7 | Bm7 | G F#m7 | Em7 | F#7sus4 F#7")
    mb.play(B, THEME.replace("E5h rh", "E5h rq E5q"), dyn="mf", oct=1, shape=5)
    tick.grid(B, "x...x...", "e", **tock)
    cel.arp(B, poly("0 . 2 . 1 . 3 . 2 .", 8, 8), lo="F#5", dyn="p")
    st.pad(B, 4, "F#3", "D5", dyn="p")
    vc.play(B, "F#3h D3h | E3h A3h | B3h D4h | B3h A3h | D4h F#3h | G3h A3h | B3h G3h | B3h A#3h", dyn="mp")
    bs.play(B, "B1w | C#2w | B1w | E1h F#1h | B1w | G1h F#1h | E1w | F#1w", dyn="p")
    ch.pad(B, 3, "A3", "D5", dyn="p", bars=(4, 8))

    # 鏡: 前向き(フルートとオルゴール)と後ろ向き(弦)を同時に
    C = s.sec("鏡", MIRROR)
    fl.play(C, THEME, dyn="mf", shape=6)
    mb.play(C, THEME, dyn="p", oct=1, shape=4)
    vln.play(C, RETRO, dyn="mf", shape=6)
    vn2.play(C, RETRO, dyn="mp", shape=6)
    tick.grid(C, "x.o.x.o.", "e", **tock)
    cel.arp(C, poly("0 2 1 3 2", 8, 8), lo="E5", dyn="p")
    mar.arp(C, poly("0 1 2 1 0", 8, 8), lo="E4", dyn="mp")
    pz.arp(C, "b . . 0 . . 1 .", lo="E3", bass="E2", dyn="mp")
    st.pad(C, 3, "F#3", "A4", dyn="p")
    ch.pad(C, 3, "A3", "D5", dyn="p")
    bs.play(C, "B1h F#1h | D2h G1h | E1h E1h | D2w | D2w | E1h E1h | G1h D2h | F#1h B1h", dyn="mp")
    hrn.play(C, "rw | rh B3h | B3h G3h | A3w | A3w | G3h B3h | B3h rh | rw", dyn="p")

    # 落丁: 頁が抜けている。時計と歯車だけが残り、低いところで逆行形の頭がつまずく
    E = s.sec("落丁", "Em9 | C#m7b5 | Gmaj7 | F#7sus4 F#7")
    vc.play(E, "E3q F#3q G3q A3q | B3h. rq | B3q A3q G3q F#3q | E3h C#3h", dyn="mf")
    hrn.play(E, "rw | rq G4q E4q B3q | rw | rq C#4q B3q A#3q", dyn="p")
    tick.grid(E, "x...x...|x...x.x.", "e", **tock)
    cel.arp(E, poly("0 . . 2 . . 1 .", 8, 4), lo="E5", dyn="p")
    mb.play(E, "rh. B6q | rw | rh. F#6q | rw", dyn="p")
    bs.play(E, "E2w | C#2w | G1w | F#1w", dyn="p")
    st.pad(E, 3, "F#3", "B4", dyn="p")
    tk.grid(E, {"C2": "x.......|........"}, unit="e", dyn="mp")

    # 階段: 低音が一段ずつ上り、最後の二拍で時計が止まる
    D = s.sec("階段", "Bm | F#7/C# | D | Em | F#7sus4 | G | A | A#dim7 N")
    vln.play(D, "D5q B5q. A5e F#5q | E5q C#6q. B5e A#5q | F#5q D6q. C#6e A5q | G5q E6q. D6e B5q | B5q. C#6e E6h |"
                "D6q. B5e G5q B5q | C#6q. A5e E6q C#6q | E6q C#6q rh", dyn="mf", shape=6)
    vn2.play(D, "D5q B5q. A5e F#5q | E5q C#6q. B5e A#5q | F#5q D6q. C#6e A5q | G5q E6q. D6e B5q | B5q. C#6e E6h |"
                "D6q. B5e G5q B5q | C#6q. A5e E6q C#6q | E6q C#6q rh", dyn="mf", shape=6, oct=-1)
    hrn.play(D, "F#3h B3h | A#3h C#4h | A3h D4h | B3h G4h | C#4h E4h | D4h B3h | E4h C#4h | G4h rh", dyn="mf")
    vc.play(D, "B3h D4h | C#4h E4h | D4h F#4h | E4h B3h | E4h C#4h | B3h D4h | C#4h A3h | C#4h rh", dyn="mf")
    ob.arp(D, "b b O b b O b O", lo="F#3", bass="B2", unit="e", dyn="mp", bars=(0, 7), gate=.6)
    ob.play(D, "A#2e A#2 A#3 A#2 rh", at=7, dyn="mf")
    bs.play(D, "B1w | C#2w | D2w | E2w | F#1w | G1w | A1w | A#1h rh", dyn="mf")
    ch.pad(D, 4, "A3", "F#5", dyn="mp")
    st.pad(D, 3, "F#3", "A4", dyn="mp")
    tick.grid(D, "xoxoxoxo", "e", bars=(0, 7), **tock)
    tick.grid(D, "xoxo....", "e", bars=(7, 8), **tock)
    cel.arp(D, poly("0 2 1 3 2", 8, 7), lo="E5", dyn="p", bars=(0, 7))
    tk.grid(D, {"C2": "X.....x.x.....x.|X.....x.x...x.xx"}, unit="s", dyn="mf", bars=(0, 7))
    tk.grid(D, {"C2": "X...X..........."}, unit="s", dyn="f", bars=(7, 8))
    for b in range(0, 8, 2):
        tb.hit(D, b, "F#3" if b == 4 else "B3" if b in (0,) else "D4" if b == 2 else "A3", "mp", d=4)
    pc.roll(D, "ocym", 6, 4, "ppp", "mp", rate=8)
    return s
