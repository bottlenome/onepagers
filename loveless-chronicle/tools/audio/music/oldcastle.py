"""百年の番 — 古城。

五小節の低音(五人ぶんの足どり)を四たびくり返す変奏曲。三度目に、去っていった仲間の「また明日」の節が、
ゆっくりした短調のなかに混じる(deep.py と同じ旋律)。
"""
from lc.score import Song


def build():
    s = Song("oldcastle", "百年の番", bpm=60, room="church", lufs=-18.5, kbps=92, wet=1.0, over=5.0)
    org = s.part("オルガン", "organ", level=-19.5, pan=0, rev=.36, swell=0, lp=5200)
    oin = s.part("オルガン内声", "organ", level=-24.5, pan=-.06, rev=.4, role="pad", lp=3600)
    ped = s.part("足鍵盤", "organ2", level=-23.5, pan=0, rev=.3, role="bass", lp=900)
    vcs = s.part("チェロ独唱", "cello", level=-18.5, pan=.14, rev=.36, swell=3.2)
    ob = s.part("オーボエ", "oboe", level=-19, pan=-.12, rev=.42, vib=6)
    vln = s.part("ヴァイオリン", "slowstr", level=-18.5, pan=-.2, rev=.4, lead=100)
    hrn = s.part("ホルン", "horns", level=-21.5, pan=.24, rev=.44, role="ctr")
    st = s.part("弦", "slowstr", level=-26, pan=.05, rev=.46, role="pad", rel=.7)
    tr = s.part("さざめく弦", "trem", level=-29.5, pan=-.1, rev=.5, role="pad", rel=.8)
    ch = s.part("合唱", "ahh", level=-24.5, pan=0, rev=.6, role="pad", lp=5000)
    bs = s.part("低音", "cbass", level=-24.5, pan=.06, rev=.22, role="bass", layered=True)
    tbn = s.part("トロンボーン", "trombone", level=-25, pan=.3, rev=.4, role="ctr", lp=3600)
    hp = s.part("ハープ", "harp", level=-26, pan=-.36, rev=.44, role="acc")
    tm = s.part("ティンパニ", "timp", level=-24.5, pan=-.08, rev=.4, role="perc", evenness=.3)
    bell = s.part("鐘", "chbell", level=-28, pan=.2, rev=.6, role="perc", lp=4000)
    dr = s.part("大太鼓", "orchkit", level=-28, pan=0, rev=.4)

    def toll(sec, dyn="p", bell_on=(0,)):
        for i, n in enumerate(("G2", "Eb3", "C3", "A2", "D3")):
            tm.hit(sec, i, n, dyn)
            tm.hit(sec, i, n, dyn, beat=2, vel=-6)
            tm.hit(sec, i, n if i != 4 else "D3", dyn, beat=3.5, vel=-10, d=.5)
        for b in bell_on:
            bell.hit(sec, b, "G3", "mp", d=4)

    ground = "G2w | Eb2w | C2w | A2w | D2w"

    I = s.sec("前奏", "Gm | D7sus4 D7")
    s.lift(I, 2)
    tm.play(I, "G2q G2q G2q. G2e | D3q D3q D3q. D3e", dyn="p")
    ped.play(I, "G2w | D2w", dyn="p")
    bell.hit(I, 0, "G3", "mp", d=4)

    s.loop_here()

    # 一度目: 番人ひとり。オルガン
    A = s.sec("変奏1", "Gm | Eb | Cm | Am7b5 | D7sus4 D7")
    org.play(A, "Bb4q. A4e Bb4q D5q | G4h Bb4h | C5q. Bb4e C5q Eb5q | A4h C5h | G4h F#4h", dyn="mp", shape=3)
    oin.pad(A, 3, "G3", "G4", dyn="p")
    ped.play(A, ground, dyn="mp")
    toll(A)

    # 二度目: チェロが立ちあがる
    B = s.sec("変奏2", "Gm Gm/F | Eb | Cm Cm/Bb | Am7b5 | D7sus4 D")
    vcs.play(B, "rq D4q G4q. A4e | Bb4h G4q Eb4q | rq C4q G4q. F4e | Eb4h C4q A3q | G4h F#4q. D4e", dyn="mf", shape=9)
    oin.pad(B, 3, "G3", "G4", dyn="p")
    ped.play(B, "G2h F2h | Eb2w | C2h Bb2h | A2w | D2w", dyn="p")
    bs.play(B, "G1h F1h | Eb2w | C2h Bb1h | A1w | D2w", dyn="p")
    st.pad(B, 3, "Bb3", "Bb4", dyn="p", bars=(2, 5))
    hp.arp(B, "b . 0 . 2 . 1 . | b . 0 . 1 . 2 .", lo="Bb3", bass="G2", dyn="p")
    toll(B)

    # 三度目: 「また、あした」。いちどだけ変ロ長調の光がさす
    C = s.sec("変奏3 また明日", "Gm | Ebmaj7 | Cm7 | F7 | Bb D7")
    ob.play(C, "D5q D5q Eb5q D5q | Bb4h. rq | Eb5q Eb5q F5q Eb5q | C5h. rq | D5q C5q Bb4q A4q", dyn="mf", shape=6)
    vln.play(C, "rw | rq G5q F5q Eb5q | rw | rq A5q G5q F5q | F5h F#5h", dyn="p", shape=4)
    tr.pad(C, 3, "G4", "G5", dyn="pp")
    st.pad(C, 3, "Bb3", "Bb4", dyn="p")
    hp.arp(C, "b 0 1 2 3 4 3 2", lo="Bb3", bass="G2", dyn="p")
    ped.play(C, "G2w | Eb2w | C2w | F2w | Bb2h D2h", dyn="p")
    bs.play(C, "G1w | Eb2w | C2w | F1w | Bb1h D2h", dyn="p")
    hrn.play(C, "rw | rw | rw | rw | F3h F#3q A3q", dyn="p")
    bell.hit(C, 0, "G3", "p", d=4)

    # 四度目: 誓約の全員で
    D = s.sec("変奏4", "Gm | Eb | Cm/Eb | Am7b5 | D7sus4 D7")
    vln.play(D, "D5q. C5e D5q G5q | Bb5h G5q Eb5q | Eb5q. D5e Eb5q G5q | C6h A5q Eb5q | G5h F#5h", dyn="f", shape=8)
    org.play(D, "D5q. C5e D5q G5q | Bb5h G5q Eb5q | Eb5q. D5e Eb5q G5q | C6h A5q Eb5q | G5h F#5h", dyn="mp", shape=3, oct=-1)
    hrn.play(D, "Bb3q. A3e Bb3q D4q | G4h Eb4q Bb3q | C4q. Bb3e C4q Eb4q | A3h C4h | D4h D4h", dyn="f")
    tbn.play(D, "G3h Bb3h | Bb3h G3h | G3h C4h | Eb3h G3h | G3h A3h", dyn="mf")
    ch.pad(D, 4, "G3", "G5", dyn="mf")
    st.pad(D, 3, "Bb3", "D5", dyn="p")
    oin.pad(D, 3, "G3", "G4", dyn="p")
    ped.play(D, "G2w | Eb2w | Eb2w | A2w | D2w", dyn="mf")
    bs.play(D, "G1w | Eb2w | Eb2w | A1w | D2w", dyn="mf")
    toll(D, "mf", (0, 2))
    dr.hit(D, 0, "bd", "mp")
    dr.hit(D, 2, "bd", "p")
    dr.hit(D, 4, "bd", "mp")
    tm.roll(D, "D3", 4.5, 2, "p", "mf", rate=8)
    s.rit(D.beat(4), D.end, 54, back=60)
    return s
