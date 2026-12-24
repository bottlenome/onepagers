"""また明日 — 古城・深層。

「ま・た・あ・し・た」と五つの音で呼ぶ、子どもの別れの合図のような節。
むかしのブラウザゲームの矩形波が四声で鳴っていて、曲の終わりに一人ずつ抜けていく。最後の一人は、弦のなかに残される。
"""
from lc import dsp
from lc.score import Song


def _old(x):
    """古い音源らしく、帯域を少しせまくする"""
    return dsp.eq(x, [("hp", 180), ("lp", 6200, 0, .7), ("pk", 1500, 1.5, .8)])


def build():
    s = Song("deep", "また明日", bpm=102, room="hall", lufs=-18.5, kbps=80, wet=1.1, over=4.2)
    a = s.part("矩形波1", "square", level=-18.5, pan=.04, rev=.26, vib=12, tone=_old, hum=1, swell=0, width=.4)
    b = s.part("矩形波2", "square", level=-24.5, pan=-.35, rev=.26, role="ctr", tone=_old, hum=1, swell=0, width=.3)
    c = s.part("矩形波3", "square", level=-26, pan=.38, rev=.26, role="acc", tone=_old, hum=1, swell=0, width=.3)
    d = s.part("三角波の低音", "ocarina", level=-23.5, pan=0, rev=.12, role="bass", hum=1, swell=0, hp=60, lp=900, lo="E2")
    st = s.part("弦", "slowstr", level=-23.5, pan=-.06, rev=.48, role="pad", rel=.7, lp=6000)
    hi = s.part("高い弦", "slowstr", level=-24, pan=.14, rev=.5, role="ctr", swell=3)
    vc = s.part("チェロ", "cello", level=-23.5, pan=.22, rev=.4, role="ctr", swell=3)
    bs = s.part("コントラバス", "cbass", level=-26, pan=.05, rev=.22, role="bass", layered=True)
    pno = s.part("ピアノ", "piano", level=-24.5, pan=-.18, rev=.34, role="acc", pedal=True)

    chA = "C | Am7 | F | G7 | C/E | Am | Dm7 G7 | C"
    melA = ("G5e G5e A5e G5e E5h | rq C5e D5e E5q G5q | A5e A5e B5e A5e F5h | rq D5e E5e F5q A5q |"
            "G5e G5e A5e G5e E6h | D6q. C6e A5q E5q | F5q. A5e G5q B4q | C5h. rq")
    alt = ("E5e E5e F5e E5e C5h | rq A4e B4e C5q E5q | F5e F5e G5e F5e C5h | rq B4e C5e D5q F5q |"
           "E5e E5e F5e E5e G5h | F5q. E5e C5q C5q | A4q. C5e B4q G4q | E4h. rq")

    I = s.sec("前奏", "C | C")
    s.lift(I, 4)
    st.pad(I, 3, "G3", "E5", dyn="p")
    bs.play(I, "C2w | C2w", dyn="p")
    a.play(I, "rh. G5e? G5e? | A5e? G5e? E5h. ", dyn="p")

    s.loop_here()

    # A: 四人そろっていたころの、小さな合奏
    A = s.sec("A", chA)
    a.play(A, melA, dyn="mf", gate=.86, shape=2)
    c.arp(A, "0 1 2 1 0 1 2 1", unit="e", lo="C4", dyn="p", gate=.6)
    d.play(A, "C3q. C3e G2q C3q | A2q. A2e E3q A2q | F3q. F3e C3q F3q | G2q. G2e D3q G2q |"
              "E3q. E3e B2q E3q | A2q. A2e E3q A2q | D3q D3q G2q G2q | C3q. G2e C3h",
           dyn="mp", gate=.9)

    A2 = s.sec("A2", chA)
    a.play(A2, melA, dyn="mf", gate=.86, shape=2)
    b.play(A2, alt, dyn="mp", gate=.86, shape=2)
    c.arp(A2, "0 1 2 3 2 1 0 1", unit="e", lo="C4", dyn="p", gate=.6)
    d.play(A2, "C3q. C3e G3q C3q | A2q. A2e E3q A2q | F3q. F3e C3q F3q | G2q. G2e D3q G2q |"
               "E3q. E3e B2q E3q | A2q. A2e E3q A2q | D3q D3q G2q G2q | C3q. G2e C3h", dyn="mp", gate=.9)
    st.pad(A2, 3, "G3", "E5", dyn="p")
    bs.bass(A2, "R - - -", "q", lo="E1", dyn="p", gate=.96)

    # B: 弦が入って、夕暮れになる
    B = s.sec("B", "Fmaj7 | C/E | Dm7 | C | Fmaj7 | Em7 Am | Dm7 | G7sus4 G7")
    a.play(B, "A5q. G5e F5q A5q | G5h E5h | F5q. E5e D5q F5q | E5h. rq | A5q. B5e C6q A5q | G5q B5q A5h |"
              "F5q A5q D6q C6q | C6h B5h", dyn="mf", gate=.92, shape=4)
    hi.play(B, "C5h F5h | E5h C5h | A4h D5h | G4h C5h | F5h E5h | E5h E5h | D5h F5h | F5h D5h", dyn="p", shape=4)
    st.pad(B, 3, "G3", "D5", dyn="p")
    vc.play(B, "F3h A3h | G3h E3h | D3h F3h | E3h G3h | A3h C4h | B3h C4h | A3h F3h | G3h. B3q", dyn="mp")
    bs.play(B, "F1w | E1w | D2w | C2w | F1w | E1h A1h | D2w | G1w", dyn="p")
    pno.arp(B, "b 0 2 3 4 3 2 0", lo="G3", bass="E2", dyn="p")
    c.arp(B, ". . 0 . 1 . 2 . | . . 2 . 1 . 0 .", lo="C5", unit="e", dyn="p", gate=.5)

    # A3: 一人ずつ、抜けていく
    A3 = s.sec("A3", "C | Am7 | Fmaj7 | G7sus4 G7 | C/E | Am | Dm7 G7sus4 | Cadd9")
    a.play(A3, melA.replace("C5h. rq", "C5w"), dyn="mp", gate=.9, shape=3)
    b.play(A3, "|".join(alt.split("|")[:4]), dyn="p", gate=.86, shape=2)           # 二人目は四小節で
    c.arp(A3, "0 1 2 3 2 1 0 1", unit="e", lo="C4", dyn="p", gate=.6, bars=(0, 2))    # 三人目は二小節で
    d.play(A3, "C3q. C3e G3q C3q | A2q. A2e E3q A2q | F3q. F3e C3q F3q | G2q. G2e D3q G2q |"
               "E3q. E3e B2q E3q | A2h rh", dyn="p", gate=.9)                       # 低音は六小節で
    st.pad(A3, 4, "G3", "E5", dyn="p")
    hi.play(A3, "rw | rw | rw | rw | C5h E5h | C5h E5h | A4h C5h | D5h E5h", dyn="p", shape=4)
    vc.play(A3, "C3h G3h | A3h E3h | F3h A3h | G3h B3h | E3h G3h | A3h C4h | F3h G3h | C3w", dyn="mp")
    bs.play(A3, "C2w | A1w | F1w | G1w | E1w | A1w | D2h G1h | C2w", dyn="p")
    pno.arp(A3, "b 0 2 3 4 3 2 0", lo="G3", bass="E2", dyn="pp", bars=(4, 8))
    s.rit(A3.beat(6), A3.beat(8), 88, back=102)
    return s
