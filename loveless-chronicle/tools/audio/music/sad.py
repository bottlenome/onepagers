"""白い頁 — 悲しい場面。

ほとんど何も起こらない。ピアノがひと言おいて、弦が長くつなぐ。台詞の下で鳴っても邪魔をしない薄さにする。
"""
from lc.score import Song


def build():
    s = Song("sad", "白い頁", bpm=54, room="church", lufs=-20.2, kbps=80, wet=1.0, over=4.8)
    p = s.part("ピアノ", "piano", level=-19, pan=.04, rev=.42, pedal=True, hum=10, lp=5000)
    l = s.part("左手", "piano", level=-25, pan=-.1, rev=.34, pedal=True, role="acc", hum=10, lp=3500)
    v1 = s.part("ヴァイオリン", "slowstr", level=-21, pan=-.2, rev=.44, role="ctr", swell=3.2, lp=6500)
    st = s.part("弦", "slowstr", level=-24.5, pan=.06, rev=.44, role="pad", rel=.8, lp=5000)
    vc = s.part("チェロ", "cello", level=-22.5, pan=.24, rev=.38, role="ctr", swell=3.4)
    bs = s.part("低音", "cbass", level=-27.5, pan=0, rev=.25, role="bass")

    s.loop_here()

    # A: 変ロ長調なのに、明るくない。上の声が一音ずつ降りていく
    A = s.sec("A", "Bbmaj7 | F/A | Gm9 | Dm/F | Ebmaj9 | Bb/D | Cm9 | F7sus4 F7")
    p.play(A, "rq F5q A5h | rq F5q C5h | rq Bb4q A4h | rq A4q F5h | rq G5q F5h | rq D5q Bb4h | rq Eb5q D5q C5q | Bb4h A4h", dyn="mp", shape=8)
    l.play(A, "Bb1h F2h | A1h F2h | G1h D2h | F1h D2h | Eb2h Bb2h | D2h Bb2h | C2h G2h | F1h C2h", dyn="p", shape=2)
    st.pad(A, 3, "Bb3", "D5", dyn="p")
    bs.play(A, "Bb1w | A1w | G1w | F1w | Eb2w | D2w | C2w | F1w", dyn="pp")
    vc.play(A, "rw | rw | rw | rw | G3w | F3w | Eb3h G3h | Eb3w", dyn="p")

    # B: 言いかけては、やめる
    B = s.sec("B", "Gm | Gm/F | Ebmaj7 | Bb/D | Cm7 | Ebm6/Bb | Bb/F Gm7 | C7/E F7sus4")
    v1.play(B, "D5w | rh Bb4q D5q | G5h. F5q | D5h. rq | C5h Eb5h | C5h. Bb4q | D5h F5q. Eb5e | D5h C5h", dyn="mp", shape=8)
    p.play(B, "rq Bb4q G4h | rq Bb4q F4h | rh D5q Bb4q | rq F5q D5h | rq G5q Eb5h | rq Gb5q Eb5h | rq F5q D5h | rq E5q Eb5h", dyn="p", shape=5)
    l.play(B, "G1h D2h | F1h D2h | Eb2h Bb2h | D2h Bb2h | C2h G2h | Bb1h Gb2h | F1h G1h | E2h F1h", dyn="p", shape=2)
    st.pad(B, 3, "F3", "Bb4", dyn="p")
    vc.play(B, "Bb3h G3h | Bb3h F3h | Bb3h G3h | F3h Bb3h | G3h C4h | Gb3h C4h | Bb3h G3h | G3h Bb3h", dyn="p")
    bs.play(B, "G1w | F1w | Eb2w | D2w | C2w | Bb1w | F1h G1h | E1h F1h", dyn="pp")

    # 結び: 主音の上で、だれも旋律を弾かない
    C = s.sec("結び", "Bbadd9 | Ebmaj7/Bb")
    p.play(C, "rq F5q C5h | rw", dyn="p", shape=4)
    l.play(C, "Bb1h F2h | Bb1h G2h", dyn="pp")
    st.pad(C, 3, "Bb3", "D5", dyn="p")
    bs.play(C, "Bb1w | Bb1w", dyn="pp")
    vc.play(C, "D3w | G3h. rq", dyn="p")
    return s
