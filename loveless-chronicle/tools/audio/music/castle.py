"""理由なき王城 — 城。

堂々とした行進だが、旋律が主音にたどり着くたび、和音のほうがよそを向く(偽終止)。
治める理由を忘れた王の城。
"""
from lc.score import Song


def build():
    s = Song("castle", "理由なき王城", bpm=92, room="hall", lufs=-17, kbps=92)
    hrn = s.part("ホルン", "horns", level=-18.5, pan=.18, rev=.36)
    tpt = s.part("トランペット", "trumpet", level=-22.5, pan=-.14, rev=.4, layered=True, lp=6000)
    ob = s.part("オーボエ", "oboe", level=-18.5, pan=-.1, rev=.34, vib=6)
    vln = s.part("ヴァイオリン", "strings", level=-20, pan=-.26, rev=.36)
    hc = s.part("チェンバロ", "harpsi", level=-23, pan=.24, rev=.24, role="acc", hum=4)
    hcl = s.part("チェンバロ旋律", "harpsi", level=-19, pan=.12, rev=.26, hum=4)
    st = s.part("弦", "slowstr", level=-25.5, pan=0, rev=.38, role="pad", rel=.6)
    vc = s.part("チェロ", "cello", level=-23.5, pan=.28, rev=.28, role="ctr")
    bs = s.part("低音", "cbass", level=-23.5, pan=.1, rev=.16, role="bass")
    bn = s.part("ファゴット", "bassoon", level=-25.5, pan=.16, rev=.24, role="bass", layered=True)
    tbn = s.part("トロンボーン", "trombone", level=-25, pan=.3, rev=.34, role="ctr", lp=4500)
    ch = s.part("合唱", "ooh", level=-27, pan=0, rev=.6, role="pad")
    tm = s.part("ティンパニ", "timp", level=-25.5, pan=-.1, rev=.32, role="perc")
    sn = s.part("小太鼓", "orchkit", level=-32, pan=-.2, rev=.34)

    I = s.sec("前奏", "Bb5 | Eb/Bb F/Bb")
    hc.arp(I, "b . 1 2 3 2 1 2", lo="F3", bass="Bb2", dyn="mp")
    tm.play(I, "Bb2q. F2e Bb2q rq | Bb2q. F2e Bb2q F2q", dyn="p")

    s.loop_here()

    # A: 付点の行進
    A = s.sec("A", "Bb | F/A | Gm | Eb F | Bb/D | Ebmaj7 | Cm7 F7 | Gm")
    mel = ("F4q. Bb4e D5q. C5e | C5h A4q F4q | G4q. Bb4e Eb5q. D5e | C5h. Bb4e A4e |"
           "F4q. Bb4e F5q. Eb5e | D5q C5q Bb4q G4q | C5q. Eb5e D5q C5q | Bb4h. rq")
    hrn.play(A, mel, dyn="mf")
    tpt.play(A, "rw | rw | rw | rw | F4q. Bb4e F5q. Eb5e | D5q C5q Bb4q G4q | C5q. Eb5e D5q C5q | Bb4h. rq", dyn="mp")
    hc.arp(A, "b 1 2 3 2 1 2 3 b 1 2 3 2 1 2 1", unit="s", lo="F3", bass="F2", dyn="p")
    vc.play(A, "D3h F3h | F3h C3h | D3h Bb2h | G3h F3h | F3h Bb3h | G3h Bb3h | G3h A3h | G3q F3e Eb3e D3h", dyn="mp")
    bs.play(A, "Bb1q. Bb1e F1h | A1q. A1e F1h | G1q. G1e D2h | Eb2h F1h | D2q. D2e Bb1h | Eb2q. Eb2e Bb1h | C2h F1h | G1q F1e G1e D2q Eb2q", dyn="mf")
    bn.play(A, "Bb2q. Bb2e F2h | A2q. A2e F2h | G2q. G2e D3h | Eb3h F2h | D3q. D3e Bb2h | Eb3q. Eb3e Bb2h | C3h F2h | G2q F2e G2e D3q Eb3q", dyn="mp")
    st.pad(A, 3, "Bb3", "F5", dyn="p")
    tm.play(A, "Bb2q. F2e Bb2q rq | F2q. F2e F2q rq | G2q. D3e G2q rq | rh F2q F2q |"
               "Bb2q. F2e Bb2q rq | Eb3q. Bb2e Eb3q rq | C3q rq F2q F2q | G2q. D3e G2q rq", dyn="mp")
    sn.grid(A, {"sn": "x..xx.x.x..xx.xx"}, unit="s", dyn="p", bars=(4, 8))

    # B: 長い廊下。低音が半音ずつ降りていく
    B = s.sec("B", "Gm | D/F# | Gm/F | C/E | Eb | Bb/D | Cm7 F7 | Dsus4 D")
    ob.play(B, "D5h. Eb5e D5e | C5q. Bb4e A4h | Bb4h. C5e Bb4e | G4h C5h | Bb4q. C5e D5q Eb5q | F5h D5q Bb4q |"
               "Eb5q. D5e C5q A4q | G4h F#4h", dyn="mf", shape=7)
    hc.arp(B, "b . 1 . 2 . 3 . 4 . 3 . 2 . 1 .", unit="s", lo="D3", bass="G2", dyn="p")
    st.pad(B, 3, "G3", "Bb4", dyn="p")
    vc.play(B, "G3w | F#3w | F3w | E3w | Eb3h G3h | D3h F3h | C3h F3h | D3h D3h", dyn="mp")
    bs.play(B, "G1h. D2q | F#1h. D2q | F1h. D2q | E1h. G1q | Eb2h Bb1h | D2h Bb1h | C2h F1h | D2h D2h", dyn="mp")
    ch.pad(B, 3, "F4", "G5", dyn="p", bars=(4, 8))

    # C: 誰もいない広間のチェンバロ。五度ずつ巡って元へ戻る
    C = s.sec("C", "Gm | Cm7 | F7 | Bbmaj7 | Eb | Am7b5 | D7 | Gm F7")
    hcl.play(C, "G4s A4 Bb4 C5 D5e G5e F5s Eb5 D5 C5 Bb4e D5e | Eb5s D5 C5 Bb4 C5e G4e C5s D5 Eb5 F5 G5e Eb5e |"
                "F4s G4 A4 Bb4 C5e F5e Eb5s D5 C5 Bb4 A4e C5e | D5s C5 Bb4 A4 Bb4e F4e Bb4s C5 D5 Eb5 F5e D5e |"
                "Eb4s F4 G4 A4 Bb4e Eb5e D5s C5 Bb4 A4 G4e Bb4e | C5s Bb4 A4 G4 A4e Eb4e A4s Bb4 C5 D5 Eb5e C5e |"
                "D4s E4 F#4 G4 A4e D5e C5s Bb4 A4 G4 F#4e A4e | Bb4s A4 G4 F#4 G4e D5e C5s Bb4 A4 G4 F4e A4e",
             dyn="mf", shape=4)
    hc.play(C, "G2q Bb2q D3q G3q | C3q Eb3q G3q Bb3q | A2q C3q F3q A3q | Bb2q D3q F3q A3q |"
               "G2q Bb2q Eb3q G3q | A2q C3q Eb3q G3q | F#2q A2q D3q C3q | G2q Bb2q A2q F2q", dyn="mp")
    vln.play(C, "Bb4w | Bb4h Eb5h | A4w | A4h D5h | G4w | G4h C5h | F#4w | G4h Eb5h", dyn="p", shape=3)
    st.pad(C, 2, "D4", "G4", dyn="p")
    bs.play(C, "G1h D2h | C2h G1h | F1h C2h | Bb1h F1h | Eb2h Bb1h | A1h Eb2h | D2h A1h | G1h F1h", dyn="p")

    # A': 全員で。最後の主音の下に、変ト長調の和音が敷かれる
    D = s.sec("A'", "Bb | F/A | Gm | Eb F | Bb/D | Ebmaj7 | Cm7 F7 | Gbmaj7 F7sus4")
    hrn.play(D, mel, dyn="f")
    tpt.play(D, mel, dyn="f")
    vln.play(D, "D5h F5h | F5h. Eb5q | D5h G5h | G5h F5q Eb5q | D5h Bb5h | Bb5q A5q G5q Eb5q | Eb5q. G5e F5q Eb5q | F5h Eb5h",
             dyn="mf")
    tbn.play(D, "Bb3h D4h | C4h A3h | Bb3h D4h | Bb3h A3h | Bb3h D4h | Bb3w | Eb4h A3h | Bb3h C4h", dyn="mf")
    hc.arp(D, "b 1 2 3 2 1 2 3 b 1 2 3 2 1 2 1", unit="s", lo="F3", bass="F2", dyn="mp")
    vc.play(D, "D3h F3h | F3h C3h | D3h Bb2h | G3h F3h | F3h Bb3h | G3h Bb3h | G3h A3h | Db4h C4h", dyn="mf")
    bs.play(D, "Bb1q. Bb1e F1h | A1q. A1e F1h | G1q. G1e D2h | Eb2h F1h | D2q. D2e Bb1h | Eb2q. Eb2e Bb1h | C2h F1h | F#1h F1h", dyn="f")
    bn.play(D, "Bb2q. Bb2e F2h | A2q. A2e F2h | G2q. G2e D3h | Eb3h F2h | D3q. D3e Bb2h | Eb3q. Eb3e Bb2h | C3h F2h | F#2h F2h", dyn="mf")
    st.pad(D, 4, "Bb3", "F5", dyn="mp")
    ch.pad(D, 3, "F4", "F5", dyn="mp")
    tm.play(D, "Bb2q. F2e Bb2q F2q | F2q. F2e F2q rq | G2q. D3e G2q D3q | rh F2e F2e F2q |"
               "Bb2q. F2e Bb2q F2q | Eb3q. Bb2e Eb3q rq | C3q C3q F2q F2q | F#2h F2h", dyn="mf")
    sn.grid(D, {"sn": "x..xx.x.x..xx.xx"}, unit="s", dyn="mp")
    sn.hit(D, 0, "crash", "p")
    s.rit(D.beat(7), D.beat(8), 80, back=92)
    return s
