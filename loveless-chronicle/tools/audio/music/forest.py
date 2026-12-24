"""迷いの森 — 迷いの森と魔の森。

五拍子。どのフレーズも同じ減七の和音(道しるべ)で終わり、そこから短三度上の別の調へ出てしまう。
四度くり返すと、元の場所に戻っている。
"""
from lc.score import Song

KEYS = {0: "Am9 | Fmaj7#11 | Dm9 | G#dim7", 3: "Cm9 | Abmaj7#11 | Fm9 | Bdim7",
        6: "Ebm9 | Bmaj7#11 | G#m9 | Ddim7", -3: "F#m9 | Dmaj7#11 | Bm9 | Fdim7"}
MEL = "B4q. C5e E5h A4q | B4h. C5q E5q | F5q. E5e C5h A4q | G#4h. B4q D5q"
LOW = "A3h. E3h | A3h. C4q B3q | A3h F3h A3q | F3h. D3h"


def build():
    s = Song("forest", "迷いの森", bpm=94, meter=5, room="church", lufs=-18.5, kbps=92, wet=1.0, over=4.6)
    cl = s.part("クラリネット", "clarinet", level=-19.5, pan=-.2, rev=.4)
    fl = s.part("フルート", "flute", level=-19.5, pan=.2, rev=.45, vib=8)
    cl2 = s.part("クラリネット内声", "clarinet", level=-25.5, pan=-.24, rev=.42, role="ctr")
    eh = s.part("イングリッシュホルン", "ehorn", level=-19.5, pan=-.1, rev=.42, vib=5)
    bn = s.part("ファゴット", "bassoon", level=-24.5, pan=.3, rev=.36, role="ctr")
    ob = s.part("オーボエ", "oboe", level=-23.5, pan=-.32, rev=.46, role="ctr")
    cel = s.part("チェレスタ", "celesta", level=-23, pan=.32, rev=.45, role="acc")
    vib = s.part("ヴィブラフォン", "vibes", level=-27, pan=-.4, rev=.45, role="acc")
    hp = s.part("ハープ", "harp", level=-25, pan=-.34, rev=.42, role="acc")
    tr = s.part("さざめく弦", "trem", level=-29, pan=.1, rev=.5, role="pad", rel=.8)
    st = s.part("弦", "slowstr", level=-28, pan=-.05, rev=.5, role="pad", rel=.7)
    pz = s.part("ピチカート", "pizz", level=-26.5, pan=.14, rev=.35, role="acc")
    bs = s.part("低音", "cbass", level=-26.5, pan=0, rev=.25, role="bass")
    kt = s.part("鈴", "orchkit", level=-36, pan=.4, rev=.6)

    I = s.sec("前奏", "Am9 | Fmaj7#11")
    cel.arp(I, "0 2 4 1 3 5 2 4 3 1", lo="E5", dyn="p")
    tr.pad(I, 3, "E4", "E5", dyn="pp")

    s.loop_here()

    def phrase(tr_, lead, name, step):
        k = tr_
        S = s.sec(name, KEYS[k])
        lead.play(S, MEL, tr=k, dyn="mf", shape=8)
        if lead is not eh:
            bn.play(S, LOW, tr=k if k < 6 else k - 12, dyn="p")
        cel.arp(S, ["0 2 4 1 3 5 2 4 3 1", "0 2 4 1 3 5 2 4 3 1", "4 2 0 3 1 4 2 5 3 1", "5 3 1 4 2 0 3 1 2 4"][step], lo="E5", dyn="p")
        tr.pad(S, 3, "E4", "F5", dyn="pp")
        bs.bass(S, "R - - 5 -", "q", lo="E1", dyn="p", gate=.98)
        pz.arp(S, ["b . . . . . 1 . . .", "b . . 1 . . 2 . . .", "b . . 1 . . 2 . 1 .", "b . . . . . 0 . . ."][step], lo="G3", bass="E2", dyn="mp")
        return S

    P1 = phrase(0, cl, "A 道しるべ1", 0)
    P2 = phrase(3, fl, "A 道しるべ2", 1)
    ob.play(P2, "rq. G4e Bb4h rq | rh. rq G4q | rq Ab4q G4h Eb4q | rw rq", dyn="p")
    hp.arp(P2, ". . . . . . . . . . . . 0 1 2 3 4 5 6 7", unit="s", lo="Eb4", dyn="p", bars=(1, 4))
    P3 = phrase(6, fl, "A 道しるべ3", 2)
    cl2.play(P3, "Bb4h. Gb4h | A#4h. F#4h | A#4h. D#4h | B3h. D4q F4q", dyn="p")
    ob.play(P3, "rh. Db5q Bb4q | rh. A#4q D#5q | rh. G#4q B4q | rw rq", dyn="p")
    hp.arp(P3, "0 1 2 3 4 5 6 7 6 5 4 3 2 1 0 1 2 3 2 1", unit="s", lo="Bb3", dyn="p")
    st.pad(P3, 3, "Bb3", "Bb4", dyn="p")
    P4 = phrase(-3, eh, "A 道しるべ4", 3)
    fl.play(P4, "rh. C#6e B5e G#5q | rw rq | rh. D6e C#6e A5q | rw rq", dyn="p", shape=3)
    hp.arp(P4, "0 . . . 1 . . . 2 . . . 3 . . . 4 . . .", unit="s", lo="A3", dyn="p")
    st.pad(P4, 3, "A3", "A4", dyn="p")

    # B: 光の落ちる空き地。和音が全音ずつ沈み、葉が落ちるように旋律もさがる
    B = s.sec("B 空き地", "Dbmaj7#11 | % | Bmaj7#11 | % | Amaj7#11 | % | Gmaj7#11 | % | E7sus4 | E7b9")
    fl.play(B, "F5h. Eb5q C5q | F5h G5q Ab5h | D#5h. C#5q A#4q | D#5h F5q F#5h | C#5h. B4q G#4q | C#5h D#5q E5h |"
               "B4h. A4q F#4q | B4h C#5q D5h | E5h. D5q B4q | F5h E5q D5q G#4q", dyn="mf", shape=7)
    cel.play(B, "F6h. Eb6q C6q | rw rq | D#6h. C#6q A#5q | rw rq | C#6h. B5q G#5q | rw rq | B5h. A5q F#5q | rw rq | rw rq | rw rq",
             dyn="p", shape=3)
    vib.arp(B, "0 . . 2 . . 4 . 3 .", lo="Ab4", dyn="p")
    hp.arp(B, "b . 0 1 2 3 4 5 4 3 | b . 1 2 3 4 5 6 5 4", lo="Ab3", bass="G2", dyn="p")
    st.pad(B, 4, "Ab3", "C5", dyn="p")
    bs.bass(B, "R - - - -", "q", lo="E1", dyn="p", gate=.98)
    cl2.play(B, "Ab3w rq | rh. C4q Eb4q | F#3w rq | rh. A#3q C#4q | E3w rq | rh. G#3q B3q | D3w rq | rh. F#3q A3q | A3h. B3q D4q | D4h B3q G#3h",
            dyn="p", shape=4)
    tr.pad(B, 3, "E4", "F5", dyn="pp", bars=(8, 10))
    kt.hit(B, 0, "tri", "mp")
    kt.hit(B, 4, "tri", "mp")
    kt.hit(B, 8, "belltree", "pp")
    return s
