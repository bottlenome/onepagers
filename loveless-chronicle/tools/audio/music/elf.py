"""大樹の里 — エルフの里。

亡き妃の子守唄。ハープのゆりかごに、声と笛が重なる。変ホのリディア(半音上がった第四音)が木もれ日の色。
"""
from lc.score import Song


def build():
    s = Song("elf", "大樹の里", bpm=74, meter=3, room="church", lufs=-18.5, kbps=80, wet=.95, over=4.6)
    fl = s.part("フルート", "flute", level=-19, pan=.1, rev=.42, vib=9)
    vox = s.part("うた", "ooh", level=-19.5, pan=-.06, rev=.6, swell=3.0, lp=3800)
    vox2 = s.part("うたの重ね", "ooh", level=-25, pan=-.1, rev=.6, swell=2.0, lp=3400, role="ctr")
    ch = s.part("合唱", "ahh", level=-24.5, pan=0, rev=.6, role="pad", lp=5200)
    lo = s.part("低い合唱", "ooh", level=-26, pan=.1, rev=.6, role="pad", lp=2600)
    hp = s.part("ハープ", "harp", level=-21, pan=-.26, rev=.36, role="acc")
    hp2 = s.part("高いハープ", "harp", level=-27.5, pan=.38, rev=.5, role="acc")
    cel = s.part("チェレスタ", "celesta", level=-28, pan=.34, rev=.55, role="acc")
    st = s.part("弦", "slowstr", level=-27.5, pan=.06, rev=.5, role="pad", rel=.7)
    vc = s.part("チェロ", "cello", level=-24.5, pan=.24, rev=.4, role="ctr")
    bs = s.part("低音", "cbass", level=-27.5, pan=0, rev=.25, role="bass")

    I = s.sec("前奏", "Ebadd9 | F/Eb | Ebadd9 | F/Eb")
    hp.arp(I, "b B 0 1 2 3", lo="Bb3", bass="Eb2", dyn="p")
    lo.pad(I, 3, "A3", "Bb4", dyn="pp")
    cel.play(I, "rh. | rh A6q | G6h. | rh.", dyn="pp")

    s.loop_here()

    A = s.sec("A", "Ebadd9 | F/Eb | Ebmaj7 | Gm7 | Cm9 | Abmaj7 | Fm9 | Bb7sus4")
    fl.play(A, "Bb4q G5h | A5q. G5e F5q | G5q Eb5h | D5h Bb4q | Eb5q. D5e G4q | C5h Eb5q | G5q. F5e C5q | Eb5h rq", dyn="mp", shape=8)
    hp.arp(A, "b B 0 1 2 1 | b B 0 2 1 0", lo="Bb3", bass="Eb2", dyn="p")
    lo.pad(A, 3, "A3", "Bb4", dyn="p")
    bs.bass(A, "R - -", "q", lo="E1", dyn="p", gate=.98)

    A2 = s.sec("A2", "Ebadd9 | F/Eb | Gm7 | Cm7 | Abmaj7 | Abm6 | Eb/Bb | Bb7sus4")
    mel2 = "Bb4q G5h | A5q. Bb5e C6q | D6h Bb5q | G5h. | C6q. Bb5e G5q | F5h Eb5q | G5q. F5e Eb5q | F5h. "
    fl.play(A2, mel2, dyn="mf", shape=8)
    vox2.play(A2, "Bb4q Eb5h | F5h C5q | Bb4h D5q | Eb5h. | Eb5h C5q | B4h C5q | Bb4h G4q | Bb4h.", dyn="p", shape=4)
    hp.arp(A2, "b B 0 1 2 3 | b 0 1 2 3 2", lo="Bb3", bass="Eb2", dyn="mp")
    hp2.arp(A2, ". . 3 4 5 6 | . . . . . .", lo="Bb4", dyn="p")
    ch.pad(A2, 3, "G3", "Eb5", dyn="p")
    vc.play(A2, "G3h. | A3h C4q | Bb3h F3q | G3h Bb3q | C4h Eb4q | B3h Ab3q | Bb3h Eb3q | Ab3h Eb3q", dyn="p")
    bs.bass(A2, "R - -", "q", lo="E1", dyn="p", gate=.98)

    # B: 根の下の古い部屋。変ト長調へ沈み、声だけがうたう
    B = s.sec("B", "Gbmaj7 | Db/F | Ebm9 | Bmaj7 | Gbmaj7 | Ab/Gb | Fm7 | Bb7sus4 . Bb7")
    vox.play(B, "Db5q Bb5h | Ab5q. Gb5e F5q | Gb5q Bb4h | Eb5q. Db5e Bb4q | Db5q Bb5h | Ab5q. G5e Eb5q | F5q. G5e Ab5q | F5h D5q",
             dyn="mf", shape=8, tr=0)
    fl.play(B, "rh. | rh. | rh Db6q | Bb5h. | rh. | rq C6q Eb6q | C6h. | Bb5h Ab5q", dyn="p", shape=3)
    hp.arp(B, "b 0 2 1 3 2", lo="Ab3", bass="E2", dyn="p")
    lo.pad(B, 3, "Ab3", "Ab4", dyn="p")
    st.pad(B, 3, "Bb3", "Eb5", dyn="p")
    vc.play(B, "Bb3h. | Ab3h Db4q | Gb3h Bb3q | D#4h C#4q | Db4h Bb3q | C4h Eb4q | C4h Ab3q | Ab3h Ab3q", dyn="p")
    bs.bass(B, "R - -", "q", lo="E1", dyn="p", gate=.98)

    # A': 声と笛がひとつの節になる。最後だけ、主音に落ちつく(これは妃の歌で、空白の主題ではない)
    C = s.sec("A'", "Ebadd9 | F/Eb | Gm7 | Cm7 | Abmaj7 | Abm6 Bb7sus4 . | Ebadd9 | F/Eb")
    fl.play(C, "Bb4q G5h | A5q. Bb5e C6q | D6h Bb5q | G5h. | C6q. Bb5e G5q | F5h Ab5q | G5h. | A5q. G5e F5q", dyn="mf", shape=8)
    vox2.play(C, "Bb4q G5h | A5q. Bb5e C6q | D6h Bb5q | G5h. | C6q. Bb5e G5q | F5h D5q | Eb5h. | rh.", dyn="mp", oct=-1, shape=6)
    ch.pad(C, 4, "G3", "Eb5", dyn="mp")
    st.pad(C, 3, "Bb3", "Eb5", dyn="p")
    hp.arp(C, "b B 0 1 2 3 | b 0 1 2 3 2", lo="Bb3", bass="Eb2", dyn="mp")
    hp2.arp(C, ". . 3 4 5 6 | . . 6 5 4 3", lo="Bb4", dyn="p")
    cel.play(C, "rh. | rh A6q | rh. | rh Eb6q | rh. | rh. | G6h. | A6q. G6e F6q", dyn="p")
    vc.play(C, "G3h. | A3h C4q | Bb3h F3q | G3h Bb3q | C4h Eb4q | B3h Ab3q | G3h Bb3q | A3h.", dyn="p")
    bs.bass(C, "R - -", "q", lo="E1", dyn="p", gate=.98)
    return s
