"""草原をゆく — 始まりの草原。

三・三・二で歩く刻みの上を、笛と木管が進む。中ほどで空白の主題が顔を出し、やはり最後の一音を言わずに息をのむ。
"""
from lc.score import Song


def build():
    s = Song("grass", "草原をゆく", bpm=116, room="hall", lufs=-17, kbps=92, wet=1.05)
    fl = s.part("フルート", "flute", level=-18, pan=.12, rev=.3, vib=9)
    ob = s.part("オーボエ", "oboe", level=-20.5, pan=-.15, rev=.32)
    vln = s.part("ヴァイオリン", "strings", level=-18.5, pan=-.2, rev=.36)
    vn2 = s.part("ヴァイオリン重ね", "slowstr", level=-22.5, pan=-.3, rev=.4, layered=True, lead=100)
    hrn = s.part("ホルン", "horns", level=-23.5, pan=.3, rev=.42, role="ctr")
    vc = s.part("チェロ", "cello", level=-23.5, pan=.22, rev=.3, role="ctr")
    cl = s.part("クラリネット", "clarinet", level=-25.5, pan=.28, rev=.32, role="ctr")
    osti = s.part("刻み", "strings", level=-25, pan=.08, rev=.22, role="acc", rel=.22, lead=22, hum=4)
    pz = s.part("ピチカート", "pizz", level=-26.5, pan=-.32, rev=.3, role="acc")
    hp = s.part("ハープ", "harp", level=-27, pan=-.42, rev=.36, role="acc")
    gt = s.part("ギター", "nylon", level=-27.5, pan=.38, rev=.2, role="acc", pedal=True)
    pad = s.part("弦", "slowstr", level=-28.5, pan=0, rev=.4, role="pad", rel=.6)
    bs = s.part("低音", "cbass", level=-24.5, pan=.06, rev=.16, role="bass", rel=.6)
    bp = s.part("低音のはじき", "pizz", level=-24.5, pan=.06, rev=.2, role="bass", layered=True)
    dr = s.part("太鼓", "orchkit", level=-27, pan=-.06, rev=.28)
    sh = s.part("鈴とシェイカー", "kit", level=-33, pan=.25, rev=.16)

    walk = "X..x..x."                    # 三・三・二

    def groove(sec, bars=None, full=False):
        dr.grid(sec, {"bd": "X..o..x.", "sn": ("....o..o" if not full else "..o.x.oo")}, unit="e", dyn="mp", bars=bars)
        sh.grid(sec, {"shaker": "oxoxoxox" if not full else "xoxoxoxo", "tamb": "....x..." if full else "........"},
                unit="e", dyn="mf", bars=bars)

    # 前奏
    I = s.sec("前奏", "G | Cadd9/G")
    s.lift(I, 4.5)
    osti.hits(I, "xoxxoxxo", "e", 3, "D4", "B4", dyn="p", gate=.55)
    pz.arp(I, "b . . 1 . . 2 .", lo="G3", bass="G2", dyn="p")
    gt.arp(I, "b . 1 2 3 2 1 2", lo="D3", bass="E2", dyn="p")
    sh.grid(I, {"shaker": "oxoxoxox"}, unit="e", dyn="mf")

    s.loop_here()

    # A: 笛。六度を跳び上がって、手をのばすように始まる
    A = s.sec("A", "G | Cadd9 | G/B | D | Em7 | Bm7 | C | Dsus4 D")
    mel_a = ("D5q. B5e A5q G5q | E5q. D5e E5q G5q | D5q. B5e C6q B5q | A5h. rq |"
             "G5q. A5e B5q G5q | F#5q. E5e D5h | E5q F#5e G5e A5q B5q | A5h. , D5q")
    fl.play(A, mel_a, dyn="mf")
    osti.hits(A, "xoxxoxxo", "e", 3, "D4", "C5", dyn="p", gate=.55)
    pz.arp(A, "b . . 1 . . 2 .", lo="G3", bass="E2", dyn="mp")
    gt.arp(A, "b . 1 2 3 2 1 2", lo="D3", bass="E2", dyn="p")
    bs.bass(A, "R - . 5 . . R .", "e", lo="E1", dyn="mp")
    hrn.play(A, "rw | rw | rw | rq F#4q G4q A4q | B4w | rw | rw | rq A3q B3q C4q", dyn="p")
    hp.arp(A, ". . . . . . . . | . . . . . . . . | . . . . . . . . | 0 1 2 3 4 5 6 7", unit="s", lo="D4", dyn="p", bars=(0, 8))
    groove(A)

    # A2: オーボエが重なり、和音が一歩だけ道をそれる(♭VII)
    A2 = s.sec("A2", "G | Cadd9 | G/B | F | C | G/B Am7 | C D | G")
    mel_a2 = ("D5q. B5e A5q G5q | E5q. D5e E5q G5q | D5q. B5e C6q D6q | C6q. A5e F5q A5q |"
              "G5q. E5e G5q C6q | B5q. A5e G5q E5q | E5q. G5e F#5q A5q | G5h. rq")
    fl.play(A2, mel_a2, dyn="mf")
    ob.play(A2, "B4q. D5e D5q D5q | C5q. B4e C5q E5q | B4q. D5e E5q G5q | A5q. F5e C5q F5q |"
                "E5q. C5e E5q G5q | G5q. F#5e C5q C5q | C5q. E5e D5q F#5q | D5h. rq", dyn="p")
    vc.play(A2, "G3h B3h | C4h G3h | D4h. G3q | A3h C4h | G3q C4q E4h | D4h C4h | G3h A3h | B3h. rq", dyn="mp")
    osti.hits(A2, "xoxxoxxo", "e", 3, "D4", "C5", dyn="p", gate=.55)
    pz.arp(A2, "b . 0 1 . 0 2 1", lo="G3", bass="E2", dyn="mp")
    gt.arp(A2, "b . 1 2 3 2 1 2", lo="D3", bass="E2", dyn="p")
    bs.bass(A2, "R - . 5 . . R . | R - . 8 . . 5 .", "e", lo="E1", dyn="mp")
    pad.pad(A2, 3, "G3", "D5", dyn="p")
    groove(A2)

    # B: 弦が大きく息を吸う
    B = s.sec("B", "Em7 | Cmaj7 | G/B | D/F# | Em7 | Am7 | Em7/G | A7sus4 A7")
    vln.play(B, "mf G5h. F#5e E5e | E5h. D5e C5e | D5q G5q B5q A5q | A5h F#5q D5q |"
                "< G5h. A5e B5e | C6h. B5e A5e | f B5q. A5e G5q F#5q | E5h. C#5q", shape=5)
    vn2.play(B, "mf G5h. F#5e E5e | E5h. D5e C5e | D5q G5q B5q A5q | A5h F#5q D5q |"
                "< G5h. A5e B5e | C6h. B5e A5e | f B5q. A5e G5q F#5q | E5h. C#5q", shape=5)
    hrn.play(B, "B3h. D4q | C4h G4h | D4h. E4q | F#4h A3h | B3q D4q E4q G4q | E4h. C4q | D4h B3h | D4h C#4h", dyn="mf")
    cl.arp(B, "2 1 0 1 2 3 2 1", lo="G4", dyn="p", hi="E6")
    hp.arp(B, "b 0 1 2 3 4 3 2", lo="G3", bass="G2", dyn="mp")
    pad.pad(B, 4, "G3", "C5", dyn="p")
    bs.play(B, "E2h. B1q | C2h. G2q | B1h. D2q | F#1h. A1q | E2h. B1q | A1h. E2q | G1h B1h | A1h. C#2q", dyn="mf")
    bp.bass(B, "R . . 5 . . 8 .", "e", lo="C2", dyn="mp")
    groove(B, full=True)
    dr.roll(B, "sn", 7, 4, "pp", "mf", rate=8)

    # C: 空白の主題の変奏(ニ長調)。八小節目、全員が口をつぐむ
    C = s.sec("主題", "D | A/C# | Bm7 | G A | D | Bm F#m | G Em7 | A7sus4 N")
    cl_theme = ("re A4e D5e E5e F#5q. E5e | D5q C#5e D5e A4h | re A4e D5e F#5e G5q. F#5e | E5q D5e E5e F#5h |"
                "re A4e D5e E5e F#5q. E5e | D5q E5e F#5e B5h | A5q G5q F#5q E5q | E5h rh")
    ob.play(C, "|".join(cl_theme.split("|")[:4]), dyn="mf")
    fl.play(C, "|".join(cl_theme.split("|")[:4]), dyn="p", oct=0)
    vln.play(C, "|".join(cl_theme.split("|")[4:]), at=4, dyn="f")
    vn2.play(C, "|".join(cl_theme.split("|")[4:]), at=4, dyn="f")
    fl.play(C, "rh A5e B5 C#6 D6 | D6q. C#6e B5h | D6q B5q A5q G5q | A5h rh", at=4, dyn="mp")
    vc.play(C, "D3h F#3q A3q | E3h C#3h | D3h F#3h | G3h E3h | F#3h A3h | D4h C#4q A3q | B3q D4q E4q G4q | D4h rh", dyn="mp")
    hp.arp(C, "0 2 1 3 2 4 3 5 4 3 2 4 3 2 1 2", lo="D4", unit="s", dyn="p", bars=(0, 7))
    gt.arp(C, "b 0 1 2 3 2 1 0", lo="A3", bass="E2", dyn="p", bars=(0, 7))
    pad.pad(C, 3, "F#3", "D5", dyn="p", bars=(0, 4))
    pad.pad(C, 4, "F#3", "D5", dyn="mp", bars=(4, 8))
    hrn.play(C, "A3w | F#3h A3h | D4q B3q G3h | A3h rh", at=4, dyn="mp")
    bs.play(C, "D2h. A1q | C#2h. A1q | B1h. F#1q | G1h A1h | D2h. A1q | B1h F#1h | G1h E1h | A1h rh", dyn="mp")
    bp.bass(C, "R . . 5 . . 8 .", "e", lo="C2", dyn="p", bars=(4, 7))
    groove(C, bars=(4, 7))
    sh.grid(C, {"shaker": "oxoxoxox"}, unit="e", dyn="mp", bars=(0, 4))

    # A3: もう一度歩きだす。全員で
    A3 = s.sec("A3", "G | Cadd9 | G/B | F | C | G/B Am7 | C D | G")
    vln.play(A3, mel_a2, dyn="f")
    vn2.play(A3, mel_a2, dyn="mf", oct=-1)
    fl.play(A3, mel_a2, dyn="f")
    ob.play(A3, "B4q. D5e D5q D5q | C5q. B4e C5q E5q | B4q. D5e E5q G5q | A5q. F5e C5q F5q |"
                "E5q. C5e E5q G5q | G5q. F#5e C5q C5q | C5q. E5e D5q F#5q | D5h. rq", dyn="mp")
    hrn.play(A3, "G3h D4h | E4h C4h | D4h G4h | F4h. C4q | E4h C4h | D4h E4h | G3h A3h | B3h. rq", dyn="mf")
    osti.hits(A3, "xoxxoxxo", "e", 3, "D4", "C5", dyn="mp", gate=.55)
    pz.arp(A3, "b . 0 1 . 0 2 1", lo="G3", bass="E2", dyn="mp")
    hp.arp(A3, "0 1 2 3 4 3 2 1", lo="G4", dyn="p")
    pad.pad(A3, 3, "G3", "D5", dyn="p")
    bs.bass(A3, "R - . 5 . . R . | R - . 8 . . 5 .", "e", lo="E1", dyn="mf")
    bp.bass(A3, "R . . 5 . . R . | R . . 8 . . 5 .", "e", lo="C2", dyn="mp")
    groove(A3, full=True)
    dr.hit(A3, 0, "crash", "p")
    return s
