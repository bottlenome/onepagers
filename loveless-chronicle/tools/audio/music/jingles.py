"""短い曲(ループしない)。1.5〜6秒。

どれも最後の一音の約束を守る。主題の頭を使う j_victory と j_fragment は、主音(D)に降りないで終わる。
"""
from lc.score import Song


def _s(id, title, bpm, meter=4, tail=1.6, **kw):
    s = Song(id, title, bpm=bpm, meter=meter, loop=False, **{"room": "hall", "lufs": -16.5, "kbps": 96, **kw})
    s.tail = tail
    return s


def j_victory():
    """勝った。主題の頭が胸を張って駆け出す(三度の音で終わり、まだ先がある)"""
    s = _s("j_victory", "勝利", 160, tail=1.7)
    tp = s.part("トランペット", "trumpet", level=-18.5, pan=.1, rev=.3, lp=7000)
    t2 = s.part("トランペット2", "trumpet", level=-22.5, pan=.24, rev=.3, role="ctr", lp=6000)
    hr = s.part("ホルン", "horns", level=-20, pan=-.22, rev=.34, role="ctr")
    st = s.part("弦", "strings", level=-21, pan=-.1, rev=.3, role="pad", rel=.6)
    hp = s.part("ハープ", "harp", level=-24, pan=-.36, rev=.3, role="acc")
    bs = s.part("低音", "tuba", level=-23, pan=0, rev=.16, role="bass")
    tm = s.part("ティンパニ", "timp", level=-22, pan=.06, rev=.26, role="perc", evenness=.3)
    kt = s.part("太鼓", "orchkit", level=-25, pan=0, rev=.28)
    A = s.sec("A", "D | G A")
    tp.play(A, "A4q F#5q. E5e D5e E5e | G5q. F#5e E5q A5q", dyn="f")
    t2.play(A, "F#4q D5q. C#5e A4e C#5e | D5q. D5e C#5q E5q", dyn="f")
    hr.play(A, "D4q F#4q A4h | B4q. A4e A4q G4q", dyn="f")
    st.pad(A, 4, "A3", "F#5", dyn="mf")
    bs.play(A, "D2h D2h | G1h A1h", dyn="f")
    tm.play(A, "D3q D3q rh | G2q rq A2q A2q", dyn="f")
    kt.grid(A, {"sn": "x.xxx...x.x.x.xx|x..x..x.x.xxxxxx"}, unit="s", dyn="mp")
    B = s.sec("着地", "D", meter=2)
    tp.play(B, "F#5h", dyn="f")
    t2.play(B, "D5h", dyn="f")
    hr.play(B, "[F#4 A4]h", dyn="f")
    st.play(B, "[A3 D4 F#4 D5]h", dyn="mf")
    hp.play(B, "D4s F#4 A4 D5 F#5 A5 D6 F#6", dyn="mf")
    bs.play(B, "D2h", dyn="f")
    tm.play(B, "D3e A2e D3q", dyn="f")
    kt.hit(B, 0, "crash", "mf")
    kt.hit(B, 0, "sn", "mf")
    return s


def j_gameover():
    """倒れた。主題の終わりの下り坂だけが短調で鳴り、やはり最後の一音がない"""
    s = _s("j_gameover", "頁が閉じる", 100, tail=1.85, lufs=-19, kbps=88, room="church", wet=1.0)
    p = s.part("ピアノ", "piano", level=-18, pan=0, rev=.36, pedal=True)
    v = s.part("弦", "slowstr", level=-22, pan=-.1, rev=.42, role="pad", rel=.8)
    c = s.part("チェロ", "cello", level=-21, pan=.2, rev=.36, role="ctr")
    b = s.part("低音", "cbass", level=-24, pan=0, rev=.2, role="bass")
    t = s.part("太鼓", "taiko", level=-24, pan=0, rev=.4, role="perc")
    A = s.sec("A", "Gm9 Em7b5")
    p.play(A, "A5q G5q F5q E5q", dyn="mf", shape=4)
    p.play(A, "[G2 D3]h [E2 Bb2]h", dyn="p", strum=16)
    v.pad(A, 3, "Bb3", "D5", dyn="p", avoid=False)
    c.play(A, "Bb3q D4q G3h", dyn="mp")
    b.play(A, "G1h E1h", dyn="mp")
    B = s.sec("空白", "A7sus4", meter=2)
    p.play(B, "E5h", dyn="mp")
    p.play(B, "[A1 E2 D3 G3]h", dyn="p", strum=22)
    v.play(B, "[A3 D4 G4]h", dyn="p")
    c.play(B, "D3h", dyn="mp")
    b.play(B, "A1h", dyn="mp")
    t.hit(B, 0, "C2", "mp")
    s.rit(A.beat(.5), B.end, 78)
    return s


def j_inn():
    """宿で眠る。まぶたが落ちて、朝になる"""
    s = _s("j_inn", "おやすみ", 122, meter=3, tail=1.2, lufs=-19, kbps=88, room="chamber")
    fl = s.part("フルート", "flute", level=-19, pan=.1, rev=.34)
    ce = s.part("チェレスタ", "celesta", level=-22, pan=.2, rev=.4, role="acc")
    hp = s.part("ハープ", "harp", level=-21, pan=-.18, rev=.34, role="acc")
    st = s.part("弦", "slowstr", level=-25, pan=0, rev=.4, role="pad", rel=.7)
    A = s.sec("A", "F | Bb C7 . | F")
    fl.play(A, "C5q A5q. G5e | F5q G5e F5 E5q | F5h.", dyn="mp")
    hp.play(A, "F2e C3 A3 C4 F4 A4 | Bb2e F3 E3 G3 Bb3 C4 | F2e C3 F3 A3 C4 F4", dyn="mp")
    st.pad(A, 3, "A3", "D5", dyn="p")
    ce.play(A, "rh. | rh. | rq C6e F6 A6 C7", dyn="p")
    s.rit(A.beat(2), A.end, 104)
    return s


def j_levelup():
    """強くなった。三段跳び"""
    s = _s("j_levelup", "身体が思い出す", 156, tail=1.2, lufs=-16.5)
    gl = s.part("鉄琴", "glock", level=-22, pan=.24, rev=.36)
    tp = s.part("トランペット", "trumpet", level=-20, pan=.08, rev=.28, lp=6500)
    st = s.part("弦", "strings", level=-20, pan=-.14, rev=.3, role="pad", rel=.6)
    hp = s.part("ハープ", "harp", level=-20, pan=-.3, rev=.3, role="acc")
    hr = s.part("ホルン", "horns", level=-22, pan=-.2, rev=.3, role="ctr")
    bs = s.part("低音", "cbass", level=-23, pan=0, rev=.14, role="bass")
    kt = s.part("鈴", "orchkit", level=-29, pan=.1, rev=.36)
    A = s.sec("A", "Bb C")
    tp.play(A, "F4e Bb4 D5q G4e C5 E5q", dyn="f")
    gl.play(A, "D6e F6 Bb6q E6e G6 C7q", dyn="f")
    st.play(A, "[D4 F4 Bb4]h [E4 G4 C5]h", dyn="f")
    hr.play(A, "Bb3h C4h", dyn="f")
    hp.play(A, "Bb3s D4 F4 Bb4 D5 F5 Bb5 D6 C4s E4 G4 C5 E5 G5 C6 E6", dyn="f")
    bs.play(A, "Bb1h C2h", dyn="f")
    B = s.sec("着地", "D", meter=2)
    tp.play(B, "[F#5 D5]h", dyn="f")
    gl.play(B, "D6e3 F#6e3 A6e3 D7q", dyn="f")
    st.play(B, "[F#4 A4 D5]h", dyn="f")
    hr.play(B, "[D4 F#4]h", dyn="f")
    hp.play(B, "D4s F#4 A4 D5 F#5 A5 D6 F#6", dyn="f")
    bs.play(B, "D2h", dyn="f")
    kt.hit(B, 0, "crash2", "mp")
    kt.hit(B, 0, "tri", "f")
    return s


def j_jobchange():
    """転職の儀式。何かがほどけ、何かが刻まれる"""
    s = _s("j_jobchange", "刻む", 100, tail=2.0, lufs=-18, room="church", wet=.8)
    ch = s.part("合唱", "ahh", level=-19, pan=0, rev=.5, role="pad", lp=6000)
    vo = s.part("声", "ooh", level=-19, pan=0, rev=.5, lp=4500)
    hp = s.part("ハープ", "harp", level=-21, pan=-.3, rev=.4, role="acc")
    ce = s.part("チェレスタ", "celesta", level=-22.5, pan=.32, rev=.46, role="acc")
    be = s.part("鐘", "chbell", level=-22, pan=.1, rev=.5, role="perc")
    bs = s.part("低音", "cbass", level=-23, pan=0, rev=.2, role="bass")
    rv = s.part("逆さの金物", "revcym", level=-27, pan=0, rev=.3, role="perc")
    A = s.sec("A", "Bm9 G#m7b5")
    vo.play(A, "F#4q C#5q B4q D5q", dyn="mp")
    ch.pad(A, 4, "A3", "F#5", dyn="mp", avoid=False)
    hp.play(A, "B2s F#3 B3 C#4 D4 F#4 A4 C#5 D5 F#5 G#5 B5 D6 F#6 G#6 B6", dyn="mp")
    be.hit(A, 0, "B3", "mp", d=3)
    bs.play(A, "B1h G#1h", dyn="mp")
    rv.hit(A, 0, "C4", "mp", beat=1.0, d=3)
    B = s.sec("刻印", "Emaj7#11", meter=2)
    vo.play(B, "D#5h", dyn="mp")
    ch.play(B, "[B3 E4 G#4 A#4]h", dyn="mp")
    hp.play(B, "E3s B3 D#4 G#4 A#4 B4 D#5 G#5", dyn="mp")
    ce.play(B, "rs G#6s A#6 B6 D#7q", dyn="mp")
    be.hit(B, 0, "E4", "mf", d=4)
    bs.play(B, "E1h", dyn="mp")
    return s


def j_item():
    """見つけた"""
    s = _s("j_item", "みつけた", 150, tail=.75, room="chamber")
    ce = s.part("チェレスタ", "celesta", level=-19, pan=.1, rev=.34)
    hp = s.part("ハープ", "harp", level=-20.5, pan=-.24, rev=.3, role="acc")
    gl = s.part("鉄琴", "glock", level=-26, pan=.26, rev=.36, role="acc")
    fl = s.part("フルート", "flute", level=-22, pan=0, rev=.3, role="ctr")
    A = s.sec("A", "Gadd9 . . D")
    ce.play(A, "G5s A5 B5e D6e F#6h re", dyn="f")
    hp.play(A, "G3s D4 G4 A4 B4e D5e D4s F#4 A4 D5 F#5q", dyn="mf")
    gl.play(A, "rq re D6e F#6h", dyn="mp")
    fl.play(A, "D5q. A5e+h", dyn="mp")
    return s


def j_fragment():
    """失くした言葉の、ひとかけら。主題の頭が光り、どこにも着地せずに浮かぶ"""
    s = _s("j_fragment", "ひとかけら", 102, tail=2.0, lufs=-18, room="church", wet=1.0)
    mb = s.part("オルゴール", "mbox", level=-18.5, pan=.06, rev=.46)
    ce = s.part("チェレスタ", "celesta", level=-23, pan=.3, rev=.5, role="acc")
    st = s.part("弦", "slowstr", level=-21.5, pan=0, rev=.46, role="pad", rel=.8)
    ch = s.part("合唱", "ooh", level=-23.5, pan=0, rev=.5, role="pad", lp=3500)
    hp = s.part("ハープ", "harp", level=-22, pan=-.3, rev=.4, role="acc")
    bs = s.part("低音", "cbass", level=-25, pan=0, rev=.2, role="bass")
    A = s.sec("A", "D/F#")
    mb.play(A, "A5q F#6q. E6e D6e C#6", dyn="mf")
    st.pad(A, 4, "A3", "F#5", dyn="mp", avoid=False)
    ch.pad(A, 3, "A3", "D5", dyn="mp", avoid=False)
    hp.play(A, "F#2e D3 A3 D4 F#4 A4 D5 F#5", dyn="mp")
    bs.play(A, "F#1w", dyn="mp")
    B = s.sec("宙", "Gmaj9", meter=2)
    mb.play(B, "A5h", dyn="mf")
    st.play(B, "[B3 D4 F#4 A4]h", dyn="mp")
    ch.play(B, "[B3 D4 A4]h", dyn="mp")
    hp.play(B, "G2s D3 B3 F#4 A4 B4 D5 F#5", dyn="mp")
    ce.play(B, "re F#6s A6 B6e D7e", dyn="p")
    bs.play(B, "G1h", dyn="mp")
    s.rit(A.beat(.5), B.end, 84)
    return s


def j_quest():
    """頼まれごとが片づいた"""
    s = _s("j_quest", "頼まれごと", 132, tail=1.1, room="chamber", lufs=-17)
    fl = s.part("フルート", "flute", level=-18.5, pan=.1, rev=.3)
    ob = s.part("オーボエ", "oboe", level=-22, pan=-.12, rev=.3, role="ctr")
    cl = s.part("クラリネット", "clarinet", level=-23, pan=.24, rev=.28, role="ctr")
    pz = s.part("ピチカート", "pizz", level=-21, pan=0, rev=.24, role="bass")
    hp = s.part("ハープ", "harp", level=-22, pan=-.3, rev=.3, role="acc")
    gl = s.part("鉄琴", "glock", level=-28, pan=.3, rev=.36, role="acc")
    A = s.sec("A", "C D")
    fl.play(A, "E5e' G5e' C6q. B5e A5q", dyn="f")
    ob.play(A, "C5e' E5e' G5q. G5e F#5q", dyn="mf")
    cl.play(A, "G4e' C5e' E5q. D5e D5q", dyn="mf")
    pz.play(A, "C3q G3q D3q A2q", dyn="f")
    B = s.sec("着地", "G", meter=2)
    fl.play(B, "B5h", dyn="f")
    ob.play(B, "G5h", dyn="mf")
    cl.play(B, "D5h", dyn="mf")
    pz.play(B, "G2q G3q", dyn="f")
    hp.play(B, "G3s B3 D4 G4 B4 D5 G5 B5", dyn="mf")
    gl.play(B, "D6e G6 B6q", dyn="mp")
    return s


ALL = dict(j_victory=j_victory, j_gameover=j_gameover, j_inn=j_inn, j_levelup=j_levelup,
           j_jobchange=j_jobchange, j_item=j_item, j_fragment=j_fragment, j_quest=j_quest)
