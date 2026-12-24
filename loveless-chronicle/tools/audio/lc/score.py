"""楽譜の書き方(DSL)と演奏づけ。

    s = Song("town1", "始まりの町", bpm=126, meter=3, key="G")
    fl = s.part("笛", "recorder", level=-19, pan=.12)
    A = s.sec("A", "G | D/F# | Em7 | D")
    fl.play(A, "D5q B4e D5e G5q | F#5q. E5e D5q | ...", dyn="mf")

旋律の書式(空白区切り。| は小節線で、拍数が合わないとエラーになる):
    A4q     音名+オクターブ+長さ。w h q e s t = 全・2分・4分・8分・16分・32分
    A4q.    付点。q3 e3 s3 は3連符。h+e のように + でつなぐとタイ
    A4      長さを省くと直前と同じ
    rq      休符      [D4 F#4 A4]h  重音
    後置記号  '  短く   _  十分に保つ   >  強く   ~  次へなめらかに重ねる   ?  弱く
             !  和音とぶつかるのは意図どおり(check.py への注記)
             (C5)  前打音: (C5)D5q
    pp p mp mf f ff   強弱。 p < ... f のように < か > を挟むと次の記号まで連続的に変化
    ,       息つぎ(フレーズの切れ目)
"""
import bisect
import random
import re
import zlib

import numpy as np

from . import theory as T
from .insts import DRUM, DRUM_ORCH, INST

DUR = {"w": 4.0, "h": 2.0, "q": 1.0, "e": 0.5, "s": 0.25, "t": 0.125}
DYN = {"ppp": 26, "pp": 38, "p": 52, "mp": 65, "mf": 78, "f": 93, "ff": 108, "fff": 120}
_DUR = re.compile(r"^([whqest])(3?)(\.{0,2})$")
_TOK = re.compile(r"^((?:\([^)]*\))?)(\[[^\]]*\]|[A-G][#b]*-?\d|r)((?:[whqest]3?\.{0,2}\+?)*)([!'_>~?]*)$")


def dur_of(text):
    total = 0.0
    for p in text.split("+"):
        if not p:
            continue
        m = _DUR.match(p)
        if not m:
            raise ValueError(f"長さが読めません: {text!r}")
        v = DUR[m[1]]
        if m[2]:
            v *= 2 / 3
        v *= {0: 1, 1: 1.5, 2: 1.75}[len(m[3])]
        total += v
    return total


class Note:
    __slots__ = ("t", "d", "p", "v", "flags", "off", "sec", "ms")

    def __init__(self, t, d, p, v, flags="", off=None, sec=None, ms=0.0):
        self.t, self.d, self.p, self.v = t, d, p, v
        self.flags, self.off, self.sec, self.ms = flags, off, sec, ms


class Section:
    def __init__(self, song, name, start, meter, chords):
        self.song, self.name, self.start, self.meter = song, name, start, meter
        self.chords = []                      # (開始拍, 終了拍, Chord) 曲頭からの拍
        self.bars = 0
        self.parse(chords)

    def parse(self, text):
        prev = None
        bars = [b.strip() for b in text.strip().strip("|").split("|")]
        for b in bars:
            toks = b.split()
            if toks == ["%"]:
                toks = self._last
            self._last = toks
            step = self.meter / len(toks)
            for i, tk in enumerate(toks):
                a = self.start + self.bars * self.meter + i * step
                if tk == ".":
                    s0, _, c0 = self.chords[-1]
                    self.chords[-1] = (s0, a + step, c0)
                    continue
                if tk == "N":
                    prev = None
                    self.chords.append((a, a + step, None))
                    continue
                c = T.Chord(tk)
                if prev is not None and prev.text == tk and i > 0:
                    s0, _, c0 = self.chords[-1]
                    self.chords[-1] = (s0, a + step, c0)
                else:
                    self.chords.append((a, a + step, c))
                prev = c
            self.bars += 1

    @property
    def end(self):
        return self.start + self.bars * self.meter

    def beat(self, bar):
        return self.start + bar * self.meter

    def chord_at(self, t):
        for a, b, c in self.chords:
            if a - 1e-6 <= t < b - 1e-6:
                return a, b, c
        return self.chords[-1]


class Song:
    def __init__(self, id, title, bpm, meter=4, loop=True, lufs=-17.0, room="hall", wet=1.0,
                 kbps=96, seed=None, master=None, over=3.6, hum=1.0):
        """meter は1小節の四分音符の数(6/8 なら 3)。over はループの継ぎ目に使う重なりの秒数"""
        self.id, self.title, self.meter, self.loop = id, title, meter, loop
        self.lufs, self.room, self.wet, self.kbps = lufs, room, wet, kbps
        self.seed = zlib.crc32((seed or id).encode())
        self.master = master or {}
        self.over = over
        self.hum = hum
        self.parts, self.secs = [], []
        self.pos = 0.0
        self.loop_beat = 0.0
        self.tempi = [(0.0, float(bpm))]      # (拍, bpm)
        self.ramps = []                       # (拍0, 拍1, bpm0, bpm1)
        self.tail = 3.5                       # 一度きりの曲の余韻
        self.synths = []                      # numpy で直接足す音(名前, 関数, 音量, …)
        self.lifts = []                       # 節ごとの全体の上げ下げ [(節, dB)]

    # ---- 構成 ----
    def sec(self, name, chords, meter=None, bpm=None):
        m = meter or self.meter
        if bpm:
            self.tempo(self.pos, bpm)
        x = Section(self, name, self.pos, m, chords)
        self.secs.append(x)
        self.pos = x.end
        return x

    def loop_here(self):
        """ここからがループ本体(これより前は前奏)"""
        self.loop_beat = self.pos

    def lift(self, sec, dB):
        """節まるごとの音量を上げ下げする。前奏が細すぎるときに使う(次の節の入りで自然に退く)"""
        self.lifts.append((sec, dB))

    def tempo(self, beat, bpm):
        self.tempi = [t for t in self.tempi if abs(t[0] - beat) > 1e-6] + [(beat, float(bpm))]
        self.tempi.sort()

    def rit(self, b0, b1, bpm1, back=None):
        """b0〜b1拍で bpm1 まで緩め(速め)、b1 で back(省略時は元の速さ)に戻す"""
        self.ramps.append((b0, b1, None, float(bpm1)))
        cur = [v for b, v in self.tempi if b <= b0 + 1e-6][-1]
        self.ramps[-1] = (b0, b1, cur, float(bpm1))
        self.tempo(b1, back or cur)

    def part(self, name, inst, level=-24, pan=0.0, rev=0.3, **kw):
        p = Part(self, name, inst, level, pan, rev, **kw)
        self.parts.append(p)
        return p

    def layer(self, name, fn, level=-26, rev=0.3, pan=0.0, **kw):
        """numpy で合成した音の層。fn(song, clock, n) -> (2, n) の配列。clock(拍) は秒を返す"""
        self.synths.append(dict(name=name, fn=fn, level=level, rev=rev, pan=pan, **kw))

    # ---- 時間 ----
    def clock(self):
        """拍 -> 秒 の換算関数"""
        end = self.pos + 64
        g = np.arange(0, int(end * 48) + 1) / 48.0
        bpm = np.empty_like(g)
        bs = [b for b, _ in self.tempi]
        for i, b in enumerate(g):
            bpm[i] = self.tempi[max(0, bisect.bisect_right(bs, b + 1e-6) - 1)][1]
        for b0, b1, v0, v1 in self.ramps:
            m = (g >= b0 - 1e-6) & (g < b1 - 1e-6)
            bpm[m] = v0 + (v1 - v0) * (g[m] - b0) / (b1 - b0)
        sec = np.concatenate([[0.0], np.cumsum(60.0 / 48.0 / bpm[:-1])])
        return lambda x: np.interp(x, g, sec)

    def chords(self):
        out = []
        for s in self.secs:
            out += [c for c in s.chords]
        return out

    def notes(self, *roles):
        return [(p, n) for p in self.parts if not roles or p.role in roles for n in p.notes]


class Part:
    def __init__(self, song, name, inst, level, pan, rev, role=None, width=None, eq=(), hp=None, lp=None,
                 lead=None, hum=5.0, swell=None, vib=0.0, comp=0.0, oct=0, pedal=False, ring=None,
                 cut=0, delay=None, tone=None, evenness=0.6, layered=False, att=None, rel=None, lo=None):
        self.song, self.name, self.inst = song, name, inst
        self.i = dict(INST[inst])
        if lo:                                # 音域の下限をこの曲だけ広げる(加工して使うとき)
            self.i["lo"] = T.midi(lo)
        self.level, self.pan, self.rev = level, pan, rev
        kind = self.i["kind"]
        self.role = role or ("perc" if kind == "drum" else "mel")
        self.width = self.i["width"] if width is None else width
        self.eq = list(self.i["eq"]) + list(eq)
        self.hp = self.i["hp"] if hp is None else hp
        self.lp = lp
        self.lead = self.i["lead"] if lead is None else lead
        self.hum = hum
        self.swell = (2.2 if kind == "sus" and self.role in ("mel", "ctr") else 0.0) if swell is None else swell
        self.vib, self.comp, self.oct, self.pedal, self.cut = vib, comp, oct, pedal, cut
        # 立ち上がりと余韻の長さの倍率。弦や声の余韻は、旋律では短くしないと隣の音とにじむ
        self.att = att or 1.0
        self.rel = rel or (self.i["rel"] if self.role in ("mel", "ctr") else 1.0)
        self.ring = self.i["ring"] if ring is None else ring
        self.delay, self.tone, self.evenness = delay, tone, evenness
        self.layered = layered                # 他パートの重ね(検査で二重に数えない)
        self.notes = []
        self.autos = []                       # (拍, dB)
        self.rng = random.Random(song.seed ^ zlib.crc32(name.encode()))

    # ---- 基本 ----
    def add(self, t, d, p, v, flags="", sec=None, ms=0.0):
        self.notes.append(Note(t, d, int(p), max(1, min(127, v)), flags, None, sec, ms))

    def _human(self, amt=3.0):
        return self.rng.gauss(0, amt) * self.song.hum

    def play(self, sec, text, at=0.0, dyn="mf", oct=0, vel=0, shape=5.0, gate=None, strum=0.0, check=True, tr=0, trem=0):
        """旋律を書く。at は何小節目からか(0 始まり)。tr は半音の移調、trem は1拍あたりの連打数(マンドリンなど)"""
        m = sec.meter
        t0 = t = sec.beat(at)
        bar0 = t
        last = 1.0
        cur, marks, evs, phrase, phrases = DYN[dyn], [], [], [], []
        hair = False
        marks.append((t, cur, False))
        for tok in _split(text):
            if tok == "|":
                ln = t - bar0
                if check and abs(ln - m) > 1e-4 and ln > 1e-6:
                    raise ValueError(f"[{self.song.id}/{self.name}/{sec.name}] "
                                     f"{(bar0 - sec.start) / m + 1:.0f}小節目の長さが {ln:g} 拍です({m} 拍のはず): {text[:60]}")
                bar0 = t
                continue
            if tok in DYN:
                marks.append((t, DYN[tok], hair))
                hair = False
                continue
            if tok in "<>" and len(tok) == 1:
                hair = True
                continue
            if tok == ",":
                if phrase:
                    phrases.append(phrase)
                    phrase = []
                if evs:
                    evs[-1][4] += "'" if evs[-1][1] <= .5 else "b"
                continue
            mt = _TOK.match(tok)
            if not mt:
                raise ValueError(f"[{self.song.id}/{self.name}] 読めない記号: {tok!r}")
            grace, body, dtx, flg = mt.groups()
            d = dur_of(dtx) if dtx else last
            last = d
            if body == "r":
                if phrase:
                    phrases.append(phrase)
                    phrase = []
                t += d
                continue
            ps = [T.midi(x) for x in body[1:-1].split()] if body[0] == "[" else [T.midi(body)]
            if grace:
                gs = [T.midi(x) for x in grace[1:-1].split()]
                for k, g in enumerate(gs):
                    evs.append([t - 0.11 * (len(gs) - k), 0.13, [g], None, "g"])
            phrase.append(len(evs))
            evs.append([t, d, ps, None, flg])
            t += d
        if phrase:
            phrases.append(phrase)
        ln = t - bar0
        if check and abs(ln - m) > 1e-4 and ln > 1e-6:
            raise ValueError(f"[{self.song.id}/{self.name}/{sec.name}] 最後の小節の長さが {ln:g} 拍です({m} 拍のはず): …{text[-50:]}")
        if t > sec.end + 1e-4:
            raise ValueError(f"[{self.song.id}/{self.name}/{sec.name}] セクションからはみ出しています "
                             f"({(t - sec.start) / m:.2f} / {sec.bars} 小節)")
        # 強弱: 記号の列を補間
        mt_, mv, mh = zip(*marks)

        def level_at(x):
            k = max(0, bisect.bisect_right(mt_, x + 1e-6) - 1)
            v = mv[k]
            if k + 1 < len(marks) and mh[k + 1]:
                f = (x - mt_[k]) / max(1e-6, mt_[k + 1] - mt_[k])
                v = v + (mv[k + 1] - v) * f
            return v
        # フレーズの山: 真ん中より少し後ろに向かって強く、終わりは弱く
        arc = {}
        for ph in phrases:
            a, b = evs[ph[0]][0], evs[ph[-1]][0] + evs[ph[-1]][1]
            tops = [max(evs[k][2]) for k in ph]
            mean = sum(tops) / len(tops)
            for k, top in zip(ph, tops):
                x = (evs[k][0] - a) / max(1e-6, b - a)
                arc[k] = shape * (np.sin(np.pi * min(1.0, x / 1.25) ** 0.9) - 0.45) + np.clip((top - mean) * .45, -4, 5)
        for k, (tt, d, ps, _, fl) in enumerate(evs):
            pos = (tt - sec.start) % m
            v = level_at(tt) + vel + arc.get(k, 0)
            if fl != "g":
                v += 4 if pos < 1e-3 else (1.5 if abs(pos - round(pos)) < 1e-3 else -2)
            v += (13 if ">" in fl else 0) - (16 if "?" in fl else 0) - (8 if fl == "g" else 0)
            sus = self.i["kind"] == "sus"
            if "'" in fl:
                g = d * (.5 if sus else .55)
            elif "b" in fl:
                g = max(d * .7, d - .18)
            elif gate:
                g = d * gate
            else:
                g = d
                if sus and "_" not in fl:
                    nx = evs[k + 1] if k + 1 < len(evs) else None
                    if nx and abs(nx[0] - tt - d) < 1e-3:
                        g = d - .06 if set(nx[2]) & set(ps) else d + (.10 if "~" in fl else .035)
                    else:
                        g = d - .05
            if trem and d > 1.6 / trem and fl != "g":
                k_ = int(round(d * trem))
                for q in range(k_):
                    for p in ps:
                        self.add(tt + q / trem, .9 / trem, p + tr + 12 * (oct + self.oct),
                                 v + (2 if q == 0 else (-7 if q % 2 else -3)) + 3 * np.sin(np.pi * q / k_) + self._human(2.2),
                                 fl if q == 0 else "g", sec)
                continue
            for j, p in enumerate(sorted(ps)):
                self.add(tt, g, p + tr + 12 * (oct + self.oct), v + self._human(2.2) - (0 if j == len(ps) - 1 else 5), fl,
                         sec, strum * j)
        return t

    # ---- 伴奏の型 ----
    def _steps(self, sec, bars):
        a, b = bars or (0, sec.bars)
        return sec.beat(a), sec.beat(b)

    def _vset(self, sec, n, lo, hi, avoid=True, open_=False, center=None, bars=None, chords=None):
        """この区間の和音を n 声で連結した [(開始, 終了, Chord, 音の組)]"""
        t0, t1 = self._steps(sec, bars)
        cs = [(max(a, t0), min(b, t1), c) for a, b, c in (chords or sec.chords) if c and b > t0 + 1e-6 and a < t1 - 1e-6]
        av = None
        if avoid:
            mel = [n_ for p, n_ in self.song.notes("mel") if p is not self]
            av = [[n_.p for n_ in mel if n_.t < b - .05 and n_.t + n_.d > a + .05 and n_.d >= .45] for a, b, _ in cs]
        lo_, hi_ = T.midi(lo), T.midi(hi)
        basses = [T.near(c.bass, 40, 28, 52) for _, _, c in cs]
        vs = T.voice_lead([c for _, _, c in cs], n, lo_, hi_, av, basses, open_, center)
        return [(a, b, c, v) for (a, b, c), v in zip(cs, vs)]

    def pad(self, sec, n=4, lo="G3", hi="E5", dyn="p", tie=True, gate=None, avoid=True, bars=None, open_=False,
            roll=0.0, center=None, voices=None, vel=0):
        """和音を保続する。隣り合う和音で同じ音は、弾き直さずつなぐ。
        voices=(0,2) のように書くと、その声部だけを受け持つ(内声の振り分け用)"""
        seq = self._vset(sec, n, lo, hi, avoid, open_, center, bars)
        v0 = DYN[dyn] + vel
        live = {}
        out = []
        for i, (a, b, c, v) in enumerate(seq):
            use = [p for k, p in enumerate(v) if voices is None or k in voices]
            nxt = {}
            for k, p in enumerate(use):
                if tie and p in live and abs(live[p].t + live[p].d - a) < 1e-3:
                    live[p].d = b - live[p].t
                    nxt[p] = live[p]
                else:
                    n_ = Note(a, b - a, p, max(1, min(127, v0 + self._human(2.5))), "", None, sec, roll * k)
                    out.append(n_)
                    nxt[p] = n_
            live = nxt
        for n_ in out:
            n_.d = n_.d * gate if gate else n_.d - .02
            n_.p += 12 * self.oct
        self.notes += out
        return seq

    def hits(self, sec, pat, unit="e", n=3, lo="G3", hi="E5", dyn="mp", gate=.8, strum=0.0, avoid=True, bars=None,
             by="bar", open_=False, updown=False, center=None, vel=0):
        """和音を型どおりに刻む。pat: x 普通 / X 強く / o 弱く / . 休み / - 前の音を保つ。
        小節ごとに | で区切ると順に使う"""
        seq = self._vset(sec, n, lo, hi, avoid, open_, center, bars)
        u = dur_of(unit)
        t0, t1 = self._steps(sec, bars)
        pats = [p.replace(" ", "") for p in pat.split("|")]
        up = False
        for bar_t, pt in self._bars(sec, t0, t1, pats, u, by):
            for k, ch in enumerate(pt):
                t = bar_t + k * u
                if ch in ".-" or t >= t1 - 1e-6:
                    continue
                ln = 1
                while k + ln < len(pt) and pt[k + ln] == "-":
                    ln += 1
                row = next((r for r in seq if r[0] - 1e-6 <= t < r[1] - 1e-6), None)
                if not row:
                    continue
                d = min(ln * u, row[1] - t) * gate
                v = DYN[dyn] + vel + {"x": 0, "X": 12, "o": -14}[ch]
                vs = row[3]
                order = list(range(len(vs)))
                if updown and up:
                    order.reverse()
                for j, idx in enumerate(order):
                    self.add(t, d, vs[idx] + 12 * self.oct, v + self._human() - (0 if idx == len(vs) - 1 else 3), "", sec, strum * j)
                up = not up

    def _bars(self, sec, t0, t1, pats, u, by):
        if by == "chord":
            i = 0
            for a, b, c in sec.chords:
                if b <= t0 + 1e-6 or a >= t1 - 1e-6:
                    continue
                n = int(round((b - a) / u))
                p = pats[i % len(pats)]
                yield a, (p * (n // max(1, len(p)) + 1))[:n]
                i += 1
        else:
            t, i = t0, 0
            n = int(round(sec.meter / u))
            while t < t1 - 1e-6:
                p = pats[i % len(pats)]
                yield t, (p * (n // max(1, len(p)) + 1))[:n]
                t += sec.meter
                i += 1

    def arp(self, sec, pat, unit="e", lo="A3", hi="C7", dyn="p", by="bar", bass=None, bars=None, gate=1.0, vel=0,
            accent=5.0, start=0, scale=None):
        """分散和音。pat は空白区切り: 数字=踏み段(lo 以上の和音構成音を下から 0,1,2…) / b=低音 / B=低音の5度上 /
        O=低音のオクターブ上 / . 休み / - のばす。2音同時は 0+2。小節ごとに | で区切る"""
        u = dur_of(unit)
        t0, t1 = self._steps(sec, bars)
        lo_, hi_ = T.midi(lo), T.midi(hi)
        bl = T.midi(bass) if bass else max(24, lo_ - 14)
        pats = [p.split() for p in pat.split("|")]
        n = int(round(sec.meter / u))
        if by == "chord":
            segs, i = [], 0
            for a, b, c in sec.chords:
                if b <= t0 + 1e-6 or a >= t1 - 1e-6:
                    continue
                k = int(round((b - a) / u))
                p = pats[i % len(pats)]
                segs.append((a, (p * (k // len(p) + 1))[:k]))
                i += 1
        else:
            segs, t, i = [], t0, start
            while t < t1 - 1e-6:
                p = pats[i % len(pats)]
                segs.append((t, (p * (n // len(p) + 1))[:n]))
                t += sec.meter
                i += 1
        for a0, p in segs:
            for k, tk in enumerate(p):
                t = a0 + k * u
                if tk in (".", "-") or t >= t1 - 1e-6:
                    continue
                ln = 1
                while k + ln < len(p) and p[k + ln] == "-":
                    ln += 1
                a, b, c = sec.chord_at(t)
                if c is None:
                    continue
                lad = T.ladder(c, lo_, 120)
                for one in tk.split("+"):
                    fl = ""
                    if one.endswith(">"):
                        one, fl = one[:-1], ">"
                    if one in "bBO":
                        root = bl + (c.bass - bl) % 12
                        q = {"b": root, "O": root + 12, "B": root + _fifth(c)}[one]
                    else:
                        q = lad[int(one)]
                    while q > hi_:
                        q -= 12
                    on = abs((t - sec.start) % 1.0) < 1e-3
                    v = DYN[dyn] + vel + (accent if k == 0 else (accent * .4 if on else -accent * .4)) + (12 if fl else 0)
                    self.add(t, ln * u * gate, q + 12 * self.oct, v + self._human(2.5), fl, sec)

    def bass(self, sec, pat, unit="q", lo="E1", dyn="mf", bars=None, gate=.92, by="bar", vel=0):
        """低音。R=和音の低音 / 1=根音 / 5=5度 / 3=3度 / 7=7度 / 8=オクターブ上 / a=次の和音の低音への経過音 /
        . 休み / - のばす / 小文字の後ろに > で強調"""
        u = dur_of(unit)
        t0, t1 = self._steps(sec, bars)
        lo_ = T.midi(lo)
        pats = [p.split() for p in pat.split("|")]
        n = int(round(sec.meter / u))
        segs = []
        if by == "chord":
            i = 0
            for a, b, c in sec.chords:
                if b <= t0 + 1e-6 or a >= t1 - 1e-6:
                    continue
                k = int(round((b - a) / u))
                p = pats[i % len(pats)]
                segs.append((a, (p * (k // len(p) + 1))[:k]))
                i += 1
        else:
            t, i = t0, 0
            while t < t1 - 1e-6:
                p = pats[i % len(pats)]
                segs.append((t, (p * (n // len(p) + 1))[:n]))
                t += sec.meter
                i += 1
        prev = None
        for a0, p in segs:
            for k, tk in enumerate(p):
                t = a0 + k * u
                if tk in ".-" or t >= t1 - 1e-6:
                    continue
                ln = 1
                while k + ln < len(p) and p[k + ln] == "-":
                    ln += 1
                acc = tk.endswith(">")
                tk = tk.rstrip(">")
                a, b, c = sec.chord_at(t)
                if c is None:
                    continue
                root = lo_ + (c.bass - lo_) % 12
                if prev is not None and root + 12 <= lo_ + 19 and abs(root + 12 - prev) < abs(root - prev) - 2:
                    root += 12
                if tk == "R":
                    q = root
                elif tk == "8":
                    q = root + 12
                elif tk == "a":
                    nx = sec.chord_at(min(b, sec.end - 1e-3)) if b < sec.end - 1e-3 else None
                    if nx is None:
                        i2 = self.song.secs.index(sec) + 1
                        nx = self.song.secs[i2].chords[0] if i2 < len(self.song.secs) else sec.chords[0]
                    tgt = (nx[2] or c).bass
                    goal = T.near(tgt, prev or root, lo_, lo_ + 19)
                    q = goal - 1 if (prev or root) < goal else goal + 1
                    # 半音の経過音が和音の3度と衝突するときは全音にする
                    if q % 12 not in _scale_of(c) and (q % 12) not in c.all:
                        q = goal - 2 if (prev or root) < goal else goal + 2
                else:
                    q = T.near(c.degree(tk), root + (5 if tk in "57" else 3), lo_, lo_ + 21)
                v = DYN[dyn] + vel + (5 if k == 0 else 0) + (12 if acc else 0)
                self.add(t, ln * u * gate, q + 12 * self.oct, v + self._human(), "", sec)
                prev = q

    # ---- 打楽器 ----
    def grid(self, sec, rows, unit="s", dyn="mf", bars=None, vel=0):
        """{"bd": "X...x...", ...} 1文字が unit の長さ。x 普通 / X 強く / o 弱く / g ごく弱く。
        小節ごとに | で区切ると順に使い、足りなければ繰り返す"""
        u = dur_of(unit)
        t0, t1 = self._steps(sec, bars)
        n = int(round(sec.meter / u))
        mp = DRUM_ORCH if self.inst == "orchkit" else DRUM
        for nm, pat in rows.items():
            key = mp[nm] if self.i["kind"] == "drum" else T.midi(nm)
            pats = [p.replace(" ", "") for p in pat.split("|")]
            t, i = t0, 0
            while t < t1 - 1e-6:
                p = pats[i % len(pats)]
                p = (p * (n // max(1, len(p)) + 1))[:n]
                for k, ch in enumerate(p):
                    if ch in ".-":
                        continue
                    v = DYN[dyn] + vel + {"x": 0, "X": 15, "o": -16, "g": -30}[ch]
                    self.add(t + k * u, max(u, .25), key, v + self._human(3.5), "", sec)
                t += sec.meter
                i += 1

    def roll(self, sec, key, at, beats, dyn0="pp", dyn1="f", rate=8):
        """連打。at 小節目から beats 拍、1拍 rate 打"""
        mp = DRUM_ORCH if self.inst == "orchkit" else DRUM
        k = mp[key] if self.i["kind"] == "drum" else T.midi(key)
        n = int(beats * rate)
        t = sec.beat(at)
        for i in range(n):
            x = i / max(1, n - 1)
            v = DYN[dyn0] + (DYN[dyn1] - DYN[dyn0]) * x ** 1.3
            self.add(t + i / rate, 1.0 / rate * 1.6, k, v + (3 if i % 2 == 0 else -3) + self._human(2.5), "", sec)

    def hit(self, sec, at, key, dyn="mf", d=2.0, beat=0.0, vel=0):
        """一打。at 小節目の beat 拍"""
        mp = DRUM_ORCH if self.inst == "orchkit" else DRUM
        k = mp[key] if self.i["kind"] == "drum" and key in mp else T.midi(key)
        self.add(sec.beat(at) + beat, d, k, DYN[dyn] + vel + self._human(2), "", sec)

    # ---- 音量の動き ----
    def auto(self, sec, text):
        """'0:-6 4:0 8:-3' = 小節:dB。間は直線でつなぐ"""
        for w in text.split():
            a, b = w.split(":")
            self.autos.append((sec.beat(float(a)), float(b)))
        self.autos.sort()


def _fifth(c):
    return (c.degree("5") - c.bass) % 12 or 12


def _scale_of(c):
    minor = 3 in c.ints
    return {(c.root + i) % 12 for i in ((0, 2, 3, 5, 7, 8, 10) if minor else (0, 2, 4, 5, 7, 9, 10, 11))}


def _split(text):
    """空白で切る。ただし [ ] の中と ( ) の中は切らない"""
    out, buf, depth = [], "", 0
    for ch in text.replace("|", " | "):
        if ch in "([":
            depth += 1
        if ch in ")]":
            depth -= 1
        if ch.isspace() and depth == 0:
            if buf:
                out.append(buf)
            buf = ""
        else:
            buf += ch
    if buf:
        out.append(buf)
    return out
