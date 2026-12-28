"""楽譜 → ステム → ミックス → マスター → ループの切り出し。"""
import os
import subprocess

import numpy as np

from . import calib, dsp
from .dsp import SR, db, undb
from .fluid import BLOCK, Synth

FRAME = 1152          # MP3 の1フレーム(= 64標本 × 18)
PRE = 0.10            # 先頭の余白(秒)。発音の遅い楽器を前倒しするぶん
XF = 0.20             # 継ぎ目の手前で1周目の波形へ寄せていく時間
HOLD = 0.12           # 寄せ終えてから継ぎ目までの余裕(復号の遅れが取り除かれない環境でも継ぎ目がずれない)


class Plan:
    """拍と秒とサンプルの対応。ループは1周目のあとに2周目の頭だけを続けて鳴らす"""

    def __init__(self, song):
        self.song = song
        ck = song.clock()
        # ループの長さを MP3 のフレーム(1152標本)の倍数にそろえる。速さの調整は 0.02% 以内。
        # こうすると、継ぎ目の両側が同じ位置どりで圧縮され、復号したあともほぼ同じ波形になる
        raw = float(ck(song.pos) - ck(song.loop_beat)) * SR
        self.body = max(1, int(round(raw / FRAME))) * FRAME
        k = self.body / raw if song.loop else 1.0
        self.t = lambda b: PRE + float(ck(b)) * k
        self.tv = lambda b: PRE + ck(b) * k
        self.start = self.t(song.loop_beat)
        self.end = self.t(song.pos)
        if song.loop:
            self.n = int((self.end + song.over + .8) * SR)
        else:
            self.n = int((self.end + song.tail) * SR)
        self.n = (self.n + BLOCK - 1) // BLOCK * BLOCK

    def fold(self, sec):
        """2周目の時刻を1周目へ折り返す"""
        if not self.song.loop:
            return sec
        return np.where(sec > self.end, sec - self.body / SR, sec)


def part_events(part, plan, ch, cal):
    """パートの音符を fluidsynth のイベントへ"""
    song = plan.song
    cur = cal.get(part.inst)
    ev, spans = [], []
    chords = sorted({a for a, b, c in song.chords()} | {song.pos})
    rng = part.rng
    rows = []
    for n in sorted(part.notes, key=lambda n: (n.t, n.p)):
        t = plan.t(n.t) + n.ms / 1000 + rng.gauss(0, part.hum) / 1000 * song.hum - part.lead / 1000
        e = plan.t(n.t + n.d)
        if part.i["kind"] == "pluck":
            if part.pedal:                    # ペダル: 次の和音まで伸ばす
                nx = next((c for c in chords if c > n.t + n.d * .5 and c > n.t + .02), song.pos)
                e = max(e, plan.t(nx) + .05)
            e = max(e, t + part.ring)
        elif part.i["kind"] == "drum":
            e = max(e, t + .6)
        else:
            e -= part.lead / 1000 * .5
        v = n.v
        if cur is not None and part.evenness:
            v = v * undb(-cur[min(127, max(0, n.p))] * part.evenness / 2)      # 速度→音量は2乗
        rows.append([max(.004, t), max(e, t + .04), n.p, int(np.clip(round(v), 1, 127)), n.t])
    # 同じ鍵が重なるときは、前の音を先に切る
    last = {}
    for r in rows:
        k = r[2]
        if k in last and last[k][1] > r[0] - .004:
            last[k][1] = max(last[k][0] + .02, r[0] - .004)
        last[k] = r
    base = int(np.clip(8192 + part.i["tune"] / 200 * 8192, 0, 16383))
    ev.append((0, -1, ch, "pb", base, 0))
    for t, e, k, v, b in rows:
        s0, s1 = int(t * SR), int(e * SR)
        copies = [0]
        if song.loop and b >= song.loop_beat - 1e-6:
            copies.append(plan.body)
        for c in copies:
            a, z = s0 + c, s1 + c
            if a >= plan.n:
                continue
            ev.append((a, 1, ch, "on", k, v))
            ev.append((max(z, a + BLOCK), 0, ch, "off", k, 0))
            spans.append((a, z, k))
            if part.vib and (z - a) > .42 * SR:
                # 遅れてかかるビブラート
                st = a + int(.22 * SR)
                for q in range(st, z, BLOCK * 8):
                    x = (q - st) / SR
                    d = min(1.0, x / .5) * part.vib * np.sin(2 * np.pi * 5.3 * x)
                    ev.append((q, 0, ch, "pb", int(base + d / 200 * 8192), 0))
                ev.append((z, -1, ch, "pb", base, 0))
    # 2周目と重なる同じ鍵(曲末の音と曲頭の音)も切る
    ev.sort(key=lambda e: (e[0] // BLOCK, e[1]))
    return ev, spans


def _gens(p):
    g = {}
    if p.att != 1.0:
        g[34] = 1200 * np.log2(p.att)
    if p.rel != 1.0:
        g[38] = 1200 * np.log2(p.rel)
    if p.cut:
        g[8] = p.cut
    return g


def gain_curve(part, plan, spans):
    """音量の動き(dB)。自動化と、長い音のふくらみ"""
    g = np.zeros(plan.n // 32 + 1, np.float32)
    t = np.arange(len(g)) * 32 / SR
    if part.autos:
        b = np.array([x[0] for x in part.autos])
        v = np.array([x[1] for x in part.autos])
        s = plan.tv(b) + np.arange(len(b)) * 1e-6
        g += np.interp(plan.fold(t), s, v)
    if part.swell:
        sw = np.zeros_like(g)
        for a, z, _ in spans:
            d = (z - a) / SR
            if d < .8:
                continue
            i, j = a // 32, min(len(g), z // 32)
            x = np.linspace(0, 1, max(1, j - i))[:max(0, len(g) - i)]
            depth = part.swell * min(1.0, (d - .5) / 1.5)
            sw[i:i + len(x)] = depth * (np.sin(np.pi * x ** .75) - .62)
        k = np.hanning(61)
        g += np.convolve(sw, k / k.sum(), "same").astype(np.float32)
    return np.repeat(g, 32)[:plan.n] if not (part.autos or part.swell) else np.interp(
        np.arange(plan.n), np.arange(len(g)) * 32, g).astype(np.float32)


def echo(x, plan, spec):
    """拍に合わせた左右交互のこだま。spec = (拍, 減衰, 量)"""
    beats, fb, amt = spec
    d = int((plan.t(plan.song.loop_beat + beats) - plan.t(plan.song.loop_beat)) * SR)
    y = np.zeros_like(x)
    src = dsp.eq(x, [("hp", 300), ("lp", 4500)])
    g = amt
    for k in range(1, 7):
        if d * k >= x.shape[1] or g < .02:
            break
        s = src[::-1] if k % 2 else src
        m = np.array([[1.0], [.45]]) if k % 2 else np.array([[.45], [1.0]])
        y[:, d * k:] += s[:, :-d * k] * g * m
        g *= fb
    return y


def render(song, verbose=False, stems_out=None):
    """曲を描き出して (音声 (2,n), ループ開始, ループ終了, ステムの統計) を返す"""
    plan = Plan(song)
    cal = calib.load()
    parts = [p for p in song.parts if p.notes]
    syn = Synth(max(1, len(parts)))
    events, spans = [], {}
    for ch, p in enumerate(parts):
        ev, sp = part_events(p, plan, ch, cal)
        events += ev
        spans[p.name] = sp
    raw = syn.render({ch: (p.i["bank"], p.i["prog"]) for ch, p in enumerate(parts)}, events, plan.n,
                     {ch: _gens(p) for ch, p in enumerate(parts)})
    a0, a1 = int(PRE * SR), int(plan.end * SR)
    dry = np.zeros((2, plan.n), np.float32)
    send = np.zeros((2, plan.n), np.float32)
    stats = {}
    keep = {}

    def add(name, x, level, pan, width, rev):
        L = dsp.lufs(x[:, a0:a1])
        if L < -90:
            return
        g = undb(level - L)
        x = dsp.pan_stereo(x * g, pan, width)
        dry[:] += x
        if rev:
            send[:] += x * rev
        stats[name] = dict(level=level, gain=float(db(g)), bands=dsp.bands_energy(x[:, a0:a1]))
        if stems_out is not None:
            keep[name] = x.astype(np.float32)

    for ch, p in enumerate(parts):
        x = raw[ch]
        bands = [("hp", p.hp)] + list(p.eq)
        if p.lp:
            bands.append(("lp", p.lp, 0, .65))
        x = dsp.eq(x, bands)
        if p.tone:
            x = p.tone(x)
        if p.comp:
            L = dsp.lufs(x[:, a0:a1])
            x, _ = dsp.compress(x, L - 2, p.comp, .008, .12, side_hp=0)
        if p.autos or p.swell:
            x = x * undb(gain_curve(p, plan, spans[p.name]))
        if p.delay:
            x = x + echo(x, plan, p.delay)
        add(p.name, x.astype(np.float32), p.level, p.pan, p.width, p.rev)
    for s in song.synths:
        x = np.asarray(s["fn"](song, plan, plan.n), np.float32)
        if x.ndim == 1:
            x = np.stack([x, x])
        add(s["name"], x, s["level"], s["pan"], 1.0, s["rev"])
    wet = dsp.reverb(send, song.room) * song.wet
    if stems_out is not None:
        keep["(残響)"] = wet
        stems_out.update(keep)
    mixbus = dry + wet
    for sec, d in song.lifts:                 # 節の境目の前後 0.15 秒で移る
        t = np.arange(plan.n) / SR
        a, b = plan.t(sec.start) - .15, plan.t(sec.end) - .15
        if sec is song.secs[0]:
            a = -1
        mixbus = mixbus * undb(d * np.clip((t - a) / .3, 0, 1) * np.clip(1 - (t - b) / .3, 0, 1)).astype(np.float32)
    out = master(song, mixbus, plan)
    if song.loop:
        ls = int((plan.start + song.over) * SR)
        le = ls + plan.body
        out = out[:, :le + int(.45 * SR)].copy()
        # 継ぎ目: 直前で1周目の波形に寄せ、以後は1周目そのものを置く
        w = np.linspace(0, 1, int(XF * SR))
        w = w * w * (3 - 2 * w)
        same = le - int(HOLD * SR)
        i = np.arange(same - len(w), same)
        out[:, i] = out[:, i] * (1 - w) + out[:, i - plan.body] * w
        j = np.arange(same, out.shape[1])
        out[:, j] = out[:, j - plan.body]
        return out, ls / SR, le / SR, stats
    f = int(song.tail * .55 * SR)
    out[:, -f:] *= np.linspace(1, 0, f) ** 1.5
    return out, None, None, stats


def master(song, x, plan):
    m = song.master
    x = dsp.eq(x, [("hp", 26, 0, .8)] + list(m.get("eq", ())))
    a0, a1 = int(PRE * SR), int(plan.end * SR)
    x = x * undb(song.lufs - dsp.lufs(x[:, a0:a1]))
    c = m.get("comp", 1.8)
    if c > 1:
        x, _ = dsp.compress(x, song.lufs - 1.0 + m.get("th", 0), c, .03, .28)
    x = x * undb(song.lufs - dsp.lufs(x[:, a0:a1]))
    ceil = m.get("ceil", -2.4)
    y = x
    for _ in range(3):                        # 抑えたぶんを戻しながら目標の音量へ
        y, _ = dsp.limit(x, ceil)
        d = song.lufs - dsp.lufs(y[:, a0:a1])
        if abs(d) < .08:
            break
        x = x * undb(d)
    return y


# ---------------------------------------------------------------- 書き出し
def encode(x, path, kbps=96, cutoff=None, abr=True):
    """float (ch, n) -> MP3。平均ビットレート(ABR)。固定にすると規格の刻み(80/96/112…)に丸められる"""
    os.makedirs(os.path.dirname(path), exist_ok=True)
    cmd = ["ffmpeg", "-v", "error", "-y", "-f", "f32le", "-ar", str(SR), "-ac", str(x.shape[0]), "-i", "-",
           "-map_metadata", "-1", "-c:a", "libmp3lame", "-b:a", f"{kbps}k", "-compression_level", "0"]
    if abr:
        cmd += ["-abr", "1"]
    if x.shape[0] == 2:
        cmd += ["-joint_stereo", "1"]
    if cutoff:
        cmd += ["-cutoff", str(cutoff)]
    cmd += [path]
    subprocess.run(cmd, input=x.T.astype("<f4").tobytes(), check=True)


def encode_true(x, path, kbps, ceil=-1.3):
    """復号したときの音量が元と同じになるように書き出す(LAME は平均ビットレートの指定によって、だまって 0.4dB ほど下げる)"""
    want = dsp.lufs(x)
    g = 0.0
    for _ in range(3):
        encode(x * undb(g), path, kbps)
        y = decode(path, x.shape[0])
        d = want - dsp.lufs(y)
        over = dsp.true_peak(y) - ceil
        if abs(d) < .06 and over <= 0:
            break
        g += min(d, -over)
    return y


def settle(x, a, b, span=.10):
    """ループの両端を同じだけ後ろへずらし、復号した波形どうしがいちばん近い所でつなぐ
    (圧縮のしかたが1周目と2周目でわずかに違うことがあるため。ずれは最大 span 秒)"""
    i, j, n = int(round(a * SR)), int(round(b * SR)), int(span * SR)
    d = np.abs(x[:, i:i + n + 2] - x[:, j:j + n + 2]).max(0)
    k = int(np.argmin(np.maximum(d[:-1], d[1:])))              # 隣り合う2標本とも近い所
    return round((i + k) / SR, 6), round((j + k) / SR, 6)


def decode(path, ch=2):
    r = subprocess.run(["ffmpeg", "-v", "error", "-i", path, "-f", "f32le", "-ar", str(SR), "-ac", str(ch), "-"],
                       capture_output=True, check=True)
    return np.frombuffer(r.stdout, "<f4").reshape(-1, ch).T.copy()
