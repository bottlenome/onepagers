"""環境音のループ。

信号そのものを周期 N で作る(雑音は周期的なスペクトルから、出来事は端をまたいで折り返して置き、残響は巡回畳みこみ)。
だから継ぎ目は、波形として存在しない。書き出すときは前に 0.3 秒、後ろに 0.5 秒ぶんを余分に付ける。
"""
import os
import time
import zlib

import numpy as np

from lc import dsp, mix as mx

from .sfx import creak, crumple, flutter, paper
from .syn import (SR, TAU, add, band, bell, click, dec, drop, grains, ln, mix, modes, nb, norm, osc, pts, steel, sweep,
                  thump, tt, tube, voice, wander)

PRE, POST = 0.3, 0.5
KBPS = 64
LIST = {}


def amb(id, sec, lufs):
    def reg(fn):
        LIST[id] = (sec, lufs, fn)
        return fn
    return reg


# ---------------------------------------------------------------- 周期 N の道具
class Loop:
    def __init__(self, sec, r):
        self.N = int(round(sec * SR / mx.FRAME)) * mx.FRAME        # MP3 のフレームの倍数
        self.sec, self.r = self.N / SR, r
        self.t = np.arange(self.N) / SR
        self.out = np.zeros((2, self.N))
        self.wet = np.zeros((2, self.N))

    def noise(self, lo=None, hi=None, color=0.0, slope=2):
        """周期的な雑音。lo〜hi の外は slope 次のゆるい坂で落とす"""
        n = self.N
        f = np.maximum(np.fft.rfftfreq(n, 1 / SR), 1)
        a = (f / 1000) ** (color / 2)
        if lo:
            a = a / np.sqrt(1 + (lo / f) ** (2 * slope))
        if hi:
            a = a / np.sqrt(1 + (f / hi) ** (2 * slope))
        a[0] = 0
        x = np.fft.irfft(a * np.exp(1j * self.r.uniform(0, TAU, len(f))) * np.sqrt(self.r.exponential(1, len(f))), n)
        return x / x.std()

    def slow(self, rate, lo=0.0, hi=1.0, power=1.0):
        """周期的で、ゆっくり動く値(rate Hz 以下のゆらぎ)"""
        k = max(2, int(rate * self.sec))
        x = np.zeros(self.N)
        for i in range(1, k + 1):
            x += np.cos(TAU * i * self.t / self.sec + self.r.uniform(0, TAU)) * self.r.uniform(.4, 1) / i ** .4
        x = (x - x.min()) / (x.max() - x.min())
        return lo + (hi - lo) * x ** power

    def filt(self, x, fc, q=.8, mode="bp"):
        """動くフィルタ。1秒ぶん助走させて、頭と終わりの状態をそろえる"""
        p = SR
        fc = np.broadcast_to(np.asarray(fc, float), x.shape)
        return sweep(np.r_[x[-p:], x], np.r_[fc[-p:], fc], q, mode)[p:]

    def wide(self, x, y=None, w=.5):
        """左右に少し違う音を置く。w は広がり(0 で中央)"""
        if y is None:
            return np.stack([x, x])
        return np.stack([x * (1 - w / 2) + y * w / 2, x * (1 - w / 2) - y * w / 2])

    def bed(self, x, g=1.0, rev=0.0):
        x = x if x.ndim == 2 else np.stack([x, x])
        self.out += x * g
        if rev:
            self.wet += x * g * rev

    def put(self, x, at, g=1.0, pan=0.0, rev=0.0):
        """出来事を at 秒に置く。端からはみ出したぶんは頭へ回す"""
        i = (int(at * SR) + np.arange(len(x))) % self.N
        a = (np.clip(pan, -1, 1) + 1) * np.pi / 4
        for c, k in ((0, np.cos(a)), (1, np.sin(a))):
            np.add.at(self.out[c], i, x * g * k * 1.414)
            if rev:
                np.add.at(self.wet[c], i, x * g * k * 1.414 * rev)

    def rain(self, fn, rate, g=1.0, spread=.8, rev=0.0, dens=None):
        """fn() が返す短い音を、1秒に rate 個、ばらばらに降らせる"""
        n = self.r.poisson(rate * self.sec)
        for _ in range(n):
            t = self.r.uniform(0, self.sec)
            if dens is not None and self.r.random() > dens[int(t * SR) % self.N]:
                continue
            self.put(fn(), t, g, self.r.uniform(-spread, spread), rev)

    def grain(self, rate, lo, hi, tau, g=1.0, dens=None, q=2.0, power=2.0):
        """細かい粒の層を左右べつべつに"""
        for c in (0, 1):
            pad = ln(.1)
            s = np.ones(self.N) if dens is None else dens
            x = grains(self.sec + .1, self.r, rate, lo, hi, tau, np.r_[s, np.zeros(pad)], q, power)
            y = x[:self.N].copy()
            y[:len(x) - self.N] += x[self.N:]
            self.out[c] += y * g

    def finish(self, t60=0.0, wet=.5, hi=5000, lo=120):
        """巡回畳みこみの残響"""
        if t60 and np.any(self.wet):
            n = min(self.N, ln(t60 * 1.1))
            t = np.arange(n) / SR
            for c in (0, 1):
                ir = self.r.standard_normal(n)
                a, b = band(ir, lo, hi, 1), band(ir, lo, hi * .3, 1)
                w = np.clip(t / (t60 * .5), 0, 1)
                ir = (a * (1 - w) + b * w * 1.5) * 10 ** (-3 * t / t60)
                k = ln(.004)
                ir[:k] *= np.linspace(0, 1, k)
                ir /= np.sqrt((ir ** 2).sum())
                full = np.zeros(self.N)
                full[:n] = ir
                self.out[c] += np.fft.irfft(np.fft.rfft(self.wet[c]) * np.fft.rfft(full), self.N) * wet
        return self.out


# ---------------------------------------------------------------- 鳥と虫
def chirp(d, f0, f1, f2, r, trill=0.0, depth=.05, peak=.4):
    """鳥の一声: なめらかに動く高い正弦"""
    f = pts(d, [(0, f0), (d * peak, f1), (d, f2)], "exp")
    if trill:
        f = f * (1 + depth * np.sin(TAU * trill * tt(d)))
    ph = TAU * np.cumsum(f) / SR
    return (np.sin(ph) + .08 * np.sin(2 * ph)) * bell(d, .4, 1.2)


def song(r, n, lo, hi, d=(.045, .11), gap=(.03, .09)):
    """さえずり: 似た節を少しずつ変えながら続ける"""
    cells = [(r.uniform(*d), *np.exp(r.uniform(np.log(lo), np.log(hi), 3)), r.choice([0, 0, 38, 55])) for _ in range(4)]
    out = np.zeros(ln(n * (d[1] + gap[1]) + .1))
    t = 0.0
    for i in range(n):
        dd, a, b, c, tr = cells[(i // 2) % 4 if i % 5 else r.integers(4)]
        x = chirp(dd, a, b, c, r, tr)
        add(out, x, t, r.uniform(.5, 1))
        t += dd + r.uniform(*gap)
    return out[:ln(t + .02)]


def cricket(f, pulses, r, p=.0235, w=.014):
    """こおろぎ: 羽を数回こすり合わせる"""
    out = np.zeros(ln(p * pulses + .02))
    for i in range(pulses):
        t = tt(w)
        add(out, np.sin(TAU * f * (1 - .02 * t / w) * t) * bell(w, .45, 1.0), i * p, .55 + .45 * i / max(1, pulses - 1))
    return out


# ================================================================ それぞれの場所
@amb("amb_field", 22, -29)
def field(L, r):
    """草原: そよ風、草の波、遠い鳥"""
    w = L.slow(.32, .25, 1, 1.3)
    L.bed(L.wide(L.noise(60, 480, -1), L.noise(60, 480, -1), .7) * w, .34)
    L.bed(L.wide(L.noise(1700, 6000, -.6), L.noise(1700, 6000, -.6), .9) * w ** 1.7, .17)
    L.grain(170, 2200, 7500, (.0006, .003), .10, w ** 2)
    a = song(r, 9, 2900, 5200)
    b = song(r, 7, 3300, 6100, (.03, .07), (.02, .05))
    for t, g in ((1.3, .8), (8.9, 1.0), (15.6, .65)):
        L.put(a, t + r.uniform(-.3, .3), .34 * g, -.55, .35)
    for t, g in ((4.6, .7), (12.4, 1.0), (19.0, .6)):
        L.put(b, t + r.uniform(-.3, .3), .22 * g, .6, .4)
    for k in range(4):                                      # 二音の呼び声
        L.put(chirp(.10, 3900, 4050, 3950, r), 6.5 + k * .34, .13, .15, .5)
        L.put(chirp(.13, 3050, 3150, 3000, r), 6.65 + k * .34, .13, .15, .5)
    lark = song(r, 46, 3600, 6400, (.03, .06), (.012, .03))        # 高い空のひばり
    L.put(lark * np.hanning(len(lark)) ** .7, 10.2, .065, -.1, .6)
    return L.finish(.9, .35, 6000, 700)


@amb("amb_night", 22, -31)
def night(L, r):
    """夜: 虫の声が、近くと遠くで"""
    L.bed(L.wide(L.noise(50, 300, -1), L.noise(50, 300, -1), .7) * L.slow(.25, .4, 1), .15)
    for f, n, per, pan, g in ((4350, 4, 47, -.6, .30), (4720, 3, 53, .55, .22), (4080, 4, 41, .1, .11)):
        x = cricket(f, n, r)
        gone = L.slow(.2, 0, 1)                                  # ときどき黙る
        for i in range(per):
            t = i * L.sec / per
            if gone[int(t * SR)] > .22:
                L.put(x, t + r.uniform(-.018, .018), g * r.uniform(.8, 1), pan, .25)
    for t0 in (2.0, 9.6, 16.4):                              # 鈴虫
        for k in range(5):
            d = .62
            f = 4180
            x = (np.sin(TAU * f * tt(d)) + .7 * np.sin(TAU * f * 1.0065 * tt(d))) * (np.sin(TAU * 26 * tt(d)) * .5 + .5) ** 1.5 * bell(d, .62, 1.0)
            L.put(x, t0 + k * .74, .085 * (.6 + .1 * k), -.25, .5)
    tr = np.sin(TAU * round(2960 * L.sec) / L.sec * L.t) * (np.sin(TAU * round(46 * L.sec) / L.sec * L.t) * .5 + .5) ** 2 * L.slow(.3, .2, 1)      # 草むらの長鳴き
    L.bed(np.stack([tr * .4, tr]), .030, .3)
    for t0, k in ((12.6, .8), (13.35, 1.0)):                    # 遠い梟
        d = .42
        x = osc(pts(d, [(0, 352), (.12, 372), (d, 346)]), "sin") * bell(d, .4, 1.2)
        L.put(x, t0, .055 * k, .7, 1.0)
    return L.finish(1.4, .4, 5000, 200)


@amb("amb_sea", 23, -25)
def sea(L, r):
    """海: 寄せて、くずれて、引いていく。三つの波"""
    L.bed(L.wide(L.noise(40, 420, -1.2), L.noise(40, 420, -1.2), .8), .30)                         # 沖の鳴り
    L.bed(L.wide(L.noise(500, 3500, -.8), L.noise(500, 3500, -.8), 1.0), .06)
    body, wash = L.noise(70, 1300, -.9), L.noise(70, 1300, -.9)
    h1, h2 = L.noise(1100, 8500, -.5), L.noise(1100, 8500, -.5)
    for t0, g, pan in ((1.8, 1.0, -.35), (9.6, .72, .4), (16.7, .88, -.05)):
        u = (L.t - t0 + 2.4) % L.sec - 2.4                                                            # くずれる瞬間が 0
        swell = np.where(u < 0, np.clip(1 + u / 2.4, 0, 1) ** 2.2, np.exp(-np.maximum(u, 0) / .9))
        crash = np.where(u < -.25, 0, np.clip((u + .25) / .35, 0, 1) ** 1.5 * np.exp(-np.maximum(u, 0) / 1.5))
        fizz = np.where(u < 0, 0, np.clip(u / .8, 0, 1) * np.exp(-np.maximum(u - .5, 0) / 2.0))
        fc = 380 + 1700 * np.exp(-np.maximum(u, 0) / 1.1) * (u > -.4)
        b = L.wide(L.filt(body, fc, .6, "lp"), L.filt(wash, fc, .6, "lp"), .7)
        l, q = np.cos((pan + 1) * np.pi / 4), np.sin((pan + 1) * np.pi / 4)
        P = np.array([[l], [q]]) * 1.414
        L.bed(b * (swell * .45 + crash) * P, .85 * g)
        L.bed(L.wide(h1, h2, .9) * (crash * .55 + fizz * .34) * P, .42 * g)
        L.grain(900, 2200, 8000, (.0005, .002), .16 * g, np.where(u < .8, 0, np.clip((u - .8) / 1.2, 0, 1) * np.exp(-np.maximum(u - 2, 0) / 1.6)))      # 引く砂と泡
    return L.finish()


def murmur(r, d, male):
    """聞きとれない話し声(母音だけが移っていく)"""
    vow = ((720, 1250, 2550), (320, 2250, 2950), (340, 1150, 2350), (520, 1850, 2550), (500, 900, 2500))
    k = 1.0 if male else 1.16
    n = ln(d)
    f0 = (r.uniform(105, 145) if male else r.uniform(185, 250)) * (1 + .10 * wander(d, 2.5, r)) * pts(d, [(0, 1.06), (d, .88)])
    syl = max(2, int(d * r.uniform(4.2, 5.6)))
    seq = [vow[r.integers(5)] for _ in range(syl + 1)]
    x = np.linspace(0, syl, n)
    tr = [(np.interp(x, np.arange(syl + 1), [v[i] * k for v in seq]), .9, g) for i, g in ((0, 0), (1, -7), (2, -14))]
    e = np.clip(np.abs(np.sin(np.pi * x)) ** .7 * (1 + .3 * wander(d, 6, r)), 0, 1.4)
    return voice(d, f0, tr, r, .18, .01, .08, gain=e * pts(d, [(0, 0), (.05, 1), (d - .15, .8), (d, 0)]))


@amb("amb_town", 24, -30)
def town(L, r):
    """町: 遠いざわめき、食器、どこかの槌、通りすぎる足音"""
    L.bed(L.wide(L.noise(60, 350, -1), L.noise(60, 350, -1), .7) * L.slow(.3, .5, 1), .16)
    for s in range(15):
        pan, male, g = r.uniform(-.9, .9), r.random() < .55, r.uniform(.35, 1) ** 1.5
        t = r.uniform(0, 3)
        while t < L.sec:
            d = r.uniform(.7, 2.4)
            x = band(murmur(r, d, male), 160, r.uniform(900, 1700), 1)
            L.put(x, t, .26 * g, pan, .9)
            t += d + r.uniform(.5, 3.2)
    for t in (3.1, 3.28, 10.4, 15.7, 15.95, 21.2):                                                       # 食器
        f = r.uniform(2300, 3600)
        L.put(modes(.3, [(f, 1, .045), (f * 1.72, .6, .03), (f * 2.6, .4, .018)], r, .0003, .3), t, .055 * r.uniform(.6, 1), r.uniform(-.7, .7), .8)
    for k in range(4):                                                                                    # 大工
        L.put(modes(.25, [(620, 1, .022), (1180, .6, .014), (2400, .3, .007)], r, .0006, .4), 6.2 + k * .52, .050, .65, 1.2)
    for k in range(10):                                                                                  # 石畳を行く人
        u = k / 9
        x = mix(.14, (thump(.1, 170, 100, .012), 0, .5), (modes(.08, [(900 * r.uniform(.9, 1.1), 1, .007), (1900, .8, .005)], r, .0006, .6), 0, 1))
        L.put(x, 17.2 + k * .47 + r.uniform(-.015, .015), .050 * np.sin(np.pi * (u * .86 + .07)), -.8 + 1.6 * u, .5)
    return L.finish(1.1, .75, 2600, 180)


@amb("amb_forest", 22, -29)
def forest(L, r):
    """森: 高い梢を渡る風、羽音、つつく音"""
    w = L.slow(.28, .3, 1, 1.4)
    L.bed(L.wide(L.noise(180, 1500, -.7), L.noise(180, 1500, -.7), .9) * w, .22)
    L.bed(L.wide(L.noise(2000, 7000, -.4), L.noise(2000, 7000, -.4), 1.0) * w ** 1.8, .22)
    L.grain(380, 1800, 7000, (.0006, .003), .13, w ** 2.2)
    for t0, g in ((2.4, 1), (13.0, .7)):                                                                  # 鳩
        for k, (dt, f, d) in enumerate(((0, 430, .30), (.42, 520, .52), (1.05, 455, .34), (1.50, 445, .30))):
            L.put(osc(pts(d, [(0, f * .94), (d * .3, f), (d, f * .95)]), "sin") * bell(d, .4, 1.3) * (1 + .3 * np.sin(TAU * 24 * tt(d))), t0 + dt, .13 * g, -.5, 1.0)
    for i in range(17):                                                                                   # きつつき
        x = modes(.1, [(1050, 1, .014), (1720, .6, .009), (2900, .3, .004)], r, .0004, .4)
        L.put(x, 8.0 + i * .043 * (1 - i * .008), .20 * np.sin(np.pi * (i + 1.5) / 20), .7, 1.3)
    a = song(r, 5, 2300, 4100, (.07, .16), (.05, .13))
    b = song(r, 8, 4200, 6400, (.03, .06), (.03, .06))
    for t, x, p, g in ((5.4, a, .3, .20), (17.6, a, .3, .26), (10.8, b, -.75, .11), (19.9, b, -.75, .14)):
        L.put(x, t, g, p, .9)
    L.put(norm(creak(.7, r, .55, .7, rate=(14, 26))), 15.3, .055, -.3, 1.0)                             # 幹のきしみ
    return L.finish(1.5, .5, 4200, 250)


@amb("amb_demon", 24, -28)
def demon(L, r):
    """魔界: 地の底の息、遠い呻き、くすぶり"""
    T = L.sec
    for f, g in ((41.0, 1), (41.33, .8), (61.7, .55), (61.98, .5), (87.2, .25)):
        q = round(f * T) / T
        s = np.sin(TAU * q * L.t + r.uniform(0, 6)) + .3 * np.sin(TAU * 2 * q * L.t) + .15 * np.sin(TAU * 3 * q * L.t)
        L.bed(L.wide(s, np.cos(TAU * q * L.t + 1), .4) * L.slow(.2, .5, 1), .17 * g)
    br = np.sin(np.pi * ((L.t / 6.0) % 1)) ** 2                                                              # 六秒で一息
    n1, n2 = L.noise(120, 2600, -.8), L.noise(120, 2600, -.8)
    fc = 280 + 420 * br
    L.bed(L.wide(L.filt(n1, fc, 2.2), L.filt(n2, fc * 1.06, 2.2), .8) * (.18 + br), .55, .3)
    L.bed(L.wide(L.noise(30, 110, -1), L.noise(30, 110, -1), .5) * L.slow(.4, .3, 1), .45)
    for t0, f, d, p in ((3.5, 58, 2.6, -.6), (14.2, 47, 3.1, .55)):
        x = voice(d, pts(d, [(0, f), (d * .4, f * 1.28), (d, f * .82)], "exp"), tube(.7, 10, -3), r, .8, .02, .2, .4, .3, gain=bell(d, .45, 1.6))
        L.put(band(x, 50, 1100, 1), t0, .42, p, 1.6)
    L.grain(14, 700, 3800, (.001, .005), .30, None, 2.0, 3.0)
    x = sweep(steel(2.2, 410, .6, r, 9), 700, .7) * pts(2.2, [(0, .2), (.5, 1), (2.2, 0)])                   # どこかで鉄がこすれる
    L.put(norm(x), 19.2, .080, .8, 1.8)
    return L.finish(3.2, .55, 1800, 60)


@amb("amb_waste", 24, -27)
def waste(L, r):
    """荒野: 乾いた風が低くうなり、ときに口笛になる"""
    g = L.slow(.3, .15, 1, 1.2)
    n1, n2 = L.noise(80, 4000, -.8), L.noise(80, 4000, -.8)
    fc = 230 + 520 * g * L.slow(.7, .7, 1.2)
    L.bed(L.wide(L.filt(n1, fc, 1.1), L.filt(n2, fc * 1.05, 1.1), .9) * g, .95)
    f2 = 520 + 560 * L.slow(.45, 0, 1)
    wh = L.filt(L.noise(200, 4000), f2, 17)
    L.bed(np.stack([wh * .55, wh]) * g ** 2.4, .55, .2)
    f3 = 390 + 300 * L.slow(.4, 0, 1)
    wh = L.filt(L.noise(200, 4000), f3, 20)
    L.bed(np.stack([wh, wh * .5]) * L.slow(.35, 0, 1, 2), .32, .2)
    L.bed(L.wide(L.noise(2600, 9000, -.3), L.noise(2600, 9000, -.3), 1.0) * g ** 2, .20)                    # 砂
    L.grain(700, 3000, 8500, (.0003, .0012), .15, g ** 3)
    L.bed(L.wide(L.noise(35, 130, -1), L.noise(35, 130, -1), .4) * L.slow(1.6, .2, 1) * g, .50)               # 耳を打つ風圧
    return L.finish(1.2, .3, 3000, 200)


@amb("amb_cave", 23, -32)
def cave(L, r):
    """洞窟: 三か所から落ちるしずくと、奥の空気"""
    L.bed(L.wide(L.noise(45, 150, -1), L.noise(45, 150, -1), .6) * L.slow(.2, .5, 1), .17)
    L.bed(L.filt(L.noise(100, 1200), 260 + 60 * L.slow(.2), 3) * L.slow(.2, .3, 1), .05, .6)
    for f, times, pan, g in ((1180, (1.1, 4.9, 8.6, 12.5, 16.2, 20.1), -.55, 1), (760, (2.8, 10.3, 17.9), .6, .9), (1620, (6.4, 7.1, 14.7, 21.6), .15, .5)):
        for t in times:
            p = f * r.uniform(.97, 1.03)
            x = mix(.25, (drop(p, .7, .016), 0, 1), (drop(p * 1.9, .6, .007), .002, .4), (click(.001, r, 1500, 7000), 0, .18), (drop(p * .7, .6, .014), .062, .30))
            L.put(x, t + r.uniform(-.12, .12), .38 * g, pan, 2.0)
    L.rain(lambda: drop(np.exp(r.uniform(np.log(500), np.log(1900))), .5, r.uniform(.004, .010)), 16, .020, .3, 1.0)          # かすかな流れ
    return L.finish(3.0, .75, 3400, 160)


@amb("amb_castle", 23, -30)
def castle(L, r):
    """城: 石の廊下を抜けるすきま風"""
    g = L.slow(.28, .15, 1, 1.3)
    n1, n2 = L.noise(90, 2500, -.9), L.noise(90, 2500, -.9)
    fc = 190 + 160 * g
    L.bed(L.wide(L.filt(n1, fc, 1.4), L.filt(n2, fc * 1.07, 1.4), .8) * (.3 + g), .42, .3)
    for f0, sp, pan, k in ((410, 90, -.6, 1), (555, 120, .55, .7)):
        w = L.filt(L.noise(150, 3000), f0 + sp * L.slow(.4), 22) * L.slow(.25, 0, 1, 2.2)
        l, q = np.cos((pan + 1) * np.pi / 4), np.sin((pan + 1) * np.pi / 4)
        L.bed(np.stack([w * l, w * q]) * 1.4, .34 * k, .7)
    L.bed(L.wide(L.noise(35, 100, -1), L.noise(35, 100, -1), .4), .12)
    L.put(norm(creak(.6, r, .42, .55, rate=(18, 30))), 5.2, .080, .7, 1.5)                                    # 扉
    L.put(modes(.6, [(70, 1, .11), (128, .8, .07), (230, .5, .04)], r, .002, .2), 5.95, .28, .7, 1.8)
    for k in range(6):                                                                                      # 鎖
        L.put(steel(.4, r.uniform(1500, 2200), .06, r, 7), 13.4 + k * .11 + r.uniform(0, .05), .050 * r.uniform(.4, 1), -.7, 1.8)
    L.put(flutter(1.6, r, 7, 150, 700, .4), 17.8, .16, .2, .8)                                              # 旗
    return L.finish(2.6, .6, 2600, 90)


@amb("amb_tower", 20, -32)
def tower(L, r):
    """塔: 時計が刻み、どこかで頁がひとりでに繰られる"""
    L.bed(L.wide(L.noise(50, 200, -1), L.noise(50, 200, -1), .6) * L.slow(.2, .6, 1), .09)
    L.bed(L.wide(L.noise(700, 3800, -.6), L.noise(700, 3800, -.6), 1.0) * L.slow(.4, .05, 1, 2.5), .05, .4)
    for i in range(20):
        f, p = ((2250, -.25), (1720, .25))[i % 2]
        x = modes(.12, [(f, 1, .010), (f * 1.62, .7, .006), (f * 2.5, .4, .003), (f * .31, .9, .016)], r, .0003, .5)
        L.put(x, i + .5, .105, p, 1.1)
        L.put(x, i + .5 + .13, .028, p, .8)
    for t, d, p, g in ((1.7, .5, -.7, 1), (4.3, .38, .6, .6), (4.62, .34, .6, .5), (7.9, .55, .1, .8), (11.2, .42, -.5, .7), (11.5, .35, -.45, .7), (11.76, .30, -.4, .6), (15.4, .6, .75, 1), (18.6, .4, -.2, .5)):
        L.put(paper(d, r, .5, 900, 2700, 1500, 500), t, .22 * g, p, 1.0)
        L.put(nb(.06, r, 600, 3500) * dec(.06, .012, .002), t + d * .85, .05 * g, p, 1.0)
    L.put(crumple(.7, r, 150), 13.6, .12, .35, 1.0)
    T = L.sec
    for f, g in ((146.85, 1), (147.15, .8), (220.05, .5)):                                                     # 建物そのものの、かすかな音
        q = round(f * T) / T
        L.bed(np.sin(TAU * q * L.t + r.uniform(0, 6)) * L.slow(.2, .2, 1), .016 * g, .4)
    return L.finish(2.2, .65, 3600, 160)


@amb("amb_rain", 19, -26)
def rain(L, r):
    """雨: 遠い面と、近くの粒と、軒のしずく"""
    e = L.slow(.4, .78, 1)
    L.bed(L.wide(L.noise(900, 8500, -.35), L.noise(900, 8500, -.35), .8) * e, .17)
    L.bed(L.wide(L.noise(90, 900, -.8), L.noise(90, 900, -.8), .8), .16)
    L.grain(1500, 1500, 8000, (.0004, .0020), .24, e)
    L.rain(lambda: drop(np.exp(r.uniform(np.log(600), np.log(2600))), r.uniform(.2, .8), r.uniform(.003, .009)), 60, .22, .95)
    L.rain(lambda: nb(.05, r, 250, 1800) * dec(.05, .006), 26, .42, .95)
    x = [mix(.2, (drop(f, .6, .014), 0, 1), (nb(.05, r, 700, 4000) * dec(.05, .008), 0, .5)) for f in (690, 730, 660)]
    for i in range(14):
        L.put(x[i % 3], (i + r.uniform(-.09, .09)) * L.sec / 14, .24 * r.uniform(.7, 1), -.55 if i % 4 else .6, .5)
    return L.finish(.6, .3, 4000, 200)


@amb("amb_fire", 18, -29)
def firep(L, r):
    """焚き火: ゆらぐ炎の息と、薪のはぜる音"""
    fl = L.slow(5, .35, 1) * L.slow(.5, .6, 1)
    L.bed(L.wide(L.noise(60, 330, -1), L.noise(60, 330, -1), .5) * fl, .36)
    L.bed(L.wide(L.noise(600, 4200, -.7), L.noise(600, 4200, -.7), .7) * fl ** 1.6, .13)
    L.grain(26, 900, 6500, (.0005, .0032), 1.0, L.slow(.9, .15, 1), 1.6, 3.2)
    L.grain(150, 2500, 8500, (.0003, .0010), .09, L.slow(1.2, .1, 1, 2), 1.6, 2.5)
    for t in (1.9, 5.3, 8.1, 8.45, 12.7, 16.2):                                                                 # 大きくはぜる
        x = mix(.3, (click(.0012, r, 700, 9000), 0, 1), (modes(.1, [(r.uniform(500, 900), 1, .010), (r.uniform(1500, 2400), .8, .006)], r, .0004, .5), 0, .9), (thump(.07, 220, 130, .010), 0, .5))
        L.put(x, t, .34 * r.uniform(.6, 1), r.uniform(-.5, .5), .25)
        L.put(grains(.4, r, 60, 1500, 7000, (.0004, .002), dec(.4, .12), 1.6, 2.5), t + .03, .25, r.uniform(-.5, .5))
    L.put(nb(1.3, r, 2500, 8000) * bell(1.3, .25, 1.5), 10.2, .06, .3)                                         # 湿った薪の、しゅうという音
    return L.finish(.35, .25, 4000, 200)


@amb("amb_river", 18, -27)
def river(L, r):
    """川: 無数の泡と、石をなめる水"""
    L.bed(L.wide(L.noise(350, 5200, -.8), L.noise(350, 5200, -.8), .9) * L.slow(.8, .7, 1), .10)
    L.bed(L.wide(L.noise(90, 420, -.6), L.noise(90, 420, -.6), .7) * L.slow(2.2, .5, 1), .14)
    big = lambda: drop(np.exp(r.uniform(np.log(230), np.log(900))), r.uniform(.2, 1.1), r.uniform(.010, .030))
    sml = lambda: drop(np.exp(r.uniform(np.log(800), np.log(3400))), r.uniform(.1, .8), r.uniform(.003, .011)) * r.random() ** 1.5
    L.rain(big, 46, .20, .9, 0, L.slow(1.4, .25, 1))
    L.rain(sml, 260, .20, 1.0, 0, L.slow(1.8, .35, 1))
    return L.finish()


ALL = "amb_field amb_night amb_sea amb_town amb_forest amb_demon amb_waste amb_cave amb_castle amb_tower amb_rain amb_fire amb_river".split()
assert set(ALL) == set(LIST)


def render(id):
    """1周期ぶんの波形 (2, N)"""
    sec, lufs, fn = LIST[id]
    r = np.random.default_rng(zlib.crc32(id.encode()))
    x = fn(Loop(sec, r), r)
    X = np.fft.rfft(x)                                   # 低い所のごみを落とす(周期を保ったまま)
    f = np.fft.rfftfreq(x.shape[1], 1 / SR)
    x = np.fft.irfft(X * (f ** 2 / (f ** 2 + 30 ** 2)), x.shape[1])
    rep = np.concatenate([x, x[:, :SR]], 1).astype(np.float32)
    x = x * 10 ** ((lufs - dsp.lufs(rep)) / 20)
    pk = np.abs(x).max()
    if pk > .7:                                          # ごくまれな大粒だけを丸める
        x = np.tanh(x / .7) * .7
    return x


def build(id, dest):
    t0 = time.time()
    x = render(id)
    N = x.shape[1]
    i = np.arange(-ln(PRE), N + ln(POST)) % N
    path = os.path.join(dest, "amb", id + ".mp3")
    mx.encode(x[:, i].astype(np.float32), path, KBPS)
    a, b = mx.settle(mx.decode(path), PRE, PRE + N / SR)
    e = {"file": f"amb/{id}.mp3", "loopStart": a, "loopEnd": b, "gain": 1.0}
    return id, e, f"{id:12s} {N / SR:5.1f}秒 {LIST[id][1]:5.0f} LUFS {os.path.getsize(path) / 1e3:5.0f} KB  ({time.time() - t0:.0f}秒)"
