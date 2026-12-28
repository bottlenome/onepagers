"""効果音づくりの道具箱。

どれも (n,) の float64 の配列を返す/受けとる。長さは秒、周波数は Hz、音量は倍率。
物が鳴る仕組みごとに道具を分けてある:
    noise / band / sweep   … 擦れる音、風、炎(雑音と、動くフィルタ)
    modes                  … 打つ音(固有振動の足し合わせ)
    thump                  … 腹に来る低い音(下がる正弦)
    grains                 … 細かい粒(砂、火の粉、紙、しぶき)
    drop                   … 水滴と泡
    voice                  … のど(声帯の脈と声道の共鳴)
    room                   … 短い残響
"""
import numpy as np
from numba import njit
from scipy.signal import butter, lfilter, sosfilt

SR = 44100
TAU = 2 * np.pi


def ln(sec):
    return max(1, int(round(sec * SR)))


def tt(sec):
    return np.arange(ln(sec)) / SR


# ---------------------------------------------------------------- 時間の形
def pts(sec, points, curve="lin"):
    """折れ線の包絡。points=[(秒, 値), …]。curve="exp" なら値を対数でつなぐ(正の値だけ)"""
    t = tt(sec)
    x = [p[0] for p in points]
    y = np.array([p[1] for p in points], float)
    if curve == "exp":
        return np.exp(np.interp(t, x, np.log(np.maximum(y, 1e-6))))
    return np.interp(t, x, y)


def dec(sec, tau, a=.0008):
    """立ち上がり a 秒、時定数 tau 秒の減衰"""
    t = tt(sec)
    e = np.exp(-t / tau)
    k = ln(a)
    if k > 1:
        e[:k] *= np.sin(np.linspace(0, np.pi / 2, min(k, len(e))))[:len(e[:k])] ** 2
    return e


def bell(sec, peak=.4, sharp=2.0):
    """山形の包絡。peak は山の位置(0〜1)。両端は 0"""
    x = np.linspace(0, 1, ln(sec))
    p = np.log(.5) / np.log(peak)
    return np.sin(np.pi * x ** p) ** sharp


def fade(x, a=.0, b=.01):
    x = x.copy()
    if a:
        k = min(len(x), ln(a))
        x[:k] *= np.linspace(0, 1, k)
    if b:
        k = min(len(x), ln(b))
        x[-k:] *= np.linspace(1, 0, k) ** 1.5
    return x


def wander(sec, rate, rng, lo=-1.0, hi=1.0):
    """ゆっくりさまよう値。rate は1秒あたりの節の数"""
    n = ln(sec)
    k = max(4, int(sec * rate) + 4)
    y = rng.uniform(lo, hi, k)
    x = np.linspace(0, k - 1.001, n)
    i = x.astype(int)
    f = x - i
    f = f * f * (3 - 2 * f)
    return y[i] * (1 - f) + y[i + 1] * f


# ---------------------------------------------------------------- フィルタ
@njit(cache=True)
def _svf(x, g, k, mode):
    a = b = 0.0
    y = np.empty_like(x)
    for i in range(len(x)):
        gg = g[i]
        kk = k[i]
        a1 = 1.0 / (1.0 + gg * (gg + kk))
        a2 = gg * a1
        a3 = gg * a2
        v3 = x[i] - b
        v1 = a1 * a + a2 * v3
        v2 = b + a2 * a + a3 * v3
        a = 2 * v1 - a
        b = 2 * v2 - b
        if mode == 0:
            y[i] = v2
        elif mode == 1:
            y[i] = v1 * kk
        else:
            y[i] = x[i] - kk * v1 - v2
    return y


def sweep(x, fc, q=.7, mode="bp"):
    """中心周波数が動くフィルタ。fc, q は数でも配列でもよい"""
    n = len(x)
    f = np.clip(np.broadcast_to(np.asarray(fc, float), (n,)), 10, SR * .46)
    g = np.tan(np.pi * f / SR)
    k = 1.0 / np.broadcast_to(np.asarray(q, float), (n,)).astype(float)
    return _svf(np.asarray(x, float), g.astype(float), k.copy(), {"lp": 0, "bp": 1, "hp": 2}[mode])


def band(x, lo=None, hi=None, order=2):
    """動かない帯域(端の周波数で指定)"""
    if lo:
        x = sosfilt(butter(order, lo, "hp", fs=SR, output="sos"), x)
    if hi and hi < SR * .49:
        x = sosfilt(butter(order, hi, "lp", fs=SR, output="sos"), x)
    return x


def noise(sec, rng, color=0.0):
    """color: 0=白 -1=桃(-3dB/oct) -2=茶(-6dB/oct)"""
    n = ln(sec)
    x = rng.standard_normal(n)
    if color:
        X = np.fft.rfft(x, 2 * n)
        f = np.maximum(np.fft.rfftfreq(2 * n, 1 / SR), 20)
        x = np.fft.irfft(X * (f / 1000) ** (color / 2))[:n]
        x /= x.std() + 1e-12
    return x


def nb(sec, rng, lo, hi, color=0.0, order=2):
    """帯域雑音(大きさをそろえる)"""
    x = band(noise(sec + .02, rng, color), lo, hi, order)[ln(.02):]
    x = x[:ln(sec)]
    return x / (x.std() + 1e-12) * .25


def drive(x, g):
    return np.tanh(x * g) / np.tanh(g)


# ---------------------------------------------------------------- 打つ音
@njit(cache=True)
def _reson(x, c1, c2, amp):
    y = np.zeros_like(x)
    for m in range(len(c1)):
        p = q = 0.0
        a, b, g = c1[m], c2[m], amp[m]
        for i in range(len(x)):
            v = x[i] + a * p - b * q
            q = p
            p = v
            y[i] += v * g
    return y


def modes(sec, table, rng=None, hard=.0004, rough=.0):
    """固有振動。table=[(Hz, 大きさ, 時定数秒)]。hard は当たる時間(短いほど高い成分が立つ)。
    rough>0 で当たる瞬間に雑音をまぜる"""
    n = ln(sec)
    k = max(2, ln(hard))
    ex = np.zeros(n)
    ex[:min(n, k)] = np.hanning(k + 2)[1:-1][:n]
    ex /= ex.sum()
    if rough and rng is not None:
        r = min(n, ln(.012))
        ex[:r] += rng.standard_normal(r) * np.exp(-np.arange(r) / (r * .25)) * rough * .1
    c1, c2, am = [], [], []
    for f, a, d in table:
        if f > SR * .45:
            continue
        r = np.exp(-1 / (d * SR))
        w = TAU * f / SR
        c1.append(2 * r * np.cos(w))
        c2.append(r * r)
        am.append(a * np.sin(w))
    return _reson(ex, np.array(c1), np.array(c2), np.array(am))


def thump(sec, f0, f1, tau, drop=.02, a=.001, dist=0.0):
    """f0 から f1 へ落ちる低い音。drop は落ちる速さ(秒)"""
    t = tt(sec)
    ph = TAU * (f1 * t + (f0 - f1) * drop * (1 - np.exp(-t / drop)))
    x = np.sin(ph) * dec(sec, tau, a)
    return drive(x, dist) if dist else x


def click(sec=.004, rng=None, lo=1200, hi=9000):
    """当たる瞬間の、ごく短い音"""
    n = ln(max(sec * 4, .012))
    x = (rng.standard_normal(n) if rng is not None else np.r_[1.0, np.zeros(n - 1)]) * np.exp(-np.arange(n) / SR / (sec * .4))
    x = band(x, lo, hi, 1)
    return x / (np.abs(x).max() + 1e-12)


def shards(sec, rng, n, lo, hi, spread, tau=(.02, .12), late=2.0, amp=1.0):
    """砕けて散る硬いかけら。lo〜hi Hz の短い響きが spread 秒のあいだに散らばる(はじめほど密)"""
    out = np.zeros(ln(sec))
    for i in range(n):
        t0 = spread * rng.random() ** late
        f = np.exp(rng.uniform(np.log(lo), np.log(hi)))
        d = rng.uniform(*tau) * (3000 / f) ** .4
        a = rng.uniform(.25, 1) * np.exp(-t0 / (spread * .7)) * (2500 / f) ** .25
        m = modes(min(sec - t0, d * 7), [(f, 1, d), (f * rng.uniform(1.4, 1.9), .5, d * .6), (f * rng.uniform(2.2, 2.9), .3, d * .4)])
        add(out, m, t0, a * amp)
    return out


# ---------------------------------------------------------------- 粒
def add(out, x, at=0.0, g=1.0):
    """out の at 秒の所に x を足す(はみ出しは切る)。out を返す"""
    i = int(round(at * SR))
    if i < 0:
        x, i = x[-i:], 0
    m = min(len(x), len(out) - i)
    if m > 0:
        out[i:i + m] += x[:m] * g
    return out


def mix(sec, *items):
    """(音, 開始秒, 倍率) を重ねる"""
    out = np.zeros(ln(sec))
    for it in items:
        x, at, g = (tuple(it) + (0.0, 1.0)[len(it) - 1:])[:3] if isinstance(it, tuple) else (it, 0.0, 1.0)
        add(out, x, at, g)
    return out


def grains(sec, rng, rate, lo, hi, tau=(.0006, .003), shape=None, q=3.0, power=2.0):
    """細かい粒の雨。rate は1秒あたりの数、shape は密度の包絡(0〜1)。大きさはべき分布で、たまに大きいのが混じる"""
    n = ln(sec)
    out = np.zeros(n)
    p = np.full(n, rate / SR) if shape is None else np.clip(shape, 0, None) * rate / SR
    at = np.flatnonzero(rng.random(n) < p)
    for i in at:
        f = np.exp(rng.uniform(np.log(lo), np.log(hi)))
        d = rng.uniform(*tau)
        m = min(n - i, ln(d * 7))
        t = np.arange(m) / SR
        a = rng.random() ** power * .95 + .05
        c = np.exp(-TAU * min(f * 2.2, SR * .4) / SR)                 # 大きな粒ほど、雑音もこもらせる
        ns = lfilter([1 - c], [1, -c], rng.standard_normal(m)) / np.sqrt((1 - c) / (1 + c))
        out[i:i + m] += (ns / q + np.sin(TAU * f * t + rng.uniform(0, TAU))) * np.exp(-t / d) * a
    return out


def drop(f, up=.35, tau=.018, sec=None, a=.0008):
    """泡のはじける音: 高さが少し上がりながら消える正弦"""
    sec = sec or tau * 7
    t = tt(sec)
    fr = f * (1 + up * (t / tau) * .4)
    return np.sin(TAU * np.cumsum(fr) / SR) * dec(sec, tau, a)


def splash(sec, rng, size=1.0, n=22, lo=350, hi=2600, late=1.6):
    """水やインクのしぶき: 雑音の幕と、たくさんの泡"""
    out = nb(sec, rng, 500 / size, 7000, -.5) * dec(sec, .05 * size, .001) * 1.6
    for _ in range(n):
        t0 = sec * .75 * rng.random() ** late
        f = np.exp(rng.uniform(np.log(lo / size), np.log(hi / size)))
        add(out, drop(f, rng.uniform(.1, .9), rng.uniform(.006, .022) * size), t0, rng.uniform(.12, .5) * np.exp(-t0 / (sec * .5)))
    return out


# ---------------------------------------------------------------- 音の高さのある音
def osc(f, kind="sin", phase=0.0):
    """f(Hz の配列)の波。saw / pulse は段差をなめらかにして折り返しを抑える"""
    dt = np.asarray(f, float) / SR
    ph = (np.cumsum(dt) + phase) % 1.0
    if kind == "sin":
        return np.sin(TAU * ph)
    if kind == "tri":
        return 2 * np.abs(2 * ph - 1) - 1

    def blep(p):
        y = np.zeros_like(p)
        a = p < dt
        u = p[a] / dt[a]
        y[a] = u + u - u * u - 1
        b = p > 1 - dt
        u = (p[b] - 1) / dt[b]
        y[b] = u * u + u + u + 1
        return y
    saw = 2 * ph - 1 - blep(ph)
    if kind == "saw":
        return saw
    q = (ph + .5) % 1.0
    return .5 * (saw - (2 * q - 1 - blep(q)))


def fm(sec, f, ratio, index, tau=None):
    """FM。index は数か配列"""
    t = tt(sec)
    f = np.broadcast_to(np.asarray(f, float), t.shape)
    ph = TAU * np.cumsum(f) / SR
    x = np.sin(ph + index * np.sin(ph * ratio))
    return x * dec(sec, tau) if tau else x


def chime(sec, f, tau, bright=1.0, det=.0015, a=.001):
    """澄んだ鈴: 少しずれた二つ組の倍音で、ゆらぎをつける"""
    t = tt(sec)
    x = np.zeros(len(t))
    for r, am, d in ((1, 1, 1), (2.0, .32 * bright, .62), (2.98, .2 * bright, .4), (4.07, .13 * bright, .26), (5.4, .07 * bright, .17)):
        if f * r > SR * .42:
            continue
        x += am * (np.sin(TAU * f * r * (1 - det) * t) + np.sin(TAU * f * r * (1 + det) * t + .7)) * .5 * np.exp(-t / (tau * d))
    k = ln(a)
    x[:k] *= np.linspace(0, 1, k)
    return x


def bowl(sec, f, tau, rng):
    """鉢や盾の、丸みのある金属"""
    tb = [(f, 1, tau), (f * 1.505, .3, tau * .5), (f * 2.74, .55, tau * .55), (f * 4.1, .16, tau * .3), (f * 5.18, .3, tau * .3), (f * 8.2, .16, tau * .16)]
    return modes(sec, [(g * rng.uniform(.995, 1.005), a, d) for g, a, d in tb], rng, .0005, .3)


def steel(sec, f, tau, rng, n=9, spread=2.6):
    """刃や鎖の、ふぞろいで硬い金属"""
    tb = []
    for i in range(n):
        r = 1 + (i / n) ** 1.2 * spread * 1.9 + rng.uniform(-.06, .06)
        tb.append((f * r, (.95 ** i) * rng.uniform(.5, 1), tau * (1 / r) ** .8 * rng.uniform(.7, 1.2)))
    return modes(sec, tb, rng, .0003, .4)


# ---------------------------------------------------------------- のど
@njit(cache=True)
def _glottal(f0, oq, amp, phase0):
    """声帯の脈の微分。oq は開いている割合"""
    n = len(f0)
    y = np.empty(n)
    ph = phase0
    k = 0
    a = amp[0]
    for i in range(n):
        ph += f0[i] / 44100.0
        if ph >= 1.0:
            ph -= 1.0
            k += 1
            a = amp[min(n - 1, i)]
        o = oq[i]
        if ph < o:
            u = ph / o
            y[i] = (2 * u - 3 * u * u) * a
        else:
            y[i] = 0.0
    return y


def voice(sec, f0, tract, rng, breath=.2, jitter=.012, shimmer=.1, rough=0.0, sub=0.0, oq=.6, gain=None, q=8.0):
    """のどの声。
    f0      高さ(配列か数)
    tract   共鳴 [(Hz の配列か数, 帯域の鋭さの倍率, 大きさ dB), …]
    rough   がなり(30〜70Hz のふぞろいな揺れ)の深さ 0〜1(配列でもよい)
    sub     一つおきに弱くなる脈(しゃがれ)の深さ 0〜1
    breath  息の量
    """
    n = ln(sec)
    f = np.broadcast_to(np.asarray(f0, float), (n,)) * (1 + wander(sec, 40, rng) * jitter + wander(sec, 9, rng) * jitter)
    ph = np.cumsum(f) / SR
    amp = 1 + shimmer * wander(sec, 60, rng)
    if np.any(sub):
        amp = amp * (1 - sub * ((ph % 2) > 1))
    src = _glottal(f.copy(), np.broadcast_to(np.asarray(oq, float), (n,)).copy(), amp, rng.random())
    flow = np.clip(np.sin(np.pi * np.clip((ph % 1) / .7, 0, 1)), 0, 1)
    ns = noise(sec, rng) * (.35 + .65 * flow)
    src = src + breath * .35 * ns
    if np.any(rough):
        lf = 28 + 34 * wander(sec, 5, rng, 0, 1)
        m = .5 + .5 * np.sin(TAU * np.cumsum(lf) / SR + 2.5 * wander(sec, 24, rng))
        src = src * (1 - rough * m ** 1.5)
    out = np.zeros(n)
    for fc, w, g in tract:
        out += sweep(src, fc, q * w, "bp") * 10 ** (g / 20)
    if gain is not None:
        out = out * gain
    return out / (np.abs(out).max() + 1e-9)


def tube(length, n=8, tilt=-5.0, open_=1.0):
    """長さ length(m)ののどの共鳴。体の大きさがそのまま声の太さになる"""
    c = 350.0
    return [((2 * k + 1) * c / (4 * length) * (1 + .12 * np.sin(k * 1.7) * open_), 1.0, tilt * k * .6) for k in range(n)]


# ---------------------------------------------------------------- 残響
def room(x, t60, wet, rng, pre=.004, hi=6000, lo=150, tail=None):
    """短い残響。tail 秒だけ後ろを伸ばす"""
    tail = t60 * .8 if tail is None else tail
    n = ln(t60)
    t = np.arange(n) / SR
    ir = rng.standard_normal(n) * 10 ** (-3 * t / t60)
    ir = band(ir, lo, hi, 1)
    # 高い成分ほど早く消える
    dark = band(ir, None, hi * .3, 1)
    w = np.clip(t / (t60 * .5), 0, 1)
    ir = ir * (1 - w) + dark * w * 1.4
    k = ln(.003)
    ir[:k] *= np.linspace(0, 1, k)
    ir /= np.sqrt((ir ** 2).sum())
    m = len(x) + ln(tail)
    size = len(x) + n
    y = np.fft.irfft(np.fft.rfft(x, size) * np.fft.rfft(ir, size), size)
    out = np.zeros(m)
    out[:len(x)] = x
    p = ln(pre)
    z = y[:m - p]
    out[p:p + len(z)] += z * wet
    return fade(out, 0, min(tail * .6 + .005, .25))


def norm(x, peak=1.0):
    return x / (np.abs(x).max() + 1e-12) * peak
