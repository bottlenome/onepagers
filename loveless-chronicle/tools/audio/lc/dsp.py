"""信号処理: フィルタ、残響、音量測定(BS.1770)、圧縮、リミッタ。配列は (チャンネル, サンプル)。"""
import numpy as np
from numba import njit
from scipy.signal import oaconvolve, resample_poly

SR = 44100


def db(x):
    return 20 * np.log10(np.maximum(np.abs(x), 1e-12))


def undb(x):
    return 10.0 ** (np.asarray(x) / 20.0)


# ---------------------------------------------------------------- フィルタ
def biquad(kind, f, g=0.0, q=0.7071, sr=SR):
    """RBJ の双二次フィルタ。kind: hp lp pk(山) ls(低域棚) hs(高域棚) bp"""
    f = min(f, sr * 0.47)
    A = 10 ** (g / 40)
    w = 2 * np.pi * f / sr
    c, s = np.cos(w), np.sin(w)
    al = s / (2 * q)
    if kind == "hp":
        b = [(1 + c) / 2, -(1 + c), (1 + c) / 2]
        a = [1 + al, -2 * c, 1 - al]
    elif kind == "lp":
        b = [(1 - c) / 2, 1 - c, (1 - c) / 2]
        a = [1 + al, -2 * c, 1 - al]
    elif kind == "bp":
        b = [al, 0, -al]
        a = [1 + al, -2 * c, 1 - al]
    elif kind == "pk":
        b = [1 + al * A, -2 * c, 1 - al * A]
        a = [1 + al / A, -2 * c, 1 - al / A]
    elif kind == "ls":
        r = 2 * np.sqrt(A) * al
        b = [A * ((A + 1) - (A - 1) * c + r), 2 * A * ((A - 1) - (A + 1) * c), A * ((A + 1) - (A - 1) * c - r)]
        a = [(A + 1) + (A - 1) * c + r, -2 * ((A - 1) + (A + 1) * c), (A + 1) + (A - 1) * c - r]
    elif kind == "hs":
        r = 2 * np.sqrt(A) * al
        b = [A * ((A + 1) + (A - 1) * c + r), -2 * A * ((A - 1) + (A + 1) * c), A * ((A + 1) + (A - 1) * c - r)]
        a = [(A + 1) - (A - 1) * c + r, 2 * ((A - 1) - (A + 1) * c), (A + 1) - (A - 1) * c - r]
    else:
        raise ValueError(kind)
    b, a = np.array(b) / a[0], np.array(a) / a[0]
    return np.concatenate([b, a])


@njit(cache=True, fastmath=True)
def _sos_run(x, sos):
    """双二次フィルタの縦続(転置直接形 II)。scipy の sosfilt より数倍速い"""
    y = np.empty_like(x)
    nc, n = x.shape
    ns = sos.shape[0]
    for c in range(nc):
        z = np.zeros((ns, 2))
        for i in range(n):
            v = float(x[c, i]) + 1e-18
            for k in range(ns):
                o = sos[k, 0] * v + z[k, 0]
                z[k, 0] = sos[k, 1] * v - sos[k, 4] * o + z[k, 1]
                z[k, 1] = sos[k, 2] * v - sos[k, 5] * o
                v = o
            y[c, i] = v
    return y


def _sos(sos, x):
    x = np.ascontiguousarray(x)
    return _sos_run(x[None], sos)[0] if x.ndim == 1 else _sos_run(x, sos)


def eq(x, bands, sr=SR):
    """bands: [('hp', 80), ('pk', 300, -3, 1.0), ('hs', 8000, 2)]"""
    if not bands:
        return x
    sos = []
    for b in bands:
        kind, f = b[0], b[1]
        g = b[2] if len(b) > 2 else 0.0
        q = b[3] if len(b) > 3 else 0.7071
        sos.append(biquad(kind, f, g, q, sr))
    return _sos(np.array(sos, np.float64), x)


def hp(x, f, q=.7071):
    return eq(x, [("hp", f, 0, q)])


def lp(x, f, q=.7071):
    return eq(x, [("lp", f, 0, q)])


# ---------------------------------------------------------------- 音量測定 (ITU-R BS.1770-4)
def _kfilters(sr=SR):
    f0, G, Q = 1681.974450955533, 3.999843853973347, 0.7071752369554196
    K = np.tan(np.pi * f0 / sr)
    Vh = 10 ** (G / 20)
    Vb = Vh ** 0.4996667741545416
    a0 = 1 + K / Q + K * K
    s1 = [(Vh + Vb * K / Q + K * K) / a0, 2 * (K * K - Vh) / a0, (Vh - Vb * K / Q + K * K) / a0,
          1, 2 * (K * K - 1) / a0, (1 - K / Q + K * K) / a0]
    f0, Q = 38.13547087602444, 0.5003270373238773
    K = np.tan(np.pi * f0 / sr)
    a0 = 1 + K / Q + K * K
    s2 = [1, -2, 1, 1, 2 * (K * K - 1) / a0, (1 - K / Q + K * K) / a0]
    return np.array([s1, s2])


_KF = _kfilters().astype(np.float64)


def kweight(x):
    return _sos(_KF, x)


def block_loudness(x, win=.4, hop=.1):
    """400ms 窓ごとの音量(LUFS)"""
    x = np.atleast_2d(x)
    k = kweight(x)
    w, h = int(win * SR), int(hop * SR)
    # 100ms ごとのエネルギーを足し合わせて窓にする
    m = x.shape[1] // h
    if m * h < w or m < 4:
        e = np.array([(k.astype(np.float64) ** 2).sum() / max(1, x.shape[1])])
        return -0.691 + 10 * np.log10(np.maximum(e, 1e-12))
    q = np.zeros(m)
    for c in k:
        r = c[:m * h].reshape(m, h)
        q += np.einsum("ij,ij->i", r, r, dtype=np.float64)
    cs = np.concatenate([[0], np.cumsum(q)])
    s = w // h
    e = (cs[s:] - cs[:-s]) / (s * h)
    return -0.691 + 10 * np.log10(np.maximum(e, 1e-12))


def lufs(x):
    """統合ラウドネス(ゲート付き)"""
    l = block_loudness(x)
    g = l[l > -70]
    if not len(g):
        return -99.0
    m = 10 * np.log10(np.mean(10 ** (g / 10)))
    g = g[g > m - 10]
    return float(10 * np.log10(np.mean(10 ** (g / 10))))


def true_peak(x):
    """4倍オーバーサンプルした真のピーク(dBTP)"""
    pk = 0.0
    for c in np.atleast_2d(x):
        # 全域を4倍にするのは重いので、大きい所だけ調べる
        a = np.abs(c)
        th = a.max() * .5
        blk = 4096
        idx = np.unique(np.nonzero(a > th)[0] // blk)
        for b in idx:
            s, e = max(0, b * blk - 64), min(len(c), (b + 1) * blk + 64)
            pk = max(pk, np.abs(resample_poly(c[s:e], 4, 1)).max())
    return float(db(pk))


# ---------------------------------------------------------------- 残響
_IRS = {}
# 名前: (残響時間, 高域の残響時間の比, 前の遅れms, 明るさ(ローパスHz), 初期反射の間隔, 低域の切り捨て)
ROOMS = {
    "room":    (0.55, .55, 4, 7500, .9, 180),
    "chamber": (1.15, .50, 9, 7000, 1.3, 170),
    "hall":    (2.05, .42, 18, 6500, 2.0, 160),
    "church":  (3.4, .36, 26, 5200, 2.8, 170),
    "cave":    (4.2, .22, 32, 3600, 3.3, 130),
    "void":    (5.2, .30, 40, 4600, 3.8, 200),
    "plate":   (1.5, .75, 3, 10500, .6, 260),
}


def make_ir(room, seed=7):
    """雑音を帯域ごとに違う速さで減衰させた、ステレオのインパルス応答"""
    if (room, seed) in _IRS:
        return _IRS[room, seed]
    rt, hf, pre, bright, size, low = ROOMS[room]
    rng = np.random.default_rng(seed + sum(map(ord, room)))
    n = int((rt * 1.25 + .1) * SR)
    t = np.arange(n) / SR
    out = np.zeros((2, n))
    bands = [(0, 250, 1.12), (250, 1000, 1.0), (1000, 3000, .5 + .5 * hf), (3000, 7000, hf), (7000, 20000, hf * .6)]
    common = rng.standard_normal(n)
    for lo, hi, k in bands:
        for c in range(2):
            # 低い帯域ほど左右を似せる(低音が揺れないように)
            corr = .75 if hi <= 250 else (.25 if hi <= 1000 else 0.0)
            w = corr * common + np.sqrt(1 - corr ** 2) * rng.standard_normal(n)
            bnd = []
            if lo:
                bnd += [("hp", lo, 0, .6)]
            if hi < 20000:
                bnd += [("lp", hi, 0, .6)]
            w = eq(w, bnd)
            out[c] += w * 10 ** (-3 * t / (rt * k))
    # 立ち上がり: 拡散がゆっくり満ちる
    build = 1 - np.exp(-t / (.006 * size))
    out *= build * .9
    out /= np.sqrt((out ** 2).sum(1, keepdims=True).mean())
    # 初期反射
    er = np.zeros((2, n))
    for c in range(2):
        tm = .0045 * size
        for k in range(14):
            tm += rng.uniform(.0025, .0075) * size
            i = int(tm * SR)
            if i < n - 8:
                er[c, i] += rng.choice([-1, 1]) * .55 * np.exp(-tm / (.03 * size))
    er = eq(er, [("lp", bright * .9)])
    er /= np.sqrt((er ** 2).sum(1, keepdims=True).mean())
    ir = out * .85 + er * .42
    ir = eq(ir, [("hp", low), ("lp", bright, 0, .6)])
    d = int(pre / 1000 * SR)
    ir = np.pad(ir, ((0, 0), (d, 0)))
    fade = int(.05 * SR)
    ir[:, -fade:] *= np.linspace(1, 0, fade) ** 2
    # 送り量 1.0 で原音と同じ大きさになるようにそろえる。基準は曲らしい音(110〜5000Hz、高いほど弱い)。
    # 白色雑音を基準にすると、残響が集まる中域だけ 6〜8dB 大きくなって、曲全体がぼやける
    m = 1 << (ir.shape[1] - 1).bit_length()
    f = np.fft.rfftfreq(m, 1 / SR)
    w = np.where((f > 110) & (f < 5000), 1 / np.maximum(f, 1), 0)
    ir /= np.sqrt(((np.abs(np.fft.rfft(ir, m)) ** 2).mean(0) * w).sum() / w.sum())
    _IRS[room, seed] = ir.astype(np.float32)
    return _IRS[room, seed]


def reverb(x, room, seed=7):
    """(2, n) -> (2, n) 残響だけの音"""
    ir = make_ir(room, seed)
    return np.stack([oaconvolve(x[c], ir[c])[:x.shape[1]] for c in range(2)]).astype(np.float32)


# ---------------------------------------------------------------- 音量の整え
@njit(cache=True)
def _env_follow(p, aa, ar):
    y = np.empty_like(p)
    s = p[0]
    for i in range(len(p)):
        c = aa if p[i] > s else ar
        s = c * s + (1 - c) * p[i]
        y[i] = s
    return y


def compress(x, thresh, ratio=2.0, attack=.02, release=.25, knee=6.0, side_hp=120.0):
    """やわらかい圧縮。左右は連動する。thresh は dB(実効値)"""
    s = eq(x, [("hp", side_hp)]) if side_hp else x
    p = (s.astype(np.float64) ** 2).mean(0) + 1e-12
    # 8サンプルに間引いて計算
    m = len(p) // 8
    q = p[:m * 8].reshape(m, 8).mean(1)
    f = SR / 8
    e = _env_follow(q, np.exp(-1 / (attack * f)), np.exp(-1 / (release * f)))
    lv = 10 * np.log10(e)
    o = lv - thresh
    gr = np.where(o <= -knee / 2, 0.0, np.where(o >= knee / 2, o, (o + knee / 2) ** 2 / (2 * knee)))
    g = -gr * (1 - 1 / ratio)
    g = np.interp(np.arange(x.shape[1]), np.arange(m) * 8 + 4, g)
    return (x * undb(g)).astype(np.float32), g


@njit(cache=True)
def _limit_gain(peak, ceil, look, rel):
    n = len(peak)
    need = np.empty(n)
    for i in range(n):
        need[i] = min(1.0, ceil / peak[i]) if peak[i] > ceil else 1.0
    # 先読みの最小値(単調キュー)
    q = np.empty(n, np.int64)
    head = tail = 0
    mn = np.empty(n)
    for i in range(n + look):
        if i < n:
            while tail > head and need[q[tail - 1]] >= need[i]:
                tail -= 1
            q[tail] = i
            tail += 1
        j = i - look
        if j >= 0:
            while q[head] < j:
                head += 1
            mn[j] = need[q[head]]
    g = np.empty(n)
    s = 1.0
    for i in range(n):
        if mn[i] < s:
            s = mn[i]
        else:
            s = s + (mn[i] - s) * rel
        g[i] = s
    # 移動平均で角を取る
    out = np.empty(n)
    acc = 0.0
    for i in range(n):
        acc += g[i]
        if i >= look:
            acc -= g[i - look]
            out[i] = acc / look
        else:
            out[i] = acc / (i + 1)
    return out


def limit(x, ceil_db=-1.6, look_ms=2.5, rel_ms=90):
    """先読みリミッタ。真のピーク(4倍)を見て抑える"""
    up = np.zeros(x.shape[1])
    for c in x:
        u = np.abs(resample_poly(c, 4, 1))[:x.shape[1] * 4].reshape(-1, 4).max(1)
        up = np.maximum(up, u)
    look = int(look_ms / 1000 * SR)
    g = _limit_gain(up, float(undb(ceil_db)), look, 1 - np.exp(-1 / (rel_ms / 1000 * SR)))
    return (x * g).astype(np.float32), g


def soft_clip(x, drive=1.0, knee=.7):
    """knee より上だけを丸める"""
    y = x * drive
    a = np.abs(y)
    o = a > knee
    z = y.copy()
    z[o] = np.sign(y[o]) * (knee + (1 - knee) * np.tanh((a[o] - knee) / (1 - knee)))
    return z


# ---------------------------------------------------------------- 定位
def pan_stereo(x, pan=0.0, width=1.0):
    """幅を変えてから左右へ振る(等パワー)。pan は -1〜1"""
    a = (pan + 1) * np.pi / 4
    gl, gr = min(np.cos(a) * np.sqrt(2), 1.25), min(np.sin(a) * np.sqrt(2), 1.25)
    p, q = (1 + width) / 2, (1 - width) / 2
    out = np.empty_like(x)
    out[0] = np.float32(gl * p) * x[0] + np.float32(gl * q) * x[1]
    out[1] = np.float32(gr * q) * x[0] + np.float32(gr * p) * x[1]
    return out


def bands_energy(x, edges=(120, 500, 2000, 6000)):
    """帯域ごとのエネルギー比(dB、全体に対して)"""
    m = np.atleast_2d(x)
    n = 8192
    w = np.hanning(n)
    P = np.zeros(n // 2 + 1)
    for c in m:
        k = max(1, (len(c) - n) // (n // 2) + 1)
        for i in range(0, k, max(1, k // 400)):
            seg = c[i * n // 2:i * n // 2 + n]
            if len(seg) < n:
                break
            P += np.abs(np.fft.rfft(seg * w)) ** 2
    f = np.fft.rfftfreq(n, 1 / SR)
    tot = P[f > 20].sum() + 1e-20
    out, lo = [], 20
    for hi in list(edges) + [SR / 2]:
        out.append(10 * np.log10(P[(f >= lo) & (f < hi)].sum() / tot + 1e-9))
        lo = hi
    return out
