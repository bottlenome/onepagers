"""効果音を1本の MP3 に詰める。

    0.100秒   位置合わせの一打(復号器ごとの遅れを、ゲーム側がここで測る)
    0.500秒〜 音、すき間、音、すき間……(すき間は 0.075 秒以上)
"""
import os
import zlib

import numpy as np

from lc import dsp, mix as mx

from .sfx import LIST, ORDER
from .syn import SR, band, fade, ln

SYNC = 0.100
FIRST = 0.500
GAP = 0.075
KBPS = 112
PEAK = -1.2                                      # 復号したあとの真のピークの上限(dBTP)
CEIL = 0.78                                      # 波形の天井(MP3 にすると少しはみ出すので、-2.2 dB で止める)


def loud(x, win=.05):
    """聞こえの大きさ: 50ミリ秒ごとの K 特性の二乗平均の、最大(dB)"""
    y = dsp.kweight(np.stack([np.r_[x, np.zeros(ln(win))]] * 2).astype(np.float32))[0].astype(float)
    w = ln(win)
    c = np.r_[0, np.cumsum(y ** 2)]
    return 10 * np.log10((c[w:] - c[:-w]).max() / w + 1e-12)


def trim(x):
    """後ろの聞こえない所を切り、終わりをなめらかに 0 へ。長い音ほど、余韻は早めに切り上げる"""
    pk = np.abs(x).max()
    floor = np.interp(len(x) / SR, [.3, 1.5], [-58, -44])
    i = np.flatnonzero(np.abs(x) > pk * 10 ** (floor / 20))
    end = min(len(x), i[-1] + ln(.012)) if len(i) else len(x)
    return fade(x[:end], .0004, min(.30, end / SR * .22))


def limit(x, ceil=CEIL):
    """音の芯を残したまま天井に収める: ごく短い先読みで下げる"""
    pk = np.abs(x).max()
    if pk <= ceil:
        return x
    a = ln(.0012)
    need = np.minimum(1, ceil / np.maximum(np.abs(x), 1e-9))
    from scipy.ndimage import minimum_filter1d, uniform_filter1d
    g = minimum_filter1d(need, 2 * a + 1)
    rel = np.empty_like(g)                                     # 戻りは 40 ミリ秒
    k = np.exp(-1 / (.04 * SR))
    v = 1.0
    for i, q in enumerate(g):
        v = q if q < v else 1 - (1 - v) * k if (1 - (1 - v) * k) < q else q
        rel[i] = v
    g = uniform_filter1d(rel, a)
    y = x * g
    return y * min(1, ceil / np.abs(y).max())


def render(job):
    """1つの音を作って、大きさをそろえる"""
    id, k = job
    n, lv, fn = LIST[id]
    r = np.random.default_rng(zlib.crc32(f"{id}/{k}".encode()))
    x = np.asarray(fn(r, k), float)
    x = band(x, 28, None, 1)
    x = trim(x)
    for _ in range(4):                                         # 天井に当たったぶんは、少しずつ持ち上げて埋める
        g = lv - loud(x)
        x = limit(x * 10 ** (g / 20))
        if abs(g) < .15:
            break
    x = trim(x)
    return id, k, x.astype(np.float32)


def sync_pulse():
    """鋭い一打。3標本ぶんの幅にして、MP3 の高域の切り落としでも高さが残るようにする"""
    w = np.sinc(np.arange(-8, 9) / 1.6) * np.hanning(19)[1:-1]
    return w / w.max()


def assemble(sounds):
    """[(id, k, 波形)] → (全体の波形, 一覧)"""
    t = FIRST
    lst = {id: [] for id in ORDER}
    place = []
    for id, k, x in sounds:
        d = len(x) / SR
        lst[id].append([round(t, 4), round(d, 4)])
        place.append((int(round(round(t, 4) * SR)), x))
        t += d + GAP
        t = np.ceil(t * 1000) / 1000                           # 開始はミリ秒の切りのよい所に置く
    out = np.zeros(ln(t + .1), np.float32)
    for i, x in place:
        out[i:i + len(x)] += x
    s = sync_pulse()
    i = int(round(SYNC * SR))
    out[i - 8:i + 9] = s * .97
    return out, lst


def build(dest, pool, ids=(), preview=None):
    """パック全体を作り、manifest の sfx の項を返す"""
    jobs = [(id, k) for id in ORDER for k in range(LIST[id][0])]
    done = pool.map(render, jobs, chunksize=4)
    for id, k, x in done:
        if id in ids and preview:
            wav(x, os.path.join(preview, f"{id}_{k}.wav"))
    path = os.path.join(dest, "sfx.mp3")
    for _ in range(5):                                         # MP3 にすると波形の山が少し伸びる。復号して確かめ、はみ出した音だけ下げる
        out, lst = assemble(done)
        mx.encode(out[None], path, KBPS, abr=False)
        y = mx.decode(path, 1)[0]
        at = {id: iter(v) for id, v in lst.items()}
        over = 0
        for n, (id, k, x) in enumerate(done):
            t, d = next(at[id])
            tp = dsp.true_peak(y[None, int(t * SR):int((t + d) * SR)])
            if tp > PEAK:
                done[n] = (id, k, x * 10 ** ((PEAK - .25 - tp) / 20))
                over += 1
        if not over:
            break
    print(f"効果音 {len(jobs)}個({len(ORDER)}種) {len(out) / SR:.1f}秒 {os.path.getsize(path) / 1e6:.2f} MB")
    return {"pack": "sfx.mp3", "sync": SYNC, "list": lst}


def wav(x, path):
    from scipy.io import wavfile
    os.makedirs(os.path.dirname(path), exist_ok=True)
    wavfile.write(path, SR, (np.clip(x, -1, 1) * 32767).astype(np.int16))
