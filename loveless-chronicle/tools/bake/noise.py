"""格子ノイズ(numpy)。"""
import numpy as np

def _hash(ix, iy, seed):
    h = (ix.astype(np.int64) * 374761393 + iy.astype(np.int64) * 668265263 + (seed * 1442695041) % 4294967296) & 0xFFFFFFFF
    h = ((h ^ (h >> 13)) * 1274126177) & 0xFFFFFFFF
    return (h ^ (h >> 16)) & 0xFFFFFFFF

def perlin(x, y, seed=0):
    ix, iy = np.floor(x), np.floor(y)
    fx, fy = x - ix, y - iy
    u = fx * fx * fx * (fx * (fx * 6 - 15) + 10)
    v = fy * fy * fy * (fy * (fy * 6 - 15) + 10)
    def g(ax, ay):
        a = _hash(ix + ax, iy + ay, seed) / 4294967296.0 * 2 * np.pi
        return np.cos(a) * (fx - ax) + np.sin(a) * (fy - ay)
    n = (g(0, 0) * (1 - u) + g(1, 0) * u) * (1 - v) + (g(0, 1) * (1 - u) + g(1, 1) * u) * v
    return n * 1.5

def fbm(x, y, octaves=5, seed=0, lac=2.03, gain=0.5):
    a, s, n = 1.0, 0.0, 0.0
    for i in range(octaves):
        s = s + a * perlin(x, y, seed + i * 17)
        n += a
        x, y = x * lac + 13.7, y * lac - 7.3
        a *= gain
    return s / n

def ridged(x, y, octaves=5, seed=0, lac=2.05, gain=0.52):
    a, s, n, prev = 1.0, 0.0, 0.0, 1.0
    for i in range(octaves):
        r = 1 - np.abs(perlin(x, y, seed + i * 31)) * 1.55
        r = np.clip(r, 0, 1) ** 2
        s = s + a * r * prev
        prev = np.clip(r * 1.6, 0, 1)
        n += a
        x, y = x * lac + 3.1, y * lac + 9.2
        a *= gain
    return s / n

def sstep(a, b, x):
    t = np.clip((x - a) / (b - a), 0, 1)
    return t * t * (3 - 2 * t)
