"""音色表。値は FluidR3 を実測して決めた(調律のずれ、発音の遅れ、音域)。

bank/prog  サウンドフォントの番号
tune       調律の補正(セント)。チューブラーベルは 36 セント、合唱は 17 セントほど低く録られている
lead       発音の立ち上がりが遅い音色を前倒しする時間(ミリ秒)
lo, hi     使ってよい音域(check.py が確かめる)
rel        旋律を弾くときの余韻の長さの倍率(弦と声は録音の余韻が長く、隣の音とにじむため)
kind       sus=持続音 / pluck=減衰音 / drum=打楽器
hp         低域の切り捨て(Hz)。濁りを防ぐ
"""
from .theory import midi


def _i(bank, prog, lo, hi, kind="sus", tune=0, lead=0, hp=60, eq=(), width=1.0, ring=0.0, rel=1.0):
    return dict(bank=bank, prog=prog, lo=midi(lo), hi=midi(hi), kind=kind, tune=tune, lead=lead,
                hp=hp, eq=tuple(eq), width=width, ring=ring, rel=rel)


INST = {
    # 鍵盤
    "piano":     _i(0, 0, "A0", "C8", "pluck", hp=32, width=.8),
    "harpsi":    _i(8, 6, "F1", "F6", "pluck", hp=70, eq=[("hs", 7000, -2.5, .7)]),
    "celesta":   _i(0, 8, "C4", "C8", "pluck", hp=180, ring=1.4),
    "glock":     _i(0, 9, "F5", "C8", "pluck", tune=-4, hp=400, eq=[("hs", 6000, -3, .7)], ring=1.2),
    "mbox":      _i(0, 10, "C4", "E7", "pluck", hp=160, ring=1.6),
    "vibes":     _i(0, 11, "F3", "F6", "pluck", hp=120, ring=1.5),
    "marimba":   _i(0, 12, "C3", "C7", "pluck", hp=90, ring=.4),
    "xylo":      _i(0, 13, "F4", "C8", "pluck", hp=250, ring=.3),
    "tbells":    _i(0, 14, "C4", "G5", "pluck", tune=36, hp=120, ring=3.0),
    "chbell":    _i(8, 14, "C3", "C6", "pluck", hp=90, ring=4.0),
    "dulcimer":  _i(0, 15, "C3", "C7", "pluck", hp=120, ring=.8),
    "organ":     _i(0, 19, "C2", "C7", tune=-9, lead=20, hp=45, eq=[("hs", 5000, -4, .7)]),
    "organ2":    _i(8, 19, "C2", "C6", tune=-9, lead=30, hp=45, eq=[("hs", 4500, -4, .7)]),
    "reed":      _i(0, 20, "C2", "C7", lead=15, hp=90),
    "accord":    _i(8, 21, "F3", "A6", lead=22, hp=130, eq=[("hs", 6000, -3, .7)]),
    "bandon":    _i(0, 23, "C3", "A6", lead=15, hp=120, eq=[("hs", 6000, -3, .7)]),
    # 撥弦
    "nylon":     _i(0, 24, "E2", "B5", "pluck", hp=75, ring=.5),
    "steel":     _i(0, 25, "E2", "E6", "pluck", hp=80, ring=.5),
    "mandolin":  _i(16, 25, "G3", "E6", "pluck", hp=170, ring=.3),
    "harp":      _i(0, 46, "C1", "G7", "pluck", hp=60, ring=1.6, width=.9),
    "pizz":      _i(0, 45, "C2", "A6", "pluck", hp=55, ring=.12),
    "kalimba":   _i(0, 108, "C4", "C7", "pluck", hp=170, ring=.5),
    "abass":     _i(0, 32, "E1", "C4", "pluck", hp=36, ring=.05),
    "fbass":     _i(0, 33, "E1", "G3", "pluck", hp=36),
    "pbass":     _i(0, 34, "E1", "G3", "pluck", hp=36),
    # 弦
    "strings":   _i(0, 48, "C2", "C7", lead=28, hp=70, eq=[("hs", 9000, -2, .7)], rel=.45),
    "slowstr":   _i(0, 49, "C2", "C7", lead=90, hp=70, eq=[("hs", 8000, -3, .7)], rel=.35),
    "trem":      _i(0, 44, "C2", "C7", lead=25, hp=90, rel=.5),
    "violin":    _i(8, 40, "G3", "E7", lead=45, hp=180, width=.6, eq=[("pk", 3200, -3, 1.2), ("hs", 7000, -4, .7)]),
    "viola":     _i(0, 41, "C3", "E6", lead=30, hp=110, width=.6, eq=[("pk", 3000, -2, 1.2), ("hs", 7000, -4, .7)]),
    "cello":     _i(0, 42, "C2", "C5", lead=35, hp=55, width=.6, eq=[("hs", 6500, -4, .7)]),
    "cbass":     _i(0, 43, "E1", "E3", lead=25, hp=34, width=.4, eq=[("hs", 4000, -4, .7)]),
    # 声
    "ahh":       _i(0, 52, "F2", "C6", tune=17, lead=70, hp=110, eq=[("hs", 7000, -2, .7)], rel=.5),
    "ooh":       _i(0, 53, "C3", "C6", lead=25, hp=130, eq=[("pk", 3000, -3, 1.), ("hs", 6000, -5, .7)], width=1.3),
    # 金管
    "trumpet":   _i(0, 56, "E3", "C6", lead=8, hp=140, eq=[("hs", 6000, -3, .7)]),
    "mtrumpet":  _i(0, 59, "E3", "C6", lead=8, hp=170, eq=[("hs", 6000, -4, .7)]),
    "trombone":  _i(0, 57, "E2", "C5", lead=22, hp=75, eq=[("hs", 5000, -3, .7)]),
    "tuba":      _i(0, 58, "D1", "F3", lead=16, hp=38),
    "horns":     _i(0, 60, "F2", "G5", lead=16, hp=90),
    "brass":     _i(0, 61, "E2", "C6", lead=14, hp=85, width=2.2, eq=[("hs", 6000, -3, .7)]),
    # 木管
    "piccolo":   _i(0, 72, "D5", "C8", lead=20, hp=400),
    "flute":     _i(0, 73, "C4", "C7", lead=30, hp=190),
    "oboe":      _i(0, 68, "Bb3", "F6", lead=18, hp=190, width=.5),
    "ehorn":     _i(0, 69, "E3", "E5", lead=20, hp=130, width=.5),
    "clarinet":  _i(0, 71, "D3", "C7", lead=30, hp=120),
    "bassoon":   _i(0, 70, "Bb1", "D5", lead=14, hp=55, width=.5),
    "recorder":  _i(0, 74, "C5", "C7", lead=22, hp=260),
    "pan":       _i(0, 75, "C4", "C7", lead=30, hp=190),
    "shaku":     _i(0, 77, "G3", "C6", lead=35, hp=160),
    "ocarina":   _i(0, 79, "C4", "C7", lead=10, hp=190),
    # 電子音
    "square":    _i(0, 80, "C3", "C7", hp=150, eq=[("hs", 5000, -5, .7)], width=.5),
    "saw":       _i(0, 81, "C2", "C7", hp=60),
    "sine":      _i(8, 80, "C1", "C7", hp=25, tune=-4),
    "warmpad":   _i(0, 89, "C2", "C6", lead=150, hp=80),
    "bowed":     _i(0, 92, "C3", "C7", lead=30, hp=120),
    "halo":      _i(0, 94, "C3", "C6", lead=60, hp=120, eq=[("hs", 5000, -5, .7)]),
    "crystal":   _i(0, 98, "C3", "C7", "pluck", hp=150, ring=1.5),
    # 音程のある打楽器
    "timp":      _i(0, 47, "C2", "C4", "pluck", hp=35, ring=1.2),
    "taiko":     _i(0, 116, "C1", "C6", "pluck", hp=32, ring=.6),
    "bd":        _i(8, 116, "C1", "C6", "pluck", hp=28, ring=.8),
    "mtom":      _i(0, 117, "C1", "C6", "pluck", hp=45, ring=.4),
    "revcym":    _i(0, 119, "C1", "C7", "pluck", hp=200, ring=.5),
    # 打楽器セット
    "orchkit":   _i(128, 48, "C0", "C7", "drum", hp=30),
    "kit":       _i(128, 0, "C0", "C7", "drum", hp=30),
    "power":     _i(128, 16, "C0", "C7", "drum", hp=30),
    "brushkit":  _i(128, 40, "C0", "C7", "drum", hp=30),
}

# 打楽器の名前 -> 鍵番号
DRUM = {
    "bd": 36, "bd2": 35, "rim": 37, "sn": 38, "sn2": 40, "clap": 39, "swirl": 40,
    "hh": 42, "hhf": 44, "hho": 46, "crash": 49, "crash2": 57, "ride": 51, "bell": 53, "china": 52,
    "splash": 55, "tamb": 54, "t1": 50, "t2": 48, "t3": 47, "t4": 45, "t5": 43, "t6": 41,
    "bongoh": 60, "bongol": 61, "congas": 62, "congah": 63, "congal": 64, "timbh": 65, "timbl": 66,
    "cabasa": 69, "maracas": 70, "guiro": 73, "clave": 75, "wbh": 76, "wbl": 77, "tri": 81, "trim": 80,
    "shaker": 82, "sleigh": 83, "belltree": 84, "cast": 85, "stick": 31, "click": 32, "metro": 33, "cow": 56,
    "vibra": 58, "taikos": 86, "taikol": 87, "ocym": 59, "ocym2": 57,
}
DRUM_ORCH = {**DRUM, "hh": 27, "hhf": 28, "hho": 29, "crash": 59, "crash2": 57, "t1": 53, "t2": 50}
