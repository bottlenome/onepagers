"""音色ごとに、音の高さによる音量のむらを測って calib.json に残す。

    python -m lc.calib      (tools/audio で実行。音色表を変えたときだけでよい)
"""
import json
import os

import numpy as np

from .dsp import block_loudness
from .fluid import SR, Synth
from .insts import INST

PATH = os.path.join(os.path.dirname(__file__), "calib.json")


def measure(names=None):
    syn = Synth(16)
    out = {}
    for nm, i in INST.items():
        if i["kind"] == "drum" or (names and nm not in names):
            continue
        keys = list(range(i["lo"], i["hi"] + 1, 3))
        if keys[-1] != i["hi"]:
            keys.append(i["hi"])
        seg = 64 * 1400
        ev = []
        for k, n in enumerate(keys):
            t = k * seg + 640
            ev += [(t, 1, 0, "on", n, 90), (t + int(.9 * SR), 0, 0, "off", n, 0)]
        a = syn.render({0: (i["bank"], i["prog"])}, ev, seg * len(keys))[0]
        row = {}
        for k, n in enumerate(keys):
            x = a[:, k * seg + 640:k * seg + 640 + int(.9 * SR)]
            row[n] = round(float(block_loudness(x).max()), 2)
        out[nm] = row
    return out


def load():
    if not os.path.exists(PATH):
        with open(PATH, "w") as f:
            json.dump(measure(), f, separators=(",", ":"))
    with open(PATH) as f:
        d = json.load(f)
    tab = {}
    for nm, row in d.items():
        ks = np.array([int(k) for k in row])
        vs = np.array([row[str(k)] for k in ks], float)
        mid = np.median(vs)
        full = np.interp(np.arange(128), ks, vs)
        # となり同士をならす(録音の継ぎ目ごとの細かい段差は残し、大きな傾きを主に補正)
        tab[nm] = np.clip(full - mid, -9, 9)
    return tab


if __name__ == "__main__":
    with open(PATH, "w") as f:
        json.dump(measure(), f, separators=(",", ":"))
    print("書き出し:", PATH)
