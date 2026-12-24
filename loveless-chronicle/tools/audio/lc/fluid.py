"""FluidSynth を ctypes で直接動かし、パートごとの乾いたステムを得る。

コマンド版の fluidsynth ではなくライブラリを使う理由:
  * MIDI チャンネルごとに別々のステレオ出力を取り出せる(ミックスを numpy 側で行うため)
  * イベントを 64 サンプル格子に正確に置ける(ループ1周目と2周目が同じ波形になる)
"""
import ctypes as C
import ctypes.util
import os

import numpy as np

SR = 44100
BLOCK = 64                      # fluidsynth の内部処理単位
SF2 = os.environ.get("LC_SF2", "/usr/share/sounds/sf2/FluidR3_GM.sf2")


def _load():
    for name in ("libfluidsynth.so.3", ctypes.util.find_library("fluidsynth"), "libfluidsynth.so"):
        if not name:
            continue
        try:
            return C.CDLL(name)
        except OSError:
            pass
    raise RuntimeError("libfluidsynth が見つかりません (apt install fluidsynth)")


_lib = None


def lib():
    global _lib
    if _lib is None:
        L = _load()
        p, i, d, s = C.c_void_p, C.c_int, C.c_double, C.c_char_p
        L.new_fluid_settings.restype = p
        L.new_fluid_synth.restype = p
        L.new_fluid_synth.argtypes = [p]
        L.fluid_settings_setint.argtypes = [p, s, i]
        L.fluid_settings_setnum.argtypes = [p, s, d]
        L.fluid_synth_sfload.argtypes = [p, s, i]
        L.fluid_synth_program_select.argtypes = [p, i, i, i, i]
        L.fluid_synth_noteon.argtypes = [p, i, i, i]
        L.fluid_synth_noteoff.argtypes = [p, i, i]
        L.fluid_synth_cc.argtypes = [p, i, i, i]
        L.fluid_synth_pitch_bend.argtypes = [p, i, i]
        L.fluid_synth_pitch_wheel_sens.argtypes = [p, i, i]
        L.fluid_synth_set_interp_method.argtypes = [p, i, i]
        L.fluid_synth_system_reset.argtypes = [p]
        L.fluid_synth_set_gen.argtypes = [p, i, i, C.c_float]
        L.fluid_synth_nwrite_float.argtypes = [p, i, p, p, p, p]
        L.fluid_set_log_function.argtypes = [i, p, p]
        for lv in range(1, 5):          # 警告などを黙らせる(PANIC だけ残す)
            L.fluid_set_log_function(lv, None, None)
        _lib = L
    return _lib


class Synth:
    """nch 本のステレオ・ステムを同時に出す fluidsynth。リバーブとコーラスは切る。"""

    def __init__(self, nch=32, gain=0.35):
        L = lib()
        self.nch = nch
        st = L.new_fluid_settings()
        midi = max(16, (nch + 15) // 16 * 16)
        for k, v in (("synth.midi-channels", midi), ("synth.audio-channels", nch),
                     ("synth.audio-groups", nch), ("synth.reverb.active", 0),
                     ("synth.chorus.active", 0), ("synth.polyphony", 1024),
                     ("synth.threadsafe-api", 0), ("synth.cpu-cores", 1)):
            L.fluid_settings_setint(st, k.encode(), v)
        L.fluid_settings_setnum(st, b"synth.gain", gain)
        L.fluid_settings_setnum(st, b"synth.sample-rate", float(SR))
        self.st = st
        self.syn = L.new_fluid_synth(st)
        self.sf = L.fluid_synth_sfload(self.syn, SF2.encode(), 1)
        if self.sf < 0:
            raise RuntimeError(f"サウンドフォントを読めません: {SF2}")
        L.fluid_synth_set_interp_method(self.syn, -1, 7)      # 7次補間(最高品質)

    def render(self, programs, events, nsamples, gens=None):
        """programs: {ch: (bank, preset)}
        gens: {ch: {生成器番号: ずらす量}}(34 立ち上がり / 38 余韻 はタイムセント、8 はフィルタのセント)
        events: [(sample, order, ch, kind, a, b)]  kind = on/off/cc/pb/pbr
        返り値: float32 配列 (nch, 2, nsamples)"""
        L, syn, nch = lib(), self.syn, self.nch
        L.fluid_synth_system_reset(syn)
        for ch, (bank, preset) in programs.items():
            if L.fluid_synth_program_select(syn, ch, self.sf, bank, preset) != 0:
                raise ValueError(f"音色がありません: bank {bank} preset {preset}")
            L.fluid_synth_cc(syn, ch, 7, 127)
            L.fluid_synth_cc(syn, ch, 11, 127)
            L.fluid_synth_cc(syn, ch, 91, 0)
            L.fluid_synth_cc(syn, ch, 93, 0)
            L.fluid_synth_pitch_wheel_sens(syn, ch, 2)
            for g, v in (gens or {}).get(ch, {}).items():
                L.fluid_synth_set_gen(syn, ch, g, float(v))
        n = (nsamples + BLOCK - 1) // BLOCK * BLOCK
        out = np.zeros((nch, 2, n), np.float32)
        base = out.ctypes.data
        stride_ch, stride_lr = out.strides[0], out.strides[1]
        Arr = C.c_void_p * nch
        pos = 0

        def write(upto):
            nonlocal pos
            ln = upto - pos
            if ln <= 0:
                return
            off = pos * 4
            left = Arr(*[base + c * stride_ch + off for c in range(nch)])
            right = Arr(*[base + c * stride_ch + stride_lr + off for c in range(nch)])
            L.fluid_synth_nwrite_float(syn, ln, C.byref(left), C.byref(right), None, None)
            pos = upto

        for ev in sorted(events, key=lambda e: (e[0] // BLOCK, e[1])):
            t = ev[0] // BLOCK * BLOCK
            if t >= n:
                break
            write(max(t, 0))
            _, _, ch, kind, a, b = ev
            if kind == "on":
                L.fluid_synth_noteon(syn, ch, a, b)
            elif kind == "off":
                L.fluid_synth_noteoff(syn, ch, a)
            elif kind == "cc":
                L.fluid_synth_cc(syn, ch, a, b)
            elif kind == "pb":
                L.fluid_synth_pitch_bend(syn, ch, a)
            elif kind == "pbr":
                L.fluid_synth_pitch_wheel_sens(syn, ch, a)
        write(n)
        return out[:, :, :nsamples]
