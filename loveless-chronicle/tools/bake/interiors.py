"""内部(ダンジョンと玉座の間)を作って assets/world/sites/ に書き出す。

  python tools/bake/interiors.py              すべて
  python tools/bake/interiors.py mine tower   名前だけ

それぞれ .bin(形と焼き込んだ光) .json(立ち位置・部屋・灯り・空気) .nav(歩ける地図)の三つを書く。"""
import sys, time, importlib
ALL = {'mine': 'arch_inmine', 'throne': 'arch_incastle', 'oldcastle': 'arch_incastle', 'deep': 'arch_incastle', 'tower': 'arch_intower'}
if __name__ == '__main__':
    for n in sys.argv[1:] or list(ALL):
        t = time.time(); print('==', n, flush=True); getattr(importlib.import_module(ALL[n]), n)(); print(f'   {time.time()-t:.0f}s', flush=True)
