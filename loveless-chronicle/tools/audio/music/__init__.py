"""各曲。1曲1ファイルで、build() が lc.score.Song を返す(短い曲は jingles.py にまとめてある)。"""
import importlib

# 設計書の表の順
TRACKS = ("title grass town1 port castle mountain forest elf waste last cave oldcastle tower deep "
          "battle boss dragon final1 final2 sad warm ending").split()
JINGLES = "j_victory j_gameover j_inn j_levelup j_jobchange j_item j_fragment j_quest".split()
ALL = TRACKS + JINGLES


def compose(id):
    """曲の id から Song をつくる"""
    if id in JINGLES:
        return importlib.import_module("music.jingles").ALL[id]()
    if id in TRACKS:
        return importlib.import_module("music." + id).build()
    raise SystemExit(f"曲 {id!r} はありません。使えるのは: {' '.join(ALL)}")
