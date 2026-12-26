"""Song を標準 MIDI ファイルに書く。DAW で開いて確かめたり、譜面にしたりするためのもの。"""
import os

import mido

PPQ = 480


def write(song, path):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    f = mido.MidiFile(ticks_per_beat=PPQ, charset="utf-8")
    # 速さの地図(拍の1/4ごとに見て、変わった所だけ書く)
    ck = song.clock()
    head = mido.MidiTrack()
    head.append(mido.MetaMessage("track_name", name=f"{song.id} {song.title}"))
    last_t, last_v, b = 0, None, 0.0
    marks = [(s.start, "marker", s.name) for s in song.secs]
    ev = []
    while b < song.pos:
        us = int((ck(b + .25) - ck(b)) * 4 * 1e6)
        if last_v is None or abs(us - last_v) > 40:
            ev.append((b, "tempo", us))
            last_v = us
        b += .25
    for b, kind, v in sorted(ev + marks, key=lambda e: e[0]):
        t = int(b * PPQ)
        m = mido.MetaMessage("set_tempo", tempo=v, time=t - last_t) if kind == "tempo" else \
            mido.MetaMessage("marker", text=v, time=t - last_t)
        head.append(m)
        last_t = t
    f.tracks.append(head)
    ch = 0
    for p in song.parts:
        if not p.notes:
            continue
        drum = p.i["kind"] == "drum"
        c = 9 if drum else ch % 16
        if not drum:
            ch += 1
            if ch % 16 == 9:
                ch += 1
        tr = mido.MidiTrack()
        tr.append(mido.MetaMessage("track_name", name=p.name))
        tr.append(mido.Message("program_change", channel=c, program=p.i["prog"]))
        ev = []
        for n in p.notes:
            v = max(1, min(127, int(round(n.v))))
            ev += [(int(n.t * PPQ), 1, "note_on", n.p, v), (max(int(n.t * PPQ) + 10, int((n.t + n.d) * PPQ)), 0, "note_off", n.p, 0)]
        t0 = 0
        for t, _, kind, k, v in sorted(ev, key=lambda e: (e[0], e[1])):
            tr.append(mido.Message(kind, channel=c, note=k, velocity=v, time=t - t0))
            t0 = t
        f.tracks.append(tr)
    f.save(path)
