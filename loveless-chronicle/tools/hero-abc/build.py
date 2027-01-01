"""Generate three static-stance GLBs with four facial morph targets."""

import gzip
import json
import struct
import sys
from pathlib import Path

import numpy as np
from numpy import cos, exp, linspace, pi, sin, sqrt, stack
from scipy.interpolate import CubicSpline, PchipInterpolator

A = np.asarray


def norm(a):
    return a / np.maximum(np.linalg.norm(a, axis=-1, keepdims=True), 1e-12)


def rgb(s):
    return (
        np.frombuffer(bytes.fromhex(s.strip("#")), dtype=np.uint8) / 255
        if isinstance(s, str)
        else A(s)
    )


def blend(a, b, t):
    return rgb(a) + (rgb(b) - rgb(a)) * np.asarray(t)[..., None]


def xyz(x, y, z):
    return stack(np.broadcast_arrays(x, y, z), -1)


def clip(x):
    return np.clip(x, 0, 1)


def mesh(name, p, f, c, n=None):
    p = p.reshape(-1, 3)
    f = A(f).reshape(-1, 3)
    if n is None:
        n = np.zeros_like(p, dtype=float)
        a, b, d = p[f].transpose(1, 0, 2)
        q = np.cross(b - a, d - a)
        for i in range(3):
            np.add.at(n, f[:, i], q)
    c = np.broadcast_to(rgb(c).reshape(-1, 3), p.shape)
    n = norm(n)
    n[np.linalg.norm(n, axis=1) < 0.5] = [0, 0, 1]
    pieces.setdefault(name, []).append((p, f, c, n))


def grid(name, p, c, close=False, flip=False):
    h, w, _ = p.shape
    a = np.arange(h - 1)[:, None] * w + np.arange(w if close else w - 1)
    b = a + 1 - (a % w == w - 1) * w
    f = np.stack([a, b, a + w, b, b + w, a + w], -1).reshape(-1, 3)
    mesh(name, p, f[:, ::-1] if flip else f, c)


def join(parts):
    p, f, c, n = zip(*parts)
    f = np.vstack([q + o for q, o in zip(f, np.cumsum([0] + [len(x) for x in p]))])
    return np.vstack(p), f, np.vstack(c), np.vstack(n)


def suit():
    path = (
        Path(sys.argv[1])
        if len(sys.argv) > 1
        else Path(__file__).resolve().parents[2]
        / "assets/models/people/wear_warrior_A.bin"
    )
    r = gzip.decompress(path.read_bytes())
    off = int.from_bytes(r[:4], "little") + 4
    m = json.loads(r[4:off])["meshes"]["wear_warrior_A"]

    def arr(key, t):
        return (
            np.frombuffer(r, t, 4 * m["v"], off + m["attr"][key])
            .reshape(-1, 4)
            .astype(float)
        )

    p = (arr("pos", "<i2")[:, :3] / 65534 + 0.5) * (A(m["max"]) - m["min"]) + m["min"]
    f = np.frombuffer(r, "<u2", m["i"], off + m["idx"]).reshape(-1, 3)
    n = arr("nrm", "i1")[:, :3] / 127
    col = arr("col", "u1")
    slot = arr("mat", "u1")[:, 3].astype(int)
    pal = A(
        [
            rgb(x)
            for x in [
                "ffffff",
                "bf3140",
                "353655",
                "ffcf73",
                "000000",
                skin,
                "6c4238",
                "eae8f1",
            ]
        ]
    )
    c = pal[slot] * (col[:, :3] / 128) ** 0.75 * (0.72 + 0.28 * col[:, 3:] / 255)
    # Rotate the arms down from the game's bind pose with existing weights.
    bones = arr("ski", "u1")
    weights = arr("skw", "u1") / 255
    for s, b in [(1, 6), (-1, 11)]:
        w = (weights * ((bones >= b) & (bones <= b + 3))).sum(1)
        ang = -s * w * 0.625
        for v, org in [(p, [0.166 * s, 1.385, -0.012]), (n, [0.0, 0.0, 0.0])]:
            x, y, z = (v - org).T
            v[:] = (
                xyz(x * cos(ang) - y * sin(ang), y * cos(ang) + x * sin(ang), z) + org
            )
    for k, label in enumerate(
        ["raw", "Crimson", "Indigo", "Gold", "other", "Neck", "Leather", "Steel"]
    ):
        tri = f[slot[f[:, 0]] == k]
        if not len(tri):
            continue
        ids, ix = np.unique(tri, return_inverse=True)
        q = (p[ids] - center) / scale
        color = c[ids]
        if label == "Neck":
            x, y, z = q.T
            # Occlusion beneath the jaw and the sternocleidomastoid.
            t = clip((y + 665 - 0.55 * x) / 96) * clip((z + 90) / 110)
            color = blend(color, shadow, 0.90 * t)
            color = blend(color, shadow, 0.44 * clip((x + y * 0.3 + 62) / 22))
        mesh(label, q, ix.reshape(-1, 3), color, n[ids])


def faceZ(x, y):
    r, z, d = (
        prof(np.clip(y, ymin, 550)).T
        if np.ndim(y) == 1
        else np.moveaxis(prof(np.clip(y, ymin, 550)), -1, 0)
    )
    u = np.abs(x) / np.maximum(1, r)
    return z + d * (1 - clip(u) ** 2.38) ** 0.5 + relief(x, y)


def relief(x, y):
    # Subtle brow ridge, eye sockets, muzzle and projected nasal bridge.
    bump = exp(-((x / (34 + 14 * exp(-(((y + 155) / 36) ** 2)))) ** 2))
    nose = 56 * exp(-(((y + 157) / 30) ** 2)) + 37 * exp(-(((y + 122) / 85) ** 2))
    return (
        bump * nose
        + 12 * exp(-(((y + 234) / 48) ** 2) - (x / 104) ** 2)
        - 11 * exp(-(((y + 299) / 23) ** 2) - (x / 120) ** 2)
        + exp(-(((abs(x) - 144) / 97) ** 2))
        * (10 * exp(-(((y - 64) / 53) ** 2)) - 15 * exp(-((y / 58) ** 2)))
    )


def head():
    global prof, ymin
    w = {"A": 1.0, "B": 1.06, "C": 0.985}[v]
    ymin = {"A": -397, "B": -392, "C": -420}[v]
    rows = [
        (ymin, 1, 210, 1),
        (ymin + 6, 46, 207, 53),
        (ymin + 22, 83, 177, 110),
        (-342, 130, 124, 179),
        (-273, 204, 52, 260),
        (-188, 267, 6, 321),
        (-97, 305, -14, 355),
        (0, 317, -23, 361),
        (92, 327, -28, 369),
        (210, 335, -36, 366),
        (327, 309, -41, 321),
        (452, 225, -43, 242),
        (519, 130, -50, 135),
        (550, 1, -50, 1),
    ]
    prof = PchipInterpolator([r[0] for r in rows], A(rows)[:, 1:] * [w, 1, 1])
    a, y = np.meshgrid(np.arange(160) * 2 * pi / 160, linspace(ymin, 550, 132))
    r, z, d = np.moveaxis(prof(y), -1, 0)
    x = r * sin(a)
    zz = np.where(cos(a) > 0, faceZ(x, y), z + d * cos(a))
    dark = (
        clip((abs(sin(a)) - 0.77) * 1.85)
        + 0.22 * exp(-(((abs(x) - 147) / 116) ** 2) - ((y - 44) / 42) ** 2)
        + 0.28 * exp(-(((y - 235) / 63) ** 2))
    )
    c = blend(skin, shadow, clip(dark))
    c = blend(
        c, "ec775f", 0.125 * exp(-(((abs(x) - 210) / 88) ** 2) - ((y + 91) / 53) ** 2)
    )
    grid("Face", xyz(x, y, zz), c, True)
    for s in (-1, 1):
        t, r = np.meshgrid(np.arange(48) * 2 * pi / 48, linspace(0, 1, 15))
        ex = 318 * w + 57 * r * cos(t) + 26 * r * sin(t)
        ey = -74 + 110 * r * sin(t)
        ez = (
            39
            + 28 * exp(-(((r - 0.79) / 0.16) ** 2))
            - 46 * (ex - 318 * w) / 57
            + 15 * r * sin(t)
        )
        grid(
            "Ears",
            xyz(s * ex, ey, ez),
            blend(shadow, skin, clip((r - 0.48) * 3)),
            True,
            s > 0,
        )
        grid("Ears", xyz(s * ex, ey, ez - 88 * (1 - r * r) ** 0.55), skin, True, s < 0)
        arc(
            [
                [s * 331 * w, -111, 47],
                [s * 312 * w, -64, 57],
                [s * 344 * w, -38, 39],
                [s * 354 * w, -8, 31],
            ],
            6,
            "af5f49",
            "Ears",
        )
    # underside of the nose, nostrils and nose bridge
    u, t = np.meshgrid(linspace(-1, 1, 28), linspace(0, 1, 11))
    stamp(
        30 * u,
        -159 - 33 * (1 - u * u) * t - 7 * u * u,
        blend(skin, shadow, 0.4 + 0.6 * t),
        1.3,
        "Details",
    )
    for s in (-1, 1):
        ink(
            [[s * 9, -181], [s * 18, -173], [s * 27, -175]], 2.7, "975342", 2, "Details"
        )
    ink([[-4, -59], [-6, -103], [-4, -148]], 3.7, "ffe7cd", 1.6, "Details")
    if v == "B":
        rng = np.random.default_rng(12)
        for s in (-1, 1):
            for i in range(17):
                x = s * rng.uniform(26, 231)
                dot(
                    x,
                    rng.uniform(-102, -50) - 0.12 * abs(x),
                    rng.uniform(2, 5),
                    "d37247",
                    1.8,
                    "Details",
                )


def stamp(x, y, c, depth=2, name="Expression"):
    grid(name, xyz(x, y, faceZ(x, y) + depth), c, flip=False)


def dot(x, y, r, c, depth=6, name="Expression"):
    t, u = np.meshgrid(np.arange(20) * 2 * pi / 20, linspace(0.002, 1, 5))
    xx = x + r * cos(t) * u
    yy = y + r * sin(t) * u
    grid(name, xyz(xx, yy, faceZ(xx, yy) + depth), c, True, True)


def ribbon(p, r, c, name, side=(0, 0, 1)):
    d = norm(np.cross(np.broadcast_to(A(side), p.shape), np.gradient(p, axis=0)))
    t = linspace(-1, 1, 3)[:, None, None]
    q = p[None, :, :] + t * d * np.broadcast_to(r, (len(p),))[:, None]
    grid(name, q, c)


def arc(points, r, c, name):
    t = linspace(0, 1, 30)
    p = CubicSpline(linspace(0, 1, len(points)), points)(t)
    ribbon(p, r * sin(pi * t) ** 0.52, c, name)


def ink(pts, r, c, z=3, name="Expression"):
    t = linspace(0, 1, 39)
    x, y = CubicSpline(linspace(0, 1, len(pts)), pts)(t).T
    ribbon(xyz(x, y, faceZ(x, y) + z), r * clip(sin(pi * t)) ** 0.52, c, name)


def expression(e):
    # Parameters are shared by the five poses. All have matching vertex order.
    W = {"A": 77, "B": 74, "C": 78}[v]
    X = {"A": 137, "B": 136, "C": 140}[v]
    sl = {"A": 20, "B": 7, "C": 11}[v]
    h = {"A": 28, "B": 40, "C": 24}[v] * [1, 0.84, 0.79, 1.48, 0.8][e]
    iris = {"A": 33, "B": 40, "C": 31}[v] * [1, 1, 1, 0.87, 1][e]
    brow = {"A": "29203f", "B": "7c271d", "C": "504060"}[v]
    for s in (-1, 1):
        # t runs from inner corner to outer corner
        def lids(t):
            a = clip(1 - t * t)
            mid = sl * t + np.array([0, 3, 12, 0, -9])[e] * t
            return mid - h * a**0.72 - 8 * t, mid + h * a**0.69 + 6 * t

        def eye(t, k):
            bot, top = lids(t)
            return s * (X + W * t), bot + (top - bot) * k

        t, k = np.meshgrid(linspace(-1, 1, 48), linspace(0, 1, 15))
        x, y = eye(t, k)
        grid(
            "Expression",
            xyz(x, y, faceZ(x, y) + 2.3),
            blend("fffcf4", "d1bbbe", clip((k - 0.69) * 7)),
            flip=s < 0,
        )
        # Iris projected onto the curved lid opening, clipped at top and bottom.
        a, b = np.meshgrid(linspace(-1, 1, 48), linspace(0, 1, 33))
        dx = a * iris
        t = (dx - 5) / W
        bot, top = lids(t)
        hh = iris * 1.13 * sqrt(clip(1 - a * a))
        lo = np.maximum(-hh, bot)
        hi = np.maximum(lo, np.minimum(hh, top))
        y = lo + b * (hi - lo)
        x = s * (X + dx - 5)
        rr = np.hypot(dx / iris, y / iris / 1.13)
        color = blend(eyeLight, eyeDark, clip(0.4 + y / iris * 1.22))
        color = blend(color, "25182a", clip((rr - 0.86) * 13))
        color = blend(
            color, "211527", clip((0.39 - np.hypot(dx / iris * 1.32, y / iris)) * 21)
        )
        grid("Expression", xyz(x, y, faceZ(x, y) + 4.25), color, flip=s < 0)
        dot(
            s * (X - 5) - 0.36 * iris,
            min(0.32 * iris, h * 0.36),
            0.164 * iris,
            "fffdf3",
            7,
        )
        dot(s * (X - 5) + iris * 0.42, -0.3 * iris, 0.063 * iris, "fff9cf", 7)
        t, k = np.meshgrid(linspace(-1, 1, 64), linspace(0, 1, 4))
        bot, top = lids(t)
        x = s * (X + W * t + 18 * clip(t) ** 5 * k)
        y = top - 2 + (13 + 7 * t + 6 * t**4) * k * clip((t + 1) * 3)
        grid("Expression", xyz(x, y, faceZ(x, y) + 6), "301c27", flip=s < 0)
        ll = linspace(-1, 1, 54)
        x, y = eye(ll, 0)
        ribbon(
            xyz(x, y, faceZ(x, y) + 5.3),
            2.45 * clip(1 - ll * ll) ** 0.52,
            "582f32",
            "Expression",
        )
        x, y = eye(ll, 1)
        ribbon(
            xyz(x, y + 28, faceZ(x, y + 28) + 2),
            1.35 * (1 - ll * ll),
            "bf765f",
            "Expression",
        )
        lift = [0, 7, -12, 40, 9][e]
        slope = sl + [1, -3, 29, -8, -39][e]
        u, k = np.meshgrid(linspace(-1, 1, 48), linspace(-1, 1, 5))
        x = s * (X - 2 + W * 1.28 * u)
        y = (
            66
            + slope * u
            + lift
            + (20 if v == "B" else 9) * (1 - u**2)
            + (12 if v == "B" else 0)
        )
        w = (14 if v == "B" else 10) * clip(1 - u * u) ** 0.45 * (1 - 0.36 * u)
        y += w * k + 3 * u**3
        grid(
            "Expression",
            xyz(x, y, faceZ(x, y) + 4),
            blend(brow, "291929", 0.38 * abs(k) ** 5),
            flip=s < 0,
        )
    u, k = np.meshgrid(linspace(-1, 1, 56), linspace(0, 1, 10))
    width = [72, 105, 85, 48, 80][e]
    x = u * width
    y = -245 + [-4, 22, -10, 0, -26][e] * u**2 + (5 * u if e == 1 and v == "A" else 0)
    opening = [1, 30 if v == "B" else 2, 16, 47, 8][e]
    y += opening * (2 * k - 1) * clip(1 - u * u) ** (0.5 if e == 3 else 0.28)
    col = blend("55232c", "cc7064", clip((0.49 - k) * 10))
    teeth = e == 2 or (e == 1 and v == "B")
    ty = y[-1] + (y[0] - y[-1]) * k * (0.81 if teeth else 0.01)
    grid("Expression", xyz(x, ty, faceZ(x, ty) + (3 if teeth else -2)), "fff8e8")
    grid("Expression", xyz(x, y, faceZ(x, y) + 2), col)
    for j in (0, -1):
        ribbon(
            xyz(x[j], y[j], faceZ(x[j], y[j]) + 4),
            2.7 * clip(1 - u[j] ** 2) ** 0.3,
            "57292c",
            "Expression",
        )
    ink(
        [[-30, -276 - opening], [0, -280 - opening], [30, -276 - opening]], 5, shadow, 3
    )


def lock(points, guide, thick=0.62, light=1, side=1):
    """Swept, tapered locks. Width and depth are orthogonal to the centreline."""
    points = A(points) * [side, 1, 1, 1]
    t = linspace(0, 1, 27)
    spl = CubicSpline(linspace(0, 1, len(points)), points, bc_type="natural")
    q = spl(t)
    tangent = norm(spl(t, 1)[:, :3])
    guide = A(guide) * [side, 1, 1]
    binorm = norm(np.cross(guide, tangent))
    normal = np.cross(tangent, binorm)
    a = np.arange(28) * 2 * pi / 28
    u = sin(a)[None, :]
    h = cos(a)[None, :]
    w = np.maximum(0.4, q[:, 3:4])
    p = (
        q[:, None, :3]
        + (
            binorm[:, None, :] * u[:, :, None]
            + normal[:, None, :] * (h * thick)[:, :, None]
        )
        * w[:, None]
    )
    d = (h + 1) * 0.5
    c = blend(hairS, hair, clip((0.13 + 0.87 * d**2) * light + 0 * t[:, None]))
    c = blend(
        c,
        hairL,
        clip((d - 0.92) * 8)
        * (0.45 * exp(-(((t[:, None] - 0.44) / 0.15) ** 2)) + 0.24),
    )
    # Dark tucked roots and tips, slender sheen on the crest
    c *= 1 - 0.10 * (2 * t[:, None, None] - 1) ** 4
    # Fine grooves follow the length of each lock.
    phase = a[None, :] + 0.13 * sin(4 * t[:, None])
    line = (0.5 + 0.5 * cos(7 * phase)) ** 9
    c *= 1 - 0.20 * line[:, :, None]
    grid("Locks", p, c, True, True)
    if np.max(w) < 70:
        return
    for k, ang in enumerate([-0.78, -0.36, 0.18, 0.65]):
        # Add tapered bands slightly above the lock. Their silhouette follows the sweep.
        f = linspace(0.01, 0.99, 29)
        at = (0.06 + 0.06 * k) + (0.84 - 0.08 * k) * f if k != 2 else 0.28 + 0.29 * f
        qq = spl(at)
        tangent = norm(spl(at, 1)[:, :3])
        b = norm(np.cross(guide, tangent))
        nn = np.cross(tangent, b)
        width = (0.069 if k == 2 else 0.029) * sin(pi * f) ** 0.7
        theta = (ang + 0.14 * sin(4 * at) + linspace(-1, 1, 3)[:, None] * width)[
            :, :, None
        ]
        pp = qq[None, :, :3] + (b * sin(theta) + nn * cos(theta) * thick) * (
            np.maximum(0, qq[:, 3:4]) * 1.007 + 0.36
        )
        tint = (
            blend(hair, hairL, 0.72 if k == 2 else 0.26)
            if k % 2 == 0
            else blend(hairS, hair, 0.19)
        )
        grid("Strands", pp, tint)


def hairmesh():
    t, u = np.meshgrid(np.arange(112) * 2 * pi / 112, linspace(0, 1, 44))
    edge = 1.202 + 1.17 * clip((0.94 - cos(t)) / 0.92) + 0.034 * cos(9 * t)
    edge -= 0.43 * exp(-(((cos(t) - 0.05) / 0.36) ** 2))
    p = 0.001 + u * edge
    grid(
        "Crown",
        xyz(385 * sin(t) * sin(p), 100 + 506 * cos(p), -30 + 440 * cos(t) * sin(p)),
        blend(hairS, hair, 0.26 + 0.38 * cos(p)),
        True,
        True,
    )
    # lower occiput and nape
    for i in range(-4, 5):
        a = i * 0.36
        x = sin(a)
        z = -cos(a)
        length = {"C": 500, "B": 346, "A": 419}[v] - abs(i) * 21 + (32 if i == 0 else 0)
        lock(
            [
                (225 * x, 333, 230 * z - 64, 5),
                (360 * x, 138, 377 * z - 55, 112),
                (352 * x, -60, 360 * z - 56, 101),
                (298 * x, -218, 292 * z - 60, 77),
                (285 * x, -length, 248 * z - 45, 0),
            ],
            (x, 0.03, z),
            0.61,
            0.88,
        )
    if v == "C":
        lock(
            [
                (0, 496, -38, 6),
                (0, 549, -186, 69),
                (-8, 429, -352, 117),
                (-22, 260, -456, 106),
                (-6, 112, -484, 61),
                (22, 9, -469, 0),
            ],
            (0, 0.27, -1),
            0.55,
            0.94,
        )
        for s in [1, -1]:
            for j in range(4):
                a = 0.36 * j
                lock(
                    [
                        (0, 488, -112 - 30 * j, 12),
                        (132 + 52 * j, 484 - 47 * j, -244 + 28 * j, 124),
                        (198 + 65 * j, 337 - 37 * j, -389 + 35 * j, 130),
                        (158 + 68 * j, 128 - 25 * j, -463 + 65 * j, 105),
                        (32 + 92 * j, -62 - 34 * j, -461 + 71 * j, 69),
                        (4 + 104 * j, -200 - 41 * j, -378 + 58 * j, 0),
                    ],
                    (0.21 + 0.24 * j, 0.24, -1 + 0.18 * j),
                    0.57,
                    1,
                    s,
                )
            # broad wings, crest to temple
            lock(
                [
                    (0, 294, 312, 12),
                    (83, 465, 314, 114),
                    (215, 401, 286, 142),
                    (326, 236, 228, 116),
                    (407, 141, 42, 69),
                    (452, 7, -102, 0),
                ],
                (0.56, 0.1, 1),
                0.78,
                1.05,
                s,
            )
            lock(
                [
                    (8, 447, 229, 10),
                    (107, 539, 193, 96),
                    (259, 465, 152, 142),
                    (393, 272, 59, 130),
                    (449, 85, -94, 77),
                    (461, -103, -224, 0),
                ],
                (0.73, 0.55, 0.55),
                0.77,
                1,
                s,
            )
            lock(
                [
                    (4, 500, 95, 6),
                    (113, 561, 28, 94),
                    (279, 449, -15, 144),
                    (369, 224, -118, 153),
                    (390, 9, -211, 83),
                    (333, -206, -311, 0),
                ],
                (1, 0.45, -0.2),
                0.8,
                1,
                s,
            )
            lock(
                [
                    (0, 226, 355, 3),
                    (120, 363, 355, 73),
                    (238, 287, 325, 88),
                    (307, 167, 247, 72),
                    (388, 92, 115, 48),
                    (420, 32, -72, 0),
                ],
                (0.57, 0.1, 1),
                0.63,
                1.04,
                s,
            )
            lock(
                [
                    (262, 290, 211, 8),
                    (322, 180, 209, 46),
                    (323, 48, 170, 44),
                    (301, -63, 171, 31),
                    (254, -135, 208, 0),
                ],
                (0.65, 0, 1),
                0.82,
                0.91,
                s,
            )
            lock(
                [
                    (312, 205, -93, 8),
                    (387, 35, -95, 75),
                    (393, -84, -137, 67),
                    (349, -204, -158, 50),
                    (391, -333, -117, 0),
                ],
                (1, 0, -0.2),
                0.73,
                0.95,
                s,
            )
            lock(
                [
                    (270, 150, -225, 12),
                    (338, -51, -227, 89),
                    (319, -240, -230, 75),
                    (273, -392, -195, 44),
                    (307, -463, -174, 0),
                ],
                (1, 0.05, -0.5),
                0.78,
                0.9,
                s,
            )
    if v == "A":
        for s in [-1, 1]:
            for i in range(4):
                x = 63 * i
                lock(
                    [
                        (s * 74, 483, -39, 7),
                        (104 + x, 408, -296 + 19 * i, 119),
                        (132 + x, 212, -448 + 63 * i, 133),
                        (72 + 96 * i, -6, -434 + 74 * i, 104),
                        (7 + 112 * i, -210 - 22 * i, -366 + 50 * i, 0),
                    ],
                    (0.19 + 0.23 * i, 0.23, -1 + 0.14 * i),
                    0.78,
                    1,
                    s,
                )
            lock(
                [
                    (261, 287, 196, 1),
                    (321, 178, 189, 63),
                    (340, 61, 185, 52),
                    (323, -50, 203, 46),
                    (274, -150, 218, 0),
                ],
                (0.68, 0, 1),
                0.84,
                0.89,
                s,
            )
        for j in range(4):
            lock(
                [
                    (49, 208, 329 - 62 * j, 7),
                    (170, 278 + 26 * j, 329 - 70 * j, 72),
                    (309, 195 + 44 * j, 234 - 67 * j, 102),
                    (395, 116 + 46 * j, 64 - 73 * j, 78),
                    (442, 39 + 58 * j, -146 - 38 * j, 0),
                ],
                (0.75, 0.25, 1 - 0.26 * j),
                0.83,
                0.97,
            )
        # tall swept crests, two outward hooks, and the lock between the eyes
        lock(
            [
                (89, 252, 166, 17),
                (32, 512, 111, 142),
                (-149, 586, 49, 118),
                (-325, 554, 12, 68),
                (-441, 456, -49, 0),
            ],
            (0, 0.22, 1),
            1.18,
            1,
        )
        for j in range(3):
            lock(
                [
                    (92, 246, 213 - j * 89, 16),
                    (-20, 442, 266 - 162 * j, 123),
                    (-193, 423, 239 - 173 * j, 135),
                    (-367, 332, 203 - 135 * j, 94),
                    (-496 + 18 * j, 399, -8 - 106 * j, 0),
                ],
                (0.07, 0.19, 1),
                0.97,
                1,
            )
            lock(
                [
                    (74, 240, 303 - 110 * j, 6),
                    (-93, 347, 331 - j * 147, 115),
                    (-260, 273, 283 - 170 * j, 127),
                    (-437, 137, 199 - 172 * j, 84),
                    (-550 + 21 * j, 205, 103 - 159 * j, 0),
                ],
                (0.12, 0.23, 1),
                1.12,
                1.04,
            )
        lock(
            [
                (58, 201, 346, 7),
                (2, 369, 363, 82),
                (-110, 309, 407, 101),
                (-151, 189, 417, 79),
                (-101, 106, 416, 47),
                (-50, 12, 409, 0),
            ],
            (0, 0.1, 1),
            0.93,
            1.06,
        )
        lock(
            [
                (28, 222, 360, 3),
                (-35, 263, 389, 62),
                (-86, 178, 411, 71),
                (-65, 82, 421, 45),
                (-21, 44, 427, 0),
            ],
            (0, 0, 1),
            0.81,
            1,
        )
        lock(
            [
                (-180, 287, 207, 6),
                (-313, 213, 191, 85),
                (-413, 78, 167, 84),
                (-467, -71, 135, 0),
            ],
            (-0.5, 0, 1),
            0.85,
            1,
        )
    if v == "B":
        for s in (-1, 1):
            for j in range(4):
                # loop each heavy curl around the back
                lock(
                    [
                        (50, 425, -60, 5),
                        (s * (56 + 81 * j), 456 - 64 * j, -239 + 26 * j, 122),
                        (s * (128 + 75 * j), 300 - 47 * j, -399 + 68 * j, 139),
                        (s * (40 + 96 * j), 142 - 61 * j, -450 + 58 * j, 106),
                        (s * (-62 + 95 * j), 62 - 70 * j, -438 + 51 * j, 51),
                        (s * (-90 + 113 * j), 15 - 84 * j, -410 + 62 * j, 0),
                    ],
                    (0.16 + 0.24 * j, 0, -1 + 0.18 * j),
                    0.86,
                    1,
                )
            for j in range(3):
                lock(
                    [
                        (159, 333, 26 - 65 * j, 5),
                        (285, 328, 194 - 144 * j, 106),
                        (353, 231, 215 - j * 145, 113),
                        (417, 143, 132 - 136 * j, 87),
                        (487, 147, 42 - 117 * j, 55),
                        (511, 219, -36 - 93 * j, 0),
                    ],
                    (0.81, 0.33, 0.68 - 0.42 * j),
                    1.14,
                    1.06,
                    s,
                )
                lock(
                    [
                        (258, 398, 6 - 81 * j, 6),
                        (378, 321, 89 - 140 * j, 112),
                        (444, 243, 0 - 115 * j, 76),
                        (461, 180, -69 - 107 * j, 0),
                    ],
                    (0.88, 0.49, 0.31 - 0.29 * j),
                    0.85,
                    0.98,
                    s,
                )
            lock(
                [
                    (243, 217, 219, 8),
                    (311, 123, 217, 83),
                    (333, 17, 174, 71),
                    (288, -73, 214, 44),
                    (218, -51, 247, 0),
                ],
                (0.68, 0, 1),
                0.78,
                1,
                s,
            )
            lock(
                [(314, 65, 176, 10), (322, -48, 175, 54), (290, -126, 183, 0)],
                (0.62, 0, 1),
                0.8,
                0.87,
                s,
            )
        lock(
            [
                (136, 280, 101, 9),
                (56, 479, 138, 151),
                (-91, 523, 183, 113),
                (-257, 421, 166, 96),
                (-338, 390, 91, 63),
                (-385, 470, 45, 0),
            ],
            (0, 0.55, 0.91),
            1.12,
            1.06,
        )
        lock(
            [
                (69, 331, 125, 5),
                (175, 440, 117, 121),
                (188, 537, 58, 70),
                (111, 586, 6, 0),
            ],
            (0, 0.13, 1),
            1.25,
            1.05,
        )
        for s in (-1, 1):
            q = 64
            k = 1 if s == -1 else 0.85
            lock(
                [
                    (85, 242, 306, 11),
                    (q + s * 86, 368 * k, 318, 96),
                    (q + s * 218 * k, 343 * k, 330, 112),
                    (q + s * 276 * k, 218 * k, 314, 95),
                    (q + s * 229 * k, 125, 343, 61),
                    (q + s * 122 * k, 144, 377, 0),
                ],
                (0, 0.05, 1),
                0.93,
                1.1,
            )
            lock(
                [
                    (110, 238, 120, 9),
                    (s * 163, 382, 235, 86),
                    (s * 294, 362, 176, 98),
                    (s * 368, 401, 72, 62),
                    (s * 366, 502, 24, 0),
                ],
                (0, 0.25, 1),
                1.04,
                1,
            )
        lock(
            [
                (-116, 329, 290, 5),
                (-246, 211, 290, 90),
                (-199, 132, 328, 63),
                (-72, 82, 368, 0),
            ],
            (0, 0, 1),
            0.97,
            1,
        )


def export():
    doc = {
        "asset": {"version": "2.0", "generator": "Loveless / portrait study"},
        "scene": 0,
        "scenes": [{"nodes": []}],
        "nodes": [],
        "meshes": [],
        "bufferViews": [],
        "accessors": [],
        "materials": [],
    }
    data = bytearray()

    def put(q, idx=False):
        q = np.ascontiguousarray(q, "<u2" if idx else "<f4")
        view = {
            "buffer": 0,
            "byteOffset": len(data),
            "byteLength": q.nbytes,
            "target": 34963 if idx else 34962,
        }
        data.extend(q.tobytes())
        data.extend(bytes(-len(data) % 4))
        acc = {
            "bufferView": len(doc["bufferViews"]),
            "componentType": 5123 if idx else 5126,
            "count": len(q),
            "type": "SCALAR" if idx else "VEC3",
            "min": np.atleast_1d(q.min(0)).tolist(),
            "max": np.atleast_1d(q.max(0)).tolist(),
        }
        doc["bufferViews"].append(view)
        doc["accessors"].append(acc)
        return len(doc["accessors"]) - 1

    for label, parts in pieces.items():
        p, f, c, n = join(parts)
        assert len(p) < 65536 and np.isfinite(p).all()
        i = len(doc["meshes"])
        material = {
            "name": label,
            "doubleSided": True,
            "pbrMetallicRoughness": {
                "metallicFactor": 0.32 if label in ["Steel", "Gold"] else 0.0,
                "roughnessFactor": 0.44 if label in ["Steel", "Gold"] else 0.82,
            },
        }
        doc["materials"].append(material)
        lin = np.where(clip(c) < 0.04045, c / 12.92, ((clip(c) + 0.055) / 1.055) ** 2.4)
        prim = {
            "attributes": {
                "POSITION": put(p * scale + center),
                "NORMAL": put(n),
                "COLOR_0": put(lin),
            },
            "indices": put(f.ravel(), True),
            "material": i,
        }
        model = {"primitives": [prim], "name": label}
        if label == "Expression":
            model["extras"] = {"targetNames": ["Smile", "Anger", "Surprise", "Pain"]}
            model["weights"] = [0] * 4
            prim["targets"] = [
                {"POSITION": put((q[0] - p) * scale), "NORMAL": put(q[3] - n)}
                for q in poses
            ]
        doc["meshes"].append(model)
        doc["nodes"].append({"mesh": i, "name": label})
        doc["scenes"][0]["nodes"].append(i)
    doc["buffers"] = [{"byteLength": len(data)}]
    j = json.dumps(doc, separators=(",", ":")).encode()
    j += b" " * (-len(j) % 4)
    glb = (
        struct.pack("<4sIII4s", b"glTF", 2, len(j) + len(data) + 28, len(j), b"JSON")
        + j
        + struct.pack("<I4s", len(data), b"BIN\0")
        + data
    )
    (
        Path(__file__).resolve().parents[2]
        / "docs/chara/hero-m/3d"
        / ("Hero-" + v + ".glb")
    ).write_bytes(glb)
    print(v, len(glb), sum(len(q[1]) for parts in pieces.values() for q in parts))


center = A([0, 1.603, 0.006])
scale = 0.000245
for v, pal in {
    "C": "ffcfb6 cf907c aa94b4 564264 ffe1ee f9c960 8e5029",
    "A": "fed0b1 d28f74 413869 19142e b1a4ff 6fcadc 245182",
    "B": "fdbc8f da8059 c1492e 631f15 ffab68 ceba4e 595327",
}.items():
    skin, shadow, hair, hairS, hairL, eyeLight, eyeDark = pal.split()
    pieces = {}
    suit()
    head()
    hairmesh()
    poses = []
    for e in [1, 2, 3, 4, 0]:
        expression(e)
        if e:
            poses.append(join(pieces.pop("Expression")))
    export()
