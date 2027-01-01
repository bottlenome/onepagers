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
        # Raise the collar and ease the neck back into the shoulders.
        q[:, 1] += 73 * clip((q[:, 1] + 1560) / 690)
        if label == "Neck":
            q[:, 2] += 44 * clip((q[:, 1] + 668) / 330)
        color = c[ids]
        if label == "Neck":
            x, y, z = q.T
            # Occlusion beneath the jaw and the sternocleidomastoid.
            t = clip((y + 665 - 0.55 * x) / 96) * clip((z + 90) / 110)
            color = blend(color, shadow, 0.49 * t)
            color = blend(color, shadow, 0.44 * clip((x + y * 0.3 + 62) / 22))
        mesh(label, q, ix.reshape(-1, 3), color, n[ids])


def faceZ(x, y):
    r, z, d = (
        prof(np.clip(y, ymin, 550)).T
        if np.ndim(y) == 1
        else np.moveaxis(prof(np.clip(y, ymin, 550)), -1, 0)
    )
    u = np.abs(x) / np.maximum(1, r)
    return z + d * (1 - clip(u) ** 2.24) ** 0.5 + relief(x, y)


def relief(x, y):
    # Subtle brow ridge, eye sockets, muzzle and projected nasal bridge.
    bump = exp(-((x / (34 + 14 * exp(-(((y + 155) / 36) ** 2)))) ** 2))
    nose = 48 * exp(-(((y + 153) / 27) ** 2)) + 41 * exp(-(((y + 118) / 82) ** 2))
    return (
        bump * nose
        + 16 * exp(-(((y + 234) / 41) ** 2) - (x / 94) ** 2)
        + 6 * exp(-(((y + 263) / 16) ** 2) - (x / 52) ** 2)
        - 4 * exp(-(((y + 244) / 9) ** 2) - (x / 60) ** 2)
        - 7 * exp(-(((y + 299) / 23) ** 2) - (x / 120) ** 2)
        + exp(-(((abs(x) - 144) / 97) ** 2))
        * (10 * exp(-(((y - 64) / 53) ** 2)) - 15 * exp(-((y / 58) ** 2)))
    )


def head():
    global prof, ymin
    w = {"A": 0.99, "B": 1.055, "C": 0.955}[v]
    ymin = {"A": -397, "B": -392, "C": -420}[v]
    rows = [
        (ymin, 1, 277, 1),
        (ymin + 6, 44, 264, 50),
        (ymin + 20, 80, 228, 98),
        (-341, 150 if v == "C" else 126, 154, 173),
        (-284, 220 if v == "C" else 202, 69, 260),
        (-247, 243 if v != "B" else 232, 32, 304),
        (-187, 274, -2, 351),
        (-99, 304, -16, 369),
        (0, 320, -25, 370),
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
        ex = 322 * w + 67 * r * cos(t) + 26 * r * sin(t)
        ey = -80 + 115 * r * sin(t)
        ez = (
            7
            + 38 * exp(-(((r - 0.79) / 0.16) ** 2))
            - 62 * (ex - 322 * w) / 67
            + 15 * r * sin(t)
        )
        grid(
            "Ears",
            xyz(s * ex, ey, ez),
            blend("bd6450", skin, clip((r - 0.42) * 2.9)),
            True,
            s > 0,
        )
        grid("Ears", xyz(s * ex, ey, ez - 68 * (1 - r * r) ** 0.55), skin, True, s < 0)
        arc(
            [
                [s * 332 * w, -128, 34],
                [s * 317 * w, -73, 60],
                [s * 360 * w, -41, 21],
                [s * 365 * w, -12, 13],
            ],
            6,
            "8f4538",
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
    W = {"A": 83, "B": 82, "C": 84}[v]
    X = {"A": 137, "B": 136, "C": 140}[v]
    sl = {"A": 25, "B": 15, "C": 12}[v]
    h = {"A": 30, "B": 46, "C": 27}[v] * [1, 0.95, 0.79, 1.48, 0.8][e]
    iris = {"A": 38, "B": 44, "C": 36}[v] * [1, 1, 1, 0.87, 1][e]
    brow = {"A": "29203f", "B": "7c271d", "C": "504060"}[v]
    for s in (-1, 1):
        # t runs from inner corner to outer corner
        def lids(t):
            a = clip(1 - t * t)
            mid = sl * t + np.array([0, 3, 12, 0, -9])[e] * t
            # Taper the tilt at both canthi so the eyelids meet without crossing.
            taper = sqrt(a)
            lower = mid - h * a**0.72 - 8 * t * taper
            upper = mid + h * a**0.69 + 6 * t * taper
            assert np.all(upper >= lower), (v, e, "crossed eyelids")
            assert np.all(upper[a == 0] == lower[a == 0]), (v, e, "open eye corner")
            return lower, upper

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
            color, "211527", clip((0.48 - np.hypot(dx / iris * 1.32, y / iris)) * 21)
        )
        grid("Expression", xyz(x, y, faceZ(x, y) + 4.25), color, flip=s < 0)
        dot(
            s * (X - 5) - 0.36 * iris,
            min(0.32 * iris, h * 0.36),
            0.191 * iris,
            "fffdf3",
            7,
        )
        dot(s * (X - 5) + iris * 0.42, -0.3 * iris, 0.083 * iris, "fff9cf", 7)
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
        slope = sl + [5, -3, 27, -9, -42][e]
        u, k = np.meshgrid(linspace(-1, 1, 48), linspace(-1, 1, 5))
        x = s * (X - 2 + W * 1.28 * u)
        y = (
            (53 if v == "C" else 65)
            + slope * u
            + lift
            + (20 if v == "B" else 9) * (1 - u**2)
            + (12 if v == "B" else 0)
        )
        w = (16 if v == "B" else 11.5) * clip(1 - u * u) ** 0.38 * (1 - 0.52 * u)
        y += w * k + 3 * u**3
        grid(
            "Expression",
            xyz(x, y, faceZ(x, y) + 4),
            blend(brow, "291929", 0.38 * abs(k) ** 5),
            flip=s < 0,
        )
    u, k = np.meshgrid(linspace(-1, 1, 56), linspace(0, 1, 10))
    width = [65, 99, 85, 48, 80][e]
    x = u * width
    y = -243 + [-4, 26, -10, 0, -26][e] * u**2 + (5 * u if e == 1 and v == "A" else 0)
    opening = [1, 24 if v == "B" else 2, 16, 47, 8][e]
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


def parted_hair():
    """Comb the parting into the temples with a continuous loft on each side.
    Rows follow the hair from the central part to the back, starting at the
    hairline. Later rows rise over the brow and wrap around the crown.
    """
    guides = A(
        [
            [
                (0, 242, 309),
                (78, 262, 303),
                (161, 250, 270),
                (244, 131, 211),
                (301, 56, 96),
                (318, 15, -70),
                (309, -81, -175),
                (292, -181, -180),
            ],
            [
                (0, 246, 341),
                (76, 273, 356),
                (167, 253, 318),
                (251, 141, 269),
                (349, 66, 138),
                (395, 26, -64),
                (385, -43, -196),
                (320, -208, -226),
            ],
            [
                (0, 277, 372),
                (81, 335, 409),
                (169, 300, 386),
                (261, 170, 322),
                (361, 84, 189),
                (422, 44, -47),
                (415, -15, -209),
                (320, -208, -226),
            ],
            [
                (0, 312, 401),
                (84, 400, 445),
                (179, 350, 419),
                (279, 209, 354),
                (384, 111, 216),
                (455, 73, -30),
                (443, 6, -238),
                (320, -208, -226),
            ],
            [
                (0, 369, 408),
                (92, 460, 418),
                (200, 394, 399),
                (318, 255, 322),
                (400, 157, 174),
                (464, 94, -57),
                (445, -5, -250),
                (320, -208, -226),
            ],
            [
                (0, 418, 346),
                (100, 509, 361),
                (221, 431, 339),
                (334, 301, 254),
                (421, 178, 96),
                (466, 97, -110),
                (436, -30, -284),
                (320, -208, -226),
            ],
            [
                (0, 484, 246),
                (123, 553, 232),
                (246, 473, 178),
                (361, 322, 102),
                (452, 190, -60),
                (451, 115, -209),
                (390, -70, -338),
                (320, -208, -226),
            ],
            [
                (0, 521, 107),
                (142, 563, 92),
                (267, 475, 8),
                (379, 323, -92),
                (429, 187, -194),
                (410, 78, -305),
                (362, -71, -351),
                (320, -208, -226),
            ],
            [
                (0, 540, -40),
                (132, 536, -75),
                (249, 444, -145),
                (346, 322, -219),
                (378, 174, -320),
                (356, 62, -373),
                (305, -96, -379),
                (263, -219, -284),
            ],
            [
                (0, 469, -239),
                (121, 453, -251),
                (209, 388, -294),
                (258, 268, -360),
                (282, 114, -411),
                (256, -27, -429),
                (212, -142, -389),
                (213, -268, -283),
            ],
            [
                (0, 350, -359),
                (104, 332, -390),
                (159, 239, -439),
                (176, 121, -468),
                (147, 8, -475),
                (96, -114, -467),
                (65, -215, -412),
                (35, -305, -352),
            ],
            [
                (0, 350, -359),
                (0, 286, -411),
                (0, 220, -451),
                (0, 128, -488),
                (0, 0, -490),
                (0, -117, -464),
                (0, -224, -415),
                (0, -348, -332),
            ],
        ],
        float,
    )
    # Flute the surface in the direction of growth, tapering the grooves at the ends.
    t = linspace(0, 1, 81)
    u = linspace(0, len(guides) - 1, 133)
    sections = CubicSpline(
        linspace(0, 1, guides.shape[1]), guides, axis=1, bc_type="natural"
    )(t)
    shape = CubicSpline(np.arange(len(guides)), sections, bc_type="natural")(u)
    normal = norm(np.cross(np.gradient(shape, axis=1), np.gradient(shape, axis=0)))
    phase = 0.68 * u[:, None] + 0.19 * sin(5 * t[None, :] + u[:, None] * 0.71)
    flute = (1 + cos(2 * pi * phase)) * 0.5
    ridge = (flute**2 - 0.68 * (1 - flute) ** 7) * clip(10 * t * (1 - t))
    shape += normal * ridge[:, :, None] * 5.7
    # Widest at the temples, with a receding crest toward the nape.
    shape[:, :, 0] *= 1 + 0.075 * exp(-(((shape[:, :, 1] - 132) / 213) ** 2))
    light = 0.85 + 0.13 * flute - 0.27 * (1 - flute) ** 5
    light *= 0.45 + 0.55 * clip((u[:, None] - 0.4) / 2.7)
    light *= 0.70 + 0.30 * clip(t[None, :] * 11)
    col = blend(hairS, hair, light)
    col = blend(
        col,
        hairL,
        0.28 * clip((flute - 0.80) * 6) * exp(-(((t[None, :] - 0.28) / 0.17) ** 2)),
    )
    for side in [-1, 1]:
        surface = shape.copy()
        # The longer left fringe turns down in front of the ear.
        if side < 0:
            weight = exp(-(((u[:, None] - 3.5) / 2.25) ** 2)) * exp(
                -(((t[None, :] - 0.58) / 0.26) ** 2)
            )
            surface[:, :, 1] -= 74 * weight
            surface[:, :, 2] += 84 * weight
        surface[:, :, 0] *= side
        grid("Locks", surface, col, flip=side < 0)
        # Strands follow the surface instead of floating between locks.
        crest = (
            norm(np.cross(np.gradient(surface, axis=1), np.gradient(surface, axis=0)))
            * side
        )
        loft = CubicSpline(u, surface + 0.92 * crest)
        for start, end, row, drift, width, tint in [
            (0.01, 0.93, 2.78, 0.50, 0.058, 0.18),
            (0.035, 0.65, 2.4, 1.3, 0.038, 0.11),
            (0.02, 0.85, 4.22, 0.95, 0.056, 0.18),
            (0.08, 0.88, 5.9, 0.50, 0.08, 0.05),
            (0.01, 0.97, 9.03, 1.54, 0.049, 0.11),
            (0.20, 0.91, 8.17, 1.35, 0.055, 0.16),
            (0.14, 0.73, 10.27, 0.19, 0.042, 0.18),
            (0.13, 0.5, 9.73, 0.45, 0.094, 1.31),
            (0.01, 0.54, 8.0, -0.68, 0.056, 0.14),
            (0.1, 0.51, 3.86, -0.42, 0.111, 1.36),
            (0.16, 0.36, 3.41, 0.10, 0.092, 1.6),
            (0.09, 0.40, 5.4, 0.4, 0.10, 1.45),
            (0.41, 0.78, 3.72, 0.23, 0.053, 1.25),
            (0.02, 0.47, 1.75, -0.61, 0.036, 0.18),
        ]:
            ids = np.flatnonzero((t >= start) & (t <= end))
            f = (t[ids] - start) / (end - start)
            lines = []
            for k in [-1, 0, 1]:
                at = (
                    row
                    + drift * f
                    + 0.22 * sin(pi * f)
                    + width * k * sin(pi * f) ** 0.7
                )
                lines.append(loft(at)[np.arange(len(ids)), ids])
            color = (
                blend(hairS, hair, tint) if tint < 1 else blend(hair, hairL, tint - 1)
            )
            grid("Strands", stack(lines), color, flip=side < 0)
        # Thicken the free edge at the back of the sweep.
        hem = surface[:, -1]
        grid("Locks", stack([hem, hem * [0.74, 1, 0.72]]), hairS, flip=side > 0)
        lock(
            [
                (244, 180, 190, 10),
                (285, 107, 180, 43),
                (301, 0, 142, 39),
                (278, -107, 148, 28),
                (203, -193, 188, 0),
            ],
            (0.68, 0, 1),
            0.66,
            0.84,
            side,
        )
        lock(
            [
                (281, 116, 110, 10),
                (319, 48, 108, 34),
                (303, -51, 107, 30),
                (229, -164, 154, 0),
            ],
            (0.9, 0, 0.5),
            0.66,
            0.74,
            side,
        )
        # Layered nape, with shorter outer pieces flicking back.
        for j in range(3):
            lock(
                [
                    (271, 219, -132 - j * 54, 12),
                    (341 - j * 40, 37, -178 - j * 69, 78),
                    (320 - j * 36, -143, -212 - j * 60, 72),
                    (265 - j * 20, -305 - j * 38, -160 - j * 76, 47),
                    (195 + 47 * j, -413 - 41 * j, -96 - 91 * j, 0),
                ],
                (1, 0.04, -0.44 - j * 0.32),
                0.66,
                0.81,
                side,
            )
        lock(
            [
                (326, 87, -92, 7),
                (380, 4, -179, 64),
                (352, -114, -253, 72),
                (328, -207, -287, 40),
                (364, -297, -298, 0),
            ],
            (1, 0.2, -0.23),
            0.72,
            0.94,
            side,
        )
    lock(
        [
            (-258, 185, 174, 3),
            (-322, 43, 200, 65),
            (-318, -104, 157, 62),
            (-242, -240, 99, 0),
        ],
        (-0.65, 0, 1),
        0.86,
        0.76,
    )
    # Loose ends break the silhouette on the longer side.
    lock(
        [
            (-126, 333, 339, 8),
            (-251, 189, 332, 65),
            (-338, 53, 314, 66),
            (-316, -105, 235, 46),
            (-214, -287, 171, 0),
        ],
        (-0.47, 0, 1),
        0.6,
        0.92,
    )
    lock(
        [
            (-206, 245, 360, 4),
            (-311, 144, 365, 41),
            (-399, 41, 323, 45),
            (-394, -76, 276, 34),
            (-298, -175, 228, 0),
        ],
        (-0.59, 0, 1),
        0.6,
        0.94,
    )
    lock(
        [
            (-230, 266, 321, 2),
            (-341, 104, 358, 26),
            (-424, 12, 331, 18),
            (-402, -106, 302, 0),
        ],
        (-0.72, 0, 1),
        0.54,
        0.94,
    )
    lock(
        [
            (306, 174, 248, 7),
            (396, 95, 147, 46),
            (450, 65, -27, 48),
            (463, 21, -150, 33),
            (447, -85, -221, 0),
        ],
        (0.98, 0.17, 0),
        0.68,
        0.98,
    )


def hairmesh():
    t, u = np.meshgrid(np.arange(112) * 2 * pi / 112, linspace(0, 1, 44))
    edge = 1.202 + 1.17 * clip((0.94 - cos(t)) / 0.92) + 0.034 * cos(9 * t)
    edge -= 0.43 * exp(-(((cos(t) - 0.05) / 0.36) ** 2))
    if v == "C":
        edge = (
            1.17
            + 1.14 * clip((0.88 - cos(t)) / 0.94)
            - 0.48 * exp(-(((cos(t) - 0.08) / 0.35) ** 2))
        )
    p = 0.001 + u * edge
    grid(
        "Crown",
        xyz(356 * sin(t) * sin(p), 95 + 470 * cos(p), -44 + 411 * cos(t) * sin(p))
        if v == "C"
        else xyz(
            385 * sin(t) * sin(p), 100 + 506 * cos(p), -30 + 440 * cos(t) * sin(p)
        ),
        blend(hairS, hair, 0.26 + 0.38 * cos(p)),
        True,
        True,
    )
    # lower occiput and nape
    limit = 2 if v == "C" else 4
    depth, fall, spread = {
        "A": (377, 30, 236),
        "B": (298, 33, 245),
        "C": (496, 12, 226),
    }[v]
    # Keep some depth at A's nape underneath the thinner outer locks.
    tip_offsets = (0, 15, -12, 22, 0, -11, 24, -20, 0)
    for i in range(-limit, limit + 1):
        a = i * 0.36
        x, z = sin(a), -cos(a)
        if v == "A":
            length = depth - abs(i) * fall + tip_offsets[i + limit]
            taper_point = (298 * x, -218, 304 * z - 77, 55)
        else:
            length = depth - abs(i) * fall + (32 if i == 0 else 0)
            taper_point = ((240 if v == "C" else 298) * x, -218, 292 * z - 60, 84)
        lock(
            [
                (225 * x, 333, 230 * z - 64, 5),
                (360 * x, 138, 377 * z - 55, 112),
                (352 * x, -60, (327 if v == "C" else 360) * z - 56, 101),
                taper_point,
                (spread * x, -length, 248 * z - 45, 0),
            ],
            (x, 0.03, z),
            0.46 if v == "A" else 0.61,
            0.88,
        )
    if v == "C":
        parted_hair()
    if v == "A":
        for s in [-1, 1]:
            for i in range(4):
                x = 63 * i
                lock(
                    [
                        (s * 74, 483, -39, 7),
                        (104 + x, 408, -296 + 19 * i, 119),
                        (132 + x, 212, -448 + 63 * i, 133),
                        (57 + 93 * i, -6, -450 + 74 * i, 48),
                        (7 + 112 * i, -293 - 12 * i + 16 * s, -383 + 54 * i, 0),
                    ],
                    (0.19 + 0.23 * i, 0.23, -1 + 0.14 * i),
                    0.35,
                    1,
                    s,
                )
            lock(
                [
                    (261, 287, 196, 1),
                    (321, 178, 189, 63),
                    (322, 61, 138, 41),
                    (316, -50, 146, 31),
                    (268, -154, 163, 0),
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
                    (304, 218 + 43 * j, 227 - 68 * j, 85),
                    (386, 104 + 44 * j, 31 - 84 * j, 70),
                    (399 + 11 * j, -27 + 62 * j, -191 - 52 * j, 0),
                ],
                (0.75, 0.25, 1 - 0.26 * j),
                0.83,
                0.97,
            )
        lock(
            [
                (-139, 322, 244, 0),
                (-264, 163, 314, 88),
                (-302, 26, 296, 64),
                (-255, -176, 264, 0),
            ],
            (-0.48, 0, 1),
            0.77,
            0.94,
        )
        lock(
            [
                (-170, 303, 210, 0),
                (-334, 158, 307, 81),
                (-427, 36, 278, 61),
                (-434, -78, 218, 0),
            ],
            (-0.51, 0, 1),
            0.77,
            0.95,
        )
        # tall swept crests, two outward hooks, and the lock between the eyes
        lock(
            [
                (89, 252, 166, 17),
                (32, 512, 111, 142),
                (-144, 549, 133, 100),
                (-306, 574, 165, 51),
                (-496, 493, 200, 0),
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
                    (-189, 393, 265 - 173 * j, 115),
                    (-391, 302, 257 - 135 * j, 73),
                    (-518 + 40 * j, 427 - 60 * j, 205 - 185 * j, 0),
                ],
                (0.07, 0.19, 1),
                0.97,
                1,
            )
            lock(
                [
                    (74, 240, 303 - 110 * j, 6),
                    (-93, 347, 331 - j * 147, 115),
                    (-250, 229, 340 - 170 * j, 113),
                    (-427, 118, 342 - 172 * j, 83),
                    (-575 + 41 * j, 229 - 64 * j, 299 - 170 * j, 0),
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
                (-120, 192, 422, 71),
                (-94, 112, 428, 49),
                (-39, 3, 410, 0),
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
        lock(
            [
                (-135, 379, 165, 5),
                (-306, 312, 272, 81),
                (-398, 200, 276, 67),
                (-491, 142, 241, 39),
                (-523, 238, 222, 0),
            ],
            (-0.54, 0.15, 1),
            0.95,
            1.06,
        )
        lock(
            [
                (-227, 337, 210, 1),
                (-337, 214, 289, 91),
                (-365, 79, 308, 64),
                (-294, -28, 314, 0),
            ],
            (-0.46, 0, 1),
            0.76,
            1,
        )
        lock(
            [
                (171, 389, 159, 4),
                (293, 364, 159, 73),
                (377, 419, 142, 49),
                (332, 458, 102, 0),
            ],
            (0.64, 0.15, 1),
            0.92,
            1,
        )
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
                        (487 - 27 * j, 147 + 58 * j, 42 - 117 * j, 55),
                        (474 - 38 * j, 241 + 16 * j, -36 - 89 * j, 0),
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
                    (303, 132, 204, 66),
                    (313, 20, 149, 58),
                    (278, -48, 172, 38),
                    (232, -27, 207, 0),
                ],
                (0.68, 0, 1),
                0.78,
                1,
                s,
            )
            lock(
                [(314, 65, 176, 10), (304, -48, 167, 43), (274, -126, 169, 0)],
                (0.62, 0, 1),
                0.8,
                0.87,
                s,
            )
        lock(
            [
                (136, 280, 101, 9),
                (31, 474, 165, 141),
                (-105, 495, 221, 115),
                (-257, 421, 166, 96),
                (-309, 416, 145, 73),
                (-363, 479, 203, 28),
                (-356, 540, 242, 0),
            ],
            (0, 0.55, 0.91),
            1.12,
            1.06,
        )
        lock(
            [
                (69, 331, 125, 5),
                (175, 440, 117, 121),
                (210, 527, 208, 73),
                (193, 598, 244, 37),
                (115, 625, 247, 0),
            ],
            (0, 0.13, 1),
            1.25,
            1.05,
        )
        for s in (-1, 1):
            q = 54
            k = 1 if s == -1 else 0.82
            lock(
                [
                    (85, 242, 306, 11),
                    (q + s * 86, 368 * k, 318, 96),
                    (q + s * 218 * k, 343 * k, 330, 112),
                    (q + s * 239 * k, 230 * k, 338, 83),
                    (q + s * 184 * k, 146 + 20 * s, 372, 53),
                    (q + s * 104 * k, 160 + 19 * s, 398, 0),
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
                    (s * 329, 449, 35, 0),
                ],
                (0, 0.25, 1),
                1.04,
                1,
            )
        lock(
            [
                (-116, 329, 290, 5),
                (-233, 211, 348, 82),
                (-154, 135, 361, 55),
                (-88, 152, 392, 0),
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
