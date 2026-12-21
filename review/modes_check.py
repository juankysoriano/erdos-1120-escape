"""Independent check of the signed-mode lower bound for Erdős 1120.

The gain uses four Rouché disks and Jensen's formula. Tensor
quadrature uses the actual matrix on each strip. The gradient of the base angle is included
as one more Fourier component. All printed bounds are outward rounded.
This script requires only the Python standard library.
"""
# Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
# Project led by Juan Soriano. Mathematics and code by OpenAI Codex (GPT-6).

from fractions import Fraction as F
from math import comb, factorial, isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# Integer coefficients, in units of 10^-4.
W0 = [27153, 4374, 1424, 600]
W1 = [
    [27438, 6331, 1985, 4381, 1440, 858, 472, 636],
    [26731, 7025, 1944, 4012, 1361, 915, 412, 522],
    [25485, 7821, 1986, 3577, 1247, 951, 329, 387],
    [23458, 8604, 2159, 3148, 1045, 912, 251, 252],
    [20477, 9312, 2267, 2657, 703, 729, 205, 128],
    [16291, 9363, 1812, 2040, 460, 402, 170, 44],
    [8916, 8115, 1777, 1326, 457, 184, 95, 19],
]
ANGLE = [
    [0, 0, 0, 0, -51, 129, -820, -562, -33, -56, 897, -1549, -12, 13, -256, 549],
    [
        -674,
        561,
        -2001,
        2054,
        186,
        238,
        -2308,
        -1482,
        -13,
        -317,
        3106,
        -4360,
        169,
        -80,
        -284,
        1271,
    ],
    [
        -214,
        -205,
        -1873,
        2732,
        493,
        824,
        -3417,
        -1924,
        -12,
        -785,
        4421,
        -5256,
        100,
        97,
        -310,
        1327,
    ],
    [
        77,
        -392,
        -2460,
        4023,
        468,
        2327,
        -4982,
        -2677,
        175,
        -1692,
        6019,
        -6127,
        61,
        239,
        -222,
        1267,
    ],
    [
        123,
        216,
        -3924,
        6005,
        205,
        3959,
        -5448,
        -4668,
        379,
        -2272,
        6610,
        -6215,
        31,
        309,
        28,
        1053,
    ],
    [
        -14,
        1254,
        -5808,
        8486,
        -87,
        4549,
        -2838,
        -8997,
        355,
        -1458,
        4685,
        -4667,
        9,
        254,
        497,
        674,
    ],
    [
        -134,
        1757,
        -6263,
        9913,
        -202,
        3467,
        3338,
        -14950,
        84,
        661,
        291,
        -1522,
        -11,
        156,
        627,
        496,
    ],
    [
        -117,
        1342,
        -5038,
        9591,
        -89,
        979,
        11456,
        -19882,
        -149,
        2425,
        -4058,
        1487,
        -21,
        180,
        342,
        606,
    ],
    [0, 0, 0, 0, 73, -1128, 13275, -12044, -165, 2264, -3173, 1116, 1, -20, -92, 639],
]


def gain():
    # 20000 z^4 W'(iy), z=exp(iy), increasing powers.
    poly = [2400, -4272, 8748, -27153, 20000, 27153, 8748, 4272, 2400]
    assert [2 * poly[k + 4] for k in range(1, 5)] == [
        2 * k * a for k, a in enumerate(W0, 1)
    ]
    assert poly[:4] == [(-1) ** k * poly[8 - k] for k in range(4)]
    radius = F(1, 10**8)
    den = 10**12
    centers = [(487408418464, 2232799779948), (-1772865787425, 695764589382)]
    centers += [(x, -y) for x, y in centers]
    start = F(poly[8], 20000)
    for x, y in centers:
        assert all(
            (x - u) ** 2 + (y - v) ** 2 > (2 * den * radius) ** 2
            for u, v in centers
            if (x, y) != (u, v)
        )
        length = F(isqrt(x * x + y * y), den) - radius
        assert length > 1
        start *= length
        lo, hi = [], []
        for k in range(9):
            # Coefficient of z^k in P((x+iy)/den + z).
            a, b = 0, 0
            for j in range(8, k - 1, -1):
                a, b = (
                    a * x - b * y + poly[j] * comb(j, k) * den ** (8 - j),
                    b * x + a * y,
                )
            sc = radius**k / den ** (8 - k)
            lo.append(max(abs(a), abs(b)) * sc)
            hi.append((abs(a) + abs(b)) * sc)
        assert lo[1] > hi[0] + sum(hi[2:])
    # All other roots enter Jensen's formula with a factor >=1.
    g = F(8212459, 10**7)
    assert start > sum(g**k / factorial(k) for k in range(22)) + F(2, factorial(22))
    print("gain > 0.8212459")


U = 1 << 108


class B:
    """Closed ball, midpoint n/U, radius r/U."""

    __slots__ = ("n", "r")

    def __init__(self, n, r=0):
        self.n, self.r = n, r

    def __neg__(self):
        return B(-self.n, self.r)

    def __add__(self, v):
        if isinstance(v, int):
            return B(self.n + U * v, self.r)
        return B(self.n + v.n, self.r + v.r)

    __radd__ = __add__

    def __sub__(self, v):
        return self + (-v)

    def __rsub__(self, v):
        return -self + v

    def __mul__(self, v):
        if isinstance(v, int):
            return B(self.n * v, self.r * abs(v))
        err = (abs(self.n) + self.r) * v.r + abs(v.n) * self.r
        return B((self.n * v.n) >> 108, (err >> 108) + 2)

    __rmul__ = __mul__

    def recip(self):
        assert self.n > self.r
        lo = U * U // (self.n + self.r)
        hi = U * U // (self.n - self.r) + 1
        return B((lo + hi) // 2, (hi - lo + 1) // 2)

    def __truediv__(self, v):
        if isinstance(v, int):
            assert v > 0
            return B(self.n // v, self.r // v + 2)
        return self * v.recip()

    def inside(self, lo, hi):
        assert lo * U < self.n - self.r and self.n + self.r < hi * U

    def ceil(self):
        a = -((-(self.n + self.r) * 10**12) // U)
        return "%d.%012d" % (a // 10**12, a % 10**12)


def enc(x):
    return B((x * U) // 1, 1)


ONE = B(U)
ZERO = B(0)


def taylor(x, cosine=False):
    # For |x| <= 2 the omitted absolute tail is < 2*(2^54)/54!.
    assert abs(x) <= 2
    tail = F(2**55, factorial(54))
    assert tail * U < 1
    if cosine:
        s = sum((-1) ** k * x ** (2 * k) / factorial(2 * k) for k in range(27))
    else:
        s = sum(x**k / factorial(k) for k in range(54))
    return B(enc(s).n, 2)


def atan_inv(n):
    v = sum(F((-1) ** k, (2 * k + 1) * n ** (2 * k + 1)) for k in range(32))
    return v, v + F(1, 65 * n**65)


a0, a1 = atan_inv(5)
b0, b1 = atan_inv(239)
pi0, pi1 = 16 * a0 - 4 * b1, 16 * a1 - 4 * b0
assert pi1 < F(22, 7) and (pi1 - pi0) * U < 1
pi0 = F(enc(pi0).n, U)
assert (pi1 - pi0) * U < 2

A = 512
H = 128
assert A % (2 * H) == 0
tab = [B(taylor(pi0 * 2 * k / A, True).n, 3) for k in range(A // 4 + 1)]


def co(k):
    k %= A
    k = min(k, A - k)
    return tab[k] if k <= A // 4 else -tab[A // 2 - k]


def sn(k):
    return co(A // 4 - k)


def nodes():
    # Fejer's second rule integrates polynomials of degree <= H-2.
    for j in range(1, H):
        k = j * A // (2 * H)
        w = (sn(k) * 4 / H) * sum(sn(k * l) / l for l in range(1, H, 2))
        w.inside(0, 2)
        yield co(k), w


V = list(nodes())
assert len(V) == H - 1
for d in range(6):
    integral = ZERO
    for z, w in V:
        for i in range(d):
            w = w * z
        integral += w
    value = (1 + (-1) ** d) * F(1, d + 1)
    assert abs(integral.n - value * U) <= integral.r


def coefficients():
    h = F(16, 100)
    start = []
    for k, raw in enumerate(W0, 1):
        ep, em = taylor(k * h), taylor(-k * h)
        c, s = (ep + em) / 2, (ep - em) / 2
        a, b = (c, s) if k % 2 else (s, c)
        start.extend([a * raw / 10000, b * raw / 10000])
    return [start] + [[enc(F(x, 10000)) for x in row] for row in W1] + [[ZERO] * 8]


def geom(row, k):
    xp = -sum(row[2 * j - 2] * j * sn(k * j) for j in range(1, 5))
    yp = 1 + sum(row[2 * j - 1] * j * co(k * j) for j in range(1, 5))
    return xp, yp


def matrices(left, right, dx):
    slopes = [(b - a) / dx for a, b in zip(left, right)]
    # For each horizontal node, weighted means of Q_xx, Q_yy, Q_xy
    # against cos(d theta), cos(d theta), sin(d theta).
    out = [[[ZERO] * 4 for _ in range(3)] for _ in V]
    for k in range(A // 2 + 1):
        m = 1 if k == 0 or k == A // 2 else 2
        trig = [co(k * d) * m / A for d in range(4)]
        odd = [sn(k * d) * m / A for d in range(4)]
        dx0 = 1 + sum(slopes[2 * j - 2] * co(k * j) for j in range(1, 5))
        dx1 = sum(slopes[2 * j - 1] * sn(k * j) for j in range(1, 5))
        dx0.inside(-100, 100)
        dx1.inside(-100, 100)
        g = dx0 * dx0 + dx1 * dx1
        e0, f0 = geom(left, k)
        e1, f1 = geom(right, k)
        for e, f in ((e0, f0), (e1, f1)):
            e.inside(-10, 10)
            f.inside(F(27, 100), 5)
            (dx0 * f - dx1 * e).inside(F(1, 4), F(11, 2))
        e, f, de, df = (e1 + e0) / 2, (f1 + f0) / 2, (e1 - e0) / 2, (f1 - f0) / 2
        j0, dj = dx0 * f - dx1 * e, dx0 * df - dx1 * de
        (dj / j0).inside(F(-47, 100), F(47, 100))
        for (z, w), (a, c, b) in zip(V, out):
            u, v = e + de * z, f + df * z
            inv = (j0 + dj * z).recip()
            aa, cc, bb = (u * u + v * v) * inv, g * inv, -(dx0 * u + dx1 * v) * inv
            for d in range(4):
                a[d] += aa * trig[d]
                c[d] += cc * trig[d]
                b[d] += bb * odd[d]
    return out


rad = [F(k, 100) for k in (16, 24, 36, 54, 81, 122, 184, 280, 432)]
q = 27
assert rad[-1] == rad[0] * q
rad = [rad[0] / q] + rad + [rad[1] * q]
assert len(ANGLE) == 9 and all(len(r) == 16 for r in ANGLE)
assert all(x == 0 for x in ANGLE[0][:4] + ANGLE[-1][:4])
corr = [[0] * 16] + ANGLE + [[0] * 16]
mode = [0, 1, 2, -1]
shift = [F(1, 5), F(1, 2), F(6, 5), F(3)]
rho = F(5279, 10000)


def primitives(j, f):
    l, r = f * rad[j], f * rad[j + 1]
    if l >= rad[-1] or r <= rad[0]:
        assert f != 1
        return []
    p = next(k for k in range(len(rad) - 1) if rad[k] <= l < r <= rad[k + 1])
    terms = []
    for k, (v, w) in enumerate(zip(corr[p], corr[p + 1])):
        if v == w == 0:
            continue
        s = shift[k % 4]
        m = mode[k // 4]
        assert f == 1 or m != 0
        lam = F(w - v, 10000) / (rad[p + 1] - rad[p])
        mid = F(v, 10000) + lam * ((l + r) / 2 - rad[p])
        change = lam * (r - l) / 2
        assert abs(lam) < 1000 and abs(mid) + 2 * abs(change) < 100
        terms.append((m, enc(s), enc(lam), enc(mid), enc(change)))
    return terms


def contracted(G, z, x, terms, central):
    # Positive-frequency gradient vectors at one node have the form
    # (-i u, v+t*lambda) exp(-s*lambda-i p*theta).
    a, g, b = G
    data = [(p, s, u, -p * (m + d * z), m + d * z) for p, s, u, m, d in terms]
    if central:
        data.append((0, enc(rho) * x, -enc(rho), ONE, ZERO))
    value = ZERO
    for p, s, u, v, t in data:
        for P, S, U1, V1, T1 in data:
            if not central and p != P:
                continue
            d = abs(p - P)
            cross = b[d] if p >= P else -b[d]
            # Lambda integration via its three exponential moments.
            h = (s + S).recip()
            y = v + t * h
            Y = V1 + T1 * h
            value += h * (
                a[d] * u * U1 + g[d] * (y * Y + t * T1 * h * h) - 2 * cross * u * Y
            )
    return value


def tensor():
    rows = coefficients()
    total = ZERO
    for j in range(1, 9):
        left, right = rad[j], rad[j + 1]
        assert (left + right - 2 * (right - left)) * rho / 2 > F(3, 100)
        width = enc(right - left)
        grid = matrices(rows[j - 1], rows[j], width)
        part = ZERO
        for f in (F(1), F(1, q), F(q)):
            terms = primitives(j, f)
            if not terms:
                assert f != 1
                continue
            for (z, w), G in zip(V, grid):
                x = enc((left + right) / 2) + z * width / 2
                part += contracted(G, z, x, terms, f == 1) * w * enc(f) * width / 2
        print("sampled piece %d < %s" % (j, part.ceil()))
        total += part
    return total


def conclude(energy):
    e = 32 * (F(22, 7) / A) ** 2
    low, high = F(24, 100), F(555, 100)
    assert F(11, 2) / (1 - e) < high and F(1, 4) - high * e > low
    assert F(27, 100) - 5 * e / (1 - e) > 0
    x = (high + low) / (high - low)
    t0, t1 = F(1), x
    order = 60
    assert (order - 1) * 8 + 11 < A
    for _ in range(1, order):
        t0, t1 = t1, 2 * x * t1 - t0
    assert t1 > 1
    # Taylor bound for horizontal quadrature on |z| <= 2.
    # Per sample, |J|>.015, each column entry <100,
    # and the integral of each ordered gradient pair is <10^23.
    envelope = 10**26
    assert H == 128 and F(4 * 110 * envelope, 2**126) < F(1, 10**8)
    result = (energy + enc(F(1, 10**8))) * enc((t1 + 1) / (t1 - 1))
    print("full energy < " + result.ceil())
    result.inside(0, F(572204, 100000))
    assert F(82124, 100000) > F(287, 2000) * F(572204, 100000)


if __name__ == "__main__":
    gain()
    conclude(tensor())
