"""Integer-arithmetic certificate for the exponent 287/2000 in Erdős 1120.

This file is self-contained and uses only the Python standard library.
All assertions refer to rational intervals or exact integers.
Printed lower and upper bounds are rounded outwards.
"""
# Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
# Project led by Juan Soriano. Mathematics and code by OpenAI Codex (GPT-6).

from fractions import Fraction as Q
from math import factorial, isqrt

if not __debug__:
    raise RuntimeError("Run without -O so every certificate check is active.")

# All interval endpoints are integers in units of 10^-24.
D = 10**24


def bound(n, upper=True):
    """For an endpoint n/D, report twelve safe decimal places."""
    den = 10**12
    value = -((-n * den) // D) if upper else n * den // D
    assert value > 0
    return "%d.%012d" % (value // den, value % den)


class I:
    __slots__ = ("l", "u")

    def __init__(self, l, u):
        assert l <= u
        self.l = l
        self.u = u

    def __neg__(self):
        return I(-self.u, -self.l)

    def __add__(self, t):
        if not isinstance(t, I):
            t = box(t)
        return I(self.l + t.l, self.u + t.u)

    __radd__ = __add__

    def __sub__(self, t):
        return self + (-t)

    def __rsub__(self, t):
        return t + (-self)

    def __mul__(self, t):
        if isinstance(t, int):
            if t < 0:
                return I(self.u * t, self.l * t)
            return I(self.l * t, self.u * t)
        if not isinstance(t, I):
            t = box(t)
        a, b, c, d = self.l, self.u, t.l, t.u
        v = [a * c, a * d, b * c, b * d]
        return I(min(v) // D, -((-max(v)) // D))

    __rmul__ = __mul__

    def inv(self):
        assert self.l > 0
        return I(D * D // self.u, -((-D * D) // self.l))

    def __truediv__(self, t):
        return self * (t.inv() if isinstance(t, I) else 1 / Q(t))

    def sqrt(self):
        assert self.l >= 0
        return I(isqrt(self.l * D), isqrt(self.u * D) + 1)


def box(x, y=None):
    if y is None:
        y = x
    return I((x * D) // 1, -((-y * D) // 1))


def exp_box(x):
    assert 0 < x < 1
    n = 21
    y = sum(x**j / factorial(j) for j in range(n))
    return box(y, y + x**n / factorial(n) / (1 - x / (n + 1)))


def log_box(x):
    assert 1 <= x <= 5
    k = 80 if x > 2 else 18
    t = box((x - 1) / (x + 1))
    u = t
    y = box(0)
    for j in range(k):
        y += 2 * u / (2 * j + 1)
        u *= t * t
    tail = 2 * u / (2 * k + 1) / (1 - t * t)
    return I(y.l, y.u + tail.u)


def cos_box(n, j):
    assert n >= 2 and n & (n - 1) == 0
    j %= n
    j = min(j, n - j)
    if j == 0:
        return box(1)
    if 2 * j == n:
        return box(-1)
    if 4 * j == n:
        return box(0)
    if 4 * j > n:
        return -cos_box(n, n // 2 - j)
    return ((1 + cos_box(n // 2, j)) / 2).sqrt()


def data(row):
    return [Q(v, 10000) for v in row]


# The central analytic perturbation and its transition strips.
q = 27
radii = [Q(x, 100) for x in (16, 24, 36, 54, 81, 122, 184, 280, 432)]
h = radii[0]
assert radii[-1] == q * h
alpha = data([27153, 4374, 1424, 600])
rows = [[]]
for k, a in enumerate(alpha, 1):
    e = exp_box(k * h)
    rows[0].extend(
        (a * (e - (-1) ** k * e.inv()) / 2, a * (e + (-1) ** k * e.inv()) / 2)
    )
for r in [
    [27438, 6331, 1985, 4381, 1440, 858, 472, 636],
    [26731, 7025, 1944, 4012, 1361, 915, 412, 522],
    [25485, 7821, 1986, 3577, 1247, 951, 329, 387],
    [23458, 8604, 2159, 3148, 1045, 912, 251, 252],
    [20477, 9312, 2267, 2657, 703, 729, 205, 128],
    [16291, 9363, 1812, 2040, 460, 402, 170, 44],
    [8916, 8115, 1777, 1326, 457, 184, 95, 19],
]:
    rows.append(list(map(box, data(r))))
rows.append([box(0)] * 8)

# Coefficients of the angular test ordered first by mode, then by shift.
rho = Q(5279, 10000)
modes = [0, 1, 2, -1]
shifts = list(map(Q, [".2", ".5", "1.2", "3"]))
coeff = [
    data(row)
    for row in [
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
        [
            0,
            0,
            0,
            0,
            73,
            -1128,
            13275,
            -12044,
            -165,
            2264,
            -3173,
            1116,
            1,
            -20,
            -92,
            639,
        ],
    ]
]
assert len(coeff) == len(rows) == len(radii)
assert all(len(row) == 16 for row in coeff)
assert not any(coeff[0][:4] + coeff[-1][:4])

N = 512
trig = []
for i in range(N // 2 + 1):
    trig.append(
        (
            [cos_box(N, k * i) for k in range(5)],
            [cos_box(N, N // 4 - k * i) for k in range(5)],
            1 if i == 0 or i == N // 2 else 2,
        )
    )

# Bernstein's inequality applied to second derivatives.
tau = 32 * (Q(22, 7) / N) ** 2
assert tau < Q(1, 200)
assert Q("5.6") / (1 - tau) < 6
assert Q(".25") - 6 * tau > Q(".22")
assert Q(".27") - 5 * tau / (1 - tau) > 0


def gain():
    total = box(0)
    for co, si, wgt in trig:
        xr = 1 + 2 * alpha[1] * co[2] + 4 * alpha[3] * co[4]
        xi = alpha[0] * si[1] + 3 * alpha[2] * si[3]
        v = xr * xr + xi * xi
        assert 4 * D < v.l and v.u < 6 * D
        u = 1 - v / 5
        a = log_box(Q(5))
        t = box(1)
        for k in range(1, 21):
            t *= u
            a -= t / k
        total += wgt * a
    assert 4 - 6 * tau / (1 - tau) > Q("3.75") and 6 / (1 - tau) < Q("6.25")
    assert 20 * 8 < N
    error = Q(1, 4) ** 21 / 21 / (1 - Q(1, 4))
    lower = total / (2 * N) - error / 2
    print("gain lower", bound(lower.l, False))
    assert lower.l > Q(".8212459") * D


# Chebyshev approximation of the reciprocal of J on [.22,6].
t0 = (Q(6) + Q(".22")) / (Q(6) - Q(".22"))
L = 60
a, b = Q(1), t0
for k in range(1, L):
    a, b = b, 2 * t0 * b - a
assert b > 1 and 8 * (L - 1) + 11 < N
warp = (b + 1) / (b - 1)


def samples(j, m):
    left, right = rows[j : j + 2]
    dx = radii[j + 1] - radii[j]
    slope = [(v - u) / dx for u, v in zip(left, right)]
    # For p=0,1,2,3 store means of a cos(p theta),
    # g cos(p theta), b sin(p theta) in that order.
    result = [[[box(0)] * 3 for p in range(4)] for t in range(m + 1)]
    for co, si, wgt in trig:
        X = 1 + sum(slope[2 * k - 2] * co[k] for k in range(1, 5))
        Y = sum(slope[2 * k - 1] * si[k] for k in range(1, 5))
        G = X * X + Y * Y

        def col(r):
            return (
                -sum(k * r[2 * k - 2] * si[k] for k in range(1, 5)),
                1 + sum(k * r[2 * k - 1] * co[k] for k in range(1, 5)),
            )

        w, z = col(left)
        e, f = col(right)
        for i in range(m + 1):
            U = ((m - i) * w + i * e) / m
            V = ((m - i) * z + i * f) / m
            J = X * V - Y * U
            assert Q(".25") * D < J.l and J.u < Q("5.6") * D
            assert Q(".27") * D < V.l and V.u < 5 * D
            r = wgt * J.inv() / N
            aa = (U * U + V * V) * r
            gg = G * r
            bb = -(X * U + Y * V) * r
            for p in range(4):
                t = result[i][p]
                t[0] += aa * co[p]
                t[1] += gg * co[p]
                t[2] += bb * si[p]
    return result


def affine(a, b, x, y):
    return [(b * x - a * y) / (b - a), (y - x) / (b - a)]


def mul(p, r):
    z = [Q(0)] * (len(p) + len(r) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(r):
            z[i + j] += x * y
    return z


def correction(j, f):
    # The returned affine polynomials use u=f*x.
    a, b = radii[j : j + 2]
    if f < 1:
        return [affine(h / q, h, Q(0), v) for v in coeff[0]]
    if f > 1:
        if j > 0:
            return []
        return [affine(q * h, q * b, v, Q(0)) for v in coeff[-1]]
    return [affine(a, b, x, y) for x, y in zip(coeff[j], coeff[j + 1])]


def squares(F, central):
    # Coefficients of a_m, g_m and b_m in the averaged square term.
    polys = [[[Q(0)] * 3 for t in range(3)] for i in range(4)]

    def add(P, f, R):
        for i, v in enumerate(R):
            P[i] += f * v

    for i, A in enumerate(F):
        p = modes[i // 4]
        for j, B in enumerate(F):
            r = modes[j // 4]
            d = p - r
            if not central and d != 0:
                continue
            t = 1 / (shifts[i % 4] + shifts[j % 4])
            a, g, b = polys[abs(d)]
            add(a, t, [A[1] * B[1]])
            add(g, t * (2 * t * t - (p + r) * t + p * r), mul(A, B))
            if d != 0:
                sig = 1 if d > 0 else -1
                add(b, sig * t * (t - p) * B[1], A)
                add(b, -sig * t * (t - r) * A[1], B)
    return polys


def integrated(a, b, W, F, polys, central):
    # W is a linear weight, either endpoint basis function.
    tab = {}

    def moment(k, s, e):
        if (k, s, e) in tab:
            return tab[k, s, e]
        if e == 0:
            z = box((b ** (k + 1) - a ** (k + 1)) / (k + 1))
        elif k == 0:
            l, r = s + rho * a, s + rho * b
            z = log_box(r / l) / rho if e == 1 else box((1 / l - 1 / r) / rho)
        else:
            z = (moment(k - 1, s, e - 1) - s * moment(k - 1, s, e)) / rho
        tab[k, s, e] = z
        return z

    def integ(P, s=Q(0), e=0):
        return sum(c * moment(k, s, e) for k, c in enumerate(mul(W, P)))

    val = [[integ(P) for P in L] for L in polys]
    if central:
        val[0][0] += integ([rho * rho / 2], Q(0), 1)
        val[0][1] += integ([Q(1, 2)], Q(0), 1)
        for i, A in enumerate(F):
            p = modes[i // 4]
            t = shifts[i % 4]
            c = integ([A[1]], t, 1)
            g = integ(A, t, 2) - p * integ(A, t, 1)
            val[abs(p)][0] -= 2 * rho * c
            val[abs(p)][1] += 2 * g
            val[abs(p)][2] -= (2 if p >= 0 else -2) * (c + rho * g)
    return val


def certify(m):
    total = box(0)
    for j in range(len(radii) - 1):
        a, b = radii[j : j + 2]
        vals = samples(j, m)
        part = box(0)
        for f in (Q(1, q), Q(1), Q(q)):
            F = correction(j, f)
            if not F:
                continue
            polys = squares(F, f == 1)
            for i in range(m):
                lo = f * (a + (b - a) * i / m)
                hi = f * (a + (b - a) * (i + 1) / m)
                for t in (0, 1):
                    W = affine(lo, hi, 1 - t, t)
                    c = integrated(lo, hi, W, F, polys, f == 1)
                    part += sum(
                        u * v for r, s in zip(c, vals[i + t]) for u, v in zip(r, s)
                    )
        total += part
        print("piece", j, "upper", bound(part.u))
    total *= warp
    print("warped energy upper", bound(total.u))
    return total.u


gain()
assert certify(32) < Q("5.72225") * D
assert Q(".82124") > Q(287, 2000) * Q("5.7223")
