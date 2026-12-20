"""Independent exact check using polynomial moments instead of angular samples.

Coefficients track multiples of 10^(-120) with integer outward rounding.
"""
# Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
# Project led by Juan Soriano. Mathematics and code by OpenAI Codex (GPT-6).

from fractions import Fraction as Q
from math import factorial, comb

if not __debug__:
    raise RuntimeError("Run without -O")

P = 10**120


def rd(a):
    return int((a * P) // 1)


class Bounds:
    def __init__(self, lo, hi=None, scaled=False):
        if scaled:
            self.lo, self.hi = lo, hi
        else:
            self.lo, self.hi = rd(lo), -rd(-(hi if hi is not None else lo))
        assert self.lo <= self.hi

    def __add__(self, other):
        y = box(other)
        return Bounds(self.lo + y.lo, self.hi + y.hi, True)

    __radd__ = __add__

    def __neg__(self):
        return Bounds(-self.hi, -self.lo, True)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        y = box(other)
        vals = [a * b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return Bounds(min(vals) // P, -(-max(vals) // P), True)

    __rmul__ = __mul__


def box(x):
    return x if isinstance(x, Bounds) else Bounds(x)


def add(*polys):
    return [
        sum((p[j] for p in polys if j < len(p)), box(0))
        for j in range(max(map(len, polys)))
    ]


def mul(p, q):
    out = [box(0) for _ in range(len(p) + len(q) - 1)]
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] = out[i + j] + box(a) * b
    return out


def scale(c, p):
    return [box(c) * a for a in p]


def bounds(p):
    # Bernstein coefficients on each of 32 equal subintervals of [-1,1].
    d = len(p) - 1
    values = []
    step = Q(1, 16)
    for k in range(-16, 16):
        lo = k * step
        mon = [
            sum(
                box(p[j]) * comb(j, i) * lo ** (j - i) * step**i
                for j in range(i, d + 1)
            )
            for i in range(d + 1)
        ]
        for t in range(d + 1):
            values.append(sum(mon[i] * Q(comb(t, i), comb(d, i)) for i in range(t + 1)))
    return Q(min(t.lo for t in values), P), Q(max(t.hi for t in values), P)


def hyp(x, parity):
    a = sum(x**j / factorial(j) for j in range(parity, 130, 2))
    b = a + 2 * x**130 / factorial(130)
    return Bounds(a, b)


h = Q(1, 5)
A, B = 2, Q(7, 20)
xs = [h, Q(1, 2), 1, 2, 4]
rows = [
    [A * hyp(h, 0), A * hyp(h, 1), B * hyp(2 * h, 1), B * hyp(2 * h, 0)],
    [box(Q(s)) for s in ("1.9", ".65", ".2", ".34")],
    [box(Q(s)) for s in ("1.65", ".85", ".2", ".23")],
    [box(Q(s)) for s in ("1.1", ".9", ".125", ".08")],
    [box(0)] * 4,
]
claims = (
    (1403, 1407, 1413, 1421, 1433),
    (2011, 1968, 1935, 1912, 1903),
    (2699, 2492, 2339, 2239, 2203),
    (3424, 2303, 1733, 1390, 1176),
)

jmins, jmaxs, emins = [], [], []
S = [1, 0, -1]
rho = Q(4, 5) ** 30
total = Q(0)
total_lower = Q(0)
for k, claim in enumerate(claims):
    slopes = [
        (b - a) * (Q(1) / (xs[k + 1] - xs[k])) for a, b in zip(rows[k], rows[k + 1])
    ]
    u, v, w, t = slopes
    DX, DY = [1 - w, u, 2 * w], [v, 2 * t]
    XX = [xs[k] + (xs[k + 1] - xs[k]) * Q(i, 4) for i in range(5)]
    for i, x in enumerate(XX):
        a, b, c, d = [r + (x - xs[k]) * s for r, s in zip(rows[k], slopes)]
        EX, EY = [-a, -4 * c], [1 - 2 * d, b, 4 * d]
        J = add(mul(DX, EY), scale(-1, mul(mul(DY, EX), S)))
        H = scale(
            Q(1, 2),
            add(mul(DX, DX), mul(EY, EY), mul(mul(DY, DY), S), mul(mul(EX, EX), S)),
        )
        lo, hi = bounds(J)
        e, _ = bounds(EY)
        assert Q(3, 10) < lo <= hi < Q(12, 5) and e > 0
        jmins.append(lo)
        jmaxs.append(hi)
        emins.append(e)
        # Exact arcsine moments yield a direct enclosure for the angular integral.
        C = add([1], scale(-Q(3, 4), J))
        Z = [1]
        for _ in range(29):
            Z = add([1], mul(C, Z))
        R = scale(Q(3, 4), mul(H, Z))
        integ = sum(R[j] * Q(comb(j, j // 2), 2**j) for j in range(0, len(R), 2))
        mean = Q(integ.hi, P) / (1 - rho)
        assert mean <= Q(claim[i], 1000)
    print(f"PASS  strip {k+1}, exact arcsine moments confirm all five bounds")
    for i in range(4):
        u, v = Q(claim[i], 1000), Q(claim[i + 1], 1000)
        x, y = XX[i : i + 2]
        c = (u * y - v * x) / (y - x)
        z = Q(y, x) - 1
        assert 0 < z < 1
        log_lo = sum((-1) ** (j + 1) * z**j / j for j in range(1, 31))
        log_hi = log_lo + z**31 / 31
        total += max(c * log_lo, c * log_hi) + v - u
        total_lower += min(c * log_lo, c * log_hi) + v - u

assert Q("5.742348") < total_lower <= total < Q("5.742349")
assert Q("0.352") < min(jmins) and max(jmaxs) < Q("2.241")
assert Q("0.215") < min(emins)
print("PASS  Bernstein bounds 0.352 < J < 2.241 and 0.215 < E2")
print("PASS  alternating series confirms chord sum in (5.742348, 5.742349)")
r = B / Q("1.79")
assert B * (r + 1 / r) - A * A * r / (4 * B * (1 - r) ** 2) < 1
assert A * A < 16 * B * (1 + 2 * B)
x = Q("0.582")
assert sum(x**j / factorial(j) for j in range(18)) + 2 * x**18 / factorial(18) < Q(
    "1.79"
)
print("PASS  logarithmic gain > 0.582 by the exponential series")
