"""Exact numerical bounds for Sections 15–17 of Note II.

No dependencies. All angular quantities are polynomials in cos(theta).
"""
# Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
# Project led by Juan Soriano. Mathematics and code by OpenAI Codex (GPT-6).

from fractions import Fraction as Q
from math import factorial, isqrt

if not __debug__:
    raise RuntimeError("Run without -O so all certificate checks are active.")


def exp_bounds(x):
    assert 0 < x < 1
    n = 22
    lo = sum(x**j / factorial(j) for j in range(n))
    return lo, lo + x**n / factorial(n) / (1 - x / (n + 1))


def log_bounds(x):
    assert 1 <= x <= 2
    y = (x - 1) / (x + 1)
    n = 24
    lo = sum(2 * y ** (2 * j + 1) / (2 * j + 1) for j in range(n))
    return lo, lo + 2 * y ** (2 * n + 1) / (2 * n + 1) / (1 - y * y)


def root_bounds(lo, hi):
    assert 0 <= lo <= hi
    d = 10**17
    return (
        Q(isqrt((lo.numerator * d * d) // lo.denominator), d),
        Q(1 + isqrt((hi.numerator * d * d) // hi.denominator), d),
    )


def cos_bounds(n, j):
    assert n >= 2 and n & (n - 1) == 0
    j %= n
    j = min(j, n - j)
    if j == 0:
        return Q(1), Q(1)
    if 2 * j == n:
        return Q(-1), Q(-1)
    if 4 * j == n:
        return Q(0), Q(0)
    if 4 * j > n:
        lo, hi = cos_bounds(n, n // 2 - j)
        return -hi, -lo
    lo, hi = cos_bounds(n // 2, j)
    return root_bounds((1 + lo) / 2, (1 + hi) / 2)


# Closed rational intervals.
class I:
    """An interval with rational endpoints. Division is only by a rational scalar."""

    def __init__(self, l, u=None):
        self.l, self.u = Q(l), Q(l if u is None else u)
        assert self.l <= self.u

    def __neg__(self):
        return I(-self.u, -self.l)

    def __add__(self, t):
        if not isinstance(t, I):
            t = I(t)
        return I(self.l + t.l, self.u + t.u)

    __radd__ = __add__

    def __sub__(self, t):
        return self + (-t)

    def __rsub__(self, t):
        return t + (-self)

    def __mul__(self, t):
        if not isinstance(t, I):
            t = I(t)
        a, b, c, d = self.l, self.u, t.l, t.u
        v = [a * c, a * d, b * c, b * d]
        return I(min(v), max(v))

    __rmul__ = __mul__

    def __truediv__(self, t):
        return self * (1 / Q(t))


def exp_box(x):
    lo, hi = exp_bounds(x)
    d = 10**14
    return I(Q((lo * d) // 1, d), Q(1 + ((hi * d) // 1), d)), I(
        Q((d / hi) // 1, d), Q(1 + ((d / lo) // 1), d)
    )


h, A, B = Q("0.2"), Q(2), Q("0.35")
r = B / Q("1.79")
assert B * (r + 1 / r) - A * A * r / (4 * B * (1 - r) ** 2) < 1
assert A * A < 16 * B * (1 + 2 * B)
assert log_bounds(Q("1.79"))[0] > Q("0.582")
e1, e2 = exp_box(h)
f1, f2 = exp_box(2 * h)
radii = list(map(Q, ["0.2", "0.5", "1", "2", "4"]))
rows = [
    (A * (e1 + e2) / 2, A * (e1 - e2) / 2, B * (f1 - f2) / 2, B * (f1 + f2) / 2),
    tuple(map(I, ["1.9", "0.65", "0.2", "0.34"])),
    tuple(map(I, ["1.65", "0.85", "0.2", "0.23"])),
    tuple(map(I, ["1.1", "0.9", "0.125", "0.08"])),
    (I(0),) * 4,
]
N = 128
cosines = [I(*cos_bounds(N, j)) for j in range(N // 2 + 1)]
warp = (1 + Q(4, 5) ** 30) / (1 - Q(4, 5) ** 30)


def upper(j, x):
    """Bound the complete angular mean on strip j at abscissa x."""
    lo, hi = radii[j], radii[j + 1]
    slope = [(v - u) / (hi - lo) for u, v in zip(rows[j], rows[j + 1])]
    a, b, c, d = [v + (x - lo) * w for v, w in zip(rows[j], slope)]
    u, v, w, t = slope
    total = 0
    for z, cc in enumerate(cosines):
        ss = 1 - cc * cc
        c2 = 2 * cc * cc - 1
        dx = 1 + u * cc + w * c2
        dy = v + t * 2 * cc  # multiply by sin(y) for the actual entry
        ex = -a - 4 * c * cc  # likewise
        ey = 1 + b * cc + 2 * d * c2
        J = dx * ey - dy * ex * ss
        V = (dx * dx + ey * ey + ss * (dy * dy + ex * ex)) / 2
        assert Q("0.34") < J.l and J.u < Q("2.30")
        assert Q("0.2") < ey.l and ey.u < Q("3")
        total += (1 if z in (0, N // 2) else 2) * (V.u / J.l)
    return Q(1 + ((1000 * warp * total / N) // 1), 1000)


# For degree <=4 trigonometric polynomials, nearest-sample error is <=0.005 times sup norm.
tau = 8 * (Q(22, 7) / N) ** 2
assert tau < Q("0.005")
assert Q("2.30") / (1 - tau) < Q("2.4") and Q("0.34") - tau * Q("2.4") > Q("0.3")
assert Q("0.2") - tau * 3 / (1 - tau) > 0

expected = (
    (1403, 1407, 1413, 1421, 1433),
    (2011, 1968, 1935, 1912, 1903),
    (2699, 2492, 2339, 2239, 2203),
    (3424, 2303, 1733, 1390, 1176),
)
assert 1 - 3 * Q("0.3") / 4 <= Q("0.8")
assert 1 - 3 * Q("2.4") / 4 >= -Q("0.8")
assert 4 * (1 + 29) < N
print("PASS  Jensen lower bound and sampling margins")
total = lower = 0
m = 4
for j in range(4):
    a, b = radii[j : j + 2]
    xs = [a + (b - a) * l / m for l in range(m + 1)]
    vals = [upper(j, x) for x in xs]
    assert tuple(1000 * v for v in vals) == expected[j]
    print(f"PASS  strip {j+1}, upper bounds for 1000 M: {expected[j]}")
    for l in range(m):
        lo, hi = xs[l : l + 2]
        u, v = vals[l : l + 2]
        intercept = (u * hi - v * lo) / (hi - lo)
        lo_log, hi_log = log_bounds(hi / lo)
        lower += min(intercept * lo_log, intercept * hi_log) + v - u
        total += max(intercept * lo_log, intercept * hi_log) + v - u
assert Q("5.742348") < lower <= total < Q("5.742349") < Q("5.743")
assert Q("0.58") / Q("5.77") == Q(58, 577) > Q(1, 10)
print("PASS  20 nodes x 128 angles, with symmetric samples counted twice")
print("PASS  certified chord sum in (5.742348, 5.742349) and exponent 58/577 > 1/10")
