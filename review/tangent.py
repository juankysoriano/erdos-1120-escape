"""Exact path certificate for the sextic of Notes III and V. Python 3.10+."""
# Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
# Project led by Juan Soriano. Mathematics and code by OpenAI Codex (GPT-6).

from dataclasses import dataclass
from fractions import Fraction as Q
from math import comb, isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


@dataclass(frozen=True)
class Box:
    lo: Q
    hi: Q

    def __post_init__(self):
        assert self.lo <= self.hi

    @staticmethod
    def point(a):
        if isinstance(a, Box):
            return a
        assert isinstance(a, (int, Q))
        return Box(Q(a), Q(a))

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __add__(self, other):
        b = self.point(other)
        return Box(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        b = self.point(other)
        products = [x * y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return Box(min(products), max(products))

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = self.point(other)
        assert b.hi < 0 or b.lo > 0
        return self * Box(1 / b.hi, 1 / b.lo)

    def __pow__(self, k):
        assert isinstance(k, int) and k >= 0
        out = self.point(1)
        for _ in range(k):
            out = out * self
        return out

    def sqrt(self, bits=190):
        scale = 1 << bits
        assert self.lo >= 0
        lo = isqrt(int(self.lo * scale**2))
        hi = isqrt(int(self.hi * scale**2)) + 1
        return Box(Q(lo, scale), Q(hi, scale))


def product(A, B):
    out = {}
    for (i, j), a in A.items():
        for (k, l), b in B.items():
            idx = (i + k, j + l)
            out[idx] = out.get(idx, 0) + a * b
    return {ij: v for ij, v in out.items() if v}


def quad(a):
    # Squared modulus of z^2 - 2*a*z + 1 at z=x+iy.
    real = {(2, 0): 1, (0, 2): -1, (1, 0): -2 * a, (0, 0): 1}
    imag = {(1, 1): 2, (0, 1): -2 * a}
    p = product(real, real)
    for ij, v in product(imag, imag).items():
        p[ij] = p.get(ij, 0) + v
    return p


A = quad(Q(5, 6))
B = quad(Q(-2, 5))
F = {ij: v * 5625 for ij, v in product(A, product(B, B)).items()}
assert F.pop((0, 0)) == 5625
assert all(v.denominator == 1 and j % 2 == 0 for (i, j), v in F.items())


def derive(P, axis):
    return {
        (i - 1 + axis, j - axis): (j if axis else i) * v
        for (i, j), v in P.items()
        if (j if axis else i)
    }


Fx, Fy = derive(F, 0), derive(F, 1)
Fxx, Fxy, Fyy = derive(Fx, 0), derive(Fx, 1), derive(Fy, 1)


def ev(P, x, y):
    return sum(v * x**i * y**j for (i, j), v in P.items())


def radius(P, X, Y):
    return sum(abs(v) * X**i * Y**j for (i, j), v in P.items())


def bernstein(x0, y0, x1, y1):
    # Homogenize every monomial to degree 12 in (1-t,t).
    out = [Box.point(0) for _ in range(13)]
    for (i, j), v in F.items():
        p = [Box.point(v)]
        for a, b in [(x0, x1)] * i + [(y0, y1)] * j + [(1, 1)] * (12 - i - j):
            p = [s * a + t * b for s, t in zip(p + [0], [0] + p)]
        out = [s + t for s, t in zip(out, p)]
    return [v / comb(12, k) for k, v in enumerate(out)]


def bisect(func, lo, hi, iters=190):
    # The function is strictly decreasing with a bracketed zero.
    assert func(lo) > 0 > func(hi)
    for _ in range(iters):
        mid = (lo + hi) / 2
        if func(mid) > 0:
            lo = mid
        else:
            hi = mid
    return Box(lo, hi)


def geometry():
    x = Q(2, 5)
    for k in range(2):
        c = bernstein(x, Q(k, 2), x, Q(k + 1, 2))
        assert min(z.lo for z in c) > 0

    # Squared-modulus polynomial on the circle, after substituting y^2=1-x^2.
    circ = {}
    for (i, j), v in F.items():
        for k in range(j // 2 + 1):
            t = i + 2 * k
            circ[t] = circ.get(t, 0) + v * comb(j // 2, k) * (-1) ** k
    first = {(3, 0): 600, (2, 0): -20, (1, 0): -304, (0, 0): -5}
    assert {(i, 0): v for i, v in circ.items() if v} == product(
        first, {**first, (0, 0): -155}
    )
    a = bisect(lambda u: ev(first, u, 0), Q("-.017"), Q("-.016"))
    v = (1 - a**2).sqrt()

    # Barrier and concavity on the initial arc.
    Y = Q(".001")
    assert Fx[0, 0] == -750
    assert all(c * (-1)**i <= 0 for (i, j), c in Fx.items() if j == 0)
    assert radius({ij: c for ij, c in Fx.items() if ij[1]}, 1, Y) < 2
    assert F[0, 2] == -10925
    assert sum(abs(c) * Y**(j-2) for (i, j), c in F.items() if i == 0 and j > 2) < 1
    x, y = Box(Q("-.00002"), Q(0)), Box(Q(0), Y)
    assert ev(F, x.lo, y).lo > 0
    slope = -ev(Fy, x, y) / ev(Fx, x, y)
    assert Q("-.03") < slope.lo and slope.hi < Q(".03")
    second = -(
        ev(Fyy, x, y) + 2 * ev(Fxy, x, y) * slope + ev(Fxx, x, y) * slope**2
    ) / ev(Fx, x, y)
    assert -30 < second.lo and second.hi < -28

    # The unique tangent height is certified by opposite signs.
    t = Q(".00056576603005865929456077436490020279128102")
    h = Box(t, t + Q(1, 10**44))
    coords = []
    for z, sign in ((h.lo, 1), (h.hi, -1)):
        c = bisect(lambda u: ev(F, u, z), x.lo, x.hi)
        derivative = -ev(Fy, c, z) / ev(Fx, c, z)
        assert ((c + derivative * (v - z) - a) * sign).lo > 0
        coords.append(c)
    c = Box(coords[1].lo, coords[0].hi)
    assert (c * v - h * a).lo > 0
    coeffs = bernstein(c, h, a, v)
    # The first two and last coefficients vanish exactly by tangency and incidence.
    assert all(coeffs[i].lo <= 0 <= coeffs[i].hi for i in (0, 1, 12))
    assert max(q.hi for q in coeffs[2:12]) < -160
    return a, v, c, h


def arc(h, order=44):
    # On a complex bidisc compare the polynomial with -750*x.
    X, Y = Q(".001"), Q(".005")
    rest = {ij: v for ij, v in F.items() if ij != (1, 0)}
    assert radius(rest, X, Y) < Q(1, 2)
    assert radius(derive(rest, 0), X, Y) < 30
    assert radius(Fy, X, Y) < 120
    assert h.hi < Y

    # Row i holds the series for c(y)^i, with F(c(y),y)=0 and c(0)=0.
    p = [[Q(0)] * (order + 2) for _ in range(13)]
    p[0][0] = Q(1)
    for m in range(1, order + 2):
        for i in range(2, 13):
            p[i][m] = sum(p[1][k] * p[i - 1][m - k] for k in range(1, m))
        p[1][m] = sum(
            val * p[i][m - j] for (i, j), val in rest.items() if j <= m
        ) / Q(750)
    d = [(i + 1) * p[1][i + 1] for i in range(order + 1)]
    assert d[0] == 0
    g = [Q(1)]
    for m in range(1, order + 1):
        sq = sum(d[i] * d[m - i] for i in range(m + 1))
        g.append((sq - sum(g[i] * g[m - i] for i in range(1, m))) / Q(2))

    # Integrate the series for sqrt(1+c'(y)^2). Cauchy's bound uses |g|<2.
    integral = Box.point(0)
    for i in range(order, -1, -1):
        integral = (integral + g[i] / (i + 1)) * h
    ratio = h.hi / Y
    err = 2 * h.hi * ratio ** (order + 1) / (1 - ratio)
    return integral + Box(-err, err)


def main():
    a, v, c, h = geometry()
    length = arc(h) + ((a - c) ** 2 + (v - h) ** 2).sqrt()
    lower = Q("1.0000000255934005384135371315161368607473")
    assert lower < length.lo <= length.hi < lower + Q(1, 10**40)
    print("PASS  sextic tangent, barrier and arc length to 40 decimal places")


if __name__ == "__main__":
    main()
