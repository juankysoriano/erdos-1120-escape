"""Independent rigorous 120-decimal cross-check of the sextic detour.

Use Horner evaluation of the complex sextic, the two real components
of its gradient and its Hessian. Certify the open segment by derivative
tests near its two ends and subdivisions in the interior. Integrate the
arc by 72-point Gauss-Legendre quadrature with rational node enclosures.

Decimal calculations only suggest approximate real zeros.
Each bracket is confirmed by signs using outward-rounded integers.
"""
# Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
# Project led by Juan Soriano. Mathematics and code by OpenAI Codex (GPT-6).

from decimal import Decimal as D, localcontext
from math import cos, isqrt, pi

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


# Numerical seeds. No interval endpoint is trusted without a sign check.
def jets(x, y):
    # The coefficients of (3z^2-5z+3)(5z^2+4z+5)^2, leading first.
    # Return the value, first derivative and second derivative by Horner.
    p, q, r, s, t, u = D(0), D(0), D(0), D(0), D(0), D(0)
    for c in (75, -5, 73, -90, 73, -5, 75):
        t, u = x * t - y * u + 2 * r, y * t + x * u + 2 * s
        r, s = x * r - y * s + p, y * r + x * s + q
        p, q = x * p - y * q + c, y * p + x * q
    return p, q, r, s, t, u


def arcpoint(y):
    # Locate the branch of |75f|^2=75^2 passing through zero.
    x = D(0)
    for _ in range(9):
        p, q, r, s, _, _ = jets(x, y)
        x -= (p * p + q * q - 5625) / (2 * (r * p + s * q))
    p, q, r, s, t, u = jets(x, y)
    slope = (s * p - r * q) / (r * p + s * q)
    # Twice differentiate |75f(c(y)+iy)|^2=75^2 directly.
    acc = -(
        (r * r + s * s) * (slope * slope + 1)
        + (t * p + u * q) * (slope * slope - 1)
        - 2 * slope * (u * p - t * q)
    ) / (r * p + s * q)
    return x, slope, acc


def endpoint():
    # On the circle f(z)/z^3=(6x-5)(10x+4)^2/75.
    # Choose the level -1 nearest x=0 on the negative axis.
    x = D(0)
    for _ in range(10):
        u = 6 * x - 5
        v = 10 * x + 4
        x -= (u * v * v + 75) / (6 * v * v + 20 * u * v)
    return x, (1 - x * x).sqrt()


def legendre(order, t):
    p, q = D(1), t
    for i in range(2, order + 1):
        p, q = q, ((2 * i - 1) * t * q - (i - 1) * p) / i
    return q, order * (p - t * q) / (1 - t * t)


# Uniform outward rounding to integer multiples of 1/S.
S = 10**208


def scalar(c):
    return c if isinstance(c, I) else I(c * S, c * S)


class I:
    __slots__ = ("l", "u")

    def __init__(self, l, u):
        assert isinstance(l, int) and isinstance(u, int) and l <= u
        self.l = l
        self.u = u

    def __neg__(self):
        return I(-self.u, -self.l)

    def __add__(self, a):
        a = scalar(a)
        return I(self.l + a.l, self.u + a.u)

    __radd__ = __add__

    def __sub__(self, a):
        return self + (-a)

    def __rsub__(self, a):
        return a + (-self)

    def __mul__(self, a):
        if isinstance(a, int):
            return I(self.l * a, self.u * a) if a >= 0 else I(self.u * a, self.l * a)
        p = [self.l * a.l, self.u * a.l, self.l * a.u, self.u * a.u]
        return I(min(p) // S, -((-max(p)) // S))

    __rmul__ = __mul__

    def __truediv__(self, a):
        a = scalar(a)
        assert a.l > 0 or a.u < 0
        return self * I(S * S // a.u, -((-S * S) // a.l))

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        return scalar(1) if n == 0 else self * (self ** (n - 1))

    def sqrt(self):
        return I(isqrt(self.l * S), isqrt(self.u * S) + 1)

    def sign(self):
        return -1 if self.u < 0 else 1 if self.l > 0 else 0

    def middle(self):
        return D(self.l + self.u) / (2 * S)

    def ends(self):
        return I(self.l, self.l), I(self.u, self.u)


def bracket(x, digits):
    a = int(x * S)
    r = S // 10**digits
    return I(a - r, a + r)


def evalpoly(x, y=0):
    # 75f(z) = 75(z^6+1)-5(z^5+z)+73(z^4+z^2)-90z^3.
    a, b, p, q, r, s = [scalar(0)] * 6
    for c in (75, -5, 73, -90, 73, -5, 75):
        r, s = x * r - y * s + 2 * p, y * r + x * s + 2 * q
        p, q = x * p - y * q + a, y * p + x * q + b
        a, b = x * a - y * b + c, y * a + x * b
    P = a * a + b * b - 5625
    Px = 2 * (a * p + b * q)
    Py = 2 * (b * p - a * q)
    A = 2 * (p * p + q * q)
    B = 2 * (a * r + b * s)
    Pxy = 2 * (b * r - a * s)
    return P, Px, Py, A + B, Pxy, A - B


def check_range(lo, hi, ok, depth=0):
    # Every child contains its two endpoints.
    assert depth <= 28
    if ok(I(lo, hi)):
        return 1
    m = (lo + hi) // 2
    return check_range(lo, m, ok, depth + 1) + check_range(m, hi, ok, depth + 1)


def check_geometry():
    line = scalar(2) / 5
    n = check_range(0, S, lambda y: evalpoly(line, y)[0].l > 0)
    Y = I(0, S // 1000)
    m = check_range(-S, 0, lambda x: evalpoly(x, Y)[1].u < 0)
    assert n > 0 and m > 0
    X = I(-2 * S // 100000, 0)
    assert evalpoly(X.ends()[0], Y)[0].l > 0
    _, Px, Py, Pxx, Pxy, Pyy = evalpoly(X, Y)
    assert Pyy.u < 0 and Px.u < 0
    slope = -Py / Px
    acc = -(Pyy + 2 * slope * Pxy + Pxx * slope * slope) / Px
    assert -30 * S < acc.l <= acc.u < -28 * S
    # Bounding the holomorphic continuation of the implicit branch.
    r = scalar(6) / 1000
    coef = (0, 5, 73, 90, 73, 5, 75)

    def rem(j, x, d):
        return sum((k if d else 1) * coef[k] * x ** (k - d) for k in range(j, 7))

    dev = rem(1, r, 0)
    assert (150 * rem(2, r, 0) + dev * dev).u < S // 2
    assert (150 * rem(2, r, 1) + 2 * dev * rem(1, r, 1)).u < 150 * S


def c_slope(y):
    assert y.l >= 0 and y.u < S // 1000
    # |c'| <= .25, so the numerical center needs one certified root
    # bracket plus the width of the y box. Enclose directly by signs.
    x = bracket(arcpoint(y.middle())[0], 147)
    left, right = x.ends()
    assert left.l > -2 * S // 100000 and right.u < 0
    assert evalpoly(left, y)[0].l > 0 and evalpoly(right, y)[0].u < 0
    _, Px, Py, *_ = evalpoly(x, y)
    return x, -Py / Px


def solve():
    # For |z|=1 the cubic is 75*f(z)/z^3+75, with -1 the relevant level.
    u, v0 = endpoint()
    z = D(0)
    for _ in range(10):
        c, slope, acc = arcpoint(z)
        z -= (c + (v0 - z) * slope - u) / ((v0 - z) * acc)
    a = bracket(u, 160)

    def level(x):
        return (6 * x - 5) * (10 * x + 4) ** 2 + 75

    xlo, xhi = a.ends()
    assert -17 * S // 1000 < xlo.l <= xhi.u < -16 * S // 1000
    assert level(xlo).l > 0 and level(xhi).u < 0
    v = (1 - a * a).sqrt()
    h = bracket(z, 147)
    for y, sgn in zip(h.ends(), (1, -1)):
        c, b = c_slope(y)
        assert (c + (v - y) * b - a).sign() == sgn
    c, _ = c_slope(h)
    assert (c * v - h * a).l > 0
    return a, v, h, c


def segment(a, v, h, c):
    dx = a - c
    dy = v - h

    def test(t):
        F, Fx, Fy, Fxx, Fxy, Fyy = evalpoly(c + t * dx, h + t * dy)
        # At t=0 both the value and first derivative vanish.
        if t.l == 0:
            return (Fxx * dx * dx + 2 * Fxy * dx * dy + Fyy * dy * dy).u < 0
        # The value vanishes again at t=1.
        if t.u == S:
            return (Fx * dx + Fy * dy).l > 0
        return F.u < 0

    assert check_range(0, S, test) > 0
    return (dx * dx + dy * dy).sqrt()


def poly(n, t):
    p, q = scalar(1), t
    for j in range(2, n + 1):
        p, q = q, ((2 * j - 1) * t * q - (j - 1) * p) / j
    return q, n * (p - t * q) / (1 - t * t)


def integrate(h, n):
    total = scalar(0)
    prev = S
    for i in range(n):
        t = D(cos(pi * (i + 0.75) / (n + 0.5)))
        for _ in range(10):
            val, der = legendre(n, t)
            t -= val / der
        t = bracket(t, 170)
        lo, hi = t.ends()
        assert -S < t.l < t.u < prev
        prev = t.l
        assert poly(n, lo)[0].sign() * poly(n, hi)[0].sign() == -1
        _, der = poly(n, t)
        wt = h / ((1 - t * t) * der * der)
        slope = c_slope(h * (1 + t) / 2)[1]
        total += wt * (1 + slope * slope).sqrt()
    # Exactness through degree 2n-1 and positive weights summing to h.
    # Supremum of the arc integrand on the 1/200 disk is <=2.
    t = h * 200
    err = 4 * h * t ** (2 * n) / (1 - t)
    return total + I(-err.u, err.u)


def main():
    with localcontext() as ctx:
        ctx.prec = 220
        check_geometry()
        a, v, h, c = solve()
        length = segment(a, v, h, c) + integrate(h, 72)
        digits = 120
        cut = S // 10**digits
        assert length.l // cut == length.u // cut
        assert length.l % cut
        expected = (
            "1.0000000255934005384135371315161368607473"
            "9527461613739069816898219254779990791888"
            "0590706851287616120068302550168532929990"
        )
        assert length.l // cut == int(expected.replace(".", ""))
        assert (length.u - length.l) * 10**138 < S
        print("PASS  independent Horner and Gauss-Legendre check to 120 decimal places")


if __name__ == "__main__":
    main()
