"""Exact rational arithmetic for the lacunary envelope and the final exponent."""
# Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
# Project led by Juan Soriano. Mathematics and code by OpenAI Codex (GPT-6).

from fractions import Fraction as Q
from math import factorial


def upper(t):
    """t exp(-t) bounded above by t divided by the degree-16 Taylor sum."""
    return t / sum(t**k / factorial(k) for k in range(17))


def lower(t):
    """For 0 < t <= 2 the positive tail has successive ratios at most t/18."""
    partial = sum(t**k / factorial(k) for k in range(17))
    return t / (partial + t**17 / factorial(17) / (1 - t/18))


def envelope(a, b):
    # g(t) = t exp(-t) increases up to 1, then decreases.
    best = min(b, max(Q(1), a))
    # j<=-2 by g(t)<=t. j>=2 by g(t)<=24/t^3 and a>=1/2.
    return (b/182 + upper(b/14) + upper(best) + upper(14*a)
            + Q(24, 98**3) / (1 - Q(1, 14**3)))


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def main():
    intervals = [(Q(k, 100), Q(k+1, 100)) for k in range(50, 700)]
    bounds = [(envelope(a, b), a, b) for a, b in intervals]
    worst, a, b = max(bounds)
    require((a, b) == (Q(122, 100), Q(123, 100)), "largest interval")
    require(worst < Q(447434, 10**6) < Q(9, 20), "the envelope is too large")
    x = Q(61, 50)
    require(sum(lower(x / 14**j) for j in range(4)) > Q(11, 25),
            "a stronger envelope should fail")
    print(f"PASS  g sum < 9/20 on all {len(bounds)} rational intervals")
    print(f"      largest enclosure on [{a}, {b}], below "
          f"{int(worst * 10**6)+1}/1000000")
    k = 2 * Q(2, 3) * Q(9, 20)
    require(k == Q(3, 5) and (1+k)/(1-k) == 4, "dilatation")
    bessel = sum(Q(1, 9**j * factorial(j)**2) for j in range(3))
    require(bessel == Q(361, 324), "Bessel series")
    require(361**49 > 14**2 * 324**49, "exponent 1/98")
    require(bessel**97 < 14**4, "exponent 1/97 must fail")
    print("PASS  K = 4 and 1/98 < log(361/324)/(4 log 14) < 1/97")
    print("PASS  controls detected the stronger envelope 11/25 and exponent 1/97")


if __name__ == "__main__":
    main()
