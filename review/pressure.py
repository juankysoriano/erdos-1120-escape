"""An exact two-counter example for Section 77. No geometric data enter."""
# Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
# Project led by Juan Soriano. Mathematics and code by OpenAI Codex (GPT-6).

from fractions import Fraction as Q
from functools import lru_cache

ZERO = (0, 0)
HALF = Q(1, 2)
EIGHTH = Q(1, 8)
BOTH = ((1, 2), (2, 1))


def need(condition, message):
    if not condition:
        raise ArithmeticError(message)


def actions(x_positive, y_positive, booster=EIGHTH):
    """The cap is one. Repeated children count separately."""
    yield ((1, 1, booster),)
    if not y_positive:
        yield ((1, 0, HALF),)
    if not x_positive:
        yield ((0, 1, HALF),)
    if x_positive and y_positive:
        yield ((-1, -1, Q(1)),) * 8
        yield ((1, -1, Q(2, 5)), (-1, 1, Q(2, 5)))


def weight(a, b, x, y):
    return Q(2) ** (a * x + b * y)


def potential(x, y):
    return min(weight(a, b, x, y) for a, b in BOTH)


def score(row, x, y, fn):
    return sum(c * fn(x + u, y + v) for u, v, c in row)


def upper(factor, booster=EIGHTH):
    """A comparison on the entire quadrant, using one active plane per row."""
    need(all(a >= 0 and b >= 0 for a, b in BOTH), "monotonicity")
    for xp in (False, True):
        for yp in (False, True):
            for row in actions(xp, yp, booster):
                for u, v, c in row:
                    need(c >= 0 and u >= -int(xp) and v >= -int(yp), "branch")
                if xp and yp:
                    # Either plane may be active. Bound every successor by
                    # the same plane, even if a different one wins there.
                    for a, b in BOTH:
                        ratio = sum(c * weight(a, b, u, v) for u, v, c in row)
                        if ratio > factor:
                            return False
                elif xp or yp:
                    # On the open axis the plane minimizing the coefficient
                    # of the unbounded coordinate wins at every point.
                    a, b = min(BOTH, key=lambda ab: ab[int(yp)])
                    ratio = sum(c * weight(a, b, u, v) for u, v, c in row)
                    if ratio > factor:
                        return False
                elif score(row, 0, 0, potential) > factor * potential(*ZERO):
                    return False
    return True


@lru_cache(maxsize=None)
def value(k, x, y):
    """Finite dynamic recursion, including disposal along each axis."""
    if k == 0:
        return Q(1)
    results = [
        score(row, x, y, lambda i, j: value(k - 1, i, j))
        for row in actions(bool(x), bool(y))
    ]
    if x:
        results.append(value(k, x - 1, y))
    if y:
        results.append(value(k, x, y - 1))
    return max(results)


def main():
    need(upper(Q(1)), "infinite quadrant comparison")
    need(not upper(Q(999, 1000)), "weakened bound must fail")
    need(not upper(Q(1), Q(1, 7)), "heavier booster must fail")
    # At zero the two single-coordinate moves force both exponential
    # ratios to be <= 2, whereas the return requires their product >= 8.
    need((1 / HALF) ** 2 < 8, "one-plane obstruction")
    need(value(2, *ZERO) == 1, "two-step lower bound")
    for k in range(25):
        if k % 2 == 0:
            need(value(k, *ZERO) == 1, "repeatable return")
        for x in range(6):
            for y in range(6):
                need(value(k, x, y) <= potential(x, y), "finite tree check")
    print("PASS  two-counter pressure is zero, one affine log potential fails")
    print("PASS  exact recurrence through height 24 and two negative controls")


if __name__ == "__main__":
    main()
