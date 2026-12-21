# Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
# Project led by Juan Soriano. Mathematics and code by OpenAI Codex (GPT-6).
"""Exact simultaneous radial obstruction certificate for every n >= 6."""
from fractions import Fraction as F
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def mul(p, q):
    out = [F(0)]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i+j] += x*y
    return out


def bernstein_min(poly, left, right):
    d = len(poly)-1
    shifted = [(right-left)**k * sum(poly[j]*comb(j,k)*left**(j-k)
                                    for j in range(k,d+1)) for k in range(d+1)]
    return min(sum(F(comb(i,k),comb(d,k))*shifted[k] for k in range(i+1))
               for i in range(d+1))


blocks = [
    (0,0,1,2,890,435),
    (1,0,1,2,620,550),
    (1,1,1,2,720,350),
    (1,0,1,3,825,430),
    (2,0,1,3,477,482),
    (0,1,2,3,825,375)
]
bands = [
    ("1/1000", "-1", "-.020"),
    ("1", "-.065", ".400"),
    ("1/2", ".395", ".700"),
    ("1/2", ".700", "1")
]


expected = [
    [28,93,129,21], [55,2027,26,39], [65,36,41,35],
    [74,21,170,15], [17,28,8,8], [13,66,32,15]
]

for n,(p,l,k,m,a,b) in enumerate(blocks,6):
    assert 0<a<1000 and 0<b<1000 and p+l+2*(k+m)==n
    a,b = F(a,1000),F(b,1000)
    certificate = []
    for T,L,H in bands:
        t = F(T)
        def pair(c):
            return [(1-t*t)**2 + (2*c*t)**2,-4*c*t*(1+t*t),4*t*t]
        factors = ([[1+t*t,-2*t]]*p + [[1+t*t,2*t]]*l
                   + [pair(a)]*k + [pair(-b)]*m)
        poly = [F(1)]
        for term in factors:
            poly = mul(poly, term)
        assert len(poly)==n+1
        residual = bernstein_min(poly,F(L),F(H))-1
        assert residual>F(1,10**7)
        scale = 10**8 if T=="1/1000" else 10**3
        certificate.append(int(scale*residual))
    assert certificate == expected[n-6]
    print("PASS  degree",n,"block margins",*certificate)

assert 11*2**22*F(1,10**16)<F(1,10**7)
assert F(1,2000)*F(".045")**2>F(1,10**6)
assert F(1,4)*F(".005")**2>F(1,10**6)
print("PASS  common obstruction and inward perturbation in every degree >= 6")
