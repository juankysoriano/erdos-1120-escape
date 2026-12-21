# Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
# Project led by Juan Soriano. Mathematics and code by OpenAI Codex (GPT-6).
"""Independent exact proof of the small-product box and scalar bounds.

This version uses rational midpoint boxes with a different traversal, a
fixed rational lower bound on lambda, exact squared comparisons, and
direct polynomial arithmetic for the scalar inequalities.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb, isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


@lru_cache(None)
def lam(x):
    if x == 1:
        return F(100)
    scale = 10**8
    m = isqrt(int(F(scale**2)/(1-x)))
    assert m*m*(1-x) <= scale**2
    return 4*F(m, scale) - 4 - 2*x + x*x


def rule(box):
    n = len(box)
    low, high = map(list, zip(*box))
    A = max(sum(1-u*u for u in high), 1-F(161, 200)**2)
    Q = n-A
    top = [max((Q-lam(l))/2, F(1, 5)-F(71, 100)*A-F(5, 2)*(1-h))
           for l,h in box]
    total = sum(max(l*v, h*v) for (l,h),v in zip(box, top))
    partial = total
    s = F(0)
    for (l,h),v in zip(box, top):
        if partial < -s*s/4:
            return 0
        partial -= max(l*v, h*v)
        s += h
    z = max(0, 2*high[-1]-1)
    margin = A-n*z*z
    if margin >= 0 and margin*margin >= 4*z*z*total:
        return 1


def boxes(n):
    queue = [([(F(0), F(83,100) if n==5 and i<2 else F(1))
               for i in range(n)], 0)]
    counts = [0,0]
    depth = 0
    while queue:
        box, index = queue.pop()
        assert all(l<=h for l,h in box)
        assert all(a<=c and b<=d for (a,b),(c,d) in zip(box,box[1:]))
        result = rule(box)
        if result is not None:
            counts[result] += 1
            depth = max(index,depth)
            continue
        assert index < 60
        i = max(range(n), key=lambda k:(box[k][1]-box[k][0],k))
        m = sum(box[i])/2
        queue.append(([(l,min(h,m)) if j<=i else (l,h)
                       for j,(l,h) in enumerate(box)], index+1))
        queue.append(([(max(l,m),h) if j>=i else (l,h)
                       for j,(l,h) in enumerate(box)], index+1))
    print("radii", n, depth, counts)


class Poly(tuple):
    def __add__(self, value):
        from itertools import zip_longest
        if not isinstance(value, Poly):
            value = Poly([F(value)])
        return Poly(x+y for x,y in zip_longest(self,value,fillvalue=0))
    __radd__ = __add__
    def __neg__(self):
        return Poly(-x for x in self)
    def __sub__(self, value):
        return self + (-value)
    def __rsub__(self, value):
        return (-self) + value
    def __mul__(self, value):
        if not isinstance(value, Poly):
            return Poly(x*F(value) for x in self)
        b = [F(0)]*(len(self)+len(value)-1)
        for i,x in enumerate(self):
            for j,y in enumerate(value):
                b[i+j] += x*y
        return Poly(b)
    __rmul__ = __mul__
    def __pow__(self, k):
        a = Poly([F(1)])
        for _ in range(k):
            a = a*self
        return a


def prove(p, a=0, b=1, strict=False, depth=0):
    """Use actual degree and split into thirds if needed."""
    a,b = F(a),F(b)
    n = len(p)-1
    coeff = [sum(p[j]*a**(j-i)*comb(j,i) for j in range(i,n+1))*(b-a)**i
             for i in range(n+1)]
    s = min(sum(F(comb(i,j),comb(n,j))*coeff[j] for j in range(i+1))
            for i in range(n+1))
    if s > 0 or s == 0 and not strict:
        return
    assert depth < 8, (a,b,p)
    for i in range(3):
        prove(p,a+(b-a)*i/3,a+(b-a)*(i+1)/3,strict,depth+1)


def scalars():
    t = Poly([F(0), F(1)])
    prove(27-(1-t)**2*(3+3*t**2+2*t-F(".075"))**3)
    for v in [F(".35"), F(".6222"), F(5), F(".351975")]:
        if v==F(".35"):
            m,end = v,1
        elif v==F(".351975"):
            m,end = v-F(".21")*t,F(".1")
        else:
            m,end = v+(F(".4")-F("1.42")*v)*t,1
        prove(16-(1-t)*(4+4*t*t+2*t-m)**2,0,end)
    small = F(".83")
    y = 1+t*t-F("1.2")*t
    z = 1+t*t+F("3.41")*F(1,3)*t-(1-small**2)/3
    prove(z-y,F(".1"))
    prove(1-(1-t)**2*y*z**3,F(".1"),1,True)
    for a,b in product([F(0),F(".04")],[F(0),F(".12")]):
        err = (a*(t+t**4)+b*(t*t+t**3))**2
        B0 = (t**5*(t**5-2)+err-(1-t**5)*
              (F(".60")*a*t*(1-t**3)+F(".50")*b*t*t*(1-t)))
        B1 = (t**5*(t**5-F("1.28"))+err
              -F(".276")*a*(t+t**9)+2*a*(t**4+t**6)
              -F(".068")*b*(t**2+t**8)-F(".50")*b*(t**3+t**7))
        for B in [B0,B1]:
            prove(-B)
            prove(-B-F(".09"), F(".97"),1,True)
    for l,h,r in [("-1","-.01","1/4000"),("-.01",".70","1"),
                  (".70",".95","1/2"),(".95","1","1")]:
        q = F(r)
        def pair(c):
            return ((1-q*q)**2+4*(q*t)**2-4*c*q*(1+q*q)*t+4*(c*q)**2)
        prove(pair(F(5,6))*pair(-F(2,5))**2-1-F(1,10**7),F(l),F(h),True)
    print("independent scalar checks passed")


if __name__=="__main__":
    scalars()
    for n in range(2,6):
        boxes(n)
