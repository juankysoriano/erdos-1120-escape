# Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
# Project led by Juan Soriano. Mathematics and code by OpenAI Codex (GPT-6).
"""Exact one-variable inequalities for the safe-radius proof."""
from fractions import Fraction as F
from math import comb, factorial

if not __debug__:
    raise RuntimeError("Run without -O")


def certify(p,left=0,right=1,strict=False,depth=12):
    """Bernstein coefficients on a closed interval and its bisections.

    All inputs are polynomials of degree at most ten. Recover the
    coefficients by interpolation at eleven equally spaced points.
    """
    a,b = F(left),F(right)
    diff = [p(a+(b-a)*j/10) for j in range(11)]
    c = [F(0)]*11
    q = [F(1)]
    for i in range(11):
        for j,v in enumerate(q):
            c[j] += v*diff[0]/factorial(i)
        diff = [y-x for x,y in zip(diff,diff[1:])]
        # Multiply by 10X-i.
        q = [10*x-i*y for x,y in zip([0]+q,q+[0])]
    e = [sum(c[k]*comb(i,k)/comb(10,k) for k in range(i+1))
         for i in range(11)]
    if min(e)>0 or (not strict and min(e)==0):
        return
    assert depth>0,(a,b,min(e))
    certify(p,a,(a+b)/2,strict,depth-1)
    certify(p,(a+b)/2,b,strict,depth-1)


def trigonometry():
    def atan(k):
        a = sum(F((-1)**j, (2*j+1)*k**(2*j+1)) for j in range(16))
        return a, a + F(1, 33*k**33)
    a,b = atan(5)
    c,d = atan(239)
    l,h = 16*a-4*d,16*b-4*c
    for degrees,bound in [(50,'.64'),(72,'.30'),(75,'.25'),(82,'.138'),(88,'.034')]:
        u = h*degrees/180
        assert 0<l<h and 0<u<F(8,5)
        assert sum((-1)**j*u**(2*j)/factorial(2*j) for j in range(12))>F(bound)
    assert 10**10*F(8,5)**24<factorial(24)


def small_product():
    # Bounds on g_4 and g_5.
    certify(lambda t: 27-(1-t)**2*(3+3*t*t+2*t-F('.075'))**3)

    def g5(t,m):
        return 16-(1-t)*(4+4*t*t+2*t-m)**2

    certify(lambda t: g5(t,F('.35')))
    for A in [F('.6222'),F(5)]:
        certify(lambda t: g5(t,A+2*t*(F('.2')-F('.71')*A)))

    # Four large roots. For t<.1 use the first comparison.
    certify(lambda t: g5(t,F('.351975')-F('.21')*t),0,F('.1'))
    a = F('.83')
    assert 1-F('.805')**2>F('.35')
    assert (1-a)*(2+a/2)**2 < 1
    assert (1-a)*(2-(1-a*a)/4+(a+F('.105'))/2)**2 < 1
    assert a/8 < F('.105') and a**2*(1-F(4,9))>F('.60')**2

    def y(t):
        return 1+t*t-2*F('.60')*t

    def z(t):
        return 1+t*t+F(2,3)*(1+F('.105')+F('.60'))*t-(1-a*a)/3

    certify(lambda t: z(t)-y(t),F('.1'),1)
    certify(lambda t: 1-(1-t)**2*y(t)*z(t)**3,F('.1'),1,True)


def central_case():
    for a in [F(0),F('.04')]:
        for b in [F(0),F('.12')]:
            def bound(t,shifted):
                loss = (a*(t+t**4)+b*(t*t+t**3))**2
                if shifted:
                    return (t**5*(t**5-F('1.28'))+loss
                            +2*a*t*(-F('.138')*(1+t**8)+t**3*(1+t*t))
                            -2*b*t*t*(F('.034')*(1+t**6)+F('.25')*t*(1+t**4)))
                return (t**5*(t**5-2)+loss
                        -2*F('.30')*a*t*(1-t**3)*(1-t**5)
                        -2*F('.25')*b*t*t*(1-t)*(1-t**5))

            for shifted in (False,True):
                certify(lambda t: -bound(t,shifted))
                certify(lambda t: -bound(t,shifted)-F('.09'),F('.97'),1,True)
    assert F('.97')**2 < F('.95')
    assert F('.91')+F('.05')**2*F('5.8')**2 < 1


def obstruction():
    a,b = F(5,6),-F(2,5)
    assert a+2*b > 0
    def square(t,x):
        def piece(c):
            return ((1+t*t)*x-2*c*t)**2 + (1-t*t)**2*(1-x*x)
        return piece(a)*piece(b)**2

    for l,h,t in [('-1','-.01','1/4000'),('-.01','.70','1'),
                  ('.70','.95','1/2'),('.95','1','1')]:
        certify(lambda x: square(F(t),x)-1-F(1,10**7),F(l),F(h),True)
    certify(lambda x: 8*(a-x)*(x-b)**2-1,0,F('.70'),True)
    certify(lambda x: 8*(x-a)*(x-b)**2-1,F('.95'),1,True)

    def factor(x,v):
        return (F(5,4)*x-v)**2+F(9,16)*(1-x*x)

    certify(lambda x: factor(x,a)*factor(x,b)**2-1,F('.70'),F('.95'),True)


if __name__ == '__main__':
    trigonometry()
    small_product()
    central_case()
    obstruction()
    print("All scalar comparisons verified, including the sextic obstruction.")
