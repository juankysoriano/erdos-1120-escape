# Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
# Project led by Juan Soriano. Mathematics and code by OpenAI Codex (GPT-6).
"""Independent angular proof for both high-product ranges in the quintic check.

One turn has 25*2**24 units. Cosines use 27 nested double-angle
steps with fixed-point interval arithmetic. Univariate inequalities
use the signs of monomial prefix sums on binary subintervals.
Neither method needs Bernstein coefficients.
"""
from functools import lru_cache
from fractions import Fraction as F
from math import comb, isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

PERIOD = 25 * 2**24
SCALE = 2**38
GUARD = 2**112
HALVES = 27


def get_pi():
    def atan(k):
        lo = sum(F((-1)**i,k**(2*i+1)*(2*i+1)) for i in range(28))
        return lo,lo+F(1,k**57*57)
    u,v = atan(5)
    x,y = atan(239)
    a = int((16*u-4*y)*GUARD)
    b = int((16*v-4*x)*GUARD)+1
    assert b-a<3 and 3*GUARD < a < b < 4*GUARD
    return a,b


PI_LOW,PI_HIGH = get_pi()


def ceildiv(a,b):
    return -((-a)//b)


@lru_cache(maxsize=300000)
def cos_small(k):
    assert 0<=k<=PERIOD//4
    if k==PERIOD//4:
        return 0,0
    # y = x / 2**HALVES, |x| <= pi/2. Then
    # 1 - y²/2 <= cos y <= 1 - y²/2 + y^4/24.
    den = PERIOD * 2**HALVES
    low = 2*PI_LOW*k//den
    high = ceildiv(2*PI_HIGH*k,den)
    a = GUARD-ceildiv(high*high,2*GUARD)
    b = GUARD-low*low//(2*GUARD)+ceildiv(high**4,24*GUARD**3)
    for _ in range(HALVES):
        # Actual intermediate cosines are nonnegative by the range.
        assert 0<=a<=b and b>=0
        a = max(0, 2*a*a//GUARD-GUARD)
        b = min(GUARD,ceildiv(2*b*b,GUARD)-GUARD)
    return a*SCALE//GUARD,ceildiv(b*SCALE,GUARD)


def cos_lower(k):
    k = abs((k+PERIOD//2)%PERIOD-PERIOD//2)
    if k<=PERIOD//4:
        return cos_small(k)[0]
    return -cos_small(PERIOD//2-k)[1]


def lower(a,b):
    # Minimum at an endpoint or a point congruent to pi.
    assert a<=b
    if (b-PERIOD//2)//PERIOD>=ceildiv(a-PERIOD//2,PERIOD):
        return -SCALE
    return min(cos_lower(a),cos_lower(b))


def upper(a,b):
    return -lower(a+PERIOD//2,b+PERIOD//2)


def near_regular(lines):
    def max_abs(k):
        def comp(delta):
            l,u = 0,0
            for a,b in lines:
                l += lower(k*a+delta,k*b+delta)
                u += upper(k*a+delta,k*b+delta)
            return max(abs(l),abs(u))
        return 1+isqrt(comp(0)**2 + comp(PERIOD//4)**2)

    r = max_abs(1)
    return 25*r<=SCALE and 25*(r*r+SCALE*max_abs(2))<=6*SCALE**2


def factors(xs):
    p = [1]
    for x in xs:
        q = [SCALE*v for v in p]
        front = q+[0,0]
        for j,c in enumerate(p):
            front[j+2] += q[j]
            front[j+1] -= 2*x*c
        p = front
    return p


PASCAL = [[comb(i,j) for i in range(j,11)] for j in range(11)]


def negative(c,limit=9):
    # If all prefix sums are nonpositive, the polynomial is
    # nonpositive on [0,1] by summation by parts.
    s = 0
    m = c[0]
    for x in c:
        s += x
        m = max(m,s)
    if m<=0:
        return True
    if limit==0 or c[0]>0 or s>0 or (c[0]==0 and c[1]>0):
        return False
    # Replace x by x/2 on the left and (1+x)/2 on the right.
    left = [v << (10-j) for j,v in enumerate(c)]
    if not negative(left,limit-1):
        return False
    right = []
    for j,row in enumerate(PASCAL):
        right.append(sum(a*b for a,b in zip(row,left[j:])))
    return negative(right,limit-1)


def attempt(lo,hi,first):
    """Return 0 for no proof, 1 for conditional, 2 for unconditional."""
    lo.sort()
    full = factors(lo)
    conditional = 0
    if first==190:
        unit = full[:]
        unit[0] -= SCALE**5
        deficit = -sum(lo)
        if deficit>0:
            if hi is None:
                return 0
            # Fill the cosine deficit to prove the conditional assertion
            # when the actual sum is nonnegative. Every coordinate increase
            # gives at least the following pointwise gain.
            conditional = 1
            base = factors(sorted(hi)[1:])
            for k,x in enumerate(base):
                unit[k+1] -= 2*deficit*x
        if not negative(unit):
            return 0
    for v,others in [(lo[0],lo[1:]),(lo[-1],lo[:-1])]:
        p = factors(others)
        for c in ([first,190] if first!=190 else [first]):
            # Multiply the four unmoved factors by the moved
            # factor directly, in units of 40,000*SCALE.
            q = [0]*11
            for i,x in enumerate(p):
                q[i] += x*c*c*SCALE
                q[i+1] -= x*400*c*v
                q[i+2] += x*40000*SCALE
            q[0] -= 40000*SCALE**5
            if not negative(q):
                return 0
    return 2-conditional


def examine(lines,first,depth):
    choices = []
    if first==190 and depth>=14 and near_regular(lines):
        return "regular"
    offsets = [0]
    if depth>=13:
        offsets.extend([5,-5,2,-2])
    if depth>=18:
        offsets.extend([9,-9,4,-4,12,-12])
    if depth>=26:
        offsets.extend([1,-1,3,-3,6,-6,7,-7,8,-8,10,-10,11,-11,13,-13,14,-14])
    for k in offsets:
        d = k*(PERIOD//200)
        for i,(l,h) in enumerate(lines):
            lo = [lower(a-h-d,b-l-d) if j!=i else cos_lower(d)
                  for j,(a,b) in enumerate(lines)]
            if attempt(lo,None,first):
                return "relative"
            if first==190 and depth>=10:
                z = ((2*l+h)//3+d)%PERIOD
                lo = [lower(a-z,b-z) for a,b in lines]
                hi = [upper(a-z,b-z) for a,b in lines]
                score = attempt(lo,hi,first)
                if score==2:
                    return "absolute"
                if score==1:
                    choices.append(z)
                    choices.sort()
                    chain = choices+[choices[0]+PERIOD]
                    if all(2*(y-x)<=PERIOD for x,y in zip(chain,chain[1:])):
                        return "angular hull"
    return None


def normalize(box):
    # Put consecutive unit directions at 0,x1,...,x4 and x5=PERIOD.
    # Choose the shortest gap first and orient so that x2-x1 <= x5-x4.
    l = [0]+[v[0] for v in box]+[PERIOD]
    h = [0]+[v[1] for v in box]+[PERIOD]
    for _ in range(3):
        l[1] = max(l[1],l[2]+l[4]-PERIOD)
        h[1] = min(ceildiv(h[i]-l[j],i-j)
                   for i in range(1,6) for j in range(i))
        h[2] = min(h[2],PERIOD+h[1]-l[4])
        h[4] = min(h[4],PERIOD+h[1]-l[2])
        for i in range(5,1,-1):
            h[i-1] = min(h[i-1],h[i]-l[1])
        for i in range(2,6):
            l[i] = max(l[i],l[i-1]+l[1])
        if any(a>b for a,b in zip(l,h)):
            return None
    return list(zip(l,h))[:5]


def cover(first):
    stack = [([(0,PERIOD)]*4,0)]
    depth = 0
    totals = {}
    while stack:
        box,d = stack.pop()
        depth = max(depth,d)
        lines = normalize(box)
        result = "empty" if lines is None else examine(lines,first,d)
        if result is not None:
            totals[result] = totals.get(result,0)+1
            continue
        box = lines[1:]
        width,i = max((b-a,i) for i,(a,b) in enumerate(box))
        assert width>=2 and d<64, (lines,d)
        a,b = box[i]
        m = (a+b)//2
        for interval in [(m,b),(a,m)]:
            nxt = box[:]
            nxt[i] = interval
            stack.append((nxt,d+1))
    print(first, "depth",depth, "leaves", sum(totals.values()), totals)


if __name__=="__main__":
    cover(161)
    cover(190)
