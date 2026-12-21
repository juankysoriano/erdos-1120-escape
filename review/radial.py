# Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
# Project led by Juan Soriano. Mathematics and code by OpenAI Codex (GPT-6).
"""An integer interval certificate for the safe radius of a quintic.

Run with Python 3.10+ and assertions enabled. Uses the standard library only.
See the proof for the two reductions and the meaning of the tests.
"""
from functools import lru_cache
from math import comb, isqrt

if not __debug__:
    raise RuntimeError("Run without -O")

# One turn is U ticks. All angular bounds are inclusive.
U = 200 * 2**20
R = 10**10
P = 3141592653589793
D = 10**15


def check_pi():
    from fractions import Fraction as F

    def atan_bounds(k):
        a = sum(F((-1)**j, (2*j+1)*k**(2*j+1)) for j in range(16))
        return a, a + F(1, 33*k**33)

    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    assert F(P,D) < 16*a - 4*d < 16*b - 4*c < F(P+1,D)


@lru_cache(maxsize=131072)
def trig(t):
    """Lower and upper bounds on R cos(2 pi t/U) in the first quadrant."""
    assert 0 <= t <= U//4
    if t == 0:
        return R,R
    if t == U//4:
        return 0,0
    # Round down the magnitudes of a Taylor sum at the rational angle.
    # Dropping the pi error costs less than one unit. Each term costs
    # less than one unit, and the next Taylor term costs less than one.
    a,b = (2*P*t)**2,(D*U)**2
    u,v = R,1
    s = R
    for j in range(1,12):
        u *= a
        v *= b*(2*j-1)*(2*j)
        s += (-1)**j*(u//v)
    return max(-R,s-14),min(R,s+14)


def cos_pair(t):
    t %= U
    t = min(t,U-t)
    if t <= U//4:
        return trig(t)
    a,b = trig(U//2-t)
    return -b,-a


def angular_range(l,h):
    """Bound cosines throughout a real interval with integer endpoints."""
    assert l <= h
    l0 = l%U
    h0 = h%U
    x = min(l0,U-l0)
    y = min(h0,U-h0)
    a = 0 if (-l)%U <= h-l else min(x,y)
    b = U//2 if (U//2-l)%U <= h-l else max(x,y)
    return cos_pair(b)[0],cos_pair(a)[1]


def mul(q,v):
    """Polynomial multiplication by R - 2 v t + R t^2."""
    b = [0]*(len(q)+2)
    for j,c in enumerate(q):
        b[j] += R*c
        b[j+1] -= 2*v*c
        b[j+2] += R*c
    return b


def product(x,skip=-1):
    b = [1]
    for j,v in enumerate(x):
        if j != skip:
            b = mul(b,v)
    return b


K = [[2520*comb(i,j)//comb(10,j) for j in range(i+1)]
     for i in range(11)]


def bisect(b,depth):
    if max(b) <= 0:
        return True
    if depth == 0 or b[0] > 0 or b[-1] > 0:
        return False
    s = b[:]
    left = [b[0] << 10]
    right = [b[-1] << 10]
    for j in range(1,11):
        s = [u+v for u,v in zip(s,s[1:])]
        left.append(s[0] << (10-j))
        right.append(s[-1] << (10-j))
    return bisect(left,depth-1) and bisect(right[::-1],depth-1)


def nonpositive(p):
    assert len(p)==11
    if p[0]>0 or sum(p)>0 or (p[0]==0 and p[1]>0):
        return False
    b = [sum(w*y for w,y in zip(row,p)) for row in K]
    return bisect(b,5)


def verify_direction(pairs,low,conditional):
    """low and high are in units of 1/200."""
    lo,hi = zip(*pairs)
    s = sum(lo)
    high = 200 if low == 190 else 190
    if high == 200 and not conditional and s<0:
        return False
    full = product(lo)
    if high == 200:
        p = full[:]
        p[0] -= R**5
        if s<0:
            # Assume sum of the actual cosines is nonnegative.
            tail = product(hi,hi.index(min(hi)))
            for j,v in enumerate(tail):
                p[j+1] += 2*s*v
        if not nonpositive(p):
            return False
    for i in (lo.index(min(lo)),lo.index(max(lo))):
        other = product(lo,i)
        for c in ([low] if high==200 else [low,high]):
            # 200^2 times the squared-distance factor at radius c/200
            # equals 200 c times the unit factor plus
            # (200-c)(200 t^2-c), before cosine scaling.
            b = [200*c*t for t in full]
            for j,v in enumerate(other):
                b[j] -= (200-c)*c*R*v
                b[j+2] += (200-c)*200*R*v
            b[0] -= 200**2 * R**5
            if not nonpositive(b):
                return False
    return True


def regular(a):
    def norm(k):
        squares = 0
        for off in (0,-U//4):
            rows = [angular_range(k*l+off,k*h+off) for l,h in a]
            l,h = map(sum,zip(*rows))
            squares += max(l*l,h*h)
        return isqrt(squares)+1

    s = norm(1)
    return 25*s <= R and 25*(s*s+R*norm(2)) <= 6*R**2


def test(a,low,depth):
    good = []
    limit = 1 if depth<16 else 5 if depth<23 else 9 if depth<32 else 17
    shifts = [0,4,-4,8,-8,2,-2,6,-6,1,-1,3,-3,5,-5,7,-7]
    for k in shifts[:limit]:
        step = k*(U//200)
        for j,(l,h) in enumerate(a):
            # A common offset relative to root j.
            ls = [angular_range(x-h-step,y-l-step) if i!=j
                  else cos_pair(step) for i,(x,y) in enumerate(a)]
            if verify_direction(ls,low,False):
                return 'root' if not k else 'offset'
            if low == 190 and depth >= 12:
                # A fixed direction. It works if its cosine sum is >= 0.
                w = ((l+h)//2+step)%U
                vs = [angular_range(x-w,y-w) for x,y in a]
                if verify_direction(vs,low,True):
                    good.append(w)
                    good.sort()
                    if max(y-x for x,y in zip(good,good[1:]+[U+good[0]])) <= U//2:
                        return 'directions'
        if k==0 and low==190 and regular(a):
            return 'central'
    return ''


def angles(low):
    assert low in (161,190)
    counts = dict(root=0,offset=0,directions=0,central=0,empty=0)
    stack = [([(0,0),(0,U//5),(0,U),(0,U),(0,U)],0)]
    depth = 0
    while stack:
        a,d = stack.pop()
        depth = max(d,depth)
        l = [x for x,y in a]
        h = [y for x,y in a]
        # The first gap is minimal and the next gap <= the last.
        for j in range(2,5):
            l[j] = max(l[j],l[j-1]+l[1])
        h[4] = min(h[4],U-l[1])
        for j in (3,2):
            h[j] = min(h[j],h[j+1]-l[1])
        h[2] = min(h[2],U-l[4]+h[1])
        h[4] = min(h[4],U-l[2]+h[1])
        a = list(zip(l,h))
        if any(x>y for x,y in a):
            counts['empty'] += 1
            continue
        tag = test(a,low,d)
        if tag:
            counts[tag] += 1
            continue
        j = max(range(1,5),key=lambda j:h[j]-l[j])
        m = (l[j]+h[j])//2
        assert d<80 and l[j]<m<h[j], (low,a)
        b = a[:]
        a[j] = (l[j],m)
        b[j] = (m,h[j])
        stack.extend([(b,d+1),(a,d+1)])
    print('Angles from',low,'/ 200. Depth',depth,'leaves',sum(counts.values()),counts)


# Integer bounds on all sorted radii, on a scale of T.
T=10**6

def upper(lo,hi):
    n=len(hi)
    q=sum(v*v for v in hi)
    a=n*T*T-q
    a=max(a, T*T-(161*T//200)**2)
    q=n*T*T-a
    low=(20*T*T-71*a)//100
    # Every failed ray would have D_i < max(L_i, (Q-lambda_i)/2).
    terms=[]
    for l,h in zip(lo,hi):
        if l==T:
            gain=1000*T*T
        else:
            gain=4*isqrt(T**5//(T-l))-4*T*T-2*T*l+l*l
        cap=(q-gain)//2+1
        cap=max(cap,low+1-5*T*(T-h)//2)
        terms.append(cap*(l if cap<0 else h))
    b=0
    for i in range(n-1,-1,-1):
        b+=terms[i]
        if 4*b+T*sum(hi[:i])**2 < 0:
            return 'sum'
    h=max(0,2*hi[-1]-T)
    if n*h*h+q+2*h*(isqrt(b//T)+1)<=n*T*T:
        return 'Jensen'
    return ''


def radii(n):
    hi=[83*T//100]*2+[T]*3 if n==5 else [T]*n
    stack=[([0]*n,hi,0)]
    depth=0
    counts=dict(sum=0,Jensen=0)
    while stack:
        lo,hi,d=stack.pop()
        depth=max(depth,d)
        tag=upper(lo,hi)
        if tag:
            counts[tag]+=1
            continue
        i=max(range(n),key=lambda j:hi[j]-lo[j])
        m=(lo[i]+hi[i])//2
        assert m>lo[i] and d<90,(lo,hi)
        stack.append((lo,[min(h,m) if j<=i else h for j,h in enumerate(hi)],d+1))
        stack.append(([max(x,m) if j>=i else x for j,x in enumerate(lo)],hi,d+1))
    print("Radii",n,"depth",depth,"leaves",sum(counts.values()),counts)

if __name__ == '__main__':
    for n in range(2,6):
        radii(n)
    check_pi()
    angles(161)
    angles(190)
