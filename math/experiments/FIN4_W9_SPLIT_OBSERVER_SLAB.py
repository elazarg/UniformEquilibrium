"""Check a four-date W9 slab using outward-rounded interval operations.

Run python3 math/experiments/FIN4_W9_SPLIT_OBSERVER_SLAB.py.
Floating-point proposals select hazard boxes only. Every acceptance is rational.
"""
from fractions import Fraction
from itertools import product
from math import ceil, floor

SCALE = 1 << 44


class Interval:
    def __init__(self, lo, hi=None):
        self.lo = floor(lo * SCALE)
        self.hi = ceil((lo if hi is None else hi) * SCALE)

    @classmethod
    def raw(cls, lo, hi):
        result = cls.__new__(cls)
        result.lo, result.hi = lo, hi
        return result

    def __add__(self, other):
        other = as_interval(other)
        return self.raw(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return self.raw(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + -as_interval(other)

    def __rsub__(self, other):
        return as_interval(other) + -self

    def __mul__(self, other):
        other = as_interval(other)
        p = [x*y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return self.raw(min(p)//SCALE, -((-max(p))//SCALE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = as_interval(other)
        assert other.lo > 0
        return self * self.raw(SCALE**2//other.hi, -((-SCALE**2)//other.lo))


def as_interval(value):
    return value if isinstance(value, Interval) else Interval(value)


def guards(v, w, A, B, c, M):
    s = (1-c*v/(1-v))/(1+M*w)
    t = (1-c*w/(1-w))/(1+M*v)

    def head(q, T):
        return -2*q+(2+T)*q*q

    f = head(w,A)+(1-w)*(1-w)*(3*(1-t)+t*head(v,A))
    g = head(v,B)+(1-v)*(1-v)*(3*(1-s)+s*head(w,B))
    quiet = (c*(1-s)+s*head(w,B), c*(1-t)+t*head(v,A),
             s*M*w-(1-s)/10, t*M*v-(1-t)/10)
    return f, g, (*quiet, s, 1-s, t, 1-t)


def proposal(A, B):
    def residual(v, w):
        return guards(v, w, float(A), float(B), 1/3, 8/3)[:2]
    v, w = .54, .43
    for _ in range(24):
        f, g = residual(v,w)
        if max(abs(f),abs(g)) < 1e-12:
            return v,w
        eps = 1e-7
        fv,gv = residual(v+eps,w)
        fw,gw = residual(v,w+eps)
        a,b,c,d = (fv-f)/eps,(fw-f)/eps,(gv-g)/eps,(gw-g)/eps
        det = a*d-b*c
        v -= (d*f-b*g)/det
        w -= (a*g-c*f)/det
    raise ArithmeticError("No numerical box proposal")


def cells(a,b,count):
    return [(a+(b-a)*i/count,a+(b-a)*(i+1)/count) for i in range(count)]


def certify(A0,A1,B0,B1):
    candidates=[proposal(A,B) for A,B in product((A0,A1),(B0,B1))]
    boxes=[]
    for axis in range(2):
        a,b=min(p[axis] for p in candidates),max(p[axis] for p in candidates)
        padding=max(.0001, .75*(b-a))
        boxes.append((Fraction(floor((a-padding)*10**7),10**7),
                      Fraction(ceil((b+padding)*10**7),10**7)))
    (v0,v1),(w0,w1)=boxes
    assert 0<v0<v1<1 and 0<w0<w1<1
    def check(v,w):
        return guards(v,w,Interval(A0,A1),Interval(B0,B1),
                      Interval(Fraction(1,3)),Interval(Fraction(8,3)))
    # Thresholds are monotone in A and B in their respective contacts.
    for n in (4,16,64):
        vs=[Interval(a,b) for a,b in cells(v0,v1,n)]
        ws=[Interval(a,b) for a,b in cells(w0,w1,n)]
        if (all(check(v,Interval(w0))[0].lo>0 and check(v,Interval(w1))[0].hi<0 for v in vs)
            and all(check(Interval(v0),w)[1].lo>0 and check(Interval(v1),w)[1].hi<0 for w in ws)):
            for m in (1,4,16):
                if all(all(x.lo>0 for x in check(Interval(*u),Interval(*v))[2])
                       for u,v in product(cells(v0,v1,m),cells(w0,w1,m))):
                    return True
            return False
    return False


def cover(box,depth=0):
    if certify(*box):
        return 1
    if depth>=16:
        raise ArithmeticError(f"Unverified cell {box}")
    a,b,c,d=box
    if b-a>=d-c:
        m=(a+b)/2
        return cover((a,m,c,d),depth+1)+cover((m,b,c,d),depth+1)
    m=(c+d)/2
    return cover((a,b,c,m),depth+1)+cover((a,b,m,d),depth+1)


SLABS = (
    ("-.85", "-.8", ".33", ".35"),
    ("-.8", "-.75", ".25", ".35"),
    ("-.75", "-.7", ".15", ".35"),
    ("-.7", "-.65", ".05", ".35"),
    ("-.65", "-.6", "-.1", ".35"),
    ("-.6", "-.573", "-.32", ".35"),
    ("-.573", "-.5", "-.573", ".35"),
    ("-.5", "1/3", "1/3", ".35"),
)


def exclude(A, B):
    """Exhaust the two-hazard square outside the analytic small-hazard box."""
    Q = Fraction
    stack = [(Q(0),Q(3,4),Q(0),Q(3,4),0)]
    count = 0
    while stack:
        a,b,c,d,depth = stack.pop()
        if max(b,d)<=Q(1,16):
            count += 1
            continue
        f,g,quiet = guards(Interval(a,b),Interval(c,d),Interval(A),Interval(B),
                           Interval(Q(1,3)),Interval(Q(8,3)))
        if any(e.lo>0 or e.hi<0 for e in (f,g)) or any(e.hi<0 for e in quiet):
            count += 1
            continue
        if depth>=32:
            raise ArithmeticError(f"Unexcluded hazard box {a,b,c,d}")
        if b-a>=d-c:
            m=(a+b)/2
            stack.extend(((a,m,c,d,depth+1),(m,b,c,d,depth+1)))
        else:
            m=(c+d)/2
            stack.extend(((a,b,c,m,depth+1),(a,b,m,d,depth+1)))
    return count


if __name__=='__main__':
    for slab in SLABS:
        print(slab, cover(tuple(map(Fraction,slab))), "verified cells")
    for levels in (("-1","-.2"),("-1",".25")):
        print(levels, exclude(*map(Fraction,levels)), "excluded hazard cells")
