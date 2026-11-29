"""Certify the two price-independent W8 hazard curves and their endpoint offers.

Run with python3 math/experiments/ASTRA_RETURN_PLANE__PAIR_WORD_QUADRANT.py.
The proof, game and limits are in the ASTRA_RETURN_PLANE notebook. Floating
point chooses trial centers and preconditioners; all accepted bounds use
integer outward rounding at denominator 10^15.
"""
from fractions import Fraction
from math import prod


SCALE = 10**15


class Box:
    def __init__(self, lo, hi):
        self.lo = lo
        self.hi = hi

    def __add__(self, other):
        other = box(other)
        return Box(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-box(other))

    def __rsub__(self, other):
        return box(other) + (-self)

    def __mul__(self, other):
        other = box(other)
        data = [i*j for i in (self.lo, self.hi) for j in (other.lo, other.hi)]
        return Box(min(data)//SCALE, -((-max(data))//SCALE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = box(other)
        assert other.lo > 0
        return self * Box(SCALE*SCALE//other.hi, -((-SCALE*SCALE)//other.lo))

    def __rtruediv__(self, other):
        return box(other) / self

    def size(self):
        return max(abs(self.lo), abs(self.hi))


def box(x):
    if isinstance(x, Box):
        return x
    v = Fraction(x) * SCALE
    return Box(v.numerator//v.denominator, -((-v.numerator)//v.denominator))


def constants(m):
    a = 1 / (Fraction(3, 2)**m - 1)
    b = Fraction(1, 2**m - 1)
    c = [a*Fraction(3, 2)**i / 2 for i in range(m)]
    d = [b*2**i for i in range(m)]
    before_c = sum(c[i]*sum(d[:i]) for i in range(m))
    before_d = sum(d[i]*sum(c[:i]) for i in range(m))
    return a, b, 5*before_c-4*before_d, 4*before_c-6*before_d, Fraction(4, 3), Fraction(6, 5)


def field(point, const):
    x, y, r, u, v = point
    a, b, cost0, cost1, four_thirds, six_fifths = const
    h0, h1 = (1-y)*(1-r), (1-x)*(1-r)
    s = (1-u)*(1-v)
    return [
        (6*y-12*r)*(four_thirds-h0*s) - h0*(-5*u+4*v+cost0*u*v),
        (6*x-6*r)*(2-h1*s) - h1*(-4*u+6*v+cost1*u*v),
        (x+3*y-5*r+5*b*v*(1-x)*h0)*(1-v)-5*(1+b)*v,
        (x-six_fifths*y-4*a*u*(1-x)*(1-y))*(1-u)+4*(1+a)*u,
    ]


def derivatives(point, const):
    x, y, r, u, v = point
    a, b, cost0, cost1, four_thirds, six_fifths = const
    h0, h1, h3 = (1-y)*(1-r), (1-x)*(1-r), (1-x)*(1-y)
    h2 = (1-x)*h0
    s = (1-u)*(1-v)
    w0, w1 = 6*y-12*r, 6*x-6*r
    z0 = s*w0-5*u+4*v+cost0*u*v
    z1 = s*w1-4*u+6*v+cost1*u*v
    z2 = x+3*y-5*r+5*b*v*h2
    z3 = x-six_fifths*y-4*a*u*h3
    f0, f1 = four_thirds-h0*s, 2-h1*s
    return [
        [0, 6*f1+(1-r)*z1, (1-5*b*v*h0)*(1-v), (1+4*a*u*(1-y))*(1-u)],
        [6*f0+(1-r)*z0, 0, (3-5*b*v*h1)*(1-v), (-six_fifths+4*a*u*(1-x))*(1-u)],
        [-12*f0+(1-y)*z0, -6*f1+(1-x)*z1, (-5-5*b*v*h3)*(1-v), 0],
        [h0*((1-v)*w0+5-cost0*v), h1*((1-v)*w1+4-cost1*v),
         0, -4*a*h3*(1-u)-z3+4*(1+a)],
        [h0*((1-u)*w0-4-cost0*u), h1*((1-u)*w1-6-cost1*u),
         5*b*h2*(1-v)-z2-5*(1+b), 0],
    ]


def inverse(mat):
    n = len(mat)
    data = [list(row) + [float(i == j) for j in range(n)] for i, row in enumerate(mat)]
    for i in range(n):
        k = max(range(i, n), key=lambda j: abs(data[j][i]))
        data[i], data[k] = data[k], data[i]
        d = data[i][i]
        data[i] = [a/d for a in data[i]]
        for j in range(n):
            if j != i:
                v = data[j][i]
                data[j] = [a-v*b for a, b in zip(data[j], data[i])]
    return [row[n:] for row in data]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def trial(x, m, const):
    x = float(x)
    result = [1.75*x+.4*x*x, .95*x-.006, .22*x, .3*x+.005]
    for _ in range(9):
        p = [x, *result]
        f = field(p, const)
        inv = inverse(zip_matrix(derivatives(p, const)[1:]))
        result = [value-dot(row, f) for value, row in zip(result, inv)]
    return [Fraction(round(y*10**12), 10**12) for y in result]


def zip_matrix(columns):
    return list(zip(*columns))


def guard(m, point, const):
    x, y, r, u, v = point
    a, b = const[:2]
    w0, w1 = 6*y-12*r, 6*x-6*r
    if min(x.lo, y.lo, r.lo, u.lo, v.lo) <= 0 or max(q.hi for q in point) >= SCALE:
        return False
    if (5*(1+b)*v/(1-v) + x+3*y-5*r).lo <= 0:
        return False
    c, d = a*u/2, b*v
    pairs = []
    for _ in range(m):
        if max(c.hi, d.hi) >= SCALE or min(c.lo, d.lo) <= 0:
            return False
        pairs.append((c, d))
        c, d = 3*c/(2*(1-c)), 2*d/(1-d)
    for c, d in reversed(pairs):
        p0, p1 = -5*c+4*d, -4*c+6*d
        h = (1-c)*(1-d)
        w0, w1 = p0+h*w0, p1+h*w1
        if (w0+3*p0).lo <= 0 or (w1+p1).lo <= 0:
            return False
    return True


def certify(m, step_den=1000):
    exact = constants(m)
    floating = tuple(map(float, exact))
    certified = tuple(map(box, exact))
    knots = {}
    radius = Fraction(1, 10**6)
    count = 0

    def knot(x):
        if x not in knots:
            knots[x] = [x, *trial(x, m, floating)]
        return knots[x]

    def slab(left, right):
        nonlocal count
        p, q = knot(left), knot(right)
        tube = [Box(min(box(i).lo, box(j).lo), max(box(i).hi, box(j).hi))
                for i, j in zip(p, q)]
        center_line = tube.copy()
        tube = [tube[0]] + [a + Box(-box(radius).hi, box(radius).hi) for a in tube[1:]]
        mid = [float((i+j)/2) for i, j in zip(p, q)]
        inv = inverse(zip_matrix(derivatives(mid, floating)[1:]))
        matrix = [[box(Fraction(round(i*10**8), 10**8)) for i in row] for row in inv]
        jacobian = derivatives(tube, certified)
        ok = all(sum((int(i==j)-dot(row, col)).size() for j, col in enumerate(jacobian[1:]))
                 < SCALE//3 for i, row in enumerate(matrix))
        if ok:
            # Along the affine interpolant, F' is its Jacobian times (q-p).
            change = [box(j-i) for i,j in zip(p,q)]
            velocity = [dot(row, change) for row in zip_matrix(derivatives(center_line, certified))]
            initial = field(list(map(box, p)), certified)
            ok = all(dot(row, initial).size()+dot(row, velocity).size() < box(radius).lo//2
                     for row in matrix)
        if ok and guard(m, tube, certified):
            count += 1
        else:
            assert right-left > Fraction(1, 10**7), (m, left, right, ok)
            half = (left+right)/2
            slab(left, half)
            slab(half, right)

    ends = (Fraction(8, 1000), Fraction(445 if m == 2 else 140, 1000))
    l = ends[0]
    while l < ends[1]:
        r = min(l + Fraction(1, step_den), ends[1])
        slab(l, r)
        l = r
    offers = []
    for x in ends:
        p = [box(q) + Box(-box(radius).hi, box(radius).hi) for q in knot(x)]
        x, y, r, u, v = p
        coeff = x*(1-y)
        offers.append([((1-x)*y)/coeff, x*y/coeff,
                       (-2*(x-certified[5]*y)+4*(1+certified[0])*u/(1-u))/coeff])
    return count, offers


def check():
    for m, ranges in [
        (2, [[(1.66,1.68),(.01,.02),(3.79,3.82)],
             [(8,8.4),(6.4,6.7),(30,32)]]),
        (6, [[(1.66,1.67),(.01,.02),(3.08,3.11)],
             [(2.07,2.10),(.33,.35),(4.77,4.80)]]),
    ]:
        count, offers = certify(m)
        for row, bounds in zip(offers, ranges):
            for entry, (lo, hi) in zip(row, bounds):
                assert box(Fraction(str(lo))).hi < entry.lo <= entry.hi < box(Fraction(str(hi))).lo
        print(f'Word with {m} pair dates passed on {count} slabs, including both endpoint offers.',
              flush=True)


if __name__ == '__main__':
    check()
