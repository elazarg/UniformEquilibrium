"""Outward bounds for the ordered full-joint operations on the split seam.

Python 3 and NumPy, standard IEEE binary64 round-to-nearest. Run without -O.
Intervals use a center and an absolute radius, with an explicit rounding
allowance. See the companion mathematical note for the arithmetic contract.
"""
from fractions import Fraction as Q
import numpy as np
if not __debug__ or np.finfo(float).nmant != 52:
    raise RuntimeError('Requires assertions and IEEE binary64')

E = 2 ** (-44)

class Interval:
    """A midpoint and an absolute radius, scalar or vectorized over independent tiles."""

    def __init__(s, m, r=0):
        s.mid = m
        s.radius = r

    def __add__(s, t):
        if not isinstance(t, Interval):
            t = Interval(t)
        m = s.mid + t.mid
        r = s.radius + t.radius
        return Interval(m, r + E * (1 + abs(s.mid) + abs(t.mid) + r))
    __radd__ = __add__

    def __neg__(s):
        return Interval(-s.mid, s.radius)

    def __sub__(s, t):
        return s + (-t)

    def __rsub__(s, t):
        return -s + t

    def __mul__(s, t):
        if not isinstance(t, Interval):
            t = Interval(t)
        m = s.mid * t.mid
        r = abs(s.mid) * t.radius + abs(t.mid) * s.radius + s.radius * t.radius
        return Interval(m, r + E * (1 + abs(m) + r))
    __rmul__ = __mul__

    def inv(s):
        """Bound the reciprocal away from zero and mark an unbounded enclosure otherwise."""
        a = abs(s.mid)
        with np.errstate(all='ignore'):
            m = 1 / s.mid
            r = s.radius / (a * (a - s.radius))
            r = np.where(a > s.radius + E * (1 + a + s.radius), r + E * (1 + abs(m) + r), np.inf)
        return Interval(m, r)

    def __truediv__(s, t):
        return s * (t.inv() if isinstance(t, Interval) else Interval(t).inv())

    def __rtruediv__(s, t):
        return s.inv() * t

    def lo(s):
        return s.mid - s.radius - E * (1 + abs(s.mid) + s.radius)

    def hi(s):
        return s.mid + s.radius + E * (1 + abs(s.mid) + s.radius)

    def mag(s):
        return abs(s.mid) + s.radius + E * (1 + abs(s.mid) + s.radius)

def const(q):
    """Enclose an exact rational constant by a binary64 midpoint and radius."""
    v = float(q)
    return Interval(v, float(abs(Q.from_float(v) - Q(q))) + 1e-16)
c = const(Q(1, 3))
M = const(Q(8, 3))
PP = [[69120, -78560, 58380, 8700], [55316, -56470, -73370, 0], [-40257, 22430, 4410, -24640], [-23282, 11650, -660, 22480]]
Pq = [[Q(x, 100000) for x in row] for row in PP]

def inv(P):
    """Invert the four-dimensional chart over the rationals."""
    a = [list(row) + [Q(i == j) for j in range(4)] for i, row in enumerate(P)]
    for j in range(4):
        if not a[j][j]:
            pivot = next(i for i in range(j + 1, 4) if a[i][j])
            a[j], a[pivot] = a[pivot], a[j]
        d = a[j][j]
        a[j] = [v / d for v in a[j]]
        for i in range(4):
            if i != j:
                a[i] = [u - a[i][j] * v for u, v in zip(a[i], a[j])]
    return [row[4:] for row in a]

def matrix(P):
    return [[const(v) for v in row] for row in P]
P = matrix(Pq)
PI = matrix(inv(Pq))
base = list(map(const, [Q(143127, 100000), Q(121343, 100000), Q(-38618, 100000), Q(-27833, 100000)]))

def matvec(P, x):
    return [sum((a * b for a, b in zip(row, x))) for row in P]

def physical(x):
    return [w + v for w, v in zip(base, matvec(P, x))]

def chart(x):
    return matvec(PI, [v - w for v, w in zip(x, base)])

def step(x, t, lower_increment=0):
    q = [1 + c / (v - c) for v in x[2:]]
    C = (1 - q[0]) * (1 - q[1])
    D = q[0] * q[1]
    return [M * q[0], M * q[1], -1 + C * (1 + x[0]) + lower_increment * D, -1 + C * (1 + x[1]) + (1 + t) * D]

def jacobian(x, t, lower_increment=0):
    """Enclose the Jacobian of the conjugated full-date operation."""
    Y = x[2:]
    q = [1 + c / (v - c) for v in Y]
    dq = [-c / ((v - c) * (v - c)) for v in Y]
    C = (1 - q[0]) * (1 - q[1])
    cols = []
    for j in range(4):
        dx = [P[i][j] for i in range(4)]
        dp, dz = (dq[0] * dx[2], dq[1] * dx[3])
        dC = -(1 - q[1]) * dp - (1 - q[0]) * dz
        cols.append(matvec(PI, [M * dp, M * dz, C * dx[0] + (1 + x[0]) * dC + lower_increment * (q[1] * dp + q[0] * dz), C * dx[1] + (1 + x[1]) * dC + (1 + t) * (q[1] * dp + q[0] * dz)]))
    return list(zip(*cols))

def guard(x, phase):
    q = [1 + c / (v - c) for v in x[2:]]
    C = (1 - q[0]) * (1 - q[1])
    d = (q[0] - q[1]) * const(Q(1 if phase % 2 == 0 else -1, 10))
    return allvec([*q, 1 - q[0], 1 - q[1], C * x[0] - d, C * x[1] + d])

def allvec(v):
    return np.logical_and.reduce(np.broadcast_arrays(*[a.lo() > 0 for a in v]))

def inflate(mid, r):
    return Interval(mid, (r + E) * (1 + E))

def move(v, t):
    """Apply the mean-value enclosure around the center of a chart box."""
    ctr = [Interval(x.mid) for x in v]
    F = chart(step(physical(ctr), t))
    J = jacobian(physical(v), t)
    return [Interval(f.mid, (f.radius + sum((a.mag() * b.radius for a, b in zip(row, v))) + E) * (1 + E)) for f, row in zip(F, J)]

def increment(v, t):
    """Enclose G(v) minus v, retaining their common first-order terms."""
    ctr = [Interval(x.mid) for x in v]
    F = chart(step(physical(ctr), t))
    J = jacobian(physical(v), t)
    return [Interval(f.mid - p.mid, (f.radius + sum(((int(i == j) - a).mag() * b.radius for j, (a, b) in enumerate(zip(row, v)))) + E * (1 + abs(f.mid) + abs(p.mid))) * (1 + E)) for i, (f, p, row) in enumerate(zip(F, v, J))]

def fit(a, b, n):
    """Enclose the equal rational subdivision, allowing for endpoint conversion."""
    a, b = (float(a), float(b))
    step = (b - a) / n
    return (a + (np.arange(n) + 0.5) * step, step / 2 + 1e-14)

def mesh(ranges):
    cs, rs = zip(*[fit(*p) for p in ranges])
    pts = [a.ravel() for a in np.meshgrid(*cs, indexing='ij')]
    return [Interval(v, w) for v, w in zip(pts, rs)]

def cone_margin(v, t, k=0.3):
    """Project each cone face covector through the Jacobian and take its minimum."""
    x = physical(v)
    Y = x[2:]
    q = [1 + c / (z - c) for z in Y]
    dq = [-c / ((z - c) * (z - c)) for z in Y]
    C = (1 - q[0]) * (1 - q[1])
    m = 1.0
    for i in range(1, 4):
        for sg in [-1, 1]:
            w = [k * a + sg * b for a, b in zip(PI[0], PI[i])]
            L = w[2] * (1 + x[0]) + w[3] * (1 + x[1])
            z0 = (M * w[0] - (1 - q[1]) * L + (1 + t) * q[1] * w[3]) * dq[0]
            z1 = (M * w[1] - (1 - q[0]) * L + (1 + t) * q[0] * w[3]) * dq[1]
            row = matvec(list(zip(*P)), [C * w[2], C * w[3], z0, z1])
            margin = row[0].lo() - k * sum((v.mag() for v in row[1:]))
            if not np.all(np.isfinite(margin)):
                raise ArithmeticError('nonfinite cone bound')
            m = min(m, np.min(margin))
    return m

def enter(r, s, y, t, n=26, lower_increment=0):
    """Carry four affine noise directions and interval remainder through the entrance."""
    val = [3 * Interval(y.mid) + (1 - Interval(y.mid)) * Interval(s.mid), Interval(0), Interval(-y.mid), (1 - Interval(y.mid)) * Interval(r.mid) - Interval(y.mid)]
    dv = chart(val)
    cols = [[Interval(0), Interval(0), Interval(0), (1 - Interval(y.mid)) * r.radius], [(1 - Interval(y.mid)) * s.radius, Interval(0), Interval(0), Interval(0)], [(3 - Interval(s.mid)) * y.radius, Interval(0), Interval(-y.radius), -(1 + Interval(r.mid)) * y.radius], [Interval(0)] * 4]
    A = [matvec(PI, col) for col in cols]
    v = [x.mid for x in dv]
    eps = [(x.radius + sum((col[i].radius for col in A)) + (PI[i][0].mag() * s.radius + PI[i][3].mag() * r.radius) * y.radius + E) * (1 + E) for i, x in enumerate(dv)]
    A = [[a.mid for a in col] for col in A]
    ok = True

    def box():
        return [Interval(x, (eps[i] + sum((abs(col[i]) for col in A)) + E) * (1 + E)) for i, x in enumerate(v)]
    for j in range(n):
        B = box()
        X = physical(B)
        ok = ok & guard(X, j)
        J = jacobian(X, t, lower_increment)
        p = [1 + c / (w - c) for w in X[2:]]
        D = chart(step(physical([Interval(w) for w in v]), Interval(t.mid), lower_increment))
        AA = [matvec(J, col) for col in A]
        AA[3] = [u + t.radius * w[3] * p[0] * p[1] for u, w in zip(AA[3], PI)]
        eps = [(u.radius + sum((col[i].radius for col in AA)) + sum((q.mag() * z for q, z in zip(row, eps))) + E) * (1 + E) for i, (u, row) in enumerate(zip(D, J))]
        v = [x.mid for x in D]
        A = [[x.mid for x in col] for col in AA]
    return (box(), ok)
Hmat = matrix([[Q(v, 1000) for v in row] for row in [[0, 0, -1277, -805, -3527, -2258, -4627, -14140, -7367], [0, 0, 247, -4, 281, 183, 787, 1985, 1746], [0, 0, 446, 149, 961, 143, 546, 398, -432]]])

def H(u, t, mode=0):
    """Polynomial center of the thin strip or its requested first partial derivative."""
    d = t + const(Q('.3332'))
    if mode == 0:
        b = [1, u, d, u * u, u * d, u * u * u, d * d, d * u * u, u * u * u * u]
    if mode == 1:
        b = [0, 1, 0, 2 * u, d, 3 * u * u, 0, 2 * d * u, 4 * u * u * u]
    if mode == 2:
        b = [0, 0, 1, 0, u, 0, 2 * d, u * u, 0]
    return matvec(Hmat, b)


def par(V):
    X = physical(V)
    p = [1 + c / (w - c) for w in X[2:]]
    return [a[3] * p[0] * p[1] for a in PI]

def graphs():
    """Verify the invariant narrow graph strip by differentiating its interpolation error."""
    u, t = mesh([(-0.065, 0.055, 400), (-0.3332, -0.331, 22)])
    uc, tc = (Interval(u.mid), Interval(t.mid))
    center = [uc] + H(uc, tc)
    F = chart(step(physical(center), tc))
    err = [a - b for a, b in zip(F[1:], H(F[0], tc))]
    v = [u] + H(u, t)
    J = jacobian(physical(v), t)
    Fc = move(v, t)[0]
    Hu = H(Fc, t, 1)
    Ht = H(Fc, t, 2)
    du = matvec(J, [1, *H(u, t, 1)])
    dt = [a + b for a, b in zip(matvec(J, [0, *H(u, t, 2)]), par(v))]
    e0 = np.array([a.mag() + (b - k * du[0]).mag() * u.radius + (d - k * dt[0] - f).mag() * t.radius for a, b, d, k, f in zip(err, du[1:], dt[1:], Hu, Ht)])
    eta = 0.0007
    v = [u] + [inflate(a.mid, a.radius + eta) for a in H(u, t)]
    assert all((np.all(a.mag() < 0.0129) for a in v[1:]))
    J = jacobian(physical(v), t)
    Fc = move(v, t)[0]
    Hu = H(Fc, t, 1)
    val = max((np.max(w + eta * sum(((J[i + 1][j] - Hu[i] * J[0][j]).mag() for j in range(1, 4)))) for i, w in enumerate(e0)))
    print('stable tube rho', val, 'center defect', np.max(e0), 'within rect', max((np.max(x.mag()) for x in v[1:])))
    assert val < 0.00069
    return val

def entry_checks():
    """Enclose every reset and check properness, strip entry and initial strict descent."""
    yparts = [(0.58, 0.6, 128), (0.6, 0.63, 96), (0.63, 0.7, 96), (0.7, 0.8, 72)]
    for lo, hi, num in yparts:
        tlo, thi, nt = (-0.3332, -0.331, 22)
        vr = mesh([(1.2945, 1.296, 3), (0.0655, 0.0673, 3), (lo, hi, num), (tlo, thi, nt)])
        for start in range(0, len(vr[0].mid), 2048):
            r, s, y, t = [Interval(q.mid[start:start + 2048], q.radius) for q in vr]
            B, ok = enter(r, s, y, t)
            d = increment(B, t)
            B1 = move(B, t)
            B2 = move(B1, t)
            assert np.all(B1[0].lo() > -0.01) and np.all(B1[0].hi() < 0.0549)
            assert np.all(B2[0].lo() > -0.01)
            res = np.minimum.reduce(np.broadcast_arrays(np.where(ok, 1.0, -1.0), B[0].lo() - 0.01, 0.055 - B[0].hi(), *[0.0007 - (a - b).mag() for a, b in zip(B[1:], H(B[0], t))], *[-0.3 * d[0].hi() - w.mag() for w in d[1:]]))
            if not np.all(res > 1e-06):
                k = np.where(~(res > 1e-06))[0][0]
                print('failed entry', lo, r.mid[k], s.mid[k], y.mid[k], t.mid[k], [q.radius[k] for q in B], ok[k], res[k])
                return False
        print('entry', lo, hi, flush=True)
    return True

def delayed():
    """Compare independent reset rectangles at a common price and a two-date delay."""
    vmin = 1
    for j in range(8):
        a = -0.3332 + j * 0.0022 / 8
        b = -0.3332 + (j + 1) * 0.0022 / 8
        v = mesh([(1.2945, 1.296, 4), (0.0655, 0.0673, 4), (a, b, 11)])
        r, s, t = v
        hot, ok = enter(r, s, Interval(0.8, 1e-15), t, 26)
        cold, ok2 = enter(r, s, Interval(0.58, 1e-15), t, 28)
        if not np.all(ok & ok2):
            return False

        def hull(v):
            return [Interval((k + l) / 2, (l - k) / 2 + 1e-14) for h in v for k, l in [(h.lo().reshape(-1, 11).min(axis=0), h.hi().reshape(-1, 11).max(axis=0))]]
        d = [a - b for a, b in zip(hull(cold), hull(hot))]
        vmin = min(vmin, np.min(0.3 * d[0].lo() - np.maximum.reduce([q.mag() for q in d[1:]])))
    print('relative delayed cone margin', vmin)
    return vmin > 1e-06

def check_tube():
    """Check physical guards, order preservation, the fixed floor, and the narrow strip."""
    U = (-0.065, 0.055, 80)
    Z = (-0.013, 0.013, 12)
    T = (-0.3332, -0.331, 1)
    v = mesh([U, Z, Z, Z, T])
    t = v.pop()
    margin = cone_margin(v, t)
    assert margin > 0.003
    assert np.all(guard(physical(v), 0)) and np.all(guard(physical(v), 1))
    f = mesh([(-0.065, -0.065, 1), Z, Z, Z, T])
    t = f.pop()
    assert np.all(increment(f, t)[0].hi() < -0.003)
    print('Cone margin:', margin, flush=True)
    graphs()
if __name__ == '__main__':
    check_tube()
    assert delayed()
    assert entry_checks()
    print('Verified the common tube, descending entrances and strict two-date order.')
