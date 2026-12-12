"""Rational implicit-function enclosures for the ordered split return.

Run with Python 3 and NumPy, without -O. Floating point proposes the
twenty-date trajectory and preconditioner. Each section and slope bound is
proved from rational polynomial coefficients.
"""
from fractions import Fraction as Q
from math import prod
import numpy as np
from CODEX_CLASS_ATTACK__ORDERED_FOLD_TUBE import P as IP, base, Hmat
from CODEX_CLASS_ATTACK__MATCHED_SPLIT_RETURN import Polynomial as Poly, rational, linear
from CODEX_CLASS_ATTACK__ORDERED_FOLD_TUBE import Pq, H, Interval
n = 20
t0 = -0.33319849

def step(v, t):
    low, high, w, z = v
    p, h = (w / (w - 1 / 3), z / (z - 1 / 3))
    C = (1 - p) * (1 - h)
    return np.array([8 * p / 3, 8 * h / 3, -1 + C * (1 + low), -1 + C * (1 + high) + (1 + t) * p * h])
HC = np.array([[a.mid for a in row] for row in Hmat])

def slow(u, t):
    d = t + 0.3332
    return HC @ np.array([1.0, u, d, u * u, u * d, u ** 3, d * d, d * u * u, u ** 4])
P = np.array([[v.mid for v in row] for row in IP])
V0 = np.array([v.mid for v in base])

def numerical(t):
    """Propose the center of a twenty-date exit section by scalar shooting."""
    u0 = -0.05478 + 4.4 * (t - t0)
    for _ in range(6):
        z = slow(u0, t)

        def orbit(a):
            u = np.array(V0 + P @ np.r_[a, z], dtype=float)
            x = [a]
            for j in range(n):
                q = u[2:] / (u[2:] - 1 / 3)
                x.extend(q)
                u = step(u, t)
            return (u[2], x, u)
        f, x, V = orbit(u0)
        h = 1e-07
        u0 -= f / ((orbit(u0 + h)[0] - f) / h)
    z = slow(u0, t)
    f, x, V = orbit(u0)
    return (np.array(x), z, V)
base_q = list(map(Q, ['1.43127', '1.21343', '-.38618', '-.27833']))

def exitpol(x, T, *, origin=base_q, basis=Pq, lower_increment=0, reset=None):
    """Build the forty active contact equations, endpoint equality, and physical guards."""
    z = T[:3]
    t = T[3]
    U = x[0]
    X = [b + sum((a * w for a, w in zip(row, [U, *z]))) for b, row in zip(origin, basis)]
    lo, hi, wl, wh = X
    F = []
    G = []
    for j in range(n):
        p, h = x[1 + 2 * j:3 + 2 * j]
        C = (1 - p) * (1 - h)
        dif = Q((-1) ** j, 10) * (p - h)
        F.extend([(1 - p) * wl + p * Q(1, 3), (1 - h) * wh + h * Q(1, 3)])
        G.extend([p, 1 - p, h, 1 - h, C * lo - dif, C * hi + dif])
        wl, wh = (-1 + C * (1 + lo) + lower_increment * p * h, -1 + C * (1 + hi) + (1 + t) * p * h)
        lo, hi = (p * Q(8, 3), h * Q(8, 3))
    F.append(wl)
    r0, r1 = (Q('1.2945'), Q('1.2960'))
    s0, s1 = (Q('.0655'), Q('.0673'))
    if reset is not None:
        r0, r1, s0, s1 = reset
    G.extend([3 * hi + wh - r0 * (1 + hi), r1 * (1 + hi) - 3 * hi - wh, lo - hi - s0 * (1 + hi), s1 * (1 + hi) - lo + hi, Q(1, 3) * hi + wh, lo + hi * Q(1, 10), hi * Q(9, 10)])
    return (F, G)

def check(t, dt, stable, pr=False, *, seed=numerical, equations=exitpol, extra_parameters=(), axis_allowance=Q('.0007')):
    """Enclose a section for an entire parameter slab, including its implicit derivative."""
    x, zc, V = seed(float(t))
    h = len(x)
    x = list(map(rational, x))
    zc = list(map(rational, zc))
    T = [*zc, t, *(value for value, _ in extra_parameters)]
    theta = [stable] * 3 + [dt, *(width for _, width in extra_parameters)]
    parameter_count = len(theta)
    poly = [Poly({(): c, (j,): 1}) for j, c in enumerate(x + T)]
    F, G = equations(poly[:h], poly[h:])
    J = linear(F, range(h))
    L = linear(F, range(h, h + parameter_count))
    ra = np.vectorize(rational, otypes=[object])
    B = ra(np.linalg.inv(np.array(J, dtype=float)))
    S = ra(-B @ L)
    I0 = abs(np.eye(h, dtype=int) - B @ J)
    e = abs(B @ np.array([p[()] for p in F])) + abs(B @ (J @ S + L)) @ theta
    terms = [[(k, abs(v)) for k, v in p.items() if v and len(k) >= 2] for p in F]

    def nonlinear(width):
        return np.array([sum((v * prod((width[j] for j in k)) for k, v in row)) for row in terms])
    pred = abs(S) @ theta
    err = np.array(e, dtype=float)
    Af = np.array(abs(B), dtype=float)
    If = np.array(I0, dtype=float)
    ff = [[(k, float(v)) for k, v in row] for row in terms]
    rad = err + 1e-09
    for _ in range(30):
        width = list(np.array(pred, dtype=float) + rad) + list(map(float, theta))
        new = err + If @ rad + Af @ np.array([sum((v * prod((width[j] for j in k)) for k, v in row)) for row in ff])
        if np.all(new < rad):
            break
        if max(new) > 0.1:
            return False
        rad = np.maximum(rad, 1.2 * new + 1e-09)
    rad = ra(rad)
    width = list(pred + rad) + theta
    if not np.all(e + I0 @ rad + abs(B) @ nonlinear(width) < rad):
        return False

    def guardmargin(g):
        a = np.array([g.get((j,), 0) for j in range(h)], dtype=object)
        b = np.array([g.get((j,), 0) for j in range(h, h + parameter_count)], dtype=object)
        return g[()] - abs(a @ S + b) @ theta - abs(a) @ rad - sum((abs(v) * prod((width[j] for j in k)) for k, v in g.items() if len(k) > 1))
    m = min(map(guardmargin, G))
    if pr:
        print('guard:', float(m), 'u width', float(width[0]), 'radMax', float(max(rad)), flush=True)
    if m <= 0 or width[0] > axis_allowance:
        return False
    der = np.zeros((h, h + parameter_count), dtype=object)
    for i, row in enumerate(terms):
        for k, v in row:
            for pos, j in enumerate(k):
                der[i, j] += v * prod((width[k[l]] for l in range(len(k)) if pos != l))
    D = I0 + abs(B) @ der[:, :h]
    force = np.sum(abs(B @ L[:, :3]), axis=1) + abs(B) @ np.sum(der[:, h:h + 3], axis=1)
    bound = ra(np.linalg.solve(np.eye(h) - np.array(D, dtype=float), np.array(force, dtype=float)) * 1.05 + 0.0001)
    good = np.all(bound > 0) and np.all(D @ bound + force < bound) and (bound[0] < Q(1))
    if pr:
        print('implicit', good, 'slope', float(bound[0]), flush=True)
    return (good, x[0], zc)
if __name__ == '__main__':
    for j in range(22):
        t = Q('-.3332') + Q(2 * j + 1, 20000)
        result = check(t, Q('.00005'), Q('.0012'))
        assert result and result[0]
        _, uc, zc = result
        assert Q('-.060') < uc < Q('-.040')
        hh = H(Interval(float(uc), 0.00070001), Interval(float(t), 5.001e-05))
        assert all(((a - float(b)).mag() < 0.00045 for a, b in zip(hh, zc)))
    print('Certified all 22 continuous twenty-date exit graphs and both solo resets.')
