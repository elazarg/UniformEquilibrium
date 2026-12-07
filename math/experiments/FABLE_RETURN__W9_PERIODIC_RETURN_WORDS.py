"""Periodic return calendars on the calibrated matched-pair family of strict singleton class 9.

Family, in centred row units Z_i(S) = (r_i(S) - r_i({i})) / l_i with players modulo four, mate m(i) = i+2 and
opponents O(i) = {i-1, i+1}:  Z_i({m(i)}) = 3,  Z_i({i+1}) = Z_i({i-1}) = -1,  Z_i({i, m(i)}) = M = 8/3,
Z_i({i, i+1}) <= -1 + d,  Z_i({i, i-1}) <= -1 - d,  d = 1/10,  T_i = Z_i(O(i)),  Z_i({i} u O(i)) <= T_i.
The other 24 nonsingleton entries are unrestricted.

A cyclic calendar lists, for each date, the players who mix; date t schedules players of parity t mod 2.
Unknowns are the hazards of the scheduled players.  For every (date, player) the function `comparisons`
returns the wait-minus-quit comparison (exact for a scheduled player, a lower bound valid under the caps for an
idle one).  A private periodic equilibrium is a hazard vector in (0,1)^h with all scheduled comparisons equal to
zero and all idle comparisons positive.

ACCEPTANCE TEST (`certify_ms`).  For a closed parameter cell and a rational centre x_c, hazards are enclosed by
first-order Taylor models in the h hazard deviations and four parameter deviations, with interval remainders;
every operation is integer fixed-point arithmetic rounded outward.  With a rational matrix B the test checks,
coordinatewise on the whole box and cell,  |x - B F(x,T) - x_c| < rho.  Brouwer then gives a zero of F for
every T in the cell (the same inequality makes B nonsingular), and the idle comparisons are checked to be
strictly positive on the whole box.  Floating point only proposes centres, B, radii and the calendars.

Replay (standard library only; the last argument of `polygon` and `box` is the number of worker processes):
    python3 math/experiments/FABLE_RETURN__W9_PERIODIC_RETURN_WORDS.py polygon 2        (all four cyclic relabellings)
    OPENBLAS_NUM_THREADS=1 python3 math/experiments/FABLE_RETURN__W9_PERIODIC_RETURN_WORDS.py replay 2
    python3 math/experiments/FABLE_RETURN__W9_PERIODIC_RETURN_WORDS.py point
    python3 math/experiments/FABLE_RETURN__W9_PERIODIC_RETURN_WORDS.py box -1 -49/50 -1 -49/50 -9/40 -7/40 9/40 11/40 1/500 5
    python3 math/experiments/FABLE_RETURN__W9_PERIODIC_RETURN_WORDS.py selftest
    python3 math/experiments/FABLE_RETURN__W9_PERIODIC_RETURN_WORDS.py direct
    python3 math/experiments/FABLE_RETURN__W9_PERIODIC_RETURN_WORDS.py seam
    python3 math/experiments/FABLE_RETURN__W9_PERIODIC_RETURN_WORDS.py splitline
    python3 math/experiments/FABLE_RETURN__W9_PERIODIC_RETURN_WORDS.py volume
`replay` covers the same trapezoid, and then the same four-dimensional box in cells of side 1/250, with the
conference's own acceptance test in place of `certify_ms`: the comparison builder `six_comparisons` and the exact
polynomial Brouwer verifier `certify_box` of CODEX_CLASS_ATTACK__MATCHED_SPLIT_CONTINUATION.py.  This mode alone
needs numpy, and it needs the revision of that file whose `six_comparisons` takes the calendar as `groups`
(see `conference_ready`).
`seam` runs the conference's four-date slab checker FIN4_W9_SPLIT_OBSERVER_SLAB.py on six taller rectangles; it
needs that file.
`selftest` samples the Taylor-model enclosures at exact rational points.  `direct` is a floating-point
cross-check that does not use `comparisons`: it enumerates the first quitting coalition in random complete
reward tables of the family.  `splitline` applies the acceptance test to the eight-date word of
CODEX_CLASS_ATTACK__MATCHED_SPLIT_RETURN.py at three points of its tube.  `volume` is a seeded Monte Carlo
estimate (an experiment) of cube volume inside the regions named in its source.
"""
import itertools
import random
import sys
import time
from fractions import Fraction as Q
from multiprocessing import Pool

P = 100
ONE = 1 << P

class I:
    """closed interval [lo,hi]/2^P with integer endpoints; every operation rounds outward"""
    __slots__ = ("lo", "hi")
    def __init__(s, lo, hi):
        s.lo = lo; s.hi = hi
    @staticmethod
    def of(x):
        if isinstance(x, I): return x
        x = Q(x); n = x.numerator << P; d = x.denominator
        return I(n // d, -((-n) // d))
    @staticmethod
    def span(a, b):
        a = I.of(a); b = I.of(b)
        return I(min(a.lo, b.lo), max(a.hi, b.hi))
    def __add__(s, o):
        if not isinstance(o, (I, int, Q)): return NotImplemented
        o = I.of(o); return I(s.lo + o.lo, s.hi + o.hi)
    __radd__ = __add__
    def __neg__(s): return I(-s.hi, -s.lo)
    def __sub__(s, o):
        if not isinstance(o, (I, int, Q)): return NotImplemented
        o = I.of(o); return I(s.lo - o.hi, s.hi - o.lo)
    def __rsub__(s, o): return I.of(o) - s
    def __mul__(s, o):
        if not isinstance(o, (I, int, Q)): return NotImplemented
        o = I.of(o)
        ps = (s.lo * o.lo, s.lo * o.hi, s.hi * o.lo, s.hi * o.hi)
        return I(min(ps) >> P, -((-max(ps)) >> P))
    __rmul__ = __mul__
    def inv(s):
        if not (s.lo > 0 or s.hi < 0): raise ZeroDivisionError("interval contains zero")
        sq = ONE * ONE
        return I(sq // s.hi, -((-sq) // s.lo))
    def __truediv__(s, o):
        if not isinstance(o, (I, int, Q)): return NotImplemented
        return s * I.of(o).inv()
    def __rtruediv__(s, o): return I.of(o) * s.inv()
    def mid(s): return Q(s.lo + s.hi, 2 * ONE)
    def lof(s): return s.lo / ONE
    def hif(s): return s.hi / ONE
    def __repr__(s): return "[%.6g,%.6g]" % (s.lof(), s.hif())

class D:
    """forward-mode derivative pair over any ring type (float or I)"""
    __slots__ = ("v", "g")
    def __init__(s, v, g):
        s.v = v; s.g = g
    def __add__(s, o):
        if isinstance(o, D): return D(s.v + o.v, [a + b for a, b in zip(s.g, o.g)])
        return D(s.v + o, s.g)
    __radd__ = __add__
    def __neg__(s): return D(-s.v, [-a for a in s.g])
    def __sub__(s, o):
        if isinstance(o, D): return D(s.v - o.v, [a - b for a, b in zip(s.g, o.g)])
        return D(s.v - o, s.g)
    def __rsub__(s, o): return (-s) + o
    def __mul__(s, o):
        if isinstance(o, D): return D(s.v * o.v, [a * o.v + s.v * b for a, b in zip(s.g, o.g)])
        return D(s.v * o, [a * o for a in s.g])
    __rmul__ = __mul__
    def inv(s):
        w = 1 / s.v
        w2 = -(w * w)
        return D(w, [a * w2 for a in s.g])
    def __truediv__(s, o):
        if isinstance(o, D): return s * o.inv()
        return D(s.v / o, [a / o for a in s.g])
    def __rtruediv__(s, o): return s.inv() * o

class Word:
    def __init__(s, j, k, c, solos):
        s.j = j; s.k = k; s.c = c; s.solos = tuple(solos)
        zeros = {c}
        for (i, t) in s.solos:
            assert i in zeros and t in ((i - 1) % 4, (i + 1) % 4), "bad closed-form solo"
            zeros = {i, t}
        assert zeros == {j, (j + 1) % 4}, "word does not close on edge j"
        # first pair date is the group of j+1; the last one must have c as an observer
        last_group = ((j + 1) + (k - 1)) % 2
        assert k >= 1 and c % 2 != last_group, "exit coordinate must be an observer of the last pair date"
    def __repr__(s): return "Word(j=%d,k=%d,c=%d,solos=%s)" % (s.j, s.k, s.c, list(s.solos))
    def roster(s):
        """real-time cyclic calendar of supports, starting with the tuned solo"""
        dates = [(s.j,)]
        g = (s.j + 1) % 2
        for m in range(s.k):
            dates.append((g, g + 2)); g = 1 - g
        dates += [(i,) for (i, t) in s.solos]
        return tuple([dates[0]] + dates[:0:-1])

def evaluate(word, al, be, z, T, M, d, third, trace=None):
    """generic evaluation; the third argument slot `z` carries sv = 1/(1+z).  returns (F, guards); guards must all be > 0.
    M, d, third are the constants 8/3, 1/10, 1/3 in the arithmetic of the arguments."""
    j = word.j
    # the tuned solo is parametrised by its survival probability sv = 1/(1+z), z = (1-sv)/sv
    sv = z
    guards = [sv, 1 - sv, 3 * al * sv + 1 - sv, be * sv - (1 - sv) * d]   # 0<sv<1, mate guard, predecessor guard (times sv)
    u = [None] * 4
    u[j] = 0
    u[(j + 1) % 4] = sv - 1                          # -z/(1+z)
    u[(j + 2) % 4] = 3 + (al - 3) * sv               # (al+3z)/(1+z)
    u[(j + 3) % 4] = (be + 1) * sv - 1               # (be-z)/(1+z)
    if trace is not None: trace.append({j: 1 - sv})
    g = (j + 1) % 2
    for m in range(word.k):
        i, k = g, g + 2
        guards += [-u[i], -u[k]]                          # both mates strictly below their singleton level
        zk = -3 * u[i]; zi = -3 * u[k]                    # odds of k and of i
        si = 1 / (1 + zi); sk = 1 / (1 + zk)              # survivals 1-q
        q = {i: 1 - si, k: 1 - sk}
        C = si * sk; Dd = q[i] * q[k]
        if trace is not None: trace.append(dict(q))
        new = list(u)
        new[i] = M * q[k]; new[k] = M * q[i]
        for o in ((g + 1) % 4, (g + 3) % 4):
            succ, pred = (o + 1) % 4, (o - 1) % 4
            if not (m == 0 and o == j):
                guards.append(C * u[o] - d * (q[succ] - q[pred]))
            else:
                # u[o] = 0 exactly, so the guard is d*(q_pred - q_succ) >= 0.  Hazards are increasing in the
                # mate's deficit, so this is u_pred - u_succ = be*sv >= 0, i.e. be >= 0.
                guards.append(be)
            new[o] = C * (2 + u[o] + T[o]) - (1 + T[o]) * (si + sk) + T[o]   # -1 + C(1+u) + (1+T)(1-si)(1-sk)
        u = new; g = 1 - g
    cval = u[word.c]
    s = list(u); s[word.c] = 0
    for (i, t) in word.solos:
        zz = s[t]
        m_, p_, q_ = (i + 2) % 4, (i - 1) % 4, (i + 1) % 4
        guards += [zz, s[m_] + zz * third, s[p_] - zz * d, s[q_] + zz * d]
        iv = 1 / (1 + zz)
        if trace is not None: trace.append({i: 1 - iv})
        other = q_ if t == p_ else p_
        ns = [None] * 4
        ns[i] = 0; ns[t] = 0
        ns[m_] = 3 + (s[m_] - 3) * iv               # (s_m+3z)/(1+z)
        ns[other] = (s[other] + 1) * iv - 1         # (s_o-z)/(1+z)
        s = ns
    al2 = s[(j + 2) % 4]; be2 = s[(j + 3) % 4]
    return [al2 - al, be2 - be, cval], guards

def feval(word, x, T):
    return evaluate(word, x[0], x[1], x[2], T, 8 / 3, 0.1, 1 / 3)

def fjac(word, x, T):
    xs = [D(x[i], [1.0 if a == i else 0.0 for a in range(3)]) for i in range(3)]
    F, G = evaluate(word, xs[0], xs[1], xs[2], T, 8 / 3, 0.1, 1 / 3)
    return [f.v for f in F], [[f.g[a] for a in range(3)] for f in F], [g.v if isinstance(g, D) else g for g in G]

def solve3(A, b):
    """solve A y = b (3x3 floats) by Gaussian elimination with pivoting"""
    n = 3
    Mx = [list(A[i]) + [b[i]] for i in range(n)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(Mx[r][c]))
        Mx[c], Mx[p] = Mx[p], Mx[c]
        for r in range(n):
            if r != c:
                f = Mx[r][c] / Mx[c][c]
                Mx[r] = [a - f * b_ for a, b_ in zip(Mx[r], Mx[c])]
    return [Mx[i][n] / Mx[i][i] for i in range(n)]

def inv3(A):
    cols = [solve3(A, [1.0 if i == c else 0.0 for i in range(3)]) for c in range(3)]
    return [[cols[c][r] for c in range(3)] for r in range(3)]

def newton(word, x0, T, iters=60, tol=1e-13):
    """float Newton for F=0; returns (x, residual, min guard) or None"""
    x = list(x0)
    for it in range(iters):
        try:
            F, J, G = fjac(word, x, T)
            dx = solve3(J, [-f for f in F])
        except (ZeroDivisionError, OverflowError):
            return None
        lam = 1.0
        x = [a + lam * b for a, b in zip(x, dx)]
        if max(abs(v) for v in dx) < tol: break
    try:
        F, G = feval(word, x, T)
    except ZeroDivisionError:
        return None
    return x, max(abs(f) for f in F), min(G)

# ---------------------------------------------------------------------------------------------
# First-order Taylor models with interval remainder, on the domain h_a in [-rho_a, rho_a].
# A model (c, g, R) encloses f(h) in c + sum_a g_a h_a + R for every h in the domain; c, g_a are (thin)
# intervals, R an interval.  All operations are inclusion-monotone and rounded outward.
# ---------------------------------------------------------------------------------------------
class TM:
    __slots__ = ("c", "g", "R")
    rho = None            # list of I (nonnegative point intervals), set by the caller
    def __init__(s, c, g, R):
        s.c = c; s.g = g; s.R = R
    @staticmethod
    def const(x):
        return TM(I.of(x), [I.of(0)] * len(TM.rho), I.of(0))
    @staticmethod
    def lift(o):
        return o if isinstance(o, TM) else TM.const(o)
    def lin(s):
        """interval [-S,S] enclosing the linear part on the domain"""
        S = 0
        for a, r in zip(s.g, TM.rho):
            S += max(abs(a.lo), abs(a.hi)) * r.hi
        S = -((-S) >> P)
        return I(-S, S)
    def rng(s):
        return s.c + s.lin() + s.R
    def __add__(s, o):
        if isinstance(o, TM): return TM(s.c + o.c, [a + b for a, b in zip(s.g, o.g)], s.R + o.R)
        return TM(s.c + o, s.g, s.R)
    __radd__ = __add__
    def __neg__(s): return TM(-s.c, [-a for a in s.g], -s.R)
    def __sub__(s, o):
        if isinstance(o, TM): return TM(s.c - o.c, [a - b for a, b in zip(s.g, o.g)], s.R - o.R)
        return TM(s.c - o, s.g, s.R)
    def __rsub__(s, o): return (-s) + o
    def __mul__(s, o):
        if not isinstance(o, TM):
            o = I.of(o)
            return TM(s.c * o, [a * o for a in s.g], s.R * o)
        L1, L2 = s.lin(), o.lin()
        quad = L1 * L2
        R = quad + s.c * o.R + o.c * s.R + L1 * o.R + L2 * s.R + s.R * o.R
        return TM(s.c * o.c, [a * o.c + s.c * b for a, b in zip(s.g, o.g)], R)
    __rmul__ = __mul__
    def inv(s):
        ci = s.c.inv()
        ci2 = ci * ci
        delta = s.lin() + s.R
        xi = s.c + delta
        if not (xi.lo > 0 or xi.hi < 0): raise ZeroDivisionError("Taylor model range contains zero")
        m = max(abs(delta.lo), abs(delta.hi))
        dsq = I(0, -((-(m * m)) >> P))
        xi3 = xi * xi * xi
        R = -(s.R * ci2) + dsq * xi3.inv()
        return TM(ci, [-(a * ci2) for a in s.g], R)
    def __truediv__(s, o):
        if isinstance(o, TM): return s * o.inv()
        return s * I.of(o).inv()
    def __rtruediv__(s, o): return s.inv() * o


# ---------------------------------------------------------------------------------------------
# Multiple-shooting form: unknowns are the hazards of all scheduled players on a cyclic real-time
# calendar whose date t schedules players of parity t mod 2.  For each (date, player) the wait-minus-quit
# comparison is computed from the player's next scheduled date by backward substitution.
# ---------------------------------------------------------------------------------------------
def calendar(word, x, T):
    """real-time calendar (date 0 of even parity) and float hazards of the periodic chain of `word`"""
    tr = []
    evaluate(word, x[0], x[1], x[2], T, 8 / 3, 0.1, 1 / 3, trace=tr)
    n = len(tr)
    order = [0] + list(range(n - 1, 0, -1))           # real time is the reverse of the backward chain
    dates = [tr[b] for b in order]
    if min(dates[0]) % 2 == 1: dates = dates[1:] + dates[:1]
    groups = tuple(tuple(sorted(dt)) for dt in dates)
    for t, g in enumerate(groups):
        assert all(i % 2 == t % 2 for i in g), "calendar does not alternate the two matched groups"
    assert len(groups) % 2 == 0
    seed = [dates[t][i] for t, g in enumerate(groups) for i in g]
    return groups, seed

def comparisons(groups, x, T, M, d):
    """active (must vanish) and idle (must be positive) wait-minus-quit comparisons; operator-generic"""
    n = len(groups)
    q = [[0] * 4 for _ in groups]
    k = 0
    for t, g in enumerate(groups):
        for i in g:
            q[t][i] = x[k]; k += 1
    active, idle = [], []
    for t, group in enumerate(groups):
        for i in range(4):
            mate = (i + 2) % 4
            u = (t + 1) % n
            while i not in groups[u]: u = (u + 1) % n
            value = M * q[u][mate]                    # quit payoff at the next scheduled date
            u = (u - 1) % n
            while u != t:
                if i % 2 == u % 2:
                    z = q[u][mate]
                    value = 3 * z + (1 - z) * value
                else:
                    w, z = q[u][u % 2], q[u][u % 2 + 2]
                    value = (1 - w) * (1 - z) * (1 + value) + (1 + T[i]) * (w * z) - 1
                u = (u - 1) % n
            if i % 2 == t % 2:
                z = q[t][mate]
                adv = (3 - M) * z + (1 - z) * value
            else:
                w, z = q[t][(i + 1) % 4], q[t][(i - 1) % 4]
                adv = (1 - w) * (1 - z) * value - d * (w - z)
            (active if i in group else idle).append(adv)
    return active, idle

def gauss_inv(A):
    n = len(A)
    Mx = [list(map(float, A[i])) + [1.0 if i == c else 0.0 for c in range(n)] for i in range(n)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(Mx[r][c]))
        if abs(Mx[p][c]) < 1e-300: raise ZeroDivisionError
        Mx[c], Mx[p] = Mx[p], Mx[c]
        piv = Mx[c][c]
        Mx[c] = [v / piv for v in Mx[c]]
        for r in range(n):
            if r != c and Mx[r][c] != 0.0:
                f = Mx[r][c]
                Mx[r] = [a - f * b for a, b in zip(Mx[r], Mx[c])]
    return [row[n:] for row in Mx]

def ms_newton(groups, seed, T, iters=30):
    h = len(seed); x = list(seed)
    for it in range(iters):
        xs = [D(x[i], [1.0 if a == i else 0.0 for a in range(h)]) for i in range(h)]
        act, idl = comparisons(groups, xs, T, 8 / 3, 0.1)
        F = [a.v for a in act]; J = [a.g for a in act]
        try:
            Bf = gauss_inv(J)
        except ZeroDivisionError:
            return None
        dx = [-sum(Bf[i][l] * F[l] for l in range(h)) for i in range(h)]
        x = [a + b for a, b in zip(x, dx)]
        if max(abs(v) for v in dx) < 1e-14: break
    act, idl = comparisons(groups, x, T, 8 / 3, 0.1)
    return x, max(abs(a) for a in act), min(idl)

def certify_ms(groups, cell, seed, verbose=False, info=None):
    """Rigorous test.  For every T in the closed cell there are hazards x in (0,1)^h with every active comparison
    equal to zero and every idle comparison positive.  Brouwer self-map test for x -> x - B F(x,T) on a box,
    with first-order Taylor models in (x,T) and outward-rounded integer arithmetic."""
    h = len(seed)
    Tq = [(a + b) / 2 for a, b in cell]
    theta = [(b - a) / 2 for a, b in cell]
    Tc = [float(t) for t in Tq]
    sol = ms_newton(groups, seed, Tc)
    if sol is None or sol[1] > 1e-9 or sol[2] <= 0 or not all(0 < v < 1 for v in sol[0]): return False
    xf = sol[0]
    xc = [Q(v).limit_denominator(10 ** 12) for v in xf]
    n = h + 4
    vs = [D(v, [1.0 if a == i else 0.0 for a in range(n)]) for i, v in enumerate(xf + Tc)]
    act, idl = comparisons(groups, vs[:h], vs[h:], 8 / 3, 0.1)
    try:
        Bf = gauss_inv([a.g[:h] for a in act])
    except ZeroDivisionError:
        return False
    B = [[Q(v).limit_denominator(10 ** 9) for v in row] for row in Bf]
    base = [sum(abs(sum(Bf[i][l] * act[l].g[h + a] for l in range(h))) * float(theta[a]) for a in range(4)) for i in range(h)]
    M_, d_ = I.of(Q(8, 3)), I.of(Q(1, 10))
    zero, one = I.of(0), I.of(1)
    scale = 1.1
    for attempt in range(7):
        r = [Q(v * scale + 1e-11).limit_denominator(10 ** 12) for v in base]
        if any(not (0 < xc[i] - r[i] and xc[i] + r[i] < 1) for i in range(h)): return False
        TM.rho = [I.of(v) for v in r] + [I.of(t) for t in theta]
        def var(c, a):
            return TM(I.of(c), [one if b == a else zero for b in range(n)], zero)
        X = [var(xc[i], i) for i in range(h)]
        TT = [var(Tq[a], h + a) for a in range(4)]
        try:
            FX, GX = comparisons(groups, X, TT, M_, d_)
        except ZeroDivisionError:
            return False
        ok = True; worst = 0.0
        for i in range(h):
            Y = TM.const(0)
            for l in range(h): Y = Y + FX[l] * I.of(B[i][l])
            tot = max(abs(Y.c.lo), abs(Y.c.hi)) + max(abs(Y.R.lo), abs(Y.R.hi))
            for a in range(n):
                e = (one - Y.g[a]) if a == i else Y.g[a]
                tot += -((-(max(abs(e.lo), abs(e.hi)) * TM.rho[a].hi)) >> P)
            tot += 4 * n                                 # slack for the integer roundings above
            if not tot < TM.rho[i].lo: ok = False
            worst = max(worst, tot / TM.rho[i].lo)
        if ok:
            gmin = min(gq.rng().lo for gq in GX)
            if gmin > 0:
                if info is not None: info.update(centre=[float(v) for v in xc], radii=[float(v) for v in r], margin=gmin / ONE)
                if verbose: print("   certified; max radius %.3g, min idle advantage %.4g" % (max(float(v) for v in r), gmin / ONE))
                return True
            if verbose: print("   idle comparisons not certified: %.4g" % (gmin / ONE))
            return False
        if verbose: print("   attempt", attempt, "scale %.2f worst ratio %.3f" % (scale, worst))
        scale *= 1.5
    return False


BASE_T = [-1.0, -1.0, -0.2, 0.25]
# words found by float search at BASE_T, with float solutions (al, be, sv) there
WORDS = [
    (Word(2, 5, 0, [(0, 3), (3, 2)]), [-0.6092, 1.7459, 0.2243]),
    (Word(3, 5, 1, [(1, 0), (0, 3)]), [-0.5978, 1.7626, 0.2567]),
    (Word(1, 6, 0, [(0, 3), (3, 2), (2, 1)]), [-0.6319, 1.7300, 0.2303]),
    (Word(0, 6, 3, [(3, 2), (2, 1), (1, 0)]), [-0.6372, 1.7134, 0.2421]),
    (Word(3, 6, 2, [(2, 1), (1, 0), (0, 3)]), [-0.6326, 1.7149, 0.3282]),
    (Word(2, 6, 1, [(1, 0), (0, 3), (3, 2)]), [-0.6365, 1.7027, 0.2856]),
    (Word(0, 5, 2, [(2, 1), (1, 0)]), [-0.5905, 1.7623, 0.0663]),
]

def seed_for(widx, Tc):
    """float single-shooting solution at Tc by straight-line continuation from BASE_T"""
    w, x = WORDS[widx]
    dist = max(abs(a - b) for a, b in zip(Tc, BASE_T))
    steps = max(1, int(dist / 0.004) + 1)
    for s in range(steps + 1):
        T = [b + (a - b) * s / steps for a, b in zip(Tc, BASE_T)]
        sol = newton(w, x, T)
        if sol is None or sol[1] > 1e-9 or sol[2] <= 0: return None
        x = sol[0]
    return calendar(w, x, Tc)

def try_cell(cell):
    Tc = [float((a + b) / 2) for a, b in cell]
    for widx in range(len(WORDS)):
        try:
            cs = seed_for(widx, Tc)
        except (AssertionError, ZeroDivisionError, OverflowError):
            cs = None
        if cs is None: continue
        if certify_ms(cs[0], cell, cs[1]): return widx
    return -1

def split(cell):
    i = max(range(4), key=lambda a: cell[a][1] - cell[a][0])
    lo, hi = cell[i]; mid = (lo + hi) / 2
    return [cell[:i] + ((lo, mid),) + cell[i + 1:], cell[:i] + ((mid, hi),) + cell[i + 1:]]


# ---------------------------------------------------------------------------------------------
# The four-date calendar  solo 0, solo 1, solo 2, pair {1,3}.  Players 0 and 2 are never scheduled together,
# so T_1 and T_3 do not occur in any comparison; they are carried as the full intervals [-1, 2/3].
# Certified region: the polygon  P = { 9/25 <= T_2 <= 2/3,  T_0 <= 2/3,  T_2 <= T_0 + 5/6 }  together with the
# strip  { 1/4 <= T_0 <= 2/3,  711/2000 <= T_2 <= 9/25 }.
# ---------------------------------------------------------------------------------------------
P4_WORD = Word(0, 1, 2, [(2, 1), (1, 0)])
P4_FULL = (Q(-1), Q(2, 3))
P4_B_LO, P4_B_HI, P4_A_HI, P4_SLANT = Q(9, 25), Q(2, 3), Q(2, 3), Q(5, 6)
P4_STRIP = ((Q(1, 4), Q(2, 3)), (Q(711, 2000), Q(9, 25)))

def p4_chain(z, be, T0):
    """float backward chain of the four-date word from the edge state (0, 0, al, be) with solo-0 odds z;
    returns (closure residual in be, the T_2 solving the exit equation, al)"""
    Mf = 8 / 3
    q3 = 3 * z / (1 + 4 * z); q1 = 3 * (z - be) / (1 + 4 * z - 3 * be)
    Cc = (1 - q1) * (1 - q3); Dd = q1 * q3
    v1 = Mf * q3; v3 = Mf * q1
    v0 = -1 + Cc + (1 + T0) * Dd
    s0 = (v0 + 3 * v1) / (1 + v1); s3 = (v3 - v1) / (1 + v1)
    al = -s0 / (1 + s0); be2 = (s3 + 3 * s0) / (1 + s0)
    u2 = (al + 3 * z) / (1 + z)
    return be2 - be, (1 - Cc * (1 + u2)) / Dd - 1, al

def p4_closure(z, T0):
    lo, hi = 0.09 * z, z * (1 - 1e-12)
    flo, fhi = p4_chain(z, lo, T0)[0], p4_chain(z, hi, T0)[0]
    if (flo > 0) == (fhi > 0): return None
    for _ in range(60):
        mid = (lo + hi) / 2
        if (p4_chain(z, mid, T0)[0] > 0) == (flo > 0): lo = mid
        else: hi = mid
    return lo

def p4_float_solution(T0, T2):
    """float proposal (al, be, sv) at (T0, T2) by nested bisection"""
    lo, hi = 1.5, 25.0
    for _ in range(60):
        mid = (lo + hi) / 2
        be = p4_closure(mid, T0)
        if be is None: return None
        if p4_chain(mid, be, T0)[1] > T2: lo = mid
        else: hi = mid
    be = p4_closure(lo, T0)
    if be is None: return None
    return [p4_chain(lo, be, T0)[2], be, 1 / (1 + lo)]

def p4_in_scope(cell):
    """does the closed rectangle (T_0 interval, T_2 interval) meet P or the strip?"""
    (a0, a1), (b0, b1) = cell
    (s0, s1), (t0, t1) = P4_STRIP
    if a0 <= s1 and a1 >= s0 and b0 <= t1 and b1 >= t0: return True
    return b0 <= P4_B_HI and b1 >= P4_B_LO and a0 <= P4_A_HI and max(b0, P4_B_LO) <= min(a1, P4_A_HI) + P4_SLANT

def relabel(groups, seed, r):
    """the same calendar and hazards after renaming player i as i + r (dates re-indexed so that date 0 is even)"""
    dates = []; k = 0
    for g in groups:
        dates.append({(i + r) % 4: seed[k + m] for m, i in enumerate(g)}); k += len(g)
    if r % 2: dates = dates[1:] + dates[:1]
    new_groups = tuple(tuple(sorted(dt)) for dt in dates)
    return new_groups, [dt[i] for dt, g in zip(dates, new_groups) for i in g]

P4_ROTATION = 0          # the certified pair is (T_r, T_{r+2}) and the calendar is solo r, solo r+1, solo r+2, pair {r+1, r+3}

def p4_try_cell(cell):
    """lower bound for the idle comparisons if the whole closed rectangle is certified, else None"""
    (a0, a1), (b0, b1) = cell
    r = P4_ROTATION
    T = [float((a0 + a1) / 2), 0.0, float((b0 + b1) / 2), 0.0]
    x0 = p4_float_solution(T[0], T[2])
    if x0 is None: return None
    sol = newton(P4_WORD, x0, T)
    if sol is None or sol[1] > 1e-9 or sol[2] <= 0: return None
    groups, seed = calendar(P4_WORD, sol[0], T)
    assert groups == ((0,), (1,), (2,), (1, 3))
    groups, seed = relabel(groups, seed, r)
    box = [P4_FULL] * 4
    box[r % 4] = (a0, a1); box[(r + 2) % 4] = (b0, b1)
    info = {}
    if certify_ms(groups, box, seed, info=info): return info["margin"]
    return None

def p4_init(r):
    global P4_ROTATION
    P4_ROTATION = r

def p4_split(cell):
    (a0, a1), (b0, b1) = cell
    am, bm = (a0 + a1) / 2, (b0 + b1) / 2
    return [((a0, am), (b0, bm)), ((am, a1), (b0, bm)), ((a0, am), (bm, b1)), ((am, a1), (bm, b1))]

def conference_ready():
    """`replay` needs numpy and a six_comparisons that takes the calendar as `groups`.  At the commit that added this
    file the committed six_comparisons still hard-codes the six-date roster; the parameter is an uncommitted change
    of its author in the shared checkout.  certify_box is the same in both revisions."""
    import inspect
    try:
        from CODEX_CLASS_ATTACK__MATCHED_SPLIT_CONTINUATION import certify_box, six_comparisons
    except ImportError as err:
        print("replay unavailable:", err); return False
    if "groups" not in inspect.signature(six_comparisons).parameters:
        print("replay unavailable: six_comparisons in CODEX_CLASS_ATTACK__MATCHED_SPLIT_CONTINUATION.py does not take "
              "the calendar as `groups` in this revision")
        return False
    return True

def conference_try_cell(cell):
    """the same rectangle tested by the conference's comparison builder and exact polynomial Brouwer verifier
    (CODEX_CLASS_ATTACK__MATCHED_SPLIT_CONTINUATION.py, needs numpy); this file only proposes the hazards"""
    from functools import partial
    from CODEX_CLASS_ATTACK__MATCHED_SPLIT_CONTINUATION import certify_box, six_comparisons
    (a0, a1), (b0, b1) = cell
    T = [float((a0 + a1) / 2), 0.0, float((b0 + b1) / 2), 0.0]
    x0 = p4_float_solution(T[0], T[2])
    if x0 is None: return None
    sol = newton(P4_WORD, x0, T)
    if sol is None or sol[1] > 1e-9 or sol[2] <= 0: return None
    groups, seed = calendar(P4_WORD, sol[0], T)
    assert groups == ((0,), (1,), (2,), (1, 3))
    z = ms_newton(groups, seed, T)[0]
    centre = [(a0 + a1) / 2, Q(-1, 6), (b0 + b1) / 2, Q(-1, 6)]          # T_1, T_3 range over [-1, 2/3]
    theta = [(a1 - a0) / 2, Q(5, 6), (b1 - b0) / 2, Q(5, 6)]
    return 1.0 if certify_box(z, centre, theta, comparisons=partial(six_comparisons, groups=groups)) else None

def conference_box_cell(cell):
    """a four-dimensional cell tested by the conference's verifier with the eight-date calendar WORDS[0]"""
    from functools import partial
    from CODEX_CLASS_ATTACK__MATCHED_SPLIT_CONTINUATION import certify_box, six_comparisons
    Tc = [float((a + b) / 2) for a, b in cell]
    try:
        cs = seed_for(0, Tc)
    except (AssertionError, ZeroDivisionError, OverflowError):
        return False
    if cs is None: return False
    groups, seed = cs
    sol = ms_newton(groups, seed, Tc)
    if sol is None: return False
    return bool(certify_box(sol[0], [(a + b) / 2 for a, b in cell], [(b - a) / 2 for a, b in cell],
                            comparisons=partial(six_comparisons, groups=groups)))

def conference_box(procs):
    box = [(Q(-1), Q(-49, 50)), (Q(-1), Q(-49, 50)), (Q(-9, 40), Q(-7, 40)), (Q(9, 40), Q(11, 40))]
    step = Q(1, 250)
    axes = []
    for lo, hi in box:
        n = int(-(-(hi - lo) // step))
        axes.append([(lo + (hi - lo) * k / n, lo + (hi - lo) * (k + 1) / n) for k in range(n)])
    cells = [tuple(c) for c in itertools.product(*axes)]
    accepted = 0
    with Pool(procs) as pool:
        for depth in range(6):
            res = pool.map(conference_box_cell, cells, chunksize=16)
            accepted += sum(1 for got in res if got)
            cells = [ch for c, got in zip(cells, res) if not got for ch in split(c)]
            if not cells: break
        else:
            print("INCOMPLETE: %d cells remain" % len(cells)); return False
    print("conference verifier: box %s with the calendar %s is accepted on %d closed cells"
          % ([(str(a), str(b)) for a, b in box], WORDS[0][0].roster(), accepted))
    return True

def polygon(procs, r=0, try_cell=None):
    conference = try_cell is not None
    try_cell = try_cell or p4_try_cell
    p4_init(r)
    na, nb = 57, 23
    a_lo = P4_B_LO - P4_SLANT                    # leftmost point of P
    As = [a_lo + (P4_A_HI - a_lo) * k / na for k in range(na + 1)]
    Bs = [P4_B_LO + (P4_B_HI - P4_B_LO) * k / nb for k in range(nb + 1)]
    cells = [((As[i], As[i + 1]), (Bs[j], Bs[j + 1])) for i in range(na) for j in range(nb)]
    (s0, s1), strip_b = P4_STRIP
    cells += [((s0 + (s1 - s0) * k / 40, s0 + (s1 - s0) * (k + 1) / 40), strip_b) for k in range(40)]
    cells = [c for c in cells if p4_in_scope(c)]
    t0 = time.time(); total = 0; margin = None
    with Pool(procs, initializer=p4_init, initargs=(r,)) as pool:
        for depth in range(9):
            res = pool.map(try_cell, cells, chunksize=8)
            rem = [c for c, got in zip(cells, res) if got is None]
            for got in res:
                if got is not None:
                    total += 1; margin = got if margin is None else min(margin, got)
            print("depth %d: %d rectangles tried, %d not certified (%.0fs)" % (depth, len(cells), len(rem), time.time() - t0), flush=True)
            if not rem: break
            cells = [ch for c in rem for ch in p4_split(c) if p4_in_scope(ch)]
        else:
            print("INCOMPLETE: %d rectangles remain" % len(rem)); return False
    if conference:
        print("conference verifier: the trapezoid and strip for the calendar solo 0, solo 1, solo 2, pair {1,3} are "
              "accepted on %d closed rectangles" % total)
        return True
    names = (r % 4, (r + 2) % 4, (r + 1) % 4, (r + 3) % 4)
    print("calendar solo %d, solo %d, solo %d, pair {%d,%d}" % (r % 4, (r + 1) % 4, (r + 2) % 4, min(names[2:]), max(names[2:])))
    print("P = {9/25 <= T_%d <= 2/3, T_%d <= 2/3, T_%d <= T_%d + 5/6} and the strip {1/4 <= T_%d <= 2/3, "
          "711/2000 <= T_%d <= 9/25},\nwith T_%d and T_%d in [-1, 2/3]: certified by %d closed rectangles; "
          "smallest lower bound for an idle comparison %.6f"
          % (names[1], names[0], names[1], names[0], names[0], names[1], names[2], names[3], total, margin))
    return True


def direct_table(T, rnd, saturate, scale=5.0):
    """a complete centred reward table of the family: caps attained (saturate) or lowered at random; free entries random"""
    Z = [dict() for _ in range(4)]
    for i in range(4):
        m, s, p = (i + 2) % 4, (i + 1) % 4, (i - 1) % 4
        low = (lambda: 0.0) if saturate else (lambda: rnd.uniform(0, scale))
        spec = {frozenset([i]): 0.0, frozenset([m]): 3.0, frozenset([s]): -1.0, frozenset([p]): -1.0,
                frozenset([i, m]): 8 / 3, frozenset([i, s]): -1 + 0.1 - low(), frozenset([i, p]): -1 - 0.1 - low(),
                frozenset([s, p]): T[i], frozenset([i, s, p]): T[i] - low()}
        for mask in range(1, 16):
            S = frozenset(k for k in range(4) if mask >> k & 1)
            Z[i][S] = spec[S] if S in spec else rnd.uniform(-scale, scale)
    return Z

def direct_check(groups, x, Z, cycles=400):
    """float: largest |wait - quit| over scheduled players and smallest wait - quit over idle players,
    computed by enumerating the quitting coalition at every date of the cyclic profile"""
    n = len(groups)
    q = [[0.0] * 4 for _ in groups]; k = 0
    for t, g in enumerate(groups):
        for i in g: q[t][i] = x[k]; k += 1
    def one_date(t, cont, force=None):
        out = [0.0] * 4
        for mask in range(16):
            pr = 1.0
            for i in range(4):
                hz = q[t][i]
                if force is not None and force[0] == i: hz = force[1]
                pr *= hz if mask >> i & 1 else 1 - hz
            if pr == 0.0: continue
            if mask == 0:
                for i in range(4): out[i] += pr * cont[i]
            else:
                S = frozenset(k for k in range(4) if mask >> k & 1)
                for i in range(4): out[i] += pr * Z[i][S]
        return out
    v = [0.0] * 4
    for c in range(cycles):
        for t in range(n - 1, -1, -1): v = one_date(t, v)
    worst_active, worst_idle = 0.0, float("inf")
    cont = v
    for t in range(n - 1, -1, -1):
        for i in range(4):
            gap = one_date(t, cont, (i, 0.0))[i] - one_date(t, cont, (i, 1.0))[i]
            if i in groups[t]: worst_active = max(worst_active, abs(gap))
            else: worst_idle = min(worst_idle, gap)
        cont = one_date(t, cont)
    return worst_active, worst_idle

def direct():
    rnd = random.Random(5)
    cases = [([0.2, -0.9, 0.5, -0.3], P4_WORD, p4_float_solution(0.2, 0.5))] + [(BASE_T, w, x) for w, x in WORDS]
    for T, w, x0 in cases:
        sol = newton(w, x0, T)
        groups, seed = calendar(w, sol[0], T)
        x = ms_newton(groups, seed, T)[0]
        res = [direct_check(groups, x, direct_table(T, rnd, trial % 2 == 0)) for trial in range(6)]
        print("%s T=%s\n   largest |wait-quit| of a scheduled player %.1e; smallest wait-quit of an idle player %.5f "
              "(six random complete tables)" % (groups, T, max(r[0] for r in res), min(r[1] for r in res)))


SEAM_SLABS = (("-17/20", "-4/5", "7/20", "9/25"), ("-4/5", "-1/2", "7/20", "9/25"), ("-1/2", "0", "7/20", "9/25"),
              ("0", "1/5", "7/20", "9/25"), ("1/5", "1/4", "7/20", "9/25"), ("1/4", "1/3", "7/20", "711/2000"))

def seam():
    """the conference's four-date slab checker (FIN4_W9_SPLIT_OBSERVER_SLAB.py, calendar pair, solo, pair, solo) on
    rectangles (A0, A1, B0, B1) of the two solo observers' receipts that reach the region of the three-solo calendar"""
    try:
        import FIN4_W9_SPLIT_OBSERVER_SLAB as slab
    except ImportError as err:
        print("seam unavailable:", err); return False
    for box in SEAM_SLABS:
        print("slab checker:", box, slab.cover(tuple(map(Q, box))), "verified cells", flush=True)
    return True


def splitline():
    """consistency with reviewed work: six joint dates B,A,B,A,B,A, solo 3, solo 0 near (-1, -1, t, t)"""
    w = Word(3, 6, 0, [(0, 3)])
    x = [-0.11574, 1.49807, 0.32468]                     # float solution at t = 0
    ok_all = True
    for t in (Q(0), Q(1, 10), Q(1, 5)):
        T = [-1.0, -1.0, float(t), float(t)]
        sol = newton(w, x, T)
        if sol is None or sol[1] > 1e-9 or sol[2] <= 0:
            print("t = %s: no float proposal" % t); ok_all = False; continue
        x = sol[0]
        groups, seed = calendar(w, x, T)
        e = Q(1, 2000); info = {}
        ok = certify_ms(groups, [(v - e, v + e) for v in (Q(-1), Q(-1), t, t)], seed, info=info)
        ok_all &= ok
        print("t = %s: calendar %s, cell of radius 1/2000 certified: %s, idle comparisons at least %.5f"
              % (t, groups, ok, info.get("margin", float("nan"))))
    return ok_all


SLABS = [(-0.85, -0.8, 0.33, 0.35), (-0.8, -0.75, 0.25, 0.35), (-0.75, -0.7, 0.15, 0.35), (-0.7, -0.65, 0.05, 0.35),
         (-0.65, -0.6, -0.1, 0.35), (-0.6, -0.573, -0.32, 0.35), (-0.573, -0.5, -0.573, 0.35), (-0.5, 1 / 3, 1 / 3, 0.35)]

def recorded(T):
    """volume-carrying sufficient regions recorded in CODEX_ROOT__BOUNDED_MATCHED_PAIR_CUBE.md and
    GLOBAL_FIN4_ATTACK__FOUR_DATES_FOR_SPLIT_MATCHED_OBSERVERS.md, as read by the author of this file"""
    pairs = ((T[0], T[2]), (T[1], T[3]))
    means = [(x + y) / 2 for x, y in pairs]
    if means[0] <= -2 / 3 and means[1] <= -2 / 3: return True                  # both pair means low
    if min(T) >= -0.5: return True                                             # middle cube
    if max(pairs[0]) >= 1 / 3 and max(pairs[1]) >= 1 / 3: return True          # a high observer in each pair
    for x, y in pairs:                                                         # one-pair regions, either order
        if -0.573 <= min(x, y) and max(x, y) <= 1 / 3: return True
        for a0, a1, b0, b1 in SLABS:
            if (a0 <= x <= a1 and b0 <= y <= b1) or (a0 <= y <= a1 and b0 <= x <= b1): return True
    if max(T) <= -1 / 3 and all(abs(x - y) <= 2 / 3 for x, y in pairs):         # compensated means
        for g in (0, 1):
            e = means[g] + 2 / 3
            if 0 <= e <= 0.1 and means[1 - g] <= -2 / 3 - 1.6 * e: return True
    return False

def in_trapezoid(a, b):
    """the region of the three-solo calendar: trapezoid and strip"""
    return (0.36 <= b <= 2 / 3 and a <= 2 / 3 and b <= a + 5 / 6) or (0.25 <= a <= 2 / 3 and 0.3555 <= b <= 0.36)

def in_seam(a, b):
    return any(float(Q(a0)) <= a <= float(Q(a1)) and float(Q(b0)) <= b <= float(Q(b1)) for a0, a1, b0, b1 in SEAM_SLABS)

def volume(n=1000000, seed=0):
    rnd = random.Random(seed)
    old = new = gain = left = 0
    kinds = [0, 0, 0]
    for _ in range(n):
        T = [rnd.uniform(-1, 2 / 3) for _ in range(4)]
        o = recorded(T)
        w = any(in_trapezoid(T[j], T[(j + 2) % 4]) or in_seam(T[j], T[(j + 2) % 4]) for j in range(4))
        old += o; new += w; gain += (w and not o)
        if not (o or w):
            left += 1
            kinds[(max(T[0], T[2]) >= 0.36) + (max(T[1], T[3]) >= 0.36)] += 1
    f = lambda k: k / n
    print("uniform sample of %d points of the cube [-1, 2/3]^4, seed %d" % (n, seed))
    print("recorded regions %.4f; three-solo region or seam rectangles for some pair %.4f; newly covered %.4f "
          "(%.3f of the complement of the recorded regions); outside both %.4f"
          % (f(old), f(new), f(gain), gain / (n - old), f(left)))
    print("outside both, by number of pairs whose larger receipt is at least 9/25: none %.3f, one %.3f, two %.3f"
          % tuple(k / max(left, 1) for k in kinds))


def selftest(samples=400):
    """Exact rational sampling of the comparison functions against their Taylor-model enclosures."""
    random.seed(1)
    cs = seed_for(6, BASE_T)
    groups, seed = cs
    h = len(seed); n = h + 4
    xc = [Q(v).limit_denominator(10 ** 12) for v in seed]
    Tq = [Q(-1), Q(-1), Q(-1, 5), Q(1, 4)]
    rad = [Q(1, 200)] * h + [Q(1, 500)] * 4
    TM.rho = [I.of(v) for v in rad]
    zero, one = I.of(0), I.of(1)
    var = lambda c, a: TM(I.of(c), [one if b == a else zero for b in range(n)], zero)
    FX, GX = comparisons(groups, [var(xc[i], i) for i in range(h)], [var(Tq[a], h + a) for a in range(4)],
                         I.of(Q(8, 3)), I.of(Q(1, 10)))
    bad = 0
    for trial in range(samples):
        hv = [Q(random.randint(-1000, 1000), 1000) * r for r in rad]
        if trial < samples // 10: hv = [random.choice([-1, 1]) * r for r in rad]
        pt = [c + dv for c, dv in zip(xc + Tq, hv)]
        act, idl = comparisons(groups, pt[:h], pt[h:], Q(8, 3), Q(1, 10))
        for tm, val in zip(FX + GX, act + idl):
            lo = Q(tm.c.lo, ONE) + Q(tm.R.lo, ONE); hi = Q(tm.c.hi, ONE) + Q(tm.R.hi, ONE)
            for g, dv in zip(tm.g, hv):
                a, b = Q(g.lo, ONE) * dv, Q(g.hi, ONE) * dv
                lo += min(a, b); hi += max(a, b)
            if not (lo <= val <= hi): bad += 1
    print("selftest: %d exact samples of %d comparison functions, %d enclosure violations" % (samples, len(FX + GX), bad))
    return bad == 0


def point():
    """The named test point T = (-1, -1, -1/5, 1/4): every listed calendar, exact point and the cell of radius 1/1000."""
    Tq = [Q(-1), Q(-1), Q(-1, 5), Q(1, 4)]
    for widx, (w, x) in enumerate(WORDS):
        groups, seed = seed_for(widx, BASE_T)
        info = {}
        exact = certify_ms(groups, [(t, t) for t in Tq], seed, info=info)
        cell = certify_ms(groups, [(t - Q(1, 1000), t + Q(1, 1000)) for t in Tq], seed)
        print("%s\n   calendar %s\n   hazards %s\n   exact point: %s (min idle comparison %.5f); cell of radius 1/1000: %s"
              % (w, groups, ["%.5f" % v for v in info.get("centre", seed)], exact, info.get("margin", float("nan")), cell))


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "point"
    if mode == "point":
        point()
    elif mode == "selftest":
        sys.exit(0 if selftest() else 1)
    elif mode == "direct":
        direct()
    elif mode == "seam":
        sys.exit(0 if seam() else 1)
    elif mode == "splitline":
        sys.exit(0 if splitline() else 1)
    elif mode == "volume":
        volume()
    elif mode == "polygon":
        procs = int(sys.argv[2]) if len(sys.argv) > 2 else 2
        sys.exit(0 if all([polygon(procs, r) for r in range(4)]) else 1)
    elif mode == "replay":
        if not conference_ready(): sys.exit(2)
        procs = int(sys.argv[2]) if len(sys.argv) > 2 else 2
        sys.exit(0 if all([polygon(procs, 0, conference_try_cell), conference_box(procs)]) else 1)
    elif mode == "box":
        box = [(Q(sys.argv[2 + 2 * a]), Q(sys.argv[3 + 2 * a])) for a in range(4)]
        step = Q(sys.argv[10]); procs = int(sys.argv[11]) if len(sys.argv) > 11 else 4
        axes = []
        for lo, hi in box:
            n = max(1, -(-(hi - lo) // step))
            axes.append([(lo + (hi - lo) * k / n, lo + (hi - lo) * (k + 1) / n) for k in range(int(n))])
        cells = [tuple(c) for c in itertools.product(*axes)]
        t0 = time.time(); counts = {}; accepted = 0
        with Pool(procs) as pool:
            for depth in range(6):
                res = pool.map(try_cell, cells, chunksize=4)
                rem = []
                for c, r in zip(cells, res):
                    if r < 0: rem.append(c)
                    else: counts[r] = counts.get(r, 0) + 1; accepted += 1
                print("depth %d: %d cells, %d not certified  (%.0fs)" % (depth, len(cells), len(rem), time.time() - t0), flush=True)
                if not rem: break
                cells = [ch for c in rem for ch in split(c)]
            else:
                print("INCOMPLETE: %d cells remain" % len(rem)); sys.exit(1)
        print("box", [(str(a), str(b)) for a, b in box], "certified with", accepted, "closed cells; per calendar:",
              {repr(WORDS[k][0]): v for k, v in sorted(counts.items())})
