"""Rational interval certificates for the actual joining ray in word 197577.

Run OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_UNGAUGED_197577_CONTINUATION.py.
NumPy proposes centers, inverses and radii. Every acceptance test uses directed
integer interval arithmetic. The proof and parameter order are in the 197577 note.
"""

from collections import defaultdict
from fractions import Fraction
from functools import partial
import math

import numpy as np

from FIN4_JOINING_TREE_CENSUS import cube
from FIN4_SINGLETON_SIGN_CLASSES import EDGES, WITNESSES
from FIN4_THREE_RATIO_SURE_OBSTRUCTIONS import differences


# Each endpoint integer represents its value divided by UNIT.
UNIT = 1 << 48
ZERO = (0, 0)
ONE = (UNIT, UNIT)
PLAYERS = (0, 1, 2, 3)
CHILDREN = (1, 2, 3)
UPPER_S = Fraction(3, 20)
UPPER_T = Fraction(49, 50)
MAGNITUDES = [10, 4, 20, 10, 20, 4, 2, 2, 1, 1, 1, 10, 1, 100, 1, 1, 1, 1,
              1, 100, 1, 10, 1, 1, 10, 10, 10, 10]
INCREMENTS = differences(197577, cube(4), MAGNITUDES)
SINGLETONS = dict(zip(EDGES, WITNESSES[8]))


def exact(value):
    return value, value


def enclose(value):
    scaled = Fraction(value) * UNIT
    return math.floor(scaled), math.ceil(scaled)


def midpoint(box):
    return (box[0] + box[1]) // 2


def magnitude(box):
    return max(-box[0], box[1])


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def subtract(a, b):
    return a[0] - b[1], a[1] - b[0]


def scale(a, integer):
    if integer >= 0:
        return a[0]*integer, a[1]*integer
    return a[1]*integer, a[0]*integer


def multiply(a, b):
    if a == ZERO or b == ZERO:
        return ZERO
    products = (a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1])
    return min(products) // UNIT, -((-max(products)) // UNIT)


def dot(coefficients, values):
    result = ZERO
    for coefficient, value in zip(coefficients, values):
        result = add(result, multiply(exact(coefficient), value))
    return result


def field(z, s):
    """F = Gz - (sum odds)(sum joining increments), scaled at z=K odds.

    A coalition T contributes s^(|T|-1) times its coordinate product. Compute
    the five derivatives in physical label order followed by the s derivative.
    """
    terms = {0: (ONE, [ZERO]*5)}
    for j in PLAYERS:
        for coalition, (value, gradient) in list(terms.items()):
            product = multiply(value, z[j])
            derivative = [multiply(entry, z[j]) for entry in gradient]
            derivative[j] = value
            if coalition:
                derivative = [multiply(entry, s) for entry in derivative]
                derivative[4] = add(derivative[4], product)
                product = multiply(product, s)
            terms[coalition | (1 << j)] = product, derivative

    residuals, jacobian = [], []
    for i in PLAYERS:
        singleton = ZERO
        d_singleton = [exact(UNIT*SINGLETONS.get((i, j), 0)) for j in PLAYERS] + [ZERO]
        for j in PLAYERS:
            singleton = add(singleton, scale(z[j], SINGLETONS.get((i, j), 0)))
        odds = joining = ZERO
        d_odds, d_joining = [ZERO]*5, [ZERO]*5
        for coalition, (value, gradient) in terms.items():
            if coalition == 0 or coalition & (1 << i):
                continue
            coefficient = INCREMENTS[1 << i][coalition]
            odds = add(odds, value)
            joining = add(joining, scale(value, coefficient))
            d_odds = [add(a, b) for a, b in zip(d_odds, gradient)]
            d_joining = [add(a, scale(b, coefficient)) for a, b in zip(d_joining, gradient)]
        residuals.append(subtract(singleton, multiply(odds, joining)))
        jacobian.append([subtract(g, add(multiply(a, joining), multiply(odds, b)))
                         for g, a, b in zip(d_singleton, d_odds, d_joining)])
    return residuals, jacobian


def curve_field(state, s, fixed):
    """The fixed child has u=1 and its state slot is t. Differentiate F(t*u,s)/t."""
    t = state[fixed]
    u = list(state)
    u[fixed] = ONE
    w = multiply(t, s)
    base, base_jac = field(u, w)
    residuals, jacobian = [], []
    for i in PLAYERS:
        linear = ZERO
        for j in PLAYERS:
            linear = add(linear, scale(u[j], SINGLETONS.get((i, j), 0)))
        residuals.append(add(multiply(subtract(ONE, t), linear), multiply(t, base[i])))
        row = [add(scale(subtract(ONE, t), SINGLETONS.get((i, j), 0)),
                   multiply(t, base_jac[i][j])) for j in PLAYERS]
        row[fixed] = add(subtract(base[i], linear), multiply(w, base_jac[i][4]))
        row.append(multiply(multiply(t, t), base_jac[i][4]))
        jacobian.append(row)
    return residuals, jacobian


def floating_values(state, fixed):
    """Approximate child residuals used solely to propose Newton boxes."""
    if fixed is None:
        z, s = state[:4], state[4]
    else:
        t = state[fixed]
        z = state[:4].copy()
        z[fixed] = 1.
        s = state[4]*t
    terms = [1.] * 16
    for coalition in range(1, 16):
        donor = coalition & -coalition
        remaining = coalition ^ donor
        terms[coalition] = z[donor.bit_length()-1]*terms[remaining]*(s if remaining else 1.)
    values = []
    for i in CHILDREN:
        linear = sum(SINGLETONS.get((i, j), 0)*z[j] for j in PLAYERS)
        row = INCREMENTS[1 << i]
        odds = sum(terms[k] for k in row if k)
        offer = sum(value*terms[k] for k, value in row.items() if k)
        values.append(linear - (1. if fixed is None else t)*odds*offer)
    return np.asarray(values)


def propose(evaluate, unknowns, state):
    """Floating Newton steps propose a dyadic center and inverse; these are untrusted."""
    point = np.asarray(state, dtype=float).copy()
    fixed = None if evaluate is field else evaluate.keywords['fixed']
    # Complex-step differentiation here affects proposals only. Every value and
    # derivative used in verified() is recomputed with integer intervals.
    perturbations = 1e-20j*np.eye(5)
    for _ in range(25):
        residual = floating_values(point, fixed)
        derivative = np.asarray([floating_values(point+e, fixed).imag/1e-20
                                 for e in perturbations]).T
        try:
            inverse = np.linalg.inv(derivative[:, unknowns])
        except np.linalg.LinAlgError:
            break
        if max(abs(residual)) < 1e-11:
            center = [round(v*UNIT) for v in point]
            preconditioner = [[round(v*UNIT) for v in row] for row in inverse]
            return center, preconditioner, np.abs(inverse @ derivative)
        point[list(unknowns)] -= inverse @ residual
    return None


def verified(evaluate, unknowns, center, preconditioner, radii, parameters, boundary=None):
    """A strict contraction into the box for every parameter in its rectangle."""
    box = [exact(v) for v in center]
    for j, radius in zip(unknowns, radii):
        box[j] = center[j] - radius, center[j] + radius
    for j, interval in parameters.items():
        box[j] = interval
    middle = [exact(midpoint(interval)) for interval in box]
    at_center, _ = evaluate(middle[:4], middle[4])
    residuals, jacobian = evaluate(box[:4], box[4])
    if boundary is not None and not boundary(box, residuals):
        return False

    for k, coefficients in enumerate(preconditioner):
        error = magnitude(dot(coefficients, [at_center[i] for i in CHILDREN]))*UNIT
        for index, j in enumerate(unknowns):
            term = dot(coefficients, [jacobian[i][j] for i in CHILDREN])
            error += radii[index]*magnitude(subtract(ONE if k == index else ZERO, term))
        for j, interval in parameters.items():
            width = (interval[1] - interval[0] + 1) // 2
            error += width*magnitude(dot(coefficients, [jacobian[i][j] for i in CHILDREN]))
        if error >= radii[k]*UNIT:
            return False
    return True


def triple_interval():
    lower, upper = UPPER_S, Fraction(100, 651)
    pending = [(lower, upper, np.array([.0092, .9604, .7779]), np.array([.00248, .9893, .9417]))]
    accepted = 0

    def quiet_guard(box, residuals):
        if min(box[j][0] for j in CHILDREN) <= 0:
            return False
        product = multiply(box[1], multiply(box[2], box[3]))
        worst_penalty = scale(multiply(box[4], product), 179)
        return subtract(residuals[0], worst_penalty)[0] > 0

    while pending:
        a, b, left, right = pending.pop()
        middle = (a+b)/2
        proposal = propose(field, CHILDREN, [0, *((left+right)/2), float(middle)])
        if proposal is None:
            raise RuntimeError('No Newton proposal for triple')
        center, inverse, slopes = proposal
        params = {4: (enclose(a)[0], enclose(b)[1])}
        for safety in (1.8, 3.0):
            radii = [max(10000, math.ceil((slope+.025)*float(b-a)/2*safety*UNIT))
                     for slope in slopes[:, 4]]
            if verified(field, CHILDREN, center, inverse, radii, params, quiet_guard):
                accepted += 1
                break
        else:
            assert b-a > Fraction(1, 10**12)
            z = np.asarray(center[1:4])/UNIT
            pending.extend(((middle, b, z, right), (a, middle, left, z)))
    print('Strict three-player interval boxes:', accepted, flush=True)


def curve_seed(s, t, fixed):
    denominator = max(t, .005)
    if fixed == 3:
        if s >= 1.5 and t > 0:
            physical = s*t
            return [min(.8, .01*(1+1/t)/physical), min(.8, .045*(1/t-1)/physical),
                    .01/(1+physical), t, s]
        if s > .15361:
            distance = s-.15
            tip = 1/(1+8*distance+23*distance*distance)
            return [min(1., .022/denominator), min(1., .022*(1-1.24*t)/denominator),
                    (1-t)*1.3 + t*tip, t, s]
        return [min(1., .021*(.965-t)/(.8*denominator)),
                min(1., .02*(1-.9*t)/denominator),
                min(1.7, 1.3+.1*t-.44*t*t), t, s]
    return [min(1., .022*(.96-t)/(.81*denominator)), min(1., .022/denominator), t,
            min(1., (.13+(t-.15)*(.25+.58*(s/.15)**3))/denominator), s]


def curve_surface(fixed, lower_s, upper_s, upper_t, allow_child_quiet=False):
    evaluate = partial(curve_field, fixed=fixed)
    unknowns = tuple(j for j in PLAYERS if j != fixed)
    # Adjacencies in t suffice: the equilibrium sought may depend on s.
    pending = [(lower_s, upper_s, Fraction(0), upper_t)]
    left_edges, right_edges = defaultdict(list), defaultdict(list)
    cells = 0
    while pending:
        a, b, left, right = pending.pop()
        s, t = (a+b)/2, (left+right)/2
        proposal = propose(evaluate, unknowns, curve_seed(float(s), float(t), fixed))

        def signs(box, _):
            if allow_child_quiet == 'oval':
                if box[0][0] <= 0 or (left == 0 and min(box[1][0], box[2][0]) <= 0):
                    return False
                if right == upper_t and box[1][1] >= 0:
                    return False
                if box[1][0] <= 0 <= box[1][1] and box[2][0] <= 0:
                    return False
                if box[2][0] <= 0 <= box[2][1]:
                    physical = multiply(box[3], box[4])
                    if multiply(physical, box[0])[1] >= enclose(Fraction(3, 5))[0]:
                        return False
                    if multiply(physical, box[1])[1] >= 10*UNIT:
                        return False
                return True
            if allow_child_quiet:
                return (box[2][0] > 0 and (left != 0 or min(box[0][0], box[1][0]) > 0)
                        and (right != upper_t or box[1][1] < 0))
            return (all(box[j][0] > 0 for j in CHILDREN if j != fixed) and
                    (left != 0 or box[0][0] > 0) and (right != upper_t or box[0][1] < 0))

        if proposal is not None:
            center, inverse, slopes = proposal
            half_width = ((slopes[:, fixed]+.004)*float(right-left)/2 +
                          (slopes[:, 4]+.01/max(1.,float(a)**2))*float(b-a)/2)
            for safety in (1.8, 3.0):
                radii = [max(10000, math.ceil(safety*w*UNIT)) for w in half_width]
                if verified(evaluate, unknowns, center, inverse, radii,
                            {fixed: (enclose(left)[0], enclose(right)[1]),
                             4: (enclose(a)[0], enclose(b)[1])}, signs):
                    box = [(center[j]-r, center[j]+r) for j, r in zip(unknowns, radii)]
                    left_edges[left].append((a, b, box))
                    right_edges[right].append((a, b, box))
                    cells += 1
                    break
            else:
                radii = None
            if radii is not None:
                continue
        assert min(b-a, right-left) > Fraction(1, 10**8)
        # Near the tangent the s dependence is quadratic in t. Splitting t
        # first avoids refining the nearly constant parameter direction.
        if 4*max(t*t, Fraction(1, 100000))*(b-a) > max(1, a*a)*(right-left):
            pending.extend(((a, s, left, right), (s, b, left, right)))
        else:
            pending.extend(((a, b, left, t), (a, b, t, right)))
    print('Strict continuation rectangles:', cells, flush=True)

    links = 0
    for t in sorted(left_edges.keys() & right_edges.keys()):
        for a, b, box_a in left_edges[t]:
            for c, d, box_b in right_edges[t]:
                low, high = max(a, c), min(b, d)
                if low >= high:
                    continue
                s = (low+high)/2
                overlap = [(max(u[0], v[0]), min(u[1], v[1])) for u, v in zip(box_a, box_b)]
                initial = [midpoint(u)/UNIT for u in overlap]
                seed = [float(t)]*4 + [float(s)]
                for j, value in zip(unknowns, initial):
                    seed[j] = value
                result = propose(evaluate, unknowns, seed)
                assert result is not None
                center, inverse, _ = result
                radii = [1000000]*3
                assert all(lo < center[j]-r and center[j]+r < hi
                           for (lo, hi), j, r in zip(overlap, unknowns, radii))
                assert verified(evaluate, unknowns, center, inverse, radii,
                                {fixed: enclose(t), 4: enclose(s)})
                links += 1
    print('Common-root edge certificates:', links, flush=True)


def positive_quotient(numerator, denominator):
    """Outward-rounded quotient by a strictly positive interval."""
    assert denominator[0] > 0
    values = [Fraction(UNIT*a, b) for a in numerator for b in denominator]
    return math.floor(min(values)), math.ceil(max(values))


def square_root(box):
    assert box[0] >= 0
    lo = math.isqrt(box[0]*UNIT)
    hi = math.isqrt(box[1]*UNIT)
    return lo, hi if hi*hi == box[1]*UNIT else hi+1


def quiet_derivative(t, s):
    """Derivative in t=z2 of F1(z0,0,t,z3;s) on F2=F3=0."""
    st = multiply(s, t)
    one_minus = subtract(ONE, t)
    product = multiply(t, one_minus)
    b = add(scale(ONE, 2), multiply(t, add(scale(ONE, 21), scale(st, 2))))
    c = multiply(add(ONE, st), add(scale(ONE, 20), st))
    discr = add(multiply(b, b), scale(multiply(c, product), 4))
    u = positive_quotient(scale(product, 2), add(b, square_root(discr)))
    a = add(ONE, multiply(s, u))
    n = subtract(ONE, scale(multiply(u, a), 5))
    if n[0] <= 0 or scale(u, 4)[1] >= UNIT:
        return False
    aa = multiply(a, a)
    discr = add(multiply(n, n), scale(multiply(aa, multiply(u, subtract(ONE, scale(u, 4)))), 4))
    v = positive_quotient(add(n, square_root(discr)), scale(aa, 2))
    _, jac = field([u, ZERO, t, v], s)
    if jac[3][0][0] <= 0 or jac[2][3][0] <= 0:
        return False
    du = positive_quotient(scale(jac[3][2], -1), jac[3][0])
    dv = positive_quotient(scale(multiply(jac[2][0], du), -1), jac[2][3])
    derivative = add(jac[1][2], add(multiply(jac[1][0], du), multiply(jac[1][3], dv)))
    return derivative[0] > 0


def quiet_continuation(lower_s, upper_s):
    pending = [(lower_s, upper_s, Fraction(0), Fraction(1))]
    accepted = 0
    while pending:
        a, b, left, right = pending.pop()
        if quiet_derivative((enclose(left)[0], enclose(right)[1]), (enclose(a)[0], enclose(b)[1])):
            accepted += 1
            continue
        assert min(b-a, right-left) > Fraction(1, 10**8)
        if b-a > max(1, a)*(right-left):
            mid = (a+b)/2
            pending.extend(((a, mid, left, right), (mid, b, left, right)))
        else:
            mid = (left+right)/2
            pending.extend(((a, b, left, mid), (a, b, mid, right)))
    print('Quiet-child monotonicity rectangles:', accepted, flush=True)


if __name__ == '__main__':
    endpoint = Fraction(651, 100)
    assert -3*endpoint**2 + 18*endpoint + 10 == Fraction(397, 10000)
    triple_interval()
    curve_surface(2, Fraction(0), UPPER_S, UPPER_T)
    curve_surface(3, UPPER_S, Fraction(100, 651), Fraction(193, 200))
    curve_surface(3, Fraction(100, 651), Fraction(299, 500), Fraction(41, 40), True)
    curve_surface(3, Fraction(299, 500), Fraction(3, 2), Fraction(41, 40), True)
    curve_surface(3, Fraction(3, 2), Fraction(5), Fraction(41, 40), True)
    curve_surface(3, Fraction(5), Fraction(40), Fraction(41, 40), 'oval')
    quiet_continuation(Fraction(100, 651), Fraction(299, 500))
    quiet_continuation(Fraction(299, 500), Fraction(40))
