"""Exact univariate owner comparison at a fully mixed +/-1 three-rival response.

Used by FIN4_EQUAL_MAGNITUDE_SURE_OPENINGS.py. Coefficients are in ascending
order. Each minority row prescribes a product of the two favored-action
probabilities exactly equal to one half.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd, lcm


def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return tuple(p)


def primitive(p):
    den = lcm(*(c.denominator for c in p))
    v = [int(c * den) for c in p]
    g = gcd(*v)
    return trim([n // g for n in v]) if g else ()


def evaluate(p, x):
    value = 0
    for c in reversed(p):
        value = value*x+c
    return value


def multiply(p, q):
    result = [0]*(len(p)+len(q))
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            result[i+j] += a*b
    return trim(result)


def subtract(p, q):
    result = [0]*max(len(p), len(q))
    for j, x in enumerate(p):
        result[j] += x
    for j, x in enumerate(q):
        result[j] -= x
    return trim(result)


def divide(p, q):
    rem = list(p)
    quotient = [0]*max(0, len(p)-len(q)+1)
    while rem and len(rem) >= len(q):
        k = len(rem)-len(q)
        factor = Fraction(rem[-1], q[-1])
        quotient[k] = factor
        for j, x in enumerate(q):
            rem[k+j] -= factor*x
        rem = list(trim(rem))
    return trim(quotient), tuple(rem)


def poly_gcd(p, q):
    while q:
        p, q = q, divide(p, q)[1]
    p = primitive(p)
    return tuple(-x for x in p) if p and p[-1] < 0 else p


def derivative(p):
    return trim([j*p[j] for j in range(1, len(p))])


@lru_cache(None)
def has_open_root(p):
    if not p:
        return True
    for x in (1, 2):
        while p and not evaluate(p, x):
            p = divide(p, (-x, 1))[0]
    if len(p) < 2:
        return False
    sturm = [p, derivative(p)]
    while True:
        rem = divide(sturm[-2], sturm[-1])[1]
        if not rem:
            break
        sturm.append(primitive([-v for v in rem]))

    def variations(x):
        signs = [evaluate(row, x) for row in sturm]
        signs = [v > 0 for v in signs if v]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return variations(1) > variations(2)


@lru_cache(None)
def positive_somewhere(p):
    if not p:
        return False
    # A root of odd multiplicity inside (1,2) gives both signs. Without one,
    # four distinct interior samples suffice: every input has degree <=3.
    common = poly_gcd(p, derivative(p))
    distinct = divide(p, common)[0]
    multiplicity = 1
    while len(distinct) > 1:
        repeat = poly_gcd(distinct, common)
        layer = divide(distinct, repeat)[0]
        if multiplicity % 2 and has_open_root(primitive(layer)):
            return True
        distinct = repeat
        common = divide(common, repeat)[0]
        multiplicity += 1
    assert len(p) <= 4
    return any(evaluate(p, Fraction(k, 5)) > 0 for k in (6, 7, 8, 9))


@lru_cache(None)
def owner_numerators(bias, edges):
    # When edges are nonempty use t in (1,2). The two linked high-probability
    # coordinates are t/2 and 1/t. A two-edge path shares its reciprocal center.
    degree = [sum(i != row for row in edges) for i in range(3)]
    reciprocal = degree.index(2) if len(edges) == 2 else (
        degree.index(1) if len(edges) == 1 else -1)
    free = [i for i in range(3) if bias[i] and not degree[i]]
    output = []
    for endpoint in product((0, 1), repeat=len(free)):
        factors = []
        for i in range(3):
            if not bias[i] or (i in free and not endpoint[free.index(i)]):
                num, den = (1,), (2,)
            elif i in free:
                num, den = (1,), (1,)
            elif i == reciprocal:
                num, den = (1,), (0,1)
            else:
                num, den = (0,1), (2,)
            other = subtract(den, num)
            factors.append((num, other) if bias[i] < 0 else (other, num))
        monomials = []
        for s in range(1,8):
            m = (1,)
            for i in range(3):
                m = multiply(m, factors[i][(s >> i) & 1])
            monomials.append(m)
        output.append(monomials)
    return output


@lru_cache(None)
def exact_owner_possible(signs, bias, edges):
    polys = []
    for terms in owner_numerators(bias, edges):
        p = [0]*4
        for i, term in enumerate(terms):
            sign = 1 if signs >> i & 1 else -1
            for k, v in enumerate(term):
                p[k] += sign*v
        polys.append(primitive(trim(p)))
    if len(edges) == 3:
        # t=sqrt(2), all three favored probabilities equal 1/sqrt(2).
        p = list(polys[0]) + [0]*4
        a, b = p[0] + 2*p[2], p[1] + 2*p[3]
        if a >= 0 and b >= 0:
            return True
        if a <= 0 and b <= 0:
            return False
        return a*a >= 2*b*b if a > 0 else 2*b*b >= a*a
    if any(positive_somewhere(p) for p in polys):
        return True
    # The unlinked biased hazards must remain strictly inside their boxes. If
    # no corner is positive, the only way to achieve zero is a common zero.
    common = ()
    for p in polys:
        common = poly_gcd(common, p)
    return has_open_root(common)
