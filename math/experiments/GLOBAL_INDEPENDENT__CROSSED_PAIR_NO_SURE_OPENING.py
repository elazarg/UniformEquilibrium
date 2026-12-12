"""Run python3 math/experiments/GLOBAL_INDEPENDENT__CROSSED_PAIR_NO_SURE_OPENING.py.

Exhaust all supports on each sure face in printed word 20901227. All arithmetic
is rational. Real roots of quadratics use proved rational square-root bounds.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, prod

from FIN4_THREE_CHILDREN_AT_A_NEGATIVE_GRAND import cube

VALUES = tuple(map(F, (
    "1 1 -1 1 -10 1 1 -1 1/3 -1 1 1 -1 1 1 1 -1 1 1 1 1 15 -1 -1 1 -1 -4 -13"
).split()))
EDGES = cube(4)
JOIN = {((u ^ v).bit_length() - 1, u): d for (u, v), d in zip(EDGES, VALUES)}
SLACK = F(1, 100)


@dataclass(frozen=True)
class I:
    lo: F
    hi: F

    def __add__(self, other):
        other = interval(other)
        return I(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __mul__(self, other):
        other = interval(other)
        corners = [a*b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return I(min(corners), max(corners))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = interval(other)
        assert other.lo > 0 or other.hi < 0
        return self * I(1/other.hi, 1/other.lo)


def interval(value):
    return value if isinstance(value, I) else I(F(value), F(value))


def field(i, sure, mixed, odds):
    mask = sum(1 << j for j in sure if i != j)
    total = interval(0)
    for bits in range(1 << len(mixed)):
        coal = mask | sum(1 << j for k, j in enumerate(mixed) if bits >> k & 1)
        # The sure owner's most favorable possible blank continuation is -SLACK.
        value = JOIN[i, coal] if coal else SLACK
        total += value * prod(odds[k] for k in range(len(mixed)) if bits >> k & 1)
    return total


def rejects(sure, quiet, mixed, odds):
    return (any(x.hi <= 0 for x in odds)
            or any(field(i, sure, mixed, odds).hi < 0 for i in sure)
            or any(field(i, sure, mixed, odds).lo > 0 for i in quiet))


def roots(c0, c1, c2):
    if c2 == 0:
        assert c1 != 0 or c0 != 0
        return [] if c1 == 0 else [interval(-c0 / c1)]
    if c2 < 0:
        return roots(-c0, -c1, -c2)
    discriminant = c1*c1 - 4*c0*c2
    if discriminant < 0:
        return []
    a, b = discriminant.numerator, discriminant.denominator
    if isqrt(a)**2 == a and isqrt(b)**2 == b:
        radical = interval(F(isqrt(a), isqrt(b)))
    else:
        scale = 1 << 60
        floor = isqrt((a*scale**2) // b)
        radical = I(F(floor, scale), F(floor+1, scale))
    return [(-c1 + sign*radical)/(2*c2) for sign in (-1, 1)]


def triple(h, mixed):
    a, b, c = mixed
    def coefficients(owner, x, y):
        return [JOIN[owner, (1 << h) | mask]
                for mask in (0, 1 << x, 1 << y, (1 << x) | (1 << y))]
    E = coefficients(a, b, c)
    H = coefficients(b, a, c)
    K = coefficients(c, a, b)
    for A, B, C, D in (H, K):
        # No positive pole can also solve the relevant affine contact.
        assert -C/D <= 0 or A*D != B*C
    def terms(row, t):
        return row[0]+row[1]*t, row[2]+row[3]*t
    def polynomial(t):
        nb, db = terms(K, t)
        nc, dc = terms(H, t)
        return E[0]*db*dc - E[1]*nb*dc - E[2]*nc*db + E[3]*nb*nc
    c0 = polynomial(0)
    c1 = (polynomial(1)-polynomial(-1))/2
    c2 = polynomial(1)-c0-c1
    for t in roots(c0, c1, c2):
        if t.hi <= 0:
            continue
        nb, db = terms(K, t)
        nc, dc = terms(H, t)
        if db.lo == db.hi == 0 or dc.lo == dc.hi == 0:
            continue
        assert rejects([h], [], mixed, [t, -nb/db, -nc/dc])


def check():
    assert len(VALUES) == 28
    assert sum((d > 0) << k for k, d in enumerate(VALUES)) == 20901227
    for h in range(4):
        others = [i for i in range(4) if i != h]
        for size in range(4):
            for mixed in combinations(others, size):
                rest = [i for i in others if i not in mixed]
                for bits in range(1 << len(rest)):
                    sure = [h]+[i for k, i in enumerate(rest) if bits >> k & 1]
                    quiet = [i for i in rest if i not in sure]
                    mask = sum(1 << i for i in sure)
                    if size == 0:
                        assert rejects(sure, quiet, mixed, [])
                    elif size == 1:
                        assert JOIN[mixed[0], mask] != 0
                    elif size == 2:
                        odds = [interval(-JOIN[j, mask]/JOIN[j, mask | (1 << i)])
                                for i, j in (mixed, mixed[::-1])]
                        assert rejects(sure, quiet, mixed, odds)
                    else:
                        triple(h, mixed)
    print("All 108 sure-face support assignments are excluded at blank continuation -1/100.")




def stationary_witness(zero_singletons=False):
    # Bounds for x -> x - B F(x) in a rational box of stationary odds.
    digits = ((25072212, 10126549, 32299098, 71337856) if zero_singletons else
              (25079984, 10136488, 32315637, 71373162))
    center = [F(v, 10**8) for v in digits]
    radius = F(1, 100000)
    box = [I(x-radius, x+radius) for x in center]
    inverse = [[F(v, 100000) for v in row] for row in (
        (-8516, 18312, -6508, 105502), (-6690, 2242, 176, 5356),
        (-11212, 27618, -10095, 46461), (-51618, -3130, -51480, -89056))]
    rows = ((0,-1,-1,3), (-1,0,2,-1), (-1,2,0,-1), (2,-1,-1,0))
    values, jacobian = [], []
    for i in range(4):
        singleton = [F(0 if zero_singletons else v, 1000) for v in rows[i]]
        passive = {1 << j: singleton[j] for j in range(4) if j != i}
        mate = i ^ 1
        opposite = 12 if i < 2 else 3
        join = JOIN[i, 1 << mate]
        active = singleton[mate]+join
        passive[opposite] = 4*join-active/2-sum(
            singleton[j] for j in range(4) if opposite >> j & 1)
        subsets = [s for s in range(1, 16) if not s >> i & 1]
        def aggregates(odds, derivative=None):
            S = P = D = interval(0)
            for s in subsets:
                if derivative is not None and not s >> derivative & 1:
                    continue
                z = prod(odds[j] for j in range(4) if s >> j & 1 and j != derivative)
                S += z
                P += passive.get(s, 0)*z
                D += JOIN[i,s]*z
            return S, P, D
        S, P, D = aggregates(center)
        values.append(P+(-S)*D)
        S, P, D = aggregates(box)
        if i == 2:
            assert (P/S).hi < F(1, 10)
        row = []
        for j in range(4):
            ds, dp, dd = aggregates(box, j)
            row.append(dp+(-ds)*D+(-S)*dd)
        jacobian.append(row)

    def magnitude(z):
        return max(abs(z.lo), abs(z.hi))
    for i in range(4):
        shift = sum(inverse[i][k]*values[k] for k in range(4))
        assert magnitude(shift) < radius/2
        norm = 0
        for j in range(4):
            entry = interval(int(i == j)) + -sum(
                inverse[i][k]*jacobian[k][j] for k in range(4))
            norm += magnitude(entry)
        assert norm < F(1, 2)
    print("The rational stationary box maps strictly inside itself, with derivative norm < 1/2.")


if __name__ == "__main__":
    check()
    stationary_witness()
    stationary_witness(zero_singletons=True)
