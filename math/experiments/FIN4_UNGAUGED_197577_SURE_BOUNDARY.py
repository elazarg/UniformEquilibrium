"""Certify at most two contacts on the quiet-2 arc through the sure-3 face.

Run python3 math/experiments/FIN4_UNGAUGED_197577_SURE_BOUNDARY.py.
The normalized score, both quadratic roots and the role of strict convexity
are derived in FIN4_POSITIVE_SWITCH__A_FREE_ROW_ON_THE_UNGAUGED_197577_RAY.md.
"""

from fractions import Fraction

from FIN4_UNGAUGED_197577_CONTINUATION import (
    ONE, UNIT, ZERO, add, enclose, exact, multiply, positive_quotient, scale,
    square_root, subtract,
)


class Derivatives:
    """Intervals for a value and its first two derivatives with respect to p."""

    def __init__(self, value, first=ZERO, second=ZERO):
        self.value = value
        self.first = first
        self.second = second

    def __add__(self, other):
        other = constant(other)
        return Derivatives(add(self.value, other.value), add(self.first, other.first),
                           add(self.second, other.second))

    __radd__ = __add__

    def __neg__(self):
        return Derivatives(scale(self.value, -1), scale(self.first, -1), scale(self.second, -1))

    def __sub__(self, other):
        return self + (-constant(other))

    def __rsub__(self, other):
        return constant(other) + (-self)

    def __mul__(self, other):
        other = constant(other)
        first = add(multiply(self.first, other.value), multiply(self.value, other.first))
        second = add(add(multiply(self.second, other.value), multiply(self.value, other.second)),
                     scale(multiply(self.first, other.first), 2))
        return Derivatives(multiply(self.value, other.value), first, second)

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = constant(other)
        if other.value[0] <= 0:
            raise ArithmeticError('subdivide a denominator interval')
        value = positive_quotient(self.value, other.value)
        first = positive_quotient(subtract(self.first, multiply(value, other.first)), other.value)
        numerator = subtract(subtract(self.second, multiply(value, other.second)),
                             scale(multiply(first, other.first), 2))
        return Derivatives(value, first, positive_quotient(numerator, other.value))

    def sqrt(self, derivatives_required):
        if self.value[1] < 0:
            raise ArithmeticError('no real square root in this box')
        value = square_root((max(0, self.value[0]), self.value[1]))
        if not derivatives_required:
            return Derivatives(value)
        if value[0] <= 0:
            raise ArithmeticError('subdivide a square-root derivative interval')
        twice = scale(value, 2)
        first = positive_quotient(self.first, twice)
        second = positive_quotient(subtract(self.second, scale(multiply(first, first), 2)), twice)
        return Derivatives(value, first, second)


def constant(value):
    if isinstance(value, Derivatives):
        return value
    if isinstance(value, int):
        return Derivatives(exact(UNIT*value))
    return Derivatives(value)


def check_box(scale_interval, owner_odds_interval):
    k = constant(scale_interval)
    p = Derivatives(owner_odds_interval, ONE)
    cutoff = enclose(Fraction(17, 2000))
    need_convexity = (p*k).value[0] <= cutoff[1]
    need_positive_lower = (p*k).value[1] >= cutoff[0]

    a = k*(1+p)*(4-2*p)
    b = k*p*(24+18*p)-1
    c = 2*p+20*k*p*p
    discriminant = b*b-4*a*c
    if not need_convexity and (discriminant.value[1] < 0 or b.value[0] >= 0):
        return True  # No strictly positive y solves the quadratic.
    if need_convexity and (discriminant.value[0] <= 0 or b.value[1] >= 0):
        return False
    root = discriminant.sqrt(need_convexity)
    upper = (-b+root)/(2*a)
    lower = 2*c/(-b+root)

    v = 10*k*p*p+p
    w = 1+k*p*(11-90*p)
    u = k*(1+p)*(100*p-1)
    reciprocal = 2*u/(w+(w*w+4*v*u).sqrt(need_convexity))

    def wait_score(y):
        r = reciprocal
        passive = (-p+2*y)*r*r-r
        odds = (p+y+p*y)*r+(1+p)*(1+y)
        joining_loss = (4*p+20*y-2*p*y)*r+(1+p)*(1+y)
        return passive+k*odds*joining_loss

    upper_score = wait_score(upper)
    lower_score = wait_score(lower)
    return (upper_score.value[0] > 0
            and (not need_convexity or lower_score.second[0] > 0)
            and (not need_positive_lower or lower_score.value[0] > 0))


def main():
    pending = [(Fraction(1, 40), Fraction(1, 5), Fraction(1, 100), Fraction(3, 5))]
    accepted = 0
    while pending:
        a, b, left, right = pending.pop()
        try:
            passed = check_box((enclose(a)[0], enclose(b)[1]), (enclose(left)[0], enclose(right)[1]))
        except ArithmeticError:
            passed = False
        if passed:
            accepted += 1
            continue
        assert min(b-a, right-left) > Fraction(1, 10**8)
        if (b-a)*left > (right-left)*a:
            mid = (a+b)/2
            pending.extend(((a, mid, left, right), (mid, b, left, right)))
        else:
            mid = (left+right)/2
            pending.extend(((a, b, left, mid), (a, b, mid, right)))
    print('Quiet-2 oval positivity and curvature rectangles:', accepted)


if __name__ == '__main__':
    main()
