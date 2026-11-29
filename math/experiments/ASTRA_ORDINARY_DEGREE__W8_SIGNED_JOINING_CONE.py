"""Certify the one-joint return for a cone of W8 joining prices."""

from fractions import Fraction

from ASTRA_TRIPLE_ARM__ONE_ROW_PRICE_BOX import Interval, as_interval


class Jet:
    """Value and one partial derivative on a box, both rational intervals."""

    def __init__(self, value, derivative=0):
        self.value = as_interval(value)
        self.derivative = as_interval(derivative)

    def __add__(self, other):
        other = as_jet(other)
        return Jet(self.value + other.value, self.derivative + other.derivative)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.value, -self.derivative)

    def __sub__(self, other):
        return self + (-as_jet(other))

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        other = as_jet(other)
        derivative = self.value * other.derivative + self.derivative * other.value
        return Jet(self.value * other.value, derivative)

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = as_jet(other)
        quotient = self.value / other.value
        return Jet(quotient, (self.derivative - quotient * other.derivative) / other.value)

    def __rtruediv__(self, other):
        return as_jet(other) / self


def as_jet(value):
    return value if isinstance(value, Jet) else Jet(value)


def field(x, alpha, passive, beta, gamma):
    ratio = beta / (1 - (gamma - beta + 1) * x)
    y = ratio * x
    r = alpha * x
    target_over_x = 1 + 3 * ratio - 5 * alpha
    p_over_x = target_over_x / (5 + x * target_over_x)
    s_over_x = (6 * ratio / 5 - 1 - (passive + Fraction(1, 5)) * y) / (4 * (1 - x) * (1 - y))
    p = x * p_over_x
    s = x * s_over_x
    survival = (1 - s) * (1 - p)
    zero = ((6 * ratio - 12 * alpha) * (4 / (3 * (1 - y) * (1 - r)) - survival)
            - 4 * p_over_x * (1 - s) + 5 * s_over_x)
    one = (6 * (1 - alpha) * (2 / ((1 - x) * (1 - r)) - survival)
           - 6 * p_over_x * (1 - s) + 4 * s_over_x)
    hazards = (x, y, r, p, s)
    core_payoffs = ((6 * ratio - 12 * alpha) * x, 6 * (1 - alpha) * x, target_over_x * x)
    return (zero, one), hazards, core_payoffs


def approximate_center(parameters):
    """Only propose a rational center and inverse. The enclosure certifies both."""
    mid = [float((part.lower + part.upper) / 2) for part in parameters]
    x, alpha = 0.02, 0.69
    step = 1e-7
    for _ in range(12):
        f, g = field(x, alpha, *mid)[0]
        f_x, g_x = field(x + step, alpha, *mid)[0]
        f_a, g_a = field(x, alpha + step, *mid)[0]
        a, b = (f_x - f) / step, (f_a - f) / step
        c, d = (g_x - g) / step, (g_a - g) / step
        det = a * d - b * c
        x, alpha = x - (d * f - b * g) / det, alpha - (a * g - c * f) / det
    return [Fraction(round(n * 10**8), 10**8) for n in (x, alpha, d/det, -b/det, -c/det, a/det)]


def magnitude(interval):
    return max(abs(interval.lower), abs(interval.upper))


def verify_box(parameters):
    x, alpha, a, b, c, d = approximate_center(parameters)
    assert a * d != b * c
    rx, ra = Fraction(1, 5000), Fraction(1, 500)
    xbox = Interval(x - rx, x + rx)
    abox = Interval(alpha - ra, alpha + ra)
    f, g = field(as_interval(x), as_interval(alpha), *parameters)[0]
    jets = [Jet(p) for p in parameters]
    (fx, gx), hazards, payoffs = field(Jet(xbox, 1), Jet(abox), *jets)
    (fa, ga), _, _ = field(Jet(xbox), Jet(abox, 1), *jets)
    assert all(0 < h.value.lower <= h.value.upper < 1 for h in hazards)
    assert all(w.value.lower > 0 for w in payoffs)
    error_x = (magnitude(a*f+b*g) + magnitude(1-a*fx.derivative-b*gx.derivative) * rx
               + magnitude(a*fa.derivative+b*ga.derivative) * ra)
    error_a = (magnitude(c*f+d*g) + magnitude(c*fx.derivative+d*gx.derivative) * rx
               + magnitude(1-c*fa.derivative-d*ga.derivative) * ra)
    assert error_x < rx and error_a < ra
    return max(error_x / rx, error_a / ra)


def verify():
    beta = Interval(Fraction(5, 3) - Fraction(1, 100000), Fraction(5, 3) + Fraction(1, 100000))
    gamma = Interval(Fraction(99999, 100000), Fraction(1))
    worst = 0
    for j in range(-100, 600):
        passive = Interval(Fraction(j, 500), Fraction(j + 1, 500))
        worst = max(worst, verify_box((passive, beta, gamma)))
    assert worst < Fraction(1, 2)
    print('All 700 exact box enclosures are strictly inside half of each radius.')


if __name__ == '__main__':
    verify()
