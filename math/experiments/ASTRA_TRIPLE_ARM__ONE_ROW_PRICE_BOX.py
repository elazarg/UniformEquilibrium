"""Regenerate the four rational face bounds in the W8 one-row proof."""

from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True)
class Interval:
    lower: Fraction
    upper: Fraction

    def __add__(self, other):
        other = as_interval(other)
        return Interval(self.lower + other.lower, self.upper + other.upper)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.upper, -self.lower)

    def __sub__(self, other):
        return self + (-as_interval(other))

    def __rsub__(self, other):
        return as_interval(other) + (-self)

    def __mul__(self, other):
        other = as_interval(other)
        products = [left * right for left in (self.lower, self.upper)
                    for right in (other.lower, other.upper)]
        return Interval(min(products), max(products))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = as_interval(other)
        assert other.lower > 0
        return self * Interval(1 / other.upper, 1 / other.lower)

    def __rtruediv__(self, other):
        return as_interval(other) / self


def as_interval(value):
    if isinstance(value, Interval):
        return value
    exact = Fraction(value)
    return Interval(exact, exact)


def field(x, alpha):
    k = Fraction(70, 41)
    target_over_x = 1 + 3 * k - 5 * alpha
    p_over_x = target_over_x / (5 + x * target_over_x)
    s_over_x = 43 / (164 * (1 - x) * (1 - k * x))
    survival = (1 - x * p_over_x) * (1 - x * s_over_x)
    zero = ((6 * k - 12 * alpha) * (4 / (3 * (1 - k * x) * (1 - alpha * x)) - survival)
            - 4 * p_over_x * (1 - x * s_over_x) + 5 * s_over_x)
    one = (6 * (1 - alpha) * (2 / ((1 - x) * (1 - alpha * x)) - survival)
           - 6 * p_over_x * (1 - x * s_over_x) + 4 * s_over_x)
    return -96 * zero + 166 * one, -782 * zero + 457 * one


def verify():
    center = [Fraction('0.0345902'), Fraction('0.8503667')]
    radius = Fraction(1, 100000)
    pieces = 256
    for face in range(2):
        for sign in (-1, 1):
            for piece in range(pieces):
                point = [as_interval(coord) for coord in center]
                point[face] += sign * radius
                point[1 - face] += Interval(-radius + 2 * radius * piece / pieces,
                                            -radius + 2 * radius * (piece + 1) / pieces)
                assert (sign * field(*point)[face]).lower > Fraction(1, 200)
    print('All 1024 rational interval face bounds exceed 1/200.')


if __name__ == '__main__':
    verify()
