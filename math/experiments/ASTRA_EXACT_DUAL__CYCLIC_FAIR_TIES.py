"""Certify a three-date equilibrium for every exceptional reward D >= 3.

Run with python3 math/experiments/ASTRA_EXACT_DUAL__CYCLIC_FAIR_TIES.py.
Only the Python standard library is used. Floating-point Newton iteration chooses
trial centers. All acceptance conditions use outward-rounded integer intervals.
The mathematical derivation is in the note with the same stem.
"""
from fractions import Fraction
from math import ceil, floor


class Interval:
    """Closed intervals on a fixed dyadic grid, with integer endpoints."""

    scale = 1 << 50

    def __init__(self, low, high=None):
        if isinstance(low, Interval):
            self.low, self.high = low.low, low.high
            return
        # Fraction converts a proposed binary float to its exact dyadic value.
        self.low = floor(Fraction(low) * self.scale)
        self.high = ceil(Fraction(low if high is None else high) * self.scale)

    @classmethod
    def endpoints(cls, low, high):
        result = object.__new__(cls)
        result.low, result.high = low, high
        return result

    def __add__(self, other):
        other = Interval(other)
        return self.endpoints(self.low + other.low, self.high + other.high)

    __radd__ = __add__

    def __neg__(self):
        return self.endpoints(-self.high, -self.low)

    def __sub__(self, other):
        return self + -Interval(other)

    def __rsub__(self, other):
        return Interval(other) + -self

    def __mul__(self, other):
        other = Interval(other)
        products = [a * b for a in (self.low, self.high) for b in (other.low, other.high)]
        return self.endpoints(min(products) // self.scale, -(-max(products) // self.scale))

    __rmul__ = __mul__

    def reciprocal(self):
        if self.low <= 0 <= self.high:
            raise ZeroDivisionError('Interval denominator contains zero')
        return self.endpoints(self.scale**2 // self.high, -(-self.scale**2 // self.low))

    def __truediv__(self, other):
        return self * Interval(other).reciprocal()

    def __rtruediv__(self, other):
        return Interval(other) * self.reciprocal()

    def midpoint(self):
        return (self.low + self.high) / (2 * self.scale)


class Jet:
    """Value and partial derivatives in Y and Z on one closed box."""

    def __init__(self, value, dy=0, dz=0):
        self.value, self.dy, self.dz = map(Interval, (value, dy, dz))

    @staticmethod
    def lift(value):
        return value if isinstance(value, Jet) else Jet(value)

    def __add__(self, other):
        other = self.lift(other)
        return Jet(self.value + other.value, self.dy + other.dy, self.dz + other.dz)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.value, -self.dy, -self.dz)

    def __sub__(self, other):
        return self + -self.lift(other)

    def __rsub__(self, other):
        return self.lift(other) + -self

    def __mul__(self, other):
        other = self.lift(other)
        return Jet(self.value * other.value,
                   self.dy * other.value + self.value * other.dy,
                   self.dz * other.value + self.value * other.dz)

    __rmul__ = __mul__

    def reciprocal(self):
        inverse = self.value.reciprocal()
        return Jet(inverse, -self.dy * inverse * inverse, -self.dz * inverse * inverse)

    def __truediv__(self, other):
        return self * self.lift(other).reciprocal()

    def __rtruediv__(self, other):
        return self.lift(other) * self.reciprocal()


def residuals_and_guards(s, Y, Z):
    y, z = 1 - s * Y, s * Z
    T = y - s * z - (1 - s) * y * z / 2
    x, remaining = T / (T + s), s / (T + s)
    w = 1 / (Y * (1 - z)) - s
    a2 = x - remaining * Z / 2
    scaled_a3 = x - s * remaining * y / 2
    c2 = w + (1 - w) * a2
    scaled_c3 = -s * w + (1 - w) * scaled_a3
    residuals = (c2 - Z / (2 * (1 - z)), scaled_c3 - y / (2 * Y))
    guards = (Y, Z, y, 1 - z, T, w, 1 - w,
              (T - s * Z) / (2 * (T + s)), scaled_a3 - x / 2,
              T - (y - s * z) / 2 + (1 - s) * y * z / 6,
              c2 - w / 2, scaled_c3 + s * w / 2)
    return residuals, guards


def trial_center(s, Y, Z):
    for _ in range(5):
        f, _ = residuals_and_guards(Jet(s), Jet(Y, 1, 0), Jet(Z, 0, 1))
        a, b = f[0].dy.midpoint(), f[0].dz.midpoint()
        c, d = f[1].dy.midpoint(), f[1].dz.midpoint()
        det = a * d - b * c
        inverse = ((d / det, -b / det), (-c / det, a / det))
        Y, Z = [v - sum(coef * r.value.midpoint() for coef, r in zip(row, f))
                for v, row in zip((Y, Z), inverse)]
    return Y, Z, inverse


def check_box(k, n, prior):
    s = Interval(Fraction(k, 3 * n), Fraction(k + 1, 3 * n))
    Y, Z, trial_inverse = trial_center(s.midpoint(), *prior)
    inverse = [[Interval(a) for a in row] for row in trial_inverse]
    det = inverse[0][0] * inverse[1][1] - inverse[1][0] * inverse[0][1]
    if det.low <= 0 <= det.high:
        return None
    radius = Interval(Fraction(10, n)).high
    displacement = Interval.endpoints(-radius, radius)
    Y0, Z0 = Interval(Y), Interval(Z)
    f, _ = residuals_and_guards(s, Y0, Z0)
    derivatives, guards = residuals_and_guards(
        Jet(s), Jet(Y0 + displacement, 1), Jet(Z0 + displacement, 0, 1))
    if min(g.value.low for g in guards) <= 0:
        return None
    # Enclose (identity - inverse * f)(center + displacement) - center.
    for j, row in enumerate(inverse):
        error = -sum(a * b for a, b in zip(row, f))
        dy = int(j == 0) - sum(a * b.dy for a, b in zip(row, derivatives))
        dz = int(j == 1) - sum(a * b.dz for a, b in zip(row, derivatives))
        image = error + displacement * dy + displacement * dz
        if image.low <= -radius or image.high >= radius:
            return None
    return Y, Z


def main():
    prior = (1.5, 2)
    work = [(k, 256) for k in reversed(range(256))]
    count = 0
    while work:
        k, n = work.pop()
        center = check_box(k, n, prior)
        if center is None:
            if n >= 65536:
                raise ArithmeticError(f'Unverified parameter slab {k}/{3*n}')
            work.extend(((2 * k + 1, 2 * n), (2 * k, 2 * n)))
        else:
            prior = center
            count += 1
    print(f'Certified the entire interval [0, 1/3] on {count} parameter slabs.')


if __name__ == '__main__':
    main()
