"""Exact closed-box check for the equal-volunteer W9 one-solo overlap.

Run with python3 math/experiments/CONSTRUCTIVE_FIN4__EQUAL_VOLUNTEER_OVERLAP.py.
The formulas and their reduction to an original payoff are in
math/notes/CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md.
Only the Python standard library is used. All bounds are dyadic integers.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache


SCALE = 1 << 70


def ceiling(numerator, denominator):
    return -(-numerator // denominator)


@dataclass(frozen=True, slots=True)
class Interval:
    """Bounds divided by SCALE, with outward rounding."""
    lo: int
    hi: int

    def __add__(self, other):
        if isinstance(other, int):
            other = integer(other)
        if not isinstance(other, Interval):
            return NotImplemented
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if isinstance(other, int):
            ends = (self.lo * other, self.hi * other)
            return Interval(min(ends), max(ends))
        if not isinstance(other, Interval):
            return NotImplemented
        products = (self.lo * other.lo, self.lo * other.hi,
                    self.hi * other.lo, self.hi * other.hi)
        return Interval(min(products) // SCALE, ceiling(max(products), SCALE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, int):
            if other <= 0:
                raise ArithmeticError("nonpositive divisor")
            return Interval(self.lo // other, ceiling(self.hi, other))
        if not isinstance(other, Interval):
            return NotImplemented
        if other.lo <= 0:
            raise ArithmeticError("unverified positive denominator")
        reciprocal = Interval(SCALE**2 // other.hi, ceiling(SCALE**2, other.lo))
        return self * reciprocal

    def __rtruediv__(self, other):
        return integer(other) / self

    def halves(self):
        middle = (self.lo + self.hi) // 2
        return Interval(self.lo, middle), Interval(middle, self.hi)


@cache
def integer(n):
    return Interval(n * SCALE, n * SCALE)


@dataclass(slots=True)
class Difference:
    """f(a), f(0), and (f(a)-f(0))/a continuously extended at zero."""
    value: Interval
    base: Interval
    slope: Interval

    def __add__(self, other):
        if not isinstance(other, Difference):
            return Difference(self.value + other, self.base + other, self.slope)
        return Difference(self.value + other.value, self.base + other.base,
                          self.slope + other.slope)

    __radd__ = __add__

    def __neg__(self):
        return Difference(-self.value, -self.base, -self.slope)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if not isinstance(other, Difference):
            return Difference(self.value * other, self.base * other, self.slope * other)
        return Difference(self.value * other.value, self.base * other.base,
                          self.slope * other.value + self.base * other.slope)

    __rmul__ = __mul__

    def __truediv__(self, other):
        if not isinstance(other, Difference):
            return Difference(self.value / other, self.base / other, self.slope / other)
        base = self.base / other.base
        return Difference(self.value / other.value, base,
                          (self.slope - base * other.slope) / other.value)

    def __rtruediv__(self, other):
        if isinstance(other, int):
            other = integer(other)
        return Difference(other, other, integer(0)) / self


def certified(inverse_scale, X, w, loss_bound, slope_bound, negative_price_bound,
              failing_loss_bound=None):
    a = Difference(inverse_scale, integer(0), integer(1))
    r = slope_bound * (1 + X) * w
    x = a * X
    s = (3 - X) / (1 + x)
    d = 1 - a * r
    v = 1 + a * s * d
    W1 = (1 + x) * (1 + x)
    W2 = (1 + x * v) * (1 + x * v)
    U0 = r / (1 + X * v)
    U = a * s * U0
    V0 = (d + v * (1 + x)) / ((1 + x * v) * (1 + X))
    V = s * V0
    if failing_loss_bound is not None:
        # Necessary when the first outsider's mate-solo comparison fails.
        k = failing_loss_bound
        failed_guard = 2 * (1 + x * U) * d / v - (
            k * (1 + x * U) * W1 - (3 - k) / (v * v)) * U0
        if failed_guard.value.hi < 0:
            return True

    high_numerator = 2 / W1 + (1 + x * U) * 2 * v - 3 * U
    eta = (2 * (1 + x * U) * v * d + 3 * U0) / high_numerator
    b = 1 + a * s * eta
    low_loss = (2 * a * v * d / W2 + 3 * V0) / (v * v / W2 + 1 + x * V)
    low = 2 - s * low_loss
    if (low.value + negative_price_bound * x.value).hi < 0:
        return True

    C = 1 + x - x * eta
    if C.value.lo <= 0:
        return False
    Z = b * C / ((1 + x * b) * (1 + X * b))
    B = s * Z
    difference = 3 * Z / (1 + x * B) - b * b * low_loss
    correction = (2 * b.value + x.value * b.value * b.value
                  + B.value / (1 + x.value * B.value))
    score = (difference.slope + loss_bound * Z.value * X * correction
             + 2 * b.value * eta.value)
    if score.lo > 0 or failing_loss_bound is None:
        return score.lo > 0

    # Try two consecutive pair dates before returning to the sole outsider.
    c = 1 + 3 * a
    eta1 = (-c * (1 + x) + eta * (1 + c + c * x)) / (1 + c * c - c * x * b)
    b1 = 1 + a * s * eta1
    C1 = 1 + x - x * eta1
    if C1.value.lo <= 0:
        return False
    eta2 = eta1 + b1 * C1 / (1 + x * b1)
    b2 = 1 + a * s * eta2
    Z2 = b1 * (1 + c) * C1 / ((1 + (1 + c) * x * b1) * (1 + X * b1))
    B2 = s * Z2
    omega1 = (1 + x * b1) * (1 + x * b1)
    omega2 = (1 + x * b2) * (1 + x * b2)
    g1 = b1 * b1 * low_loss - 2 * a * b1 * eta1
    g2 = b2 * b2 * low_loss - 2 * a * b2 * eta2
    difference2 = 3 * Z2 / (1 + x * B2) - g1 - omega1 * g2
    z1, z2 = b1.value, b2.value
    correction2 = ((2 * z1 + x.value * z1 * z1)
                   + omega1.value * (2 * z2 + x.value * z2 * z2)
                   + B2.value / (1 + x.value * B2.value))
    score2 = difference2.slope + loss_bound * Z2.value * X * correction2

    # 24-h_l*y' dominates both 3/2 and 24-(800/3)*y'.
    gain = 24 - (integer(800) / 3) * x.value * z2
    gain = Interval(max(gain.lo, 3 * SCALE // 2), max(gain.hi, 3 * SCALE // 2))
    possible_loss = Interval(loss_bound.lo, 3 * SCALE)
    pair_guard = s.value * g2.value + possible_loss * (
        gain * z2 - B2.value * omega2.value)
    return score2.lo > 0 and pair_guard.lo > 0



def opposite_branch(inverse_scale, X, d, loss_bound, negative_price_bound):
    """At equal volunteer factors, check the two distinct roots of their pulse."""
    a = inverse_scale
    x = a * X
    s = (3 - X) / (1 + x)
    v = 1 + a * s * d
    Y = X * v
    U = s * (1 - d) / (1 + X * v)
    V = (s * d + v * (3 - X)) / ((1 + x * v) * (1 + X))
    u, t = x * U, x * V
    other = (U * (1 + 3 * a - a * t) + (1 + u) * V) / (
        (1 + t) * (2 + 3 * a + (1 - a) * u))
    lo, hi = max(X.lo, other.lo, 0), min(3 * SCALE, other.hi)
    if lo > hi:
        return True
    Z = Interval(lo, hi)
    other_next = ((1 + 3 * a) * Z / (1 + a * Z) - u) / (1 + u)
    lo, hi = max(other_next.lo, Z.lo), min(3 * SCALE, other_next.hi)
    if lo > hi:
        return True
    P = Interval(lo, hi)
    W1 = (1 + x) * (1 + a * Z)
    W2 = (1 + a * Y) * (1 + a * P)
    high_num = (X + Z) / W1 + (1 + u) * (Y + P) - 3 * X * U
    high_den = X * Z / W1 + (1 + u) * Y * P
    low_num = (Y + P) / W2 + (1 + t) * (X + Z) - 3 * X * V
    low_den = Y * P / W2 + (1 + t) * X * Z
    if (3 * high_num - 2 * high_den).lo > 0 and (3 * low_num - 2 * low_den).lo > 0:
        return True
    if (low_num + negative_price_bound * a * low_den).hi < 0:
        return True
    H, L = high_num / high_den, low_num / low_den
    if ((X + Z - H * X * Z) / W1 - loss_bound * X * U).hi < 0:
        return True
    R = 2 / H
    B = R * (3 - R) / ((1 + a * R) * (1 + R))
    if B.lo <= 0:
        return False
    surplus = (3 * B / (1 + a * B) + loss_bound * B * (
        (1 + a * R) * (1 + a * R) - 1 / (1 + a * B)) - (2 * R - L * R * R))
    return surplus.lo > 0


def cover(mode):
    if mode == "weak-first":
        scale_cap = ceiling(SCALE, 30)
        constants = integer(5) / 2, integer(7) / 2, integer(41) / 10, integer(25) / 14
    elif mode == "strong-first":
        scale_cap = ceiling(SCALE, 30)
        constants = integer(25) / 14, integer(1), integer(41) / 10, integer(5) / 2
    elif mode == "general-pair-joins":
        scale_cap = ceiling(SCALE, 30)
        constants = integer(5) / 2, integer(1), integer(4)
    else:
        scale_cap = ceiling(7 * SCALE, 240)
        constants = integer(20) / 7, integer(14) / 19, integer(67) / 40
    bounds = (Interval(0, scale_cap),
              Interval(0, 3 * SCALE), Interval(0, SCALE))
    test = certified
    if mode in ("unequal-limit", "unequal-plane-limit"):
        test = opposite_branch
        constants = integer(20) / 7, integer(67) / 40
        if mode == "unequal-plane-limit":
            bounds = (Interval(0, ceiling(SCALE, 30)), bounds[1], bounds[2])
            constants = integer(25) / 14, integer(41) / 10
    stack = [(bounds, 0)]
    accepted = 0
    max_depth = 0
    while stack:
        box, depth = stack.pop()
        try:
            passed = test(*box, *constants)
        except ArithmeticError:
            passed = False
        if passed:
            accepted += 1
            max_depth = max(depth, max_depth)
            continue
        if depth >= 45:
            raise RuntimeError(f"unresolved box {box}")
        weights = (105, 1, 3)
        dim = max(range(3), key=lambda i: weights[i] * (box[i].hi - box[i].lo))
        for half in box[dim].halves():
            child = box[:dim] + (half,) + box[dim + 1:]
            stack.append((child, depth + 1))
    print(f"Accepted {accepted} closed dyadic boxes, maximum depth {max_depth}.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--general-pair-joins", action="store_true",
                        help="check the larger two-independent-gain rectangle")
    parser.add_argument("--whole-pair-plane", action="store_true",
                        help="check both orientations in the remaining mixed region")
    parser.add_argument("--unequal-limit", action="store_true",
                        help="check the other limiting roots at equal volunteer scales")
    parser.add_argument("--unequal-plane-limit", action="store_true",
                        help="check opposite limiting roots on the whole two-gain plane")
    args = parser.parse_args()
    if args.unequal_plane_limit:
        cover("unequal-plane-limit")
    elif args.unequal_limit:
        cover("unequal-limit")
    elif args.whole_pair_plane:
        cover("weak-first")
        cover("strong-first")
    else:
        cover("general-pair-joins" if args.general_pair_joins else "baseline")
