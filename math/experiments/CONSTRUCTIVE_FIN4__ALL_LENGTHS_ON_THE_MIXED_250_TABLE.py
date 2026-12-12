"""Exact one-solo exclusion on the mixed W9 price table.

Run python3 math/experiments/CONSTRUCTIVE_FIN4__ALL_LENGTHS_ON_THE_MIXED_250_TABLE.py.
The many-pair section of CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md
supplies the reduction, including the analytical tail at n >= 1000.
"""
from fractions import Fraction

from FIN4_W7_FOLDED_BOX_241050261 import Dual, inverse
from CONSTRUCTIVE_FIN4__EQUAL_VOLUNTEER_OVERLAP import Interval, SCALE, integer

ONE = integer(1)
SLOW = integer(400) / 403
FAST = integer(200) / 203
FACTOR = integer(29) / 10


def check_length(fast_power, slow_power):
    scaled_excess = (1 - fast_power * slow_power) * 50 / 201
    max_h = scaled_excess / (1 - slow_power)
    max_a = scaled_excess / (1 - fast_power)
    collision = (1 - fast_power * slow_power) / ((1 - fast_power) * (1 - slow_power)) / 201
    boxes = [(Interval(0, SCALE), 0)]
    count = depth = 0
    while boxes:
        v, level = boxes.pop()
        count += 1
        depth = max(depth, level)
        h = v * max_h
        a = (1 - v) * max_a
        th = 3 * (1 - fast_power) * h / ((1 + h) * (h + 4 * fast_power))
        ta = 3 * (1 - slow_power) * a / ((1 + a) * (a + 4 * slow_power))
        if th.hi < ta.lo or ta.hi < th.lo:
            continue
        t = Interval(max(th.lo, ta.lo), min(th.hi, ta.hi))
        ph = (1 - fast_power) / (1 + h)
        pa = (1 - slow_power) / (1 + a)
        survive = (1 - ph) * (1 - pa)
        denominator = 1 + t - survive
        assert denominator.lo > 0
        value_numerator = 3 * t * survive - 250 * (1 + t) * collision * ph * pa
        if (value_numerator + FACTOR * t * denominator).hi < 0:
            continue
        x = (1 - FAST) / (FAST + h)
        y = (1 - SLOW) / (SLOW + a)
        d = FACTOR * (-20 * x - 4 * y + 250 * x * y)
        first_guard = (1 + x) * (1 + y) * value_numerator - denominator * (d - x - y)
        if first_guard.hi < 0:
            continue
        if level >= 48:
            raise ArithmeticError(f"Unresolved parameter interval at {v}")
        boxes.extend((child, level + 1) for child in v.halves())
    return count, depth


def contacts(q):
    x, y, X, Y, t, u = q
    w = (1 + x) * (1 + y)
    W = (1 + X) * (1 + Y)
    return [
        203 * X - (1 + X) * (200 * x * (1 + t) + t),
        203 * x - (1 + x) * (200 * X * (1 + u) + u),
        403 * Y - (1 + Y) * (400 * y * (1 + t) + t),
        403 * y - (1 + y) * (400 * Y * (1 + u) + u),
        w * (3 * u - (1 + u) * (X + Y - 250 * X * Y)) - (x + y - 250 * x * y),
        W * (3 * t - (1 + t) * (x + y)) - (X + Y),
    ]


def jacobian(q):
    columns = []
    for j in range(6):
        values = contacts([Dual(z, int(i == j)) for i, z in enumerate(q)])
        columns.append([v.slope for v in values])
    return list(zip(*columns))


def interval(value):
    return integer(value.numerator) / value.denominator


def check_interlaced():
    center = [Fraction(v, 10**15) for v in
              (1065175244496, 3005922746479, 1066783741420,
               3007391215037, 2713258124322, 2178871111934)]
    radius = Fraction(1, 10**9)
    box = [Interval(interval(z-radius).lo, interval(z+radius).hi) for z in center]
    derivative = jacobian(box)
    preconditioner = inverse(jacobian(center))
    residual = contacts(center)
    for i, row in enumerate(preconditioner):
        displacement = abs(sum(c * v for c, v in zip(row, residual)))
        norm = 0
        for j in range(6):
            error = int(i == j) - sum(interval(row[k]) * derivative[k][j] for k in range(6))
            norm += max(abs(error.lo), abs(error.hi))
        assert norm < SCALE and displacement + radius * Fraction(norm, SCALE) < radius
    x, y, X, Y, t, u = box
    e1 = x + y - 250 * x * y
    e2 = X + Y - 250 * X * Y
    assert min(e1.lo, e2.lo) > 0
    for a, b in ((x, y), (X, Y)):
        assert (-4*a-20*b+250*a*b).hi < 0
        assert (-20*a-4*b+250*a*b).hi < 0
    assert (FACTOR*u-e1/((1+x)*(1+y))).lo > 0
    assert (FACTOR*t-(X+Y)/((1+X)*(1+Y))).lo > 0
    assert max(t.hi, u.hi) < 7 * min(x.lo, X.lo, y.lo, Y.lo)
    print("Verified the six phase contacts and the two-solo physical guards.")


def main():
    check_interlaced()
    assert 1000 * 200**499 < 203**499 and 40 * 400**499 < 403**499
    fast_power = slow_power = ONE
    count = depth = 0
    for _ in range(1, 1000):
        fast_power = fast_power * FAST
        slow_power = slow_power * SLOW
        used, height = check_length(fast_power, slow_power)
        count += used
        depth = max(depth, height)
    print(f"Excluded lengths 1 through 999 in {count} closed boxes, maximum depth {depth}.")


if __name__ == "__main__":
    main()
