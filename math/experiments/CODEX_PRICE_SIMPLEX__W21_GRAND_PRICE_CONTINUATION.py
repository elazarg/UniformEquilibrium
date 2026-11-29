"""Certify a continuous W21 three-date equilibrium along 220 parameter slabs.

Run with python3 math/experiments/CODEX_PRICE_SIMPLEX__W21_GRAND_PRICE_CONTINUATION.py.
All comparisons use exact integers. Rational Newton centers are search guides only.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import prod

from CODEX_PRICE_SIMPLEX__W21_THREE_DATE_BROUWER_BOX import REWARDS


D = 10**16  # Coordinate denominator for the integer box vertices.
B_SCALE = 10**12  # Round the preconditioning matrices to this denominator.
PRICE_SCALE = 10**7
IMAGE_SCALE = B_SCALE * D**9
START = [
    423976082660721, 428762437371318, 1936564210054, 105293358063938,
    29700458038765, 6674612624734361, 1981144315218, 2006702488805359,
    1034658722306394, 1092728229729,
]
# Minimum widths in the ten coordinates per unit of parameter travel, scaled by D.
WIDTHS = (
    180000000000000, 480000000000000, 3500000000000, 210000000000000,
    27000000000000, 6000000000000000, 6300000000000, 1500000000000000,
    600000000000000, 5000000000000,
)


@lru_cache(maxsize=512)
def stage(hazards, price_num):
    """Return H scaled by D^3, and P,Q scaled by D^4."""
    blank, passive, offer = [], [], []
    for i, rewards in enumerate(REWARDS):
        law = [(0, 1)]
        for j, hazard in enumerate(hazards):
            if i != j:
                law = [
                    (coalition | (quits << j), mass * weight)
                    for coalition, mass in law
                    for quits, weight in ((0, D - hazard), (1, hazard))
                    if weight
                ]
        blank.append(prod(D - x for j, x in enumerate(hazards) if j != i))
        passive.append(D * sum(mass * rewards[coalition] for coalition, mass in law))
        forced = 0
        for coalition, mass in law:
            joined = coalition | (1 << i)
            reward_num = price_num if i == 1 and joined == 15 else D * rewards[joined]
            forced += mass * reward_num
        offer.append(forced)
    return blank, passive, offer


def fields(y, parameter):
    # Coordinate 5 is R_v / 10^7. The second-date v hazard is the parameter.
    price_num = PRICE_SCALE * y[5]
    h0, p0, q0 = stage(tuple(y[:4]), price_num)
    h1, p1, q1 = stage((y[4], parameter, y[6], y[7]), price_num)
    h2, p2, q2 = stage((y[8], y[9], 0, 0), price_num)
    wait2 = [p * D**3 + h * q for p, h, q in zip(p2, h2, q0)]
    v2 = [q * D**3 for q in q2[:2]] + wait2[2:]
    f0 = [(q0[i] - p0[i]) * D**6 - h0[i] * q1[i] * D**3 for i in range(4)]
    f1 = [(q1[i] - p1[i]) * D**6 - h1[i] * v2[i] for i in range(4)]
    f2 = [(q2[i] * D**3 - wait2[i]) * D**3 for i in range(2)]
    # The active fields have denominator D^10, the two quiet guards D^7.
    return f0 + f1 + f2, [wait2[i] - q2[i] * D**3 for i in (2, 3)]


def preconditioner(center, parameter):
    value = fields(center, parameter)[0]
    rows = [[] for _ in center]
    for j in range(10):
        shifted = center.copy()
        shifted[j] += D
        at_shift = fields(shifted, parameter)[0]
        for i in range(10):
            rows[i].append(Fraction(at_shift[i] - value[i], D**10))
    for i, row in enumerate(rows):
        row.extend(Fraction(i == j) for j in range(10))
    for i in range(10):
        pivot = next(j for j in range(i, 10) if rows[j][i])
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [a / rows[i][i] for a in rows[i]]
        for j in range(10):
            if j != i:
                multiple = rows[j][i]
                rows[j] = [a - multiple * b for a, b in zip(rows[j], rows[i])]
    return [[round(a * B_SCALE) for a in row[10:]] for row in rows]


def multiply(matrix, vector):
    return [sum(a * b for a, b in zip(row, vector)) for row in matrix]


def center_at(guess, parameter):
    for _ in range(9):
        matrix = preconditioner(guess, parameter)
        values = fields(guess, parameter)[0]
        correction = [round(Fraction(a, IMAGE_SCALE)) for a in multiply(matrix, values)]
        if max(map(abs, correction)) <= 2:
            break
        guess = [x - dx for x, dx in zip(guess, correction)]
    return guess


def certify_slab(left, right, low, high, previous_radii):
    center = center_at([(a + b) // 2 for a, b in zip(left, right)], (low + high) // 2)
    matrix = preconditioner(center, (low + high) // 2)
    radii = [
        max(2 * abs(a - x), 2 * abs(b - x), w * (high - low) // D, 10)
        for a, b, x, w in zip(left, right, center, WIDTHS)
    ]
    assert all(r < x < D - r for x, r in zip(center, radii))
    if previous_radii:
        # The preceding endpoint fixed point is within old_radius/20 of left.
        assert all(
            old + 20 * abs(a - x) < 20 * r
            for old, a, x, r in zip(previous_radii, left, center, radii)
        )
    else:
        assert (20 * left[5] + radii[5]) * PRICE_SCALE < 20 * 6680000 * D
    for signs in product((-1, 1), repeat=10):
        point = [x + sign * r for x, sign, r in zip(center, signs, radii)]
        for parameter, target in ((low, left), (high, right)):
            active, guards = fields(point, parameter)
            assert min(guards) > 0
            correction = multiply(matrix, active)
            for a, e, delta, r in zip(point, target, correction, radii):
                assert 20 * abs((a - e) * IMAGE_SCALE - delta) < r * IMAGE_SCALE
    return radii


def main():
    left = START
    previous_radii = None
    for k in range(780, 1000):
        low, high = k * D // 1000, (k + 1) * D // 1000
        right = center_at(left, high)
        previous_radii = certify_slab(left, right, low, high, previous_radii)
        left = right
    print("220 rational slabs passed, including both endpoints and 219 overlaps.")


if __name__ == "__main__":
    main()
