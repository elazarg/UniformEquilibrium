"""Verify the seven stationary-in-phase indifferences and five waiting guards.

Run from the repository root with:
    python3 math/experiments/ASTRA_RETURN_PLANE__THREE_DATE_PRICE_BOX.py

The rational box and preconditioner apply to W8 prices (-8, 3/2, -1/2)
and the single word 23,013,23, under the additive base game specified in
ASTRA_RETURN_PLANE__TWO_UNRESTRICTED_JOINING_REWARDS_ON_THE_WITNESS_EIGHT_RETURN.
This certifies a local root, with no completeness claim for other prices or words.
"""

from fractions import Fraction
from math import prod

from ASTRA_TRIPLE_ARM__ONE_ROW_PRICE_BOX import Interval, as_interval


ACTIVE = ((0, 2), (0, 3), (1, 0), (1, 1), (1, 3), (2, 2), (2, 3))
CENTER = tuple(map(Fraction, (
    '0.016267461237', '0.027241177323', '0.119178847520', '0.215240548934',
    '0.105282584778', '0.010728622524', '0.013437561168',
)))
RADIUS = Fraction(1, 10**7)
G = ((0, -2, -5, 4), (-6, 0, -4, 6), (1, 3, 0, -5), (1, Fraction(-6, 5), 4, 0))
FACTORS = (3, 1, 1, 2)
M = tuple(tuple(Fraction(value, 10000) for value in row) for row in (
    (-138, 2407, 562, -904, -2288, -302, -179),
    (-2407, 408, 259, -1955, -3527, -114, 505),
    (-1551, 3409, 6294, -10126, -18570, -3382, 4809),
    (-2555, 6694, 10367, -16678, -35515, -5570, 9556),
    (-1007, 3820, 6777, -8140, -17913, -2158, 5582),
    (-90, -921, 367, -590, -1492, -197, 2402),
    (1223, 199, 126, -952, -1716, -2483, 246),
))


def residuals(coordinates):
    hazards = [[as_interval(0) for _ in range(4)] for _ in range(3)]
    for (date, player), value in zip(ACTIVE, coordinates):
        hazards[date][player] = value
    result = {}
    for player in range(4):
        passive = [sum(v * q for v, q in zip(G[player], row)) for row in hazards]
        quit_offer = [-FACTORS[player] * value for value in passive]
        if player == 3:
            for t, (x, y, z, _) in enumerate(hazards):
                quit_offer[t] += (1 - z) * (-8*x + Fraction(3, 2)*y + 6*x*y)
        survival = [prod(1 - q for j, q in enumerate(row) if j != player)
                    for row in hazards]
        for t in range(3):
            s, u = (t + 1) % 3, (t + 2) % 3
            receipt = passive[t] + survival[t] * (passive[s] + survival[s] * passive[u])
            result[t, player] = receipt - (1 - prod(survival)) * quit_offer[t]
    return result


def magnitude(interval):
    return max(abs(interval.lower), abs(interval.upper))


def verify():
    box = [Interval(value - RADIUS, value + RADIUS) for value in CENTER]
    assert all(0 < value.lower < value.upper < 1 for value in box)
    on_box = residuals(box)
    assert min(value.lower for key, value in on_box.items() if key not in ACTIVE) > Fraction(1, 100)

    at_center = residuals(list(map(as_interval, CENTER)))
    for row in M:
        displacement = sum(m * at_center[key] for m, key in zip(row, ACTIVE))
        assert magnitude(displacement) < RADIUS / 50

    # Every residual has degree at most two separately in each hazard.
    # Thus its central unit difference equals its exact partial derivative.
    derivative_columns = []
    for column in range(len(box)):
        plus, minus = box.copy(), box.copy()
        plus[column] += 1
        minus[column] -= 1
        hi, lo = residuals(plus), residuals(minus)
        derivative_columns.append([(hi[key] - lo[key]) / 2 for key in ACTIVE])

    for i, row in enumerate(M):
        bound = 0
        for j, derivative in enumerate(derivative_columns):
            entry = int(i == j) - sum(a*b for a, b in zip(row, derivative))
            bound += magnitude(entry)
        assert bound < Fraction(1, 50)
    print('All seven contraction rows and five waiting guards passed.')


if __name__ == '__main__':
    verify()
