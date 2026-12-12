"""Check all proper nonblank stationary supports of the (43) W14 calibration.

From the repository root run
python3 math/experiments/ORIGINAL_UNITS__OPPOSED_W14_STATIONARY_CHECK.py

The source table, nonstationary proof and separate sure-owner argument are in
math/notes/ORIGINAL_UNITS__FOUR_CLOCK_CHANGES_AT_A_POSITIVE_NEVER_ROW.md.
The calculation uses integer Bernstein coefficients and exact rational numbers.
"""

from fractions import Fraction
from itertools import combinations

import CODEX_ARBITRARY_TOPOLOGY__SIGNED_FIN4_STATIONARY_CHECK as bernstein


# Reward vectors indexed by their nonempty quitting coalition.
REWARDS = {
    '0': (0, -1, 1, 2), '1': (-1, 0, 3, 1),
    '2': (-2, 3, 0, -3), '3': (3, -2, -3, 0),
    '01': (-2, Fraction(-1, 2), 8, 0), '02': (1, 0, Fraction(1, 2), 0),
    '03': (0, 0, 1, 0), '12': (0, 0, 7, 0),
    '13': (0, -3, -2, 4), '23': (0, 0, 0, -4),
    '012': (0, 0, 7, 0), '013': (0, -1, 0, 0),
    '023': (1, 0, 0, 0), '123': (0, -1, -1, 0),
    '0123': (0, -1, -1, 0),
}
OWNERS = range(4)


def pair(i, j):
    return ''.join(map(str, sorted((i, j))))


def stationary_fields():
    fields = []
    for i in OWNERS:
        rival_survival = bernstein.one
        for j in OWNERS:
            if j != i:
                rival_survival = bernstein.mul(rival_survival, bernstein.cs[j])
        passive, active = {}, {}
        for coalition, reward in REWARDS.items():
            if str(i) in coalition:
                continue
            probability = bernstein.one
            for j in OWNERS:
                if j != i:
                    factor = bernstein.xs[j] if str(j) in coalition else bernstein.cs[j]
                    probability = bernstein.mul(probability, factor)
            joined = ''.join(sorted(coalition + str(i)))
            passive = bernstein.add(passive, bernstein.scale(probability, reward[i]))
            active = bernstein.add(active, bernstein.scale(probability, REWARDS[joined][i]))
        rival_absorption = bernstein.add(bernstein.one, bernstein.scale(rival_survival, -1))
        fields.append(bernstein.add(bernstein.mul(rival_absorption, active),
                                    bernstein.scale(passive, -1)))
    return fields


def possible_volunteer(j):
    # A quiet rival must prefer receiving G_ij to its immediate q_j J_ij.
    lower, upper = Fraction(0), Fraction(1)
    for i in OWNERS:
        if i == j:
            continue
        passive = REWARDS[str(j)][i]
        joined = REWARDS[pair(i, j)][i]
        if joined > 0:
            upper = min(upper, Fraction(passive, joined))
        elif joined < 0:
            lower = max(lower, Fraction(passive, joined))
        elif passive < 0:
            return False
    return upper > 0 and lower <= upper


def main():
    assert not any(possible_volunteer(j) for j in OWNERS)
    # The reused verifier takes the field as an argument and its linear
    # part G as module data for the inverse-matrix exclusion at the origin.
    bernstein.G = [[Fraction(REWARDS[str(j)][i]) for j in OWNERS] for i in OWNERS]
    fields = stationary_fields()
    results = []
    for size in (2, 3, 4):
        for support in combinations(OWNERS, size):
            pattern = tuple(2 if i in support else 0 for i in OWNERS)
            results.append(bernstein.exclude(pattern, fields))
    assert results == [15, 5, 1, 13, 37, 7, 87, 99, 57, 71, 933]
    print('Four sole volunteers excluded; exact Bernstein boxes by support:', *results)


if __name__ == '__main__':
    main()
