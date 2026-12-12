"""Exact no-stationary certificate on a W7 one-passive slice.

Run python3 math/experiments/FIN4_W7_ONE_PASSIVE_STATIONARY_EXCLUSION.py.
The associated note gives the all-Never, small-hazard and signed solo arguments.
"""

from fractions import Fraction
from itertools import combinations, product
from unittest.mock import patch

import CODEX_ARBITRARY_TOPOLOGY__SIGNED_FIN4_STATIONARY_CHECK as kernel
from FIN4_JOINING_TREE_CENSUS import cube
from FIN4_SINGLETON_SIGN_CLASSES import EDGES, WITNESSES, det


# Native centered receipt at each coalition mask, in the relabeling B,A,D,C.
REWARD = (
    (0, 0, -2, -4, 3, 2, 55, 54, -1, 0, -55, -43, -8, -6, 12, 24),
    (0, -1, 0, 2, 3, -2, 5, -1, -2, 165, 10, 157, 35, 8, 37, 20),
    (0, -2, 3, -55, 0, -3, 2, -58, -1, -5, 55, 2, -56, -25, 20, -3),
    (0, 1, 1, 12, -1, 1, -5, -20, 0, -1, 9, -8, 7, 3, -40, -12),
)


def difference(row, owner, rivals):
    return row[rivals | (1 << owner)] - row[rivals]


def actual_fields(reward):
    """(1-H)Q-P in physical probabilities, rebuilt from the actual table."""
    fields = []
    for i, row in enumerate(reward):
        passive, offer, blank = {}, {}, kernel.one
        for j in range(4):
            if j != i:
                blank = kernel.mul(blank, kernel.cs[j])
        for mask in range(16):
            if mask & (1 << i):
                continue
            probability = kernel.one
            for j in range(4):
                if i != j:
                    factor = kernel.xs[j] if mask & (1 << j) else kernel.cs[j]
                    probability = kernel.mul(probability, factor)
            passive = kernel.add(passive, kernel.scale(probability, row[mask]))
            offer = kernel.add(offer, kernel.scale(probability, row[mask | (1 << i)]))
        fields.append(kernel.add(kernel.mul(kernel.add(kernel.one, kernel.scale(blank, -1)),
                                            offer), kernel.scale(passive, -1)))
    return fields


def exclude_solo(j, reward, singleton):
    low, upper = Fraction(0), []
    for i, row in enumerate(reward):
        if i == j:
            continue
        delta = difference(row, i, 1 << j)
        assert delta
        ratio = Fraction(singleton[i][j], delta)
        if delta < 0:
            low = max(low, ratio)
        else:
            upper.append(ratio)
    assert upper and (min(upper) < low or min(upper) <= 0)


def main():
    singleton = [[Fraction(row[1 << j]) for j in range(4)] for row in REWARD]
    old = dict(zip(EDGES, WITNESSES[6]))
    order = (0, 1, 3, 2)
    assert all(singleton[i][j] == old[order[i], order[j]] for i, j in EDGES)
    assert all(row[0] == row[1 << i] == 0 for i, row in enumerate(REWARD))
    word = sum(1 << k for k, (lo, hi) in enumerate(cube(4))
               if REWARD[(hi ^ lo).bit_length()-1][hi] >
                  REWARD[(hi ^ lo).bit_length()-1][lo])
    assert word == 253992481 and REWARD[1][9] == 165
    for n in (2, 3, 4):
        for group in combinations(range(4), n):
            assert det([[singleton[i][j] for j in group] for i in group])
    assert all(min(singleton[i][j] for i in range(4)) < 0 for j in range(4))

    odds0, odds3 = Fraction(2, 5), Fraction(1, 6)
    assert difference(REWARD[0], 0, 2) + odds3*difference(REWARD[0], 0, 10) == 0
    assert difference(REWARD[3], 3, 2) + odds0*difference(REWARD[3], 3, 3) == 0
    assert all(difference(REWARD[2], 2, t) < 0 for t in (2, 3, 10, 11))
    assert sum(weight*difference(REWARD[1], 1, t) for weight, t in
               [(odds0, 1), (odds3, 8), (odds0*odds3, 9)]) == Fraction(8, 3)

    fields = actual_fields(REWARD)
    nodes = {}
    # The existing Bernstein routine takes field polynomials explicitly, but
    # reads its singleton matrix for the preconditioner and the origin test.
    with patch.object(kernel, 'G', singleton):
        for status in product((0, 1, 2), repeat=4):
            if not any(status):
                continue
            if 1 not in status and status.count(2) == 1:
                exclude_solo(status.index(2), REWARD, singleton)
                nodes[status] = 1
            else:
                nodes[status] = kernel.exclude(status, fields)
    assert len(nodes) == 80 and sum(nodes.values()) == 6420
    assert nodes[(2, 2, 2, 2)] == 4589
    print('W7 word', word, 'all 80 nonempty statuses excluded in',
          sum(nodes.values()), 'nodes; full support', nodes[(2, 2, 2, 2)])
    print('Sure-1 response and positive own guard:', odds0, odds3, Fraction(8, 3))


if __name__ == '__main__':
    main()
