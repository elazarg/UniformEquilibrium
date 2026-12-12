"""Exact exclusions. Run python3 math/experiments/FIN4_W7_FOUR_PRICE_MIDDLE_OBSTRUCTION.py."""

from fractions import Fraction
from itertools import combinations, product
from unittest.mock import patch

import CODEX_ARBITRARY_TOPOLOGY__SIGNED_FIN4_STATIONARY_CHECK as kernel
from FIN4_JOINING_TREE_CENSUS import cube, relabel
from FIN4_SINGLETON_SIGN_CLASSES import EDGES, WITNESSES, det
from FIN4_W7_ONE_PASSIVE_STATIONARY_EXCLUSION import actual_fields, difference, exclude_solo


# Center each nonempty receipt at its recipient's own singleton, originally one.
REWARD = (
    (0, 0, -2, -4, 3, 1, 3, -5, -1, 11, 3, 58, 1, -19, 35, 38),
    (0, -1, 0, 0, 3, 55, 5, 57, -2, 24, -1, -5798, 5, 35, 6, 38),
    (0, -2, 3, -1898, 0, -10, -17, -1918, -1, 55, 5, 55, -221, 7, -215, -25),
    (0, 1, 1, -5, -1, -5, -35, 12, 0, -19, 3, -40, 2, -2, -15, 9),
)


def sure_fields(reward):
    fields = []
    for i, row in enumerate(reward):
        floor = min([-1] + [row[s] for s in range(1, 16) if not s & (1 << i)])
        gains = {}
        for s in range(16):
            if s & (1 << i):
                continue
            weight = kernel.one
            for j in range(4):
                if i != j:
                    weight = kernel.mul(weight, kernel.xs[j] if s & (1 << j) else kernel.cs[j])
            value = difference(row, i, s) if s else -floor
            gains = kernel.add(gains, kernel.scale(weight, value))
        fields.append(gains)
    return fields


def exclude_table(reward, singleton):
    sure = sure_fields(reward)
    stationary = actual_fields(reward)
    sure_nodes, stationary_nodes = {}, {}
    with patch.object(kernel, 'G', singleton):
        for status in product((0, 1, 2), repeat=4):
            if not any(status):
                continue
            if 1 in status:
                sure_nodes[status] = kernel.exclude(status, sure)
            if 1 not in status and status.count(2) == 1:
                exclude_solo(status.index(2), reward, singleton)
                stationary_nodes[status] = 1
            else:
                stationary_nodes[status] = kernel.exclude(status, stationary)
    assert len(sure_nodes) == 65 and len(stationary_nodes) == 80
    return sum(sure_nodes.values()), sum(stationary_nodes.values()), stationary_nodes[2, 2, 2, 2]


def main():
    singleton = [[Fraction(row[1 << j]) for j in range(4)] for row in REWARD]
    printed = dict(zip(EDGES, WITNESSES[6]))
    order = (0, 1, 3, 2)
    assert all(singleton[i][j] == printed[order[i], order[j]] for i, j in EDGES)
    assert all(row[0] == row[1 << i] == 0 for i, row in enumerate(REWARD))
    assert all(min(singleton[i][j] for i in range(4)) < 0 for j in range(4))
    for k in range(2, 5):
        for group in combinations(range(4), k):
            assert det([[singleton[i][j] for j in group] for i in group])
    word = sum((difference(REWARD[(hi ^ lo).bit_length()-1], (hi ^ lo).bit_length()-1, lo) > 0)
               << k for k, (lo, hi) in enumerate(cube(4)))
    edges = cube(4)
    assert word == 237198881
    assert relabel(word, order, edges, {e: k for k, e in enumerate(edges)}) == 241050385
    row = REWARD[1]
    assert all(difference(row, 1, s) > 0 for s in (1, 4, 5, 8, 12, 13))
    assert difference(row, 1, 9) == -5822
    assert all(difference(REWARD[2], 2, s) < 0 for s in (1, 2, 3, 8, 9, 10, 11))
    reduced = [(0, 2), (0, 8), (0, 10), (3, 1), (3, 2), (3, 3)]
    assert [difference(REWARD[i], i, s) > 0 for i, s in reduced] == [0, 1, 1, 0, 1, 0]
    assert difference(REWARD[0], 0, 4) < 0 and difference(REWARD[3], 3, 4) > 0
    assert difference(REWARD[0], 0, 12) < 0 or difference(REWARD[3], 3, 5) > 0
    b, c = Fraction(2, 35), Fraction(2, 55)
    assert difference(REWARD[0], 0, 2) + c*difference(REWARD[0], 0, 10) == 0
    assert difference(REWARD[3], 3, 2) + b*difference(REWARD[3], 3, 3) == 0
    lower = sum(w*difference(row, 1, s) for w, s in ((b, 1), (c, 8), (b*c, 9)))
    assert lower == Fraction(-23108, 1925)
    assert all(row[s] > lower - max(0, difference(row, 1, s))
               for s in (1, 4, 5, 8, 9, 12, 13))
    assert row[9] == 24 > 0
    assert exclude_table(REWARD, singleton) == (85, 2848, 1493)
    changed = list(map(list, REWARD))
    changed[1][5], changed[1][7] = 2, 4
    assert exclude_table(changed, singleton) == (85, 2716, 1651)
    print('Joining word', word, 'sure-A normalized gain', lower)
    print('At z=55: 85 sure / 2848 stationary / 1493 fully proper nodes.')
    print('At z=2: 85 sure / 2716 stationary / 1651 fully proper nodes.')


if __name__ == '__main__':
    main()
