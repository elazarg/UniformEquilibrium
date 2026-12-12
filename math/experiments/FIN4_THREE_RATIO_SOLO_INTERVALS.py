"""Run python3 math/experiments/FIN4_THREE_RATIO_SOLO_INTERVALS.py.

Check all-scale stationary solo tests and simultaneous sure/solo obstructions
in all three-ratio words at the 21 printed singleton calibrations.
"""

from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path

from FIN4_JOINING_TREE_CENSUS import cube, relabel
from FIN4_SINGLE_ADVERSE_THREE_RATIOS import residual_orders
from FIN4_SINGLETON_SIGN_CLASSES import EDGES, WITNESSES
from FIN4_THREE_RATIO_SURE_OBSTRUCTIONS import (
    PLAYERS, SEEDS, differences, magnitudes, surviving_square, three_mixers_excluded,
)

LABELS = tuple(permutations(range(4)))
EXTRA = Path(__file__).with_name('FIN4_THREE_RATIO_SOLO_EXCEPTION_SEEDS.txt')
MATRICES = [dict(zip(EDGES, entries)) for entries in WITNESSES]


@lru_cache(maxsize=None)
def donor_choices(signs, label):
    """Each eligible donor can be defeated by one of its lower/upper pairs."""
    g = MATRICES[label]
    choices = []
    for j in range(4):
        up = [i for i in range(4) if signs[j] & (1 << i)]
        if any(g[i, j] < 0 for i in up):
            continue
        down = [k for k in range(4) if k != j and g[k, j] < 0]
        assert up and down
        choices.append(tuple((k, i, j) for k in down for i in up))
    ordered = any(all(any(order[k] < order[i] for k, i, _ in group) for group in choices)
                  for order in LABELS)
    return choices, ordered


def solo(g, d, choices):
    # Failure at j means an actual lower bound strictly exceeds an upper one.
    return any(all(g[k, j]*d[i, j] >= g[i, j]*d[k, j] for k, i, j in group)
               for group in choices)


def feasible_scaling(g, d, choices):
    """One strict inequality u_i/u_k > n/d per donor; test directed cycles."""
    for selected in product(*choices):
        edges = [(k, i, -g[i, j]*d[k, j], -g[k, j]*d[i, j]) for k, i, j in selected]

        def bad_cycle(origin, player, seen, numerator, denominator):
            for tail, head, n, m in edges:
                if tail != player:
                    continue
                nn = numerator*n
                mm = denominator*m
                if head == origin and nn >= mm:
                    return True
                if head not in seen and bad_cycle(origin, head, seen | {head}, nn, mm):
                    return True
            return False

        if not any(bad_cycle(player, player, {player}, 1, 1) for player in range(4)):
            return True
    return False


def singleton_table(table, inverse):
    return {(i, j): table[1 << inverse[i]][1 << inverse[j]] for i, j in EDGES}


def sign_masks(d):
    return tuple(sum(1 << i for i in range(4) if i != j and d[i, j] > 0) for j in range(4))


def verify_extra(word, label, seed, edges, order):
    values = magnitudes(seed)
    (i, j), (k, l), (m, n) = order
    assert values[i]*values[l] < values[k]*values[j] and values[k]*values[n] < values[m]*values[l]
    table = differences(word, edges, values)
    for coalition in range(1, 16):
        assert any((1 if coalition & i else -1)*table[i][coalition & ~i] < 0 for i in PLAYERS)
    for h in PLAYERS:
        rivals = [j for j in PLAYERS if j != h]
        assert not surviving_square(table, h, rivals) and three_mixers_excluded(table, h, rivals)
    d = singleton_table(table, range(4))
    groups, _ = donor_choices(sign_masks(d), label)
    assert not solo(MATRICES[label], d, groups)


def main():
    edges = cube(4)
    index = {edge: i for i, edge in enumerate(edges)}
    _, _, orders = residual_orders(edges)
    seeds = [tuple(map(int, row.split())) for row in SEEDS.read_text().splitlines()]
    extra = {}
    for row in EXTRA.read_text().splitlines():
        word, column, seed = map(int, row.split())
        assert (word, column-1) not in extra
        extra[word, column-1] = seed

    printed = Counter()
    adjustable = Counter()
    certified_extra = set()
    for word, seed in seeds:
        table = differences(word, edges, magnitudes(seed))
        for labels in LABELS:
            w = relabel(word, labels, edges, index)
            inverse = [labels.index(i) for i in range(4)]
            d = singleton_table(table, inverse)
            signs = sign_masks(d)
            for label, g in enumerate(MATRICES):
                groups, ordered = donor_choices(signs, label)
                adjustable[label] += bool(groups)
                passed = solo(g, d, groups)
                printed[label] += passed
                if not passed or ordered or feasible_scaling(g, d, groups):
                    continue
                key = (w, label)
                order, = orders[w]
                verify_extra(w, label, extra[key], edges, order)
                certified_extra.add(key)
    assert len(certified_extra) == 760 and certified_extra == extra.keys()
    print('printed singletons; all-scale solo counts at the unmodified certificate directions')
    print([printed[i] for i in range(21)])
    print('all singleton magnitudes; all-scale solo possible by choosing positive row factors')
    print([adjustable[i] for i in range(21)])
    print('joint sure/solo obstructions', 21*len(orders), 'supplementary seeds', len(extra))


if __name__ == '__main__':
    main()
