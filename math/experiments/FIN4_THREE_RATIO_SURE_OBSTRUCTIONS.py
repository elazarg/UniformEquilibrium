"""Run python3 math/experiments/FIN4_THREE_RATIO_SURE_OBSTRUCTIONS.py.

Verify integer magnitude witnesses for every permutation orbit of the
three-ratio residual. Each witness excludes all four sure opening players.
Use --regenerate-seeds to repeat the deterministic integer-witness search;
this optional search is slower than checking the supplied certificates.
"""

from argparse import ArgumentParser
from itertools import combinations, permutations
from pathlib import Path

from FIN4_JOINING_TREE_CENSUS import cube, hexagon_events, masks, relabel
from FIN4_RETURN_TO_A_SURE_FACE_CENSUS import face_possible
from FIN4_SINGLE_ADVERSE_THREE_RATIOS import residual_orders
from FIN4_SINGLETON_SIGN_CLASSES import EDGES, WITNESSES, det

PLAYERS = (1, 2, 4, 8)
UINT_MASK = (1 << 32) - 1
SEEDS = Path(__file__).with_name('FIN4_THREE_RATIO_OBSTRUCTION_SEEDS.txt')


def magnitudes(seed):
    result = []
    for _ in range(28):
        seed ^= (seed << 13) & UINT_MASK
        seed ^= seed >> 17
        seed ^= (seed << 5) & UINT_MASK
        result.append((128 + seed % 128) << ((seed // 128) % 18))
    return result


def differences(word, edges, values):
    table = {player: {0: 0} for player in PLAYERS}
    for j, (lower, upper) in enumerate(edges):
        table[upper ^ lower][lower] = values[j] if word & (1 << j) else -values[j]
    return table


def surviving_square(table, owner, rivals):
    for a, b in combinations(rivals, 2):
        c = 15 ^ (owner | a | b)
        for c_action in (0, c):
            fixed = owner | c_action
            if table[a][fixed] * table[a][fixed | b] > 0:
                continue
            if table[b][fixed] * table[b][fixed | a] > 0:
                continue
            a_weights = (abs(table[b][fixed | a]), abs(table[b][fixed]))
            b_weights = (abs(table[a][fixed | b]), abs(table[a][fixed]))

            def comparison(player):
                base = fixed & ~player
                return sum(a_weights[x] * b_weights[y] * table[player][base | (x*a) | (y*b)]
                           for x in (0, 1) for y in (0, 1))

            if comparison(owner) >= 0 and (1 if c_action else -1) * comparison(c) >= 0:
                return True
    return False


def linear_bounds(ends, k, denominator):
    """Bounds times denominator on [k/denominator, (k+1)/denominator]."""
    a, b = ends
    left = a * (denominator-k) + b * k
    right = left + b - a
    return min(left, right), max(left, right)


def absolute_bounds(interval):
    lower, upper = interval
    if lower >= 0:
        return lower, upper
    if upper <= 0:
        return -upper, -lower
    return 0, max(-lower, upper)


def weighted_bounds(coefficient, weight):
    lower, upper = coefficient
    lo_weight, hi_weight = weight
    return (lower * (hi_weight if lower < 0 else lo_weight),
            upper * (hi_weight if upper > 0 else lo_weight))


def three_mixers_excluded(table, owner, rivals):
    a, b, c = rivals
    subsets = (0, b, a, a | b)
    # Opponent indifferences give unnormalized wait and quit weights for a and b.
    a_lines = [(table[b][owner | j], table[b][owner | j | c]) for j in (a, 0)]
    b_lines = [(table[a][owner | j], table[a][owner | j | c]) for j in (b, 0)]
    c_values = [table[c][owner | s] for s in subsets]
    owner_lines = [(table[owner][s], table[owner][s | c]) for s in subsets]
    boxes = [(0, 1)]
    while boxes:
        k, n = boxes.pop()
        a_terms = [linear_bounds(v, k, n) for v in a_lines]
        b_terms = [linear_bounds(v, k, n) for v in b_lines]
        if any((x[0] > 0 and y[0] > 0) or (x[1] < 0 and y[1] < 0)
               for x, y in (a_terms, b_terms)):
            continue
        weights = [(x[0]*y[0], x[1]*y[1])
                   for x in map(absolute_bounds, a_terms)
                   for y in map(absolute_bounds, b_terms)]
        c_bounds = [weighted_bounds((v, v), w) for v, w in zip(c_values, weights)]
        if sum(x for x, _ in c_bounds) > 0 or sum(y for _, y in c_bounds) < 0:
            continue
        owner_bounds = [weighted_bounds(linear_bounds(v, k, n), w)
                        for v, w in zip(owner_lines, weights)]
        if sum(y for _, y in owner_bounds) < 0:
            continue
        if n >= 1 << 70:
            return False
        boxes.extend(((2*k, 2*n), (2*k+1, 2*n)))
    return True


def positive_singleton_direction(table):
    """Exclude x >= 0, sum(x) = 1, D x <= 0 by every possible vertex."""
    rows = [[int(player == j) for j in PLAYERS] for player in PLAYERS]
    rows.extend([-table[player].get(j, 0) for j in PLAYERS] for player in PLAYERS)
    for active in combinations(rows, 3):
        x = [(-1)**j * det([r[:j] + r[j+1:] for r in active]) for j in range(4)]
        if sum(x) < 0:
            x = [-v for v in x]
        if sum(x) and all(sum(a*b for a, b in zip(x, row)) >= 0 for row in rows):
            return False
    return True


def verified(word, order, seed, edges):
    values = magnitudes(seed)
    (i, j), (k, l), (m, n) = order
    if not (values[i]*values[l] < values[k]*values[j]
            and values[k]*values[n] < values[m]*values[l]):
        return False
    table = differences(word, edges, values)
    for coalition in range(1, 16):
        if all((1 if coalition & i else -1)*table[i][coalition & ~i] >= 0 for i in PLAYERS):
            return False
    for owner in PLAYERS:
        rivals = [i for i in PLAYERS if i != owner]
        if surviving_square(table, owner, rivals):
            return False
        if not three_mixers_excluded(table, owner, rivals):
            return False
    return positive_singleton_direction(table)


def main():
    parser = ArgumentParser()
    parser.add_argument('--regenerate-seeds', action='store_true')
    regenerate = parser.parse_args().regenerate_seeds
    edges = cube(4)
    index = {edge: i for i, edge in enumerate(edges)}
    _, _, orders = residual_orders(edges)
    labels = list(permutations(range(4)))
    remaining = set(orders)
    reps = []
    while remaining:
        word = remaining.pop()
        orbit = {relabel(word, p, edges, index) for p in labels}
        assert len(orbit) == 24 and orbit <= orders.keys()
        reps.append(min(orbit))
        remaining.difference_update(orbit)
    reps.sort()
    assert len(reps) == 3328
    if regenerate:
        seeds = []
        for word in reps:
            order, = orders[word]
            for iteration in range(1, 1200001):
                seed = (iteration*2654435761 + word*747796405) & UINT_MASK
                if seed and verified(word, order, seed, edges):
                    seeds.append((word, seed))
                    break
            else:
                raise ValueError(f'No verified seed at word {word}')
        SEEDS.write_text(''.join(f'{word} {seed}\n' for word, seed in seeds))
    else:
        seeds = [tuple(map(int, line.split())) for line in SEEDS.read_text().splitlines()]
    assert [word for word, _ in seeds] == reps
    for word, seed in seeds:
        order, = orders[word]
        assert verified(word, order, seed, edges), (word, seed)

    hexagons = [masks(event) for triple in combinations(range(4), 3)
                for event in hexagon_events(edges, triple)]
    assert not any(word & m == v for word in reps for m, v in hexagons)
    prior = sum(not face_possible(w, edges) for w in reps)*24
    assert prior == 1536
    print('all witnesses exclude nonzero x >= 0 with D x <= 0')
    print('verified orbits', len(seeds), 'labeled words', len(orders))
    print('older rival/owner overlap', prior, 'terminal hexagon overlap', 0)
    print('common-magnitude overlap', 0, '(all three ratios tie)')
    print('additional obstruction words', len(orders)-prior,
          'union', 3580345+len(orders)-prior)

    triples = []
    for entries in WITNESSES:
        g = dict(zip(EDGES, entries))
        choices = [(a, b, c) for a, b in combinations(range(4), 2) for c in range(4)
                   if c not in (a, b) and max(g[a, b], g[b, a]) < 0
                   and min(g[c, a], g[c, b]) < 0]
        assert choices
        triples.append(choices[0])
    print('stationary support witnesses in W order', triples)


if __name__ == '__main__':
    main()
