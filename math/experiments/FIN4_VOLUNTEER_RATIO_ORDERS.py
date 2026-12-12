"""Run python3 math/experiments/FIN4_VOLUNTEER_RATIO_ORDERS.py from the root."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path

from FIN4_JOINING_RAY_DEGREE_CENSUS import classify
from FIN4_JOINING_TREE_CENSUS import cube, face_events, fan_events, hexagon_events, masks, relabel, tree_events
from FIN4_RETURN_TO_A_SURE_FACE_CENSUS import face_possible
from FIN4_SEVERAL_ADVERSE_CORNERS_CENSUS import pack_events
from FIN4_SINGLE_ADVERSE_THREE_RATIOS import residual_orders
from FIN4_SINGLETON_SIGN_CLASSES import EDGES, WITNESSES
from FIN4_THREE_RATIO_SURE_OBSTRUCTIONS import (
    PLAYERS, differences, magnitudes, surviving_square, three_mixers_excluded,
)


def main():
    edges = cube(4)
    index = {edge: i for i, edge in enumerate(edges)}
    baseline = [masks(event) for event in face_events(4, edges, True)]
    baseline.extend(masks(event) for event in fan_events(4, edges))
    baseline.extend((m, v) for _, _, _, m, v in tree_events(edges))
    baseline.extend(event for _, event in pack_events(edges, True))
    witnesses = defaultdict(list)
    small = set()
    for h, a in combinations(PLAYERS, 2):
        locked = sum(1 << k for k, (x, y) in enumerate(edges) if x ^ y in (h, a))
        free = ((1 << 28) - 1) ^ locked
        common = [s for s in range(1, 16) if s & (h | a) == h | a]
        for n in (1, 2, 3):
            for bad in combinations(common, n):
                negative = sum((1 << index[S ^ h, S]) | (1 << index[S ^ a, S]) for S in bad)
                required = locked ^ negative
                exclusions = [(m & free, v & free) for m, v in baseline
                              if not ((v ^ required) & m & locked)]
                bits = free
                while True:
                    if not any(bits & m == v for m, v in exclusions):
                        word = required | bits
                        witnesses[word].append((h | a, n))
                        if bad == (h | a,):
                            small.add(word)
                    if not bits:
                        break
                    bits = (bits - 1) & free

    histogram = Counter(tuple(sorted(n for _, n in choices)) for choices in witnesses.values())
    assert histogram == {(1,): 66804, (2,): 81048, (3,): 25332,
                         (1, 2): 6, (1, 3): 6, (2, 2): 6, (2, 3): 6}
    assert all(len(choices) == 1 or not (choices[0][0] & choices[1][0])
               for choices in witnesses.values())
    assert len(witnesses) == 173208 and len(small) == 16704
    slots = [index[1 << j, (1 << i) | (1 << j)] for i, j in EDGES]
    classes = [classify(mask) for mask in range(4096)]

    def universal_degree(word):
        mask = sum(((word >> edge) & 1) << k for k, edge in enumerate(slots))
        return classes[mask] in (1, 2)

    assert sum(map(universal_degree, witnesses)) == 131964
    assert sum(map(universal_degree, small)) == 7728

    def orbit(word):
        return {relabel(word, p, edges, index) for p in permutations(range(4))}

    _, _, three_ratios = residual_orders(edges)
    assert witnesses.keys().isdisjoint(three_ratios)
    assert witnesses.keys().isdisjoint(orbit(197577))
    print('Residual words by adverse counts on eligible pairs:', dict(sorted(histogram.items())))
    print('Distinct, large-scale degree, small-scale, both small and large:',
          len(witnesses), 131964, len(small), 7728)

    # All four double-pair orbits have an integer all-sure obstruction.
    seeds = [(61845503, 2168809, 512), (61582335, 2195430222, 16),
             (61845494, 570694419, 1), (61582326, 3040331752, 1)]
    double = {w for w, choices in witnesses.items() if len(choices) == 2}
    assert double == set().union(*(orbit(w) for w, _, _ in seeds))
    hexagons = [masks(e) for t in combinations(range(4), 3) for e in hexagon_events(edges, t)]
    for w, seed, factor in seeds:
        assert face_possible(w, edges) and not any(w & m == v for m, v in hexagons)
        vals = [v if (w >> k) & 1 else factor * v for k, v in enumerate(magnitudes(seed))]
        table = differences(w, edges, vals)
        for coalition in range(1, 16):
            assert any((1 if coalition & i else -1) * table[i][coalition & ~i] < 0
                       for i in PLAYERS)
        for i in PLAYERS:
            rivals = [j for j in PLAYERS if j != i]
            assert not surviving_square(table, i, rivals)
            assert three_mixers_excluded(table, i, rivals)
        if w in (61845494, 61582326):
            entries = WITNESSES[13]
            donor = 0
            lower = max([Fraction(0)] + [
                Fraction(entries[EDGES.index((i, donor))], table[1 << i][1 << donor])
                for i in (1, 2, 3) if table[1 << i][1 << donor] < 0])
            upper = min(Fraction(entries[EDGES.index((i, donor))], table[1 << i][1 << donor])
                        for i in (1, 2, 3) if table[1 << i][1 << donor] > 0)
            expected = ((1310720, 241664) if w == 61845494 else (5668864, 352256))
            assert (lower, upper) == tuple(Fraction(1, x) for x in expected)
    sparse = Path(__file__).with_name('FIN4_SPARSE_ADVERSE_OBSTRUCTION_SEEDS.txt')
    assert all(double.isdisjoint(orbit(int(line.split()[0])))
               for line in sparse.read_text().splitlines())
    print('Additional all-sure obstructions on the double-pair orbits:', len(double))


if __name__ == '__main__':
    main()
