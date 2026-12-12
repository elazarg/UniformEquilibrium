"""Run python3 math/experiments/FIN4_POSITIVE_BLANK_ON_EVERY_SURE_FACE.py from the root."""

from collections import Counter
from itertools import combinations, permutations
from pathlib import Path

from FIN4_JOINING_RAY_DEGREE_CENSUS import classify
from FIN4_JOINING_TREE_CENSUS import cube, face_events, fan_events, hexagon_events, masks, relabel, tree_events
from FIN4_RETURN_TO_A_SURE_FACE_CENSUS import face_possible
from FIN4_SINGLE_ADVERSE_THREE_RATIOS import ratio_events
from FIN4_THREE_RATIO_SURE_OBSTRUCTIONS import (
    PLAYERS, differences, magnitudes, surviving_square, three_mixers_excluded,
)
from FIN4_SEVERAL_ADVERSE_CORNERS_CENSUS import pack_events
from FIN4_SINGLETON_SIGN_CLASSES import EDGES, WITNESSES


def face_test(mask):
    """The 12 edges are grouped by player, then by its rival action mask."""
    def positive(player, coalition):
        rivals = [j for j in range(3) if j != player]
        slot = sum(((coalition >> j) & 1) << k for k, j in enumerate(rivals))
        return bool((mask >> (4 * player + slot)) & 1)

    if all(not positive(i, 0) for i in range(3)):
        return 'blank'
    pure = sum(all(positive(i, S) == bool((S >> i) & 1) for i in range(3))
               for S in range(1, 8))
    lower = upper = pure
    for k in range(3):
        i, j = [h for h in range(3) if h != k]
        row = (mask >> (4 * k)) & 15
        for sure in (False, True):
            base = (1 << k) if sure else 0
            if positive(i, base) == positive(i, base | (1 << j)):
                continue
            if positive(j, base) == positive(j, base | (1 << i)):
                continue
            if not sure:
                if row == 0:
                    return 'quiet square'
                continue
            index = -1 if positive(i, base) == positive(j, base) else 1
            if row == 15:
                lower += index
                upper += index
            elif row:
                lower += min(0, index)
                upper += max(0, index)
    return 'index' if lower > 1 or upper < 1 else ''


def main():
    edges = cube(4)
    lookup = {edge: i for i, edge in enumerate(edges)}
    slots = [lookup[1 << j, (1 << i) | (1 << j)] for i, j in EDGES]
    classes = [classify(mask) for mask in range(4096)]
    row_masks = [sum(1 << k for k, (i, _) in enumerate(EDGES) if S & (1 << i))
                 for S in range(1, 16)]
    lows = [sum(1 << k for k, value in enumerate(gs) if value < 0) for gs in WITNESSES]
    common = [d for d in range(4096) if all(classes[(d & m) | (low & ~m)] != 3
                                              for low in lows for m in row_masks)]
    assert common == [63, 511, 3647, 4095]
    baseline = [masks(e) for e in face_events(4, edges, True)]
    baseline.extend(masks(e) for e in fan_events(4, edges))
    baseline.extend((m, v) for _, _, _, m, v in tree_events(edges))
    baseline.extend(e for _, e in pack_events(edges, True))
    tests = [face_test(mask) for mask in range(4096)]
    maps = []
    players = (1, 2, 4, 8)
    for h in players:
        rivals = [i for i in players if i != h]
        face = []
        for i in rivals:
            j, k = [r for r in rivals if r != i]
            for y in (0, k):
                for x in (0, j):
                    s = h | x | y
                    face.append(lookup[s, s | i])
        maps.append(face)

    def classify_word(word):
        return tuple(tests[sum(((word >> e) & 1) << k for k, e in enumerate(face))]
                     for face in maps)

    assert classify_word(197577) == ('index', 'index', 'quiet square', 'quiet square')
    assert classify_word(217929) == ('index', 'index', 'index', 'quiet square')
    all_counts = Counter()
    all_four = set()
    for d in common:
        locked = sum(1 << e for e in slots)
        required = sum(((d >> k) & 1) << e for k, e in enumerate(slots))
        free = ((1 << 28) - 1) ^ locked
        excludes = [(m & free, v & free) for m, v in baseline if not ((required ^ v) & m & locked)]
        bits = free
        counts = Counter()
        while True:
            if not any(bits & m == v for m, v in excludes):
                n = sum(bool(x) for x in classify_word(bits | required))
                counts[n] += 1
                if n == 4:
                    all_four.add(bits | required)
            if not bits:
                break
            bits = (bits - 1) & free
        print('mask', d, 'words by number of certified owners', sorted(counts.items()))
        all_counts.update(counts)
    assert all_counts == {0: 30120, 1: 17612, 2: 4784, 3: 2584, 4: 295}
    print('all common words:', sorted(all_counts.items()))

    def orbit(word):
        return {relabel(word, p, edges, lookup) for p in permutations(range(4))}

    expected = set().union(*(orbit(w) for w in all_four))
    old_events = [e for e, _ in ratio_events(edges)]
    old_events.extend(masks(e) for tri in combinations(range(4), 3)
                      for e in hexagon_events(edges, tri))
    sparse = Path(__file__).with_name('FIN4_SPARSE_ADVERSE_OBSTRUCTION_SEEDS.txt')
    later = set().union(*(orbit(int(line.split()[0])) for line in sparse.read_text().splitlines()))
    later.update(set().union(*(orbit(w) for w in (61845503, 61582335, 61845494, 61582326))))
    assert expected.isdisjoint(later)
    checked = set()
    seeds = Path(__file__).with_name('FIN4_POSITIVE_BLANK_OBSTRUCTION_SEEDS.txt')
    records = seeds.read_text().splitlines()
    assert len(records) == 75
    for line in records:
        word, seed, factor = map(int, line.split())
        equivalents = orbit(word)
        assert not equivalents & checked and equivalents <= expected
        checked.update(equivalents)
        assert face_possible(word, edges) and not any(word & m == v for m, v in old_events)
        vals = [x if (word >> k) & 1 else factor * x for k, x in enumerate(magnitudes(seed))]
        table = differences(word, edges, vals)
        for coalition in range(1, 16):
            assert any((1 if coalition & i else -1) * table[i][coalition & ~i] < 0
                       for i in PLAYERS)
        for i in PLAYERS:
            rivals = [j for j in PLAYERS if j != i]
            assert not surviving_square(table, i, rivals)
            assert three_mixers_excluded(table, i, rivals)
        unit = differences(word, edges, [1] * 28)
        if word == 8649545:
            # On owner-1's face, a uniform product of all three rivals is Nash.
            h = 1
            for i in (2, 4, 8):
                assert sum(val for S, val in unit[i].items() if S & h) == 0
            assert sum(unit[h].values()) > 0
        else:
            assert any(surviving_square(unit, i, [j for j in PLAYERS if j != i])
                       for i in PLAYERS)
    assert checked == expected and len(expected) == 1242
    assert len(expected - orbit(197577)) == 1236 and len(all_four - orbit(197577)) == 294
    print('Obstructed labelings, additional after earlier unions:', len(checked), 1236)


if __name__ == '__main__':
    main()
