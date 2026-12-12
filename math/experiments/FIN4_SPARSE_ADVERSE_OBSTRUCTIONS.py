"""Check the 60 orbit witnesses for sparse adverse corners and two volunteer faces.

Run python3 math/experiments/FIN4_SPARSE_ADVERSE_OBSTRUCTIONS.py from the root.
All arithmetic in the four-face exclusion and in the overlap test is integral.
"""

from itertools import combinations, permutations, product
from pathlib import Path

from FIN4_JOINING_TREE_CENSUS import cube, face_events, fan_events, hexagon_events, masks, relabel, tree_events
from FIN4_RETURN_TO_A_SURE_FACE_CENSUS import face_possible
from FIN4_SEVERAL_ADVERSE_CORNERS_CENSUS import pack_events
from FIN4_SINGLE_ADVERSE_THREE_RATIOS import ratio_events
from FIN4_THREE_RATIO_SURE_OBSTRUCTIONS import (
    PLAYERS, differences, magnitudes, surviving_square, three_mixers_excluded,
)


def matches(word, events):
    return any(word & mask == value for mask, value in events)


def two_volunteer_shortlist(edges, baseline):
    # Bits for H, A, B and C. The full volunteer prescription is used only
    # to select nearby orientations, never to infer an equilibrium here.
    h, a, b, c = PLAYERS
    core_mask = core = outsider_mask = outsider = 0
    for slot, (lower, upper) in enumerate(edges):
        player = lower ^ upper
        bit = 1 << slot
        if player in (h, a):
            core_mask |= bit
            if (player, lower) not in ((h, a), (a, h | b)):
                core |= bit
        elif player == c and lower & (h | a):
            outsider_mask |= bit
            if lower & (h | a) != (h | a):
                outsider |= bit
        elif player == b and lower & (h | a) in (h, a):
            outsider_mask |= bit
            if lower & h:
                outsider |= bit
    free = ((1 << 28) - 1) ^ core_mask
    words = set()
    assignment = free
    while True:
        word = core | assignment
        if ((word ^ outsider) & outsider_mask).bit_count() == 1 and not matches(word, baseline):
            words.add(word)
        if not assignment:
            return words
        assignment = (assignment - 1) & free


def main():
    edges = cube(4)
    index = {edge: i for i, edge in enumerate(edges)}
    baseline = [masks(e) for e in face_events(4, edges, True)]
    baseline.extend(masks(e) for e in fan_events(4, edges))
    baseline.extend((m, v) for _, _, _, m, v in tree_events(edges))
    baseline.extend(e for _, e in pack_events(edges, True))
    rows = [[k for k, (s, t) in enumerate(edges) if s ^ t == i] for i in PLAYERS]
    sparse = {((1 << 28) - 1) ^ sum(1 << k for k in bad) for bad in product(*rows)}
    sparse = {word for word in sparse if not matches(word, baseline)}
    short = two_volunteer_shortlist(edges, baseline)
    assert len(sparse) == 252 and len(short) == 48 and not sparse & short

    def orbit(word):
        return {relabel(word, p, edges, index) for p in permutations(range(4))}

    nested = 100400127
    nested_adverse = {upper ^ lower: lower for slot, (lower, upper) in enumerate(edges)
                      if not (nested >> slot) & 1}
    assert nested_adverse == {4: 8, 8: 4, 2: 12, 1: 14}
    assert len(orbit(nested)) == 12 and orbit(nested) <= sparse

    requested = set().union(*(orbit(word) for word in sparse | short))
    exceptional = orbit(197577)
    old_events = [e for e, _ in ratio_events(edges)]
    old_events.extend(masks(e) for triple in combinations(range(4), 3)
                      for e in hexagon_events(edges, triple))

    covered = set()
    previous = set()
    fresh = set()
    entries = Path(__file__).with_name('FIN4_SPARSE_ADVERSE_OBSTRUCTION_SEEDS.txt')
    for line in entries.read_text().splitlines():
        word, seed, negative_factor = map(int, line.split())
        variants = orbit(word)
        assert variants <= requested and not variants & covered
        covered.update(variants)
        values = [v if (word >> k) & 1 else negative_factor * v
                  for k, v in enumerate(magnitudes(seed))]
        table = differences(word, edges, values)
        for coalition in range(1, 16):
            assert any((1 if coalition & i else -1) * table[i][coalition & ~i] < 0
                       for i in PLAYERS)
        for i in PLAYERS:
            others = [j for j in PLAYERS if j != i]
            assert not surviving_square(table, i, others)
            assert three_mixers_excluded(table, i, others)
        if not face_possible(word, edges) or matches(word, old_events) or word in exceptional:
            previous.update(variants)
        else:
            unit = differences(word, edges, [1] * 28)
            assert any(surviving_square(unit, i, [j for j in PLAYERS if j != i])
                       for i in PLAYERS)
            fresh.update(variants)
    assert covered == requested and len(requested) == 1404
    assert len(previous) == 288 and len(fresh) == 1116
    print('One adverse per row, fixed-label one-edge shortlist, relabeled union:',
          len(sparse), len(short), len(requested))
    print('Previously obstructed, additional all-sure obstructions:', len(previous), len(fresh))
    print('Additional in the one-adverse family and in the relabeled shortlist:',
          len(fresh & sparse), len(fresh - sparse))


if __name__ == '__main__':
    main()
