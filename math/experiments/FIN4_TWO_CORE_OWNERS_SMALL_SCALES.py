"""Check the residual membership and all 15 ordinal hybrid tests of word 197577.

Run python3 math/experiments/FIN4_TWO_CORE_OWNERS_SMALL_SCALES.py at the root.
The strategic arguments for the small-row and all-scale conclusions are in
FIN4_POSITIVE_SWITCH__FOUR_SMALL_ROW_THRESHOLDS_IN_WORD_197577.md.
"""

from itertools import combinations, permutations

from FIN4_FREE_ROW_ARC_WORDS import locked_edges
from FIN4_JOINING_RAY_DEGREE_CENSUS import classify
from FIN4_JOINING_TREE_CENSUS import cube, face_events, fan_events, hexagon_events, masks, relabel, tree_events
from FIN4_SEVERAL_ADVERSE_CORNERS_CENSUS import pack_events
from FIN4_RETURN_TO_A_SURE_FACE_CENSUS import face_possible
from FIN4_SINGLE_ADVERSE_THREE_RATIOS import ratio_events
from FIN4_THREE_RATIO_SURE_OBSTRUCTIONS import PLAYERS, differences, surviving_square, three_mixers_excluded
from FIN4_SINGLETON_SIGN_CLASSES import EDGES, WITNESSES, canonical, det, valid_matrix


def main():
    edges = cube(4)
    word = 197577
    positive = {i: set() for i in range(4)}
    for slot, (lower, upper) in enumerate(edges):
        if word & (1 << slot):
            positive[(upper ^ lower).bit_length() - 1].add(lower)
    assert positive == {0: {2, 4, 8}, 1: {1, 4, 8}, 2: {3}, 3: {3}}

    baseline = [masks(event) for event in face_events(4, edges, True)]
    baseline.extend(masks(event) for event in fan_events(4, edges))
    baseline.extend((m, v) for _, _, _, m, v in tree_events(edges))
    baseline.extend(event for _, event in pack_events(edges, True))
    assert all(word & mask != values for mask, values in baseline)

    free_row = sum(1 << k for k, (lo, hi) in enumerate(edges) if lo ^ hi == 1)
    refinements = []
    assignment = free_row
    while True:
        candidate = (word & ~free_row) | assignment
        if all(candidate & mask != required for mask, required in baseline):
            refinements.append(candidate)
        if not assignment:
            break
        assignment = (assignment - 1) & free_row
    assert free_row.bit_count() == 7 and len(refinements) == 60
    matrix = [[0]*4 for _ in range(4)]
    for (i, j), value in zip(EDGES, WITNESSES[8]):
        matrix[i][j] = value
    templates = [locked_edges(matrix, outsider, edges) for outsider in range(4)]
    assert all(candidate & mask != required for candidate in refinements for mask, required in templates)
    w10 = [row[:] for row in matrix]
    w10[0] = [0, 1, -2, 2]
    printed_w10 = [[0]*4 for _ in range(4)]
    for (i, j), value in zip(EDGES, WITNESSES[9]):
        printed_w10[i][j] = value
    assert canonical(w10) == canonical(printed_w10) and det(w10) == 4 and valid_matrix(w10, 0)
    print('residual words met by the row-0 fiber:', len(refinements),
          'outside all four designed free-row sign templates')

    direction = sum(1 << slot for slot, (i, j) in enumerate(EDGES)
                    if 1 << j in positive[i])
    low = sum(1 << slot for slot, value in enumerate(WITNESSES[8]) if value < 0)
    classes = []
    for active in range(1, 16):
        selected = sum(1 << slot for slot, (i, _) in enumerate(EDGES) if active & (1 << i))
        classes.append(classify((direction & selected) | (low & ~selected)))
    assert all(value in (1, 2) for value in classes)
    values = [10, 4, 20, 10, 20, 4, 2, 2, 1, 1, 1, 10, 1, 100, 1, 1, 1, 1,
              1, 100, 1, 10, 1, 1, 10, 10, 10, 10]
    table = differences(word, edges, values)
    for coalition in range(1, 16):
        assert any((1 if coalition & i else -1)*table[i][coalition & ~i] < 0
                   for i in PLAYERS)
    for h in PLAYERS:
        rivals = [i for i in PLAYERS if i != h]
        assert not surviving_square(table, h, rivals)
        assert three_mixers_excluded(table, h, rivals)

    index = {edge: k for k, edge in enumerate(edges)}
    orbit = {relabel(word, perm, edges, index) for perm in permutations(range(4))}
    assert len(orbit) == 6
    hexagons = [masks(event) for triple in combinations(range(4), 3)
                for event in hexagon_events(edges, triple)]
    ratio_masks = [event for event, _ in ratio_events(edges)]
    for equivalent in orbit:
        assert face_possible(equivalent, edges)
        assert all(equivalent & mask != values for mask, values in hexagons + ratio_masks)
    # Equal magnitudes give the common-minimizer sure equilibrium of the note.
    print('six new sign words with an all-sure obstruction:', sorted(orbit))
    print('W9 word', word, 'outside all previous whole-word events')
    print('hybrid classes for divergent-row masks 1 through 15:', classes)


if __name__ == '__main__':
    main()
