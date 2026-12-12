"""Count W9 residual words having either crossed matching positive on its four edges."""
from itertools import permutations

from FIN4_THREE_CHILDREN_AT_A_NEGATIVE_GRAND import (
    cube, face_events, fan_events, masks, pack_events, residual_count, tree_events,
)
from FIN4_SPARSE_ADVERSE_OBSTRUCTIONS import relabel


def main():
    edges = cube(4)
    index = {edge: k for k, edge in enumerate(edges)}
    baseline = [masks(event) for event in face_events(4, edges, True)]
    baseline += [masks(event) for event in fan_events(4, edges)]
    baseline += [(mask, value) for _, _, _, mask, value in tree_events(edges)]
    baseline += [event for _, event in pack_events(edges, True)]

    def requirements(pairs):
        return {index[1 << j, (1 << i) | (1 << j)]: 1
                for pair in pairs for i, j in (pair, pair[::-1])}

    def count(fixed):
        # Partition by all remaining singleton bits before building the finite bitsets.
        split = [k for k, (lo, _) in enumerate(edges) if lo.bit_count() == 1 and k not in fixed]
        return sum(residual_count(edges, fixed | {k: (word >> j) & 1 for j, k in enumerate(split)},
                                  baseline) for word in range(1 << len(split)))

    # Printed W9 has positive mates 03 and 12.
    left = requirements(((0, 1), (2, 3)))
    right = requirements(((0, 2), (1, 3)))
    single, both = count(left), count(left | right)
    orbit = {relabel(100400127, p, edges, index) for p in permutations(range(4))}
    def passes(word, req):
        return all((word >> k) & 1 for k in req)
    print("One crossed matching, intersection, union:", single, both, 2 * single - both)
    favorites = requirements(((0, 3), (1, 2)))
    no_positive_favorite = (left | right) | {k: 0 for k in favorites}
    print("Full-support exterior with some positive favorite:", both - count(no_positive_favorite))
    print("Volunteer orbit at least once, twice:",
          sum(passes(w, left) or passes(w, right) for w in orbit),
          sum(passes(w, left) and passes(w, right) for w in orbit))


if __name__ == '__main__':
    main()
