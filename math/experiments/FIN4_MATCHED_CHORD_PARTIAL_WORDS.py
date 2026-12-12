"""Count labeled partial joining words with a matched skeleton and no baseline refinement.

Run python3 math/experiments/FIN4_MATCHED_CHORD_PARTIAL_WORDS.py from the repository root.
"""
from collections import Counter
from itertools import combinations, permutations, product

from FIN4_THREE_CHILDREN_AT_A_NEGATIVE_GRAND import (
    cube, face_events, fan_events, masks, pack_events, tree_events,
)

# The 12 nonzero successors in each row are the matched core of its orientation.
# Vertices are nonempty quitter-set masks in numerical order.
SKELETONS = (
    (0, 0, 0, 5, 13, 14, 6, 12, 8, 11, 15, 4, 9, 10, 7),
    (0, 0, 0, 5, 13, 14, 6, 12, 11, 8, 15, 4, 9, 10, 7),
    (0, 6, 11, 12, 7, 4, 3, 10, 13, 2, 9, 8, 5, 0, 0),
)


def allowed_edges(edges, row):
    """An edge state is +1 for uphill, -1 for downhill and zero for a tie."""
    successor = dict(enumerate(row, 1))
    result = []
    for low, high in edges:
        if successor[low] == high:
            states = (1,)
        elif successor[high] == low:
            states = (-1,)
        else:
            # A selected corner may have only its listed departure.
            states = (0,) + ((1,) if successor[low] == 0 else ())
            states += (-1,) if successor[high] == 0 else ()
        result.append(states)
    return tuple(result)


def matches_baseline(strict, positive, baseline):
    return any(((positive ^ value) & strict & mask) == 0 for mask, value in baseline)


def edge_images(edges):
    for permutation in permutations(range(4)):
        def image(vertex):
            return sum(1 << permutation[j] for j in range(4) if vertex & (1 << j))

        yield tuple(edges.index((image(low), image(high))) for low, high in edges)


def relabel_mask(mask, image):
    return sum(1 << target for j, target in enumerate(image) if mask & (1 << j))


def count_by_completions(choices, baseline):
    words = set()
    for states in product(*choices):
        strict = sum(1 << k for k, value in enumerate(states) if value)
        positive = sum(1 << k for k, value in enumerate(states) if value == 1)
        if not matches_baseline(strict, positive, baseline):
            words.add((strict, positive))
    return words


def count_by_exclusion(choices, baseline):
    """Coefficient of t^d counts d ties. A baseline hits a partial word iff no fixed bit conflicts."""
    def count(conditions):
        coefficients = Counter({0: 1})
        for k, allowed in enumerate(choices):
            options = [
                state for state in allowed if state == 0 or all(
                    not (mask >> k & 1) or (value >> k & 1) == int(state == 1)
                    for mask, value in conditions
                )
            ]
            if not options:
                return Counter()
            updated = Counter()
            for count, n in coefficients.items():
                for state in options:
                    updated[count + int(state == 0)] += n
            coefficients = updated
        return coefficients

    possible = [pattern for pattern in baseline if count([pattern])]
    residual = count([])
    for size in range(1, len(possible) + 1):
        for intersection in combinations(possible, size):
            if size % 2:
                residual.subtract(count(intersection))
            else:
                residual.update(count(intersection))
    return +residual


def main():
    edges = cube(4)
    baseline = {masks(x) for x in face_events(4, edges, True)}
    baseline.update(masks(x) for x in fan_events(4, edges))
    baseline.update((mask, value) for _, _, _, mask, value in tree_events(edges))
    baseline.update(event for _, event in pack_events(edges, True))
    assert len(baseline) == 597
    all_words = set()
    images = tuple(edge_images(edges))
    independent = Counter()
    for row in SKELETONS:
        choices = allowed_edges(edges, row)
        words = count_by_completions(choices, baseline)
        by_ties = Counter(28 - strict.bit_count() for strict, _ in words)
        assert by_ties == count_by_exclusion(choices, baseline)
        family = set()
        placements = set()
        for image in images:
            placed = [None] * len(choices)
            for old, new in enumerate(image):
                placed[new] = choices[old]
            placements.add(tuple(placed))
            family.update(
                (relabel_mask(strict, image), relabel_mask(positive, image))
                for strict, positive in words
            )
        for ties, n in by_ties.items():
            independent[ties] += len(placements) * n
        assert all_words.isdisjoint(family)
        all_words.update(family)
        print('distinct placements', len(placements), 'labeled partial words', len(family))
    exact = Counter(28 - strict.bit_count() for strict, _ in all_words)
    assert exact == independent
    assert [exact[d] for d in range(6, 14)] == [8, 72, 432, 1640, 3624, 4584, 3144, 936]
    assert sum(exact.values()) == 14440
    print('ties, labeled partial words')
    for ties in sorted(exact):
        print(ties, exact[ties])


if __name__ == '__main__':
    main()
