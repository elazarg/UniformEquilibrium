"""Replay the singleton-sign and row-order certificate for all residual joining words.

Run python3 math/experiments/FIN4_THIRD_IDENTITY_IN_EVERY_RESIDUAL_WORD.py.
The all-sure census and the nonsure equilibrium-direction theorem are separate inputs.
"""

from itertools import combinations, permutations

from FIN4_SINGLETON_SIGN_CLASSES import EDGES, I, WITNESSES, sign_orbit


def positive_mask(values):
    return sum(1 << k for k, value in enumerate(values) if value > 0)


DONORS = tuple(sum(1 << k for k, (_, j) in enumerate(EDGES) if j == donor) for donor in I)
PAIRS = tuple(
    sum(1 << k for k, edge in enumerate(EDGES) if set(edge) == {a, b})
    for a, b in combinations(I, 2)
)
RANKS = tuple(permutations(I))


def excludes_all_solos(joins, singletons):
    uncovered = []
    for donor_bits in DONORS:
        if joins & ~singletons & donor_bits:
            continue
        hostile = [i for k, (i, _) in enumerate(EDGES) if (donor_bits & ~singletons) >> k & 1]
        favorable_join = [i for k, (i, _) in enumerate(EDGES) if (donor_bits & joins) >> k & 1]
        uncovered.append((hostile, favorable_join))
    return any(
        all(max(ranks[i] for i in h) > min(ranks[i] for i in f) for h, f in uncovered)
        for ranks in RANKS
    )


def covered(joins, singletons):
    return all((joins ^ singletons) & pair for pair in PAIRS) and excludes_all_solos(joins, singletons)


def main():
    invaded = {mask for mask in range(1 << len(EDGES)) if all(mask & donor for donor in DONORS)}
    assert len(invaded) == 7**4
    selected = {}
    for index in (1, 7):
        placements = {positive_mask(row) for row in sign_orbit(WITNESSES[index - 1])}
        selected[index] = {d for d in invaded if any(covered(d, g) for g in placements)}
    assert len(selected[1]) == 2374 and len(selected[7]) == 2368
    assert selected[1] | selected[7] == invaded
    print("W1: 2374; W7: 2368; union: all 2401 invaded singleton joining patterns.")


if __name__ == "__main__":
    main()


def w9_four_actor_counts():
    from FIN4_THREE_CHILDREN_AT_A_NEGATIVE_GRAND import (
        cube, face_events, fan_events, masks, pack_events, tree_events,
    )

    edges = cube(4)
    events = [masks(event) for event in face_events(4, edges, True)]
    events.extend(masks(event) for event in fan_events(4, edges))
    events.extend((mask, value) for _, _, _, mask, value in tree_events(edges))
    events.extend(event for _, event in pack_events(edges, True))
    mate = (3, 2, 1, 0)
    lower, hostile_pairs = {}, {}
    for bit, (lo, hi) in enumerate(edges):
        owner = (hi ^ lo).bit_length() - 1
        if lo.bit_count() == 1:
            lower[bit] = int(lo != 1 << mate[owner])
        if lo.bit_count() == 2 and not lo & (1 << mate[owner]):
            hostile_pairs[bit] = 1

    hostile_singletons = {k: v for k, v in lower.items() if v}
    cases = (
        ("reversed singleton signs", lower, 10993),
        ("reversed singleton signs and positive hostile pair joins", lower | hostile_pairs, 224),
        ("positive hostile singleton and pair joins", hostile_singletons | hostile_pairs, 3072),
    )
    for label, fixed, expected in cases:
        fixed_bits = sum(1 << k for k in fixed)
        positive = sum(value << k for k, value in fixed.items())
        remaining = [(mask & ~fixed_bits, value & ~fixed_bits)
                     for mask, value in events if mask & positive == value & fixed_bits]
        words = [0]
        for k in range(28):
            if k not in fixed:
                words += [word | (1 << k) for word in words]
        count = sum(not any(word & mask == value for mask, value in remaining)
                    for word in words)
        assert count == expected
        print(f"W9 with {label}: {count} residual words.")


if __name__ == "__main__":
    w9_four_actor_counts()
