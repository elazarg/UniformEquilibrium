"""Check six eligible singleton columns and the strict core word subcubes.

Run python3 math/experiments/FIN4_TWO_FREE_CORE_SURFACE_WORDS.py at the root.
See FIN4_POSITIVE_SWITCH__TWO_FREE_ROWS_FROM_A_COMPACT_CORE_SURFACE.md.
"""

from itertools import combinations, product

from FIN4_JOINING_TREE_CENSUS import cube, face_events, fan_events, masks, tree_events
from FIN4_SEVERAL_ADVERSE_CORNERS_CENSUS import pack_events
from FIN4_SINGLETON_SIGN_CLASSES import EDGES, WITNESSES, canonical


def residual_count(edges, required, baseline):
    """Mark all matching baseline subcubes in the free binary coordinates."""
    free = [slot for slot in range(len(edges)) if slot not in required]
    fixed_mask = sum(1 << i for i in required)
    fixed_value = sum(sign << i for i, sign in required.items())
    n = 1 << len(free)
    universe = (1 << n) - 1
    # In assignment order bit j denotes whether the j-th free-coordinate
    # assignment satisfies the pattern. Powers-of-two periods are exact.
    positive = []
    for j in range(len(free)):
        length = 1 << j
        positive.append((universe // ((1 << length) + 1)) << length)
    uncovered = universe
    for mask, value in baseline:
        if (value ^ fixed_value) & mask & fixed_mask:
            continue
        hit = universe
        for j, slot in enumerate(free):
            if mask & (1 << slot):
                hit &= positive[j] if value & (1 << slot) else universe ^ positive[j]
        uncovered &= universe ^ hit
    return uncovered.bit_count()


def main():
    positive_cores = {}
    for label, entries in enumerate(WITNESSES, 1):
        g = [[0]*4 for _ in range(4)]
        for (i, j), value in zip(EDGES, entries):
            g[i][j] = value
        matches = [pair for pair in combinations(range(4), 2)
                   if all(g[i][j] > 0 for i, j in [pair, pair[::-1]])
                   and all(g[i][j] < 0 for i in pair for j in range(4) if j not in pair)]
        if matches:
            positive_cores[label] = matches
            print('W', label, canonical(g), matches)
    assert positive_cores == {2: [(1, 3)], 4: [(0, 3)], 7: [(1, 3)],
                              9: [(0, 3), (1, 2)], 10: [(1, 2)], 20: [(0, 3)]}

    edges = cube(4)
    baseline = [masks(event) for event in face_events(4, edges, True)]
    baseline.extend(masks(event) for event in fan_events(4, edges))
    baseline.extend((m, v) for _, _, _, m, v in tree_events(edges))
    baseline.extend(event for _, event in pack_events(edges, True))

    signs = {i: int(hi ^ lo == 2 and lo != 9) for i, (lo, hi) in enumerate(edges)
             if hi ^ lo in (2, 4)}
    assert len(signs) == 14
    witness = 100797065
    assert all((witness >> i) & 1 == sign for i, sign in signs.items())
    assert all(witness & m != v for m, v in baseline)
    small = residual_count(edges, signs, baseline)
    assert small == 2048
    print('All-scale one-negative-pair pattern:', small, 'residual of', 1 << 14,
          'witness', witness)

    reduced_slots = [edges.index((lo, lo | owner)) for owner, rivals in
                     [(1, (2, 8, 10)), (8, (1, 2, 3))] for lo in rivals]
    patterns = []
    for bits in product((0, 1), repeat=6):
        n = residual_count(edges, signs | dict(zip(reduced_slots, bits)), baseline)
        assert n in (0, 256)
        if n:
            patterns.append(''.join(map(str, bits)))
    assert patterns == ['001010', '001011', '011010', '011011',
                        '100001', '100101', '101001', '101101']
    print('Reduced hard three-player words with 256 extensions each:', patterns)

    def positive_tail_count(sigma_b, sigma_c):
        # This relabeling has A=1,D=2,B=0,C=3. Require the two singletons
        # in each leaf. Either choice of the leaf solved by a quadratic works.
        bit = lambda owner, lo: edges.index((lo, lo | owner))
        fixed = signs | {bit(1, 8): int(not sigma_b), bit(1, 4): sigma_b,
                         bit(8, 1): int(not sigma_c), bit(8, 4): sigma_c}
        left = {bit(1, 12): sigma_b}
        right = {bit(8, 5): sigma_c}
        return (residual_count(edges, fixed | left, baseline)
                + residual_count(edges, fixed | right, baseline)
                - residual_count(edges, fixed | left | right, baseline))

    positive_tails = {}
    for label, pairs in positive_cores.items():
        g = dict(zip(EDGES, WITNESSES[label-1]))
        for pair in pairs:
            for a, d in (pair, pair[::-1]):
                b, c = sorted(set(range(4)) - set(pair))
                if g[b, c]*g[b, d] < 0 and g[c, b]*g[c, d] < 0:
                    positive_tails[label, a, d] = positive_tail_count(
                        int(g[b, c] > 0), int(g[c, b] > 0))
    assert positive_tails == {(4, 0, 3): 96, (7, 1, 3): 96, (9, 0, 3): 192,
                              (9, 3, 0): 192, (9, 1, 2): 192, (9, 2, 1): 192,
                              (10, 2, 1): 192}
    print('Three-player positive tails by (W,A,D):', positive_tails)

    singleton_signs = {i: sign for i, sign in signs.items() if edges[i][0].bit_count() == 1}
    assert len(singleton_signs) == 6
    # The high-scale test fixes exactly the six singleton increments.
    large = residual_count(edges, singleton_signs, baseline)
    assert large == 1147240
    print('One fixed ordered large-scale core:', large, 'residual of', 1 << 22)
    second = {i: int(hi ^ lo == 1 and lo != 6) for i, (lo, hi) in enumerate(edges)
              if hi ^ lo in (1, 8)}
    all_four = signs | second
    high_intersection = residual_count(edges, {i: sign for i, sign in all_four.items()
                                      if edges[i][0].bit_count() == 1}, baseline)
    all_scale_intersection = residual_count(edges, all_four, baseline)
    # Within a single core the two ordered sign cases are disjoint. Between
    # the two disjoint pairs all four intersections are equal by relabeling.
    print('W9 ordered-core unions, large/all scales:',
          4*(large-high_intersection), 4*(small-all_scale_intersection))


if __name__ == '__main__':
    main()
