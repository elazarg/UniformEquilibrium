"""Replay the sure-opening interval counts. Run from the repository root with Python 3."""
from functools import lru_cache
from itertools import combinations, permutations

from FIN4_THREE_CHILDREN_AT_A_NEGATIVE_GRAND import (
    cube, face_events, fan_events, joining_conditions, masks, pack_events, residual_count,
    tree_events,
)


def main():
    edges = cube(4)
    baseline = [masks(event) for event in face_events(4, edges, True)]
    baseline += [masks(event) for event in fan_events(4, edges)]
    baseline += [(mask, value) for _, _, _, mask, value in tree_events(edges)]
    baseline += [event for _, event in pack_events(edges, True)]
    assignments = []
    smaller = {}
    for h, a, b, c in permutations(range(4)):
        fixed = joining_conditions(edges, h, a, b, c)
        fixed[edges.index((1 << b, (1 << b) | (1 << a)))] = 1
        assert len(fixed) == 14
        mirror = joining_conditions(edges, a, h, b, c)
        mirror[edges.index((1 << b, (1 << b) | (1 << h)))] = 1
        assert mirror == fixed
        if h > a:
            continue
        cube_key = tuple(sorted(fixed.items()))
        assert cube_key not in assignments
        assignments.append(cube_key)
        child_signs = fixed.copy()
        for k, (low, high) in enumerate(edges):
            if (high ^ low) != (1 << c) and low & (1 << c):
                child_signs[k] = 1
        assert len(child_signs) == 23
        smaller[h, a, b, c] = tuple(sorted(child_signs.items()))

    @lru_cache(None)
    def count(fixed):
        return residual_count(edges, dict(fixed), baseline)

    assert len(assignments) == 12
    assert all(count(cube_key) == 11244 for cube_key in assignments)
    total = 0
    for size in range(1, 13):
        for selected in combinations(assignments, size):
            entries = set().union(*selected)
            if len(dict(entries)) == len(entries):
                total += (-1)**(size-1) * count(tuple(sorted(entries)))
    assert any(all((100400127 >> k) & 1 == expected for k, expected in assignment)
               for assignment in assignments)
    assert total == 134928 == 12 * 11244
    assert all(count(cube_key) == 30 for cube_key in smaller.values())
    from FIN4_SINGLETON_SIGN_CLASSES import EDGES, WITNESSES
    applicable = {}
    for column, entries in enumerate(WITNESSES, 1):
        singleton = dict(zip(EDGES, entries))
        orders = [(h,a,b,c) for h,a,b,c in smaller
                  if min(singleton[h,a],singleton[a,h]) > 0
                  and max(singleton[i,j] for i in (h,a) for j in (b,c)) < 0]
        if orders:
            # All 14-sign placements have disjoint residual parts, proved above.
            applicable[column] = 30 * len(orders)
    assert applicable == {2:60,4:60,7:60,9:120,10:60,20:60}
    print("Reciprocal-core two-component refinements:", applicable)
    print("Each volunteer pair and ordered outsiders:", 11244)
    print("Distinct baseline residuals over all twelve placements:", total)


if __name__ == '__main__':
    main()
