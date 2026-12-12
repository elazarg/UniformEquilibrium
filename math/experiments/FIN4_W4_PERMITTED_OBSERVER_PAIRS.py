"""Run python3 math/experiments/FIN4_W4_PERMITTED_OBSERVER_PAIRS.py."""
from collections import Counter
from itertools import product

from FIN4_TWO_FREE_CORE_SURFACE_WORDS import (
    cube, face_events, fan_events, masks, pack_events, residual_count, tree_events,
)


def main():
    edges = cube(4)
    baseline = [masks(e) for e in face_events(4, edges, True)]
    baseline += [masks(e) for e in fan_events(4, edges)]
    baseline += [(m, v) for _, _, _, m, v in tree_events(edges)]
    baseline += [e for _, e in pack_events(edges, True)]
    A,B,D,C = 0,2,1,3

    def slot(i, rival_mask):
        return edges.index((rival_mask, rival_mask | (1 << i)))

    fixed = {slot(i, 1 << j): int((i, j) in ((A,C),(C,A)))
             for i in range(4) for j in range(4) if i != j and (i != C or j == A)}
    both_refuse = {**fixed, slot(B, (1<<A)|(1<<C)):0, slot(D, (1<<A)|(1<<C)):0}
    assert residual_count(edges, both_refuse, baseline) == 0
    counts = Counter()
    for bc, dc in product(range(4), repeat=2):
        signs = fixed.copy()
        for j, value in ((B,bc),(D,dc)):
            for pos, i in enumerate(i for i in (0,1,2) if i != j):
                signs[slot(i, (1<<C)|(1<<j))] = (value>>pos)&1
        counts[bool(bc), bool(dc)] += residual_count(edges, signs, baseline)
    assert counts == {(False,False):2060,(True,False):6088,
                      (False,True):6088,(True,True):15617}
    assert sum(counts.values()) == 29853
    force_d = {**fixed, slot(B, (1<<A)|(1<<C)):0, slot(C, (1<<A)|(1<<B)):1}
    word = 594980
    assert residual_count(edges, force_d, baseline) == 4844
    assert all((word>>k)&1 == sign for k,sign in force_d.items())
    assert all(word&m != value for m,value in baseline)
    print('W4 middle, permitted BC and DC:', sorted(counts.items()))
    print('D necessary after B invades AC: 4844 residual words, including', word)


if __name__ == '__main__':
    main()
