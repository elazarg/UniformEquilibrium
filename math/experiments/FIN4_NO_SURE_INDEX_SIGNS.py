"""Exact determinant-sign census. Run python3 math/experiments/FIN4_NO_SURE_INDEX_SIGNS.py.

NumPy performs only integer arithmetic on arrays whose entries have absolute value <=24.
"""
from functools import lru_cache
from itertools import permutations, product
from math import prod

import numpy as np

from FIN4_JOINING_RAY_DEGREE_CENSUS import classify
from FIN4_TWO_FREE_CORE_SURFACE_WORDS import (
    EDGES, cube, face_events, fan_events, masks, pack_events, tree_events,
)

PLAYERS = range(4)


@lru_cache(None)
def wedge(left, right, size):
    u = np.array(left, dtype=np.int16)[:, None, :]
    v = np.array(right, dtype=np.int16)[None, :, :]
    columns = [u[...,i]*v[...,j]-u[...,j]*v[...,i] for i in range(size)
               for j in range(i+1, size)]
    pairs = np.stack(columns, axis=-1).reshape(-1, len(columns))
    return np.unique(pairs, axis=0)


@lru_cache(None)
def possible_index_signs(rows):
    n = len(rows)
    if n == 2:
        values = wedge(*rows, n)
    elif n == 3:
        w = wedge(*rows[:2], n)
        v = np.array(rows[2], dtype=np.int16)
        values = -(w @ (v[:, [2,1,0]] * np.array([1,-1,1], dtype=np.int16)).T)
    else:
        assert n == 4
        w, v = wedge(*rows[:2], n), wedge(*rows[2:], n)
        values = w @ (v[:, [5,4,3,2,1,0]] * np.array([1,-1,1,1,-1,1], dtype=np.int16)).T
    return int(values.min() < 0) + 2*int(values.max() > 0)


@lru_cache(None)
def coordinate_can_be_isolated(i, j, axes):
    remaining_rows = [r for r in PLAYERS if r != i]
    remaining_cols = [c for c in PLAYERS if c != j]
    return any(all(axes[r]>>c & 1 for r,c in zip(remaining_rows, perm))
               for perm in permutations(remaining_cols))


def run(physical_blank):
    start = int(physical_blank)
    corners = [[m for m in range(start, 16) if m & (1<<i) == 0] for i in PLAYERS]
    row_patterns = range(1, 1 << (len(corners[0])-1))

    @lru_cache(None)
    def positive(i, pattern, corner):
        # The first permitted corner is negative in each normalized row.
        return (pattern<<1) >> corners[i].index(corner) & 1

    @lru_cache(None)
    def restricted(i, pattern, support):
        active = [j for j in PLAYERS if support>>j & 1]
        available = [m for m in corners[i] if not m & ~support]
        yes = [m for m in available if positive(i, pattern, m)]
        no = [m for m in available if not positive(i, pattern, m)]
        vectors = {tuple(((p>>j)&1)-((n>>j)&1) for j in active) for p in yes for n in no}
        return int(bool(no)) + 2*int(bool(yes)), tuple(sorted(vectors))

    forms = {}
    for i in PLAYERS:
        for k in row_patterns:
            difference = set(restricted(i,k,15)[1])
            axes = sum(1<<j for j in PLAYERS if any(
                tuple(sign if r==j else 0 for r in PLAYERS) in difference for sign in (-1,1)))
            one_sided = sum(1<<j for j in PLAYERS if j!=i and
                            not {v[j] for v in difference}.issuperset((-1,1)))
            forms[i,k] = axes,one_sided

    edges = cube(4)
    indices = {(i,m):edges.index((m,m|(1<<i))) for i in PLAYERS for m in range(1,16)
               if not m & (1<<i)}
    baseline = [masks(event) for event in face_events(4,edges,True)]
    baseline += [masks(event) for event in fan_events(4,edges)]
    baseline += [(m,v) for _,_,_,m,v in tree_events(edges)]
    baseline += [event for _,event in pack_events(edges,True)]
    prefiltered = one_sided = 0
    passed, new = set(), set()
    possible_axes = [[m for m in range(1,16) if not m & (1<<i)] for i in PLAYERS]
    for axes in product(*possible_axes):
        must_be_one_sided = [sum(1<<j for j in PLAYERS if i!=j and
                                 coordinate_can_be_isolated(i,j,axes)) for i in PLAYERS]
        choices = [[k for k in row_patterns if forms[i,k][0]==axes[i] and
                    forms[i,k][1] & must_be_one_sided[i] == must_be_one_sided[i]]
                   for i in PLAYERS]
        prefiltered += prod(map(len, choices))
        for patterns in product(*choices):
            full_sign = possible_index_signs(tuple(restricted(i,k,15)[1]
                                                    for i,k in enumerate(patterns)))
            if full_sign == 3:
                continue
            one_sided += 1
            proper = [(15, full_sign)]
            for support in range(1,15):
                active = [i for i in PLAYERS if support>>i & 1]
                if all(restricted(i,patterns[i],support)[0]==3 for i in active):
                    proper.append((support, possible_index_signs(
                        tuple(restricted(i,patterns[i],support)[1] for i in active))))
            for flips in range(0 if physical_blank else 1, 16):
                if physical_blank:
                    donor = sum((positive(i,patterns[i],1<<j) ^ ((flips>>i)&1))<<bit
                                for bit,(i,j) in enumerate(EDGES))
                    if classify(donor) not in (1,2):
                        continue
                for support, signs in proper:
                    positive_bit = 1 if (flips & support).bit_count()%2 else 2
                    if signs & positive_bit and not any(
                        not support>>i&1 and restricted(i,patterns[i],support)[0]
                        == (1 if flips>>i&1 else 2) for i in PLAYERS):
                        break
                else:
                    word = sum((positive(i,patterns[i],m)^((flips>>i)&1))<<bit
                               for (i,m),bit in indices.items())
                    passed.add(word)
                    if all(word&m!=v for m,v in baseline):
                        new.add(word)
    actual = (prefiltered, one_sided, len(passed), len(new))
    expected = (7101,64,296,0) if physical_blank else (7679,128,472,0)
    assert actual == expected
    print('Physical zero' if physical_blank else 'Perturbed strict blank', actual)


if __name__ == '__main__':
    run(False)
    run(True)
