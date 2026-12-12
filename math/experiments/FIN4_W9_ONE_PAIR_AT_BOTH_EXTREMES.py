"""Cover one matched pair at both extremes and an arbitrary opposite pair.

Run OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_W9_ONE_PAIR_AT_BOTH_EXTREMES.py.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q

import numpy as np

from CODEX_CLASS_ATTACK__MATCHED_SPLIT_CONTINUATION import certify_box, propose_table, six_comparisons, system
from FIN4_W9_SPLIT_OBSERVER_SLAB import SLABS

SLAB_BOXES = tuple(tuple(map(Q, row)) for row in SLABS)


def covered_by_slab(a, b, c, d):
    return any(first <= a <= b <= last and low <= c <= d <= high
               for first, last, low, high in SLAB_BOXES)


def six_date(center, widths, rotation, verify=certify_box):
    indices = [(rotation+j)%4 for j in range(4)]
    table = [center[j] for j in indices]
    native = list(map(float, table))
    z = np.array([.55,.43,.49,.285,.3,.66,.63,.72,.846])
    for _ in range(25):
        f = np.array(six_comparisons(z, native, False)[0])
        size = max(abs(f))
        if size < 1e-10:
            return min(six_comparisons(z, native, False)[1]) > 0 and verify(
                z, table, [widths[j] for j in indices], six_comparisons)
        derivative = np.column_stack([(six_comparisons(z+dx,native,False)[0]-f)/1e-7
                                      for dx in np.eye(9)*1e-7])
        try:
            step = np.linalg.solve(derivative, f)
        except np.linalg.LinAlgError:
            return False
        for k in range(7):
            trial = z-step/2**k
            if max(map(abs, six_comparisons(trial,native,False)[0])) < size:
                z = trial
                break
        else:
            return False
    return False


def certificate(center, widths, verify=certify_box):
    native = list(map(float, center))
    for visits in (4, 0, 6, 2, 8, 10, 12):
        for rotation in (0, 3, 2, 1):
            if visits == 0:
                if six_date(center, widths, rotation, verify):
                    return 'interleaved six'
                continue
            hazards = propose_table(native, visits, (1.3, .07, .65), rotation)
            indices = [(rotation+j)%4 for j in range(4)]
            if hazards is None or min(system(hazards, [native[j] for j in indices], False)[1]) <= 0:
                continue
            if verify(hazards, [center[j] for j in indices], [widths[j] for j in indices]):
                return visits
    return None


def cover(width):
    if not 0 <= width < Q(1, 3):
        raise ValueError("The fixed high must stay above 1/3.")
    # Other cells have a high observer in each matched pair.
    pending = [(Q(-1), Q(1, 3), Q(-1), Q(1, 3), 0)]
    counts = Counter()
    while pending:
        a, b, c, d, depth = pending.pop()
        if min(a, c) >= -Q(1, 2):
            counts['two observers'] += 1
            continue
        if covered_by_slab(a, b, c, d) or covered_by_slab(c, d, a, b):
            counts['slab'] += 1
            continue
        center = [-1+width/2, (a+b)/2, Q(2, 3)-width/2, (c+d)/2]
        widths = [width/2, (b-a)/2, width/2, (d-c)/2]
        result = certificate(center, widths) if max(widths) <= Q(1, 12) else None
        accepted = result is not None
        if accepted:
            counts[result] += 1
            if sum(counts.values()) % 250 == 0:
                print('Accepted', sum(counts.values()), 'near', float(a), float(c), flush=True)
            continue
        if depth >= 28:
            raise ArithmeticError(('Uncertified cell', a, b, c, d))
        if b-a >= d-c:
            midpoint = (a+b)/2
            pending.extend([(midpoint,b,c,d,depth+1),(a,midpoint,c,d,depth+1)])
        else:
            midpoint = (c+d)/2
            pending.extend([(a,b,midpoint,d,depth+1),(a,b,c,midpoint,depth+1)])
    print('Certified the opposite square', dict(counts), flush=True)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--width', type=Q, default=Q(0))
    args = parser.parse_args()
    with np.errstate(all='ignore'):
        cover(args.width)
