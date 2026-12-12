"""Certify the two-level matched W9 cube on its near-diagonal low square.

Run python3 math/experiments/FIN4_W9_NEAR_DIAGONAL_SPLIT_LEVELS.py triangle
and repeat with upper instead of triangle.
The old rational return checker prices all four receipts independently
inside each accepted leaf, even though the requested cover ties both lows
and both highs. Float arithmetic proposes witnesses only.
"""
import argparse
from collections import Counter
from fractions import Fraction as Q

import numpy as np

from CODEX_CLASS_ATTACK__MATCHED_SPLIT_CONTINUATION import certify_box, propose_table
from CODEX_CLASS_ATTACK__MATCHED_SPLIT_RETURN import system


def candidates(low, high):
    table = [float(low), float(low), float(high), float(high)]
    # Periods increase towards the lower corner. All non-None returns must
    # still be enclosed and checked by certify_box at the actual leaf.
    seed = (1.3, .07, .65)
    found = []
    lengths = (4, 6, 8, 10) if high >= Q(-1, 2) else (8, 10, 12, 14, 6, 16, 18, 20)
    for length in lengths:
        for rotation in (0, 1, 2, 3):
            rotated = table[rotation:] + table[:rotation]
            with np.errstate(all='ignore'):
                point = propose_table(table, length, seed, rotation)
            if point is None:
                continue
            margin = min(system(point, rotated, False)[1])
            if margin > 0:
                found.append((margin, length, rotation, point))
                if margin > .015:
                    break
        if found and len({row[1] for row in found}) >= 2:
            break
    return [(n, r, z) for _, n, r, z in sorted(found, key=lambda row: -row[0])]


def replay(region):
    lo, mid = Q(-5, 8), Q(-1, 2)
    if region == "triangle":
        stack = [(lo, mid, lo, mid, 0)]
    else:
        stack = [(lo, Q(-3,5), mid, Q(-1,10), 0),
                 (Q(-3,5), Q(-573,1000), mid, Q(-8,25), 0)]
    counts = Counter()
    deepest = 0
    while stack:
        a, b, c, d, depth = stack.pop()
        if a > d:
            continue  # This whole cell lies outside L <= H.
        lo, hi = (a+b)/2, (c+d)/2
        centers = [lo, lo, hi, hi]
        widths = [(b-a)/2]*2 + [(d-c)/2]*2
        ok = False
        if max(widths) <= Q(1, 250):
            for length, rotation, point in candidates(lo, hi):
                center = centers[rotation:] + centers[:rotation]
                width = widths[rotation:] + widths[:rotation]
                if certify_box(point, center, width):
                    counts[length] += 1
                    deepest = max(deepest, depth)
                    ok = True
                    break
        if ok:
            continue
        if depth >= 24:
            raise ArithmeticError(f'Uncovered at {a,b,c,d}')
        if b-a >= d-c:
            stack.extend(((a,lo,c,d,depth+1), (lo,b,c,d,depth+1)))
        else:
            stack.extend(((a,b,c,hi,depth+1), (a,b,hi,d,depth+1)))
    print('Accepted boxes by number of joint dates:', sorted(counts.items()))
    print('Maximum bisection depth:', deepest)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('region', choices=('triangle','upper'))
    replay(parser.parse_args().region)
