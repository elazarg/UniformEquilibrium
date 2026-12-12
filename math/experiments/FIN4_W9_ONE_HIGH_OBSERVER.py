"""Test a W9 high-observer interval with two arbitrary opposing observers.

Run OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_W9_ONE_HIGH_OBSERVER.py
with lower and upper bounds for the high player's mate followed by bounds for
the high player. Uncertified cells raise an exception.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from math import ceil, prod

import numpy as np

from CODEX_CLASS_ATTACK__MATCHED_SPLIT_CONTINUATION import certify_box
from CODEX_CLASS_ATTACK__MATCHED_SPLIT_RETURN import Polynomial, linear, rational, system
from FIN4_W9_TWO_LEVEL_EXTERIOR import integer_product
from FIN4_W9_ONE_PAIR_AT_BOTH_EXTREMES import certificate, covered_by_slab


def predicted_box(z, prices, widths, comparisons=system, uncertainty=Q(0)):
    """Exact inward test with an affine prediction for each physical hazard."""
    h = len(z)
    native = list(map(rational,z))+list(prices)
    variables = [Polynomial({():a,(j,):1}) for j,a in enumerate(native)]
    equations, guards = comparisons(variables[:h], variables[h:], True)
    rows = equations+guards
    jx, jp = linear(rows,range(h)), linear(rows,range(h,h+4))
    approximate = np.linalg.inv(np.array(jx[:h], dtype=float))
    round_array = np.vectorize(rational,otypes=[object])
    inverse = round_array(approximate)
    tangent = round_array(-approximate@np.asarray(jp[:h],dtype=float))
    pure = np.array([p[()] for p in rows],dtype=object)
    radii_p = np.asarray(widths,dtype=object)
    motion = abs(tangent)@radii_p
    residual_slope = integer_product(jx,tangent)+jp
    base = abs(inverse @ pure[:h]) + abs(integer_product(inverse,residual_slope[:h]))@radii_p
    base += 2*uncertainty*np.sum(abs(inverse),axis=1)
    defect = abs(np.eye(h,dtype=int)-integer_product(inverse,jx[:h]))
    keys = sorted({k for p in rows for k,v in p.items()
                   if len(k)>=2 and v and all(j<h or widths[j-h]>0 for j in k)})
    raw = np.array([[p.get(k,0) for k in keys] for p in rows],dtype=object)
    coeff = abs(integer_product(inverse,raw[:h]))
    def products(bounds):
        return np.asarray([prod(bounds[i] for i in key) for key in keys])
    b,d,c = [np.asarray(v,dtype=float) for v in (base,defect,coeff)]
    m,theta = np.asarray(motion,dtype=float),np.asarray(widths,dtype=float)
    r = 1.1*b+1e-9
    for _ in range(50):
        required = b+d@r+c@products(np.r_[m+r,theta])
        if np.all(required<r):
            break
        if not np.all(np.isfinite(required)) or max(required)>.2:
            return False
        r = np.maximum(r,1.08*required+1e-9)
    r = np.array([Q(ceil(v*10**12),10**12) for v in r],dtype=object)
    weight = products(list(motion+r)+widths)
    if not np.all(base+defect@r+coeff@weight<r):
        return False
    quiet_error = abs(residual_slope[h:])@radii_p + abs(jx[h:])@r + abs(raw[h:])@weight
    return np.all(pure[h:]>quiet_error+2*uncertainty)


def cover(mate_low, mate_high, high_low, high_high, direct=False):
    if not (-1 <= mate_low <= mate_high <= Q(2,3) and Q(1,3) <= high_low <= high_high <= Q(2,3)):
        raise ValueError('Parameters exceed the canonical interval or the high-observer condition.')
    # The rest of the square has a high observer in each pair.
    remaining = [((mate_low,mate_high), (Q(-1),Q(1,3)), (high_low,high_high), (Q(-1),Q(1,3)))]
    counts = Counter()
    while remaining:
        box = remaining.pop()
        (_, _), (a,b), (_, _), (c,d) = box
        if min(a,c) >= -Q(1, 2):
            counts['two observers'] += 1
            continue
        if covered_by_slab(a,b,c,d) or covered_by_slab(c,d,a,b):
            counts['slab'] += 1
            continue
        center = [(a+b)/2 for a,b in box]
        widths = [(b-a)/2 for a,b in box]
        if max(widths) <= Q(1,12):
            result = certificate(center, widths, certify_box if direct else predicted_box)
            if result is not None:
                counts[result] += 1
                if sum(counts.values()) % 500 == 0:
                    print('Accepted',sum(counts.values()), 'near', list(map(float, center)),flush=True)
                continue
        if max(widths) < Q(1,10**5):
            raise ArithmeticError(('Uncertified cell',box))
        i = widths.index(max(widths))
        a,b = box[i]
        mid = center[i]
        remaining.extend(box[:i]+(interval,)+box[i+1:] for interval in [(mid,b),(a,mid)])
    print('Certified high observer',mate_low,mate_high,high_low,high_high,dict(counts),flush=True)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('bounds', type=Q, nargs=4)
    parser.add_argument('--direct',action='store_true')
    args = parser.parse_args()
    with np.errstate(all='ignore'):
        cover(*args.bounds,direct=args.direct)
