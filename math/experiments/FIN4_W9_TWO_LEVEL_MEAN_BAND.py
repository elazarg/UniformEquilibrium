"""Cover L<=-5/8 and L+H>=-6/5 of the canonical W9 two-level cube.

Run OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_W9_TWO_LEVEL_MEAN_BAND.py.
"""
from collections import Counter
from fractions import Fraction as Q
import numpy as np
from CODEX_CLASS_ATTACK__MATCHED_SPLIT_CONTINUATION import certify_box, propose_table, system
from FIN4_W9_SPLIT_OBSERVER_SLAB import SLABS, certify as four_date

S = tuple(tuple(map(Q,row)) for row in SLABS)
SEED = (1.3,.07,.65)


def direct(a,b,c,d):
    return any(ll<=a and b<=lu and hl<=c and d<=hu for ll,lu,hl,hu in S)


def replay():
    ll = sorted({Q(-1),Q(-5,8)} | {x for r in S for x in r[:2] if Q(-1)<x<Q(-5,8)})
    hh = sorted({Q(-3,5),Q(1,3)} | {x for r in S for x in r[2:] if Q(-3,5)<x<Q(1,3)})
    stack = [(a,b,c,d,0) for a,b in zip(ll,ll[1:]) for c,d in zip(hh,hh[1:])]
    counts = Counter()
    while stack:
        a,b,c,d,depth=stack.pop()
        if b+d < -Q(6,5) or a>d:
            continue
        if direct(a,b,c,d):
            counts['slab']+=1
            continue
        l,h=(a+b)/2,(c+d)/2
        table = [l,l,h,h]
        widths = [(b-a)/2]*2+[(d-c)/2]*2
        success = False
        if h >= Q(-1,3) and max(widths)<=Q(1,25):
            try:
                success = four_date(a,b,c,d)
            except (ArithmeticError,AssertionError,OverflowError,ZeroDivisionError):
                success = False
            if success:
                counts['direct four-date']+=1
                continue
        if max(widths)<=Q(1,100):
            # Estimate a short slot count from distance to the fold.
            gap=float(l+h+Q(4,3))
            target = min(14,max(4,2*round(1.82/max(.12,gap)**.5)))
            order=sorted(range(4,17,2),key=lambda n:abs(n-target))
            native=list(map(float,table))
            for n in order:
                for r in (0,2,1,3):
                    z=propose_table(native,n,SEED,r)
                    rot=lambda v:v[r:]+v[:r]
                    if z is not None and min(system(z,rot(native),False)[1])>0:
                        if certify_box(z,rot(table),rot(widths)):
                            success=True
                            break
                if success:
                    counts[n]+=1
                    break
        if success:
            continue
        if depth>=24:
            raise ArithmeticError(f'Uncertified cell {a,b,c,d}')
        if b-a>=d-c:
            stack.extend(((a,l,c,d,depth+1),(l,b,c,d,depth+1)))
        else:
            stack.extend(((a,b,c,h,depth+1),(a,b,h,d,depth+1)))
    print(counts,flush=True)


if __name__=='__main__':
    replay()
