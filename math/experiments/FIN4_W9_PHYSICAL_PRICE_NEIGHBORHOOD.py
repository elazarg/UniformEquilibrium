"""Enclose original physical calendars on perturbed W9 native tables.

Run OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_W9_PHYSICAL_PRICE_NEIGHBORHOOD.py.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from functools import partial

import numpy as np

from CODEX_CLASS_ATTACK__MATCHED_SPLIT_CONTINUATION import six_comparisons, system
from FIN4_W9_ONE_HIGH_OBSERVER import predicted_box
from FIN4_W9_ONE_PAIR_AT_BOTH_EXTREMES import certificate


def physical_test(z, native, widths, comparisons=system, uncertainty=Q(1,100000)):
    if comparisons is six_comparisons:
        return predicted_box(z,native,widths,comparisons,uncertainty)
    n = (len(z)-3)//2
    high_value = 8*z[-1]/3
    rates = [high_value/(1+high_value)]
    roster = [(0,)]
    for k in range(n):
        p,h = z[3+2*(n-1-k):5+2*(n-1-k)]
        rates.extend((h,p))
        group = 1-k%2
        roster.append((group,group+2))
    rates.append(z[2])
    roster.append((3,))
    raw = partial(six_comparisons,groups=roster)
    f,g = raw(rates,list(map(float,native)),False)
    if max(map(abs,f))>1e-6 or min(g)<=0:
        return False
    return predicted_box(rates,native,widths,raw,uncertainty)


def cover(width, uncertainty):
    if not 0 <= width <= Q(1,3) or uncertainty < 0:
        raise ValueError('Expected a positive price range within the matched cube.')
    pending = [(Q(-1),Q(2,3),Q(-1),Q(2,3))]
    counts = Counter()
    test = partial(physical_test,uncertainty=uncertainty)
    while pending:
        a,b,c,d = pending.pop()
        center = [-1+width/2,(a+b)/2,Q(2,3)-width/2,(c+d)/2]
        widths = [width/2,(b-a)/2,width/2,(d-c)/2]
        if max(widths) <= Q(1,12):
            result = certificate(center,widths,test)
            if result is not None:
                counts[result] += 1
                if sum(counts.values())%100==0:
                    print('Accepted',sum(counts.values()),float(a),float(c),flush=True)
                continue
        if max(b-a,d-c) < Q(1,10**5):
            raise ArithmeticError(('Uncertified physical price cell',a,b,c,d))
        if b-a >= d-c:
            m = (a+b)/2
            pending.extend([(m,b,c,d),(a,m,c,d)])
        else:
            m = (c+d)/2
            pending.extend([(a,b,m,d),(a,b,c,m)])
    print('Certified physical neighborhood',width,uncertainty,dict(counts),flush=True)


def facet(mate_low, mate_high, width, uncertainty):
    if not -1 <= mate_low <= mate_high <= Q(2,3) or not 0 <= width <= Q(1,3) or uncertainty < 0:
        raise ValueError('Invalid physical facet rectangle.')
    pending = [((mate_low,mate_high),(Q(-1),Q(2,3)),(Q(2,3)-width,Q(2,3)),(Q(-1),Q(2,3)))]
    counts = Counter()
    test = partial(physical_test,uncertainty=uncertainty)
    while pending:
        box = pending.pop()
        center = [(a+b)/2 for a,b in box]
        widths = [(b-a)/2 for a,b in box]
        if max(widths) <= Q(1,12):
            result = certificate(center,widths,test)
            if result is not None:
                counts[result] += 1
                if sum(counts.values())%500 == 0:
                    print('Physical facet',sum(counts.values()),list(map(float,center)),flush=True)
                continue
        if max(widths) < Q(1,10**5):
            raise ArithmeticError(('Uncertified physical facet rectangle',box))
        i = widths.index(max(widths))
        a,b = box[i]
        m = center[i]
        pending.extend(box[:i]+(ab,)+box[i+1:] for ab in [(m,b),(a,m)])
    print('Certified physical facet',mate_low,mate_high,width,uncertainty,dict(counts),flush=True)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--width',type=Q,default=Q(1,100))
    parser.add_argument('--uncertainty',type=Q,default=Q(1,100000))
    parser.add_argument('--facet',type=Q,nargs=2,metavar=('MATE_LOW','MATE_HIGH'))
    args = parser.parse_args()
    with np.errstate(all='ignore'):
        if args.facet is None:
            cover(args.width,args.uncertainty)
        else:
            facet(*args.facet,args.width,args.uncertainty)
