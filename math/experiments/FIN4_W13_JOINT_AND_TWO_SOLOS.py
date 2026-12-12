"""Run python3 math/experiments/FIN4_W13_JOINT_AND_TWO_SOLOS.py."""
from fractions import Fraction as Q
from math import prod

import numpy as np

from CODEX_CLASS_ATTACK__MATCHED_SPLIT_RETURN import Polynomial
from GENERAL_RETURN__W13_COUPLED_DELETION_CHECK import FIRST


def comparisons(rows, q):
    stages = [{0: q[0], 2: q[1]}, {1: q[2]}, {3: q[3]}]
    def distribution(active):
        d = {0: 1}
        for i, t in active.items():
            d = {**{s: w*(1-t) for s,w in d.items()},
                 **{s | (1<<i): w*t for s,w in d.items()}}
        return d
    dists = [distribution(stage) for stage in stages]
    h = [d[0] for d in dists]
    used = set()
    def reward(i, s):
        if s.bit_count() > 1:
            used.add((i,s))
        return rows[i][s]
    raw = [[sum(w*reward(i,s) for s,w in d.items() if s) for i in range(4)] for d in dists]
    denominator = 1 - prod(h)
    equal, guard = [], []
    for k, stage in enumerate(stages):
        a,b = (k+1)%3, (k+2)%3
        for i in range(4):
            child = raw[a][i] + h[a]*raw[b][i] + h[a]*h[b]*raw[k][i]
            rivals = distribution({j:t for j,t in stage.items() if j!=i})
            forced = sum(w*(reward(i,s)-reward(i,s | (1<<i))) for s,w in rivals.items())
            margin = denominator*forced + rivals[0]*child
            (equal if i in stage else guard).append(margin)
    return equal, guard, used


def check():
    center = [Q(v,10**9) for v in (113031933,144030880,105159900,123141329)]
    radius = Q(1,10**7)
    q = [Polynomial({(): c, (j,): 1}) for j,c in enumerate(center)]
    equal, guard, used = comparisons(FIRST,q)
    assert len(used) == 16 and len(equal) == 4 and len(guard) == 8
    jac = [[float(f[(j,)]) for j in range(4)] for f in equal]
    inverse = [[Q(round(x*10**8),10**8) for x in row] for row in np.linalg.inv(jac)]
    for j,row in enumerate(inverse):
        residual = Polynomial({(j,): 1}) - sum(a*f for a,f in zip(row,equal))
        error = sum(abs(a)*radius**len(key) for key,a in residual.items())
        assert error < radius/10
        derivative = sum(len(key)*abs(a)*radius**(len(key)-1)
                         for key,a in residual.items() if key)
        assert derivative < Q(1,1000)
    for f in guard:
        assert f[()] - sum(abs(a)*radius**len(key) for key,a in f.items() if key) > Q(1,200)
    print('Four contacts, eight strict guards, 16 higher entries used, 28 unrestricted.')


if __name__ == '__main__':
    check()
