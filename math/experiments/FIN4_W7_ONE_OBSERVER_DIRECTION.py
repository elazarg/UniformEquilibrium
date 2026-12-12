"""Run python3 math/experiments/FIN4_W7_ONE_OBSERVER_DIRECTION.py at the root."""
from fractions import Fraction as F
from math import prod
from itertools import permutations

from FIN4_W7_RECRUITING_BETWEEN_SURE_FACES import (
    Iv, Jet, D, SECOND_SMALL, EDGES, WITNESSES, PLAYERS, cube, differences, float_inverse,
)

G = {(1 << i, 1 << j): v for (i, j), v in zip(EDGES, WITNESSES[6])}
ROW = differences(37002425, cube(4), SECOND_SMALL)
ROW[2][9], ROW[8][5], ROW[2][8], ROW[2][5], ROW[8][7] = (
    F(-1, 4), F(11, 8), F(-11, 10), F(15, 8), F(199, 200))


def fields(x, h, rate, scale):
    result = []
    for i in PLAYERS:
        total = joined = passive = 0
        for mask, increment in ROW[i].items():
            if not mask:
                continue
            mass = prod(v for j, v in zip(PLAYERS, x) if j & mask)
            mass *= scale**(mask.bit_count()-1) if isinstance(scale, (float, int, F)) else (
                1, scale, scale*scale)[mask.bit_count()-1]
            total += mass
            passive += G.get((i, mask), 0)*mass
            joined += (-h if (i, mask) == (4, 1) else increment)*mass
        result.append(passive-total*joined*(1 if i == 4 else rate))
    return result


def jacobian(field, point):
    cols = []
    for j in range(len(point)):
        positive, negative = point.copy(), point.copy()
        positive[j] += 1e-6
        negative[j] -= 1e-6
        cols.append([(p-n)/2e-6 for p, n in zip(field(positive), field(negative))])
    return list(zip(*cols))


def proposal(field, initial):
    v = initial.copy()
    for _ in range(18):
        f = field(v)
        inv = float_inverse(jacobian(field, v))
        if max(map(abs, f)) < 1e-14:
            break
        v = [c-sum(a*b for a, b in zip(row, f)) for c, row in zip(v, inv)]
    den = 2**32
    return ([F(round(c*den), den) for c in v],
            [[F(round(c*den), den) for c in row] for row in inv])


def certify_box(point, inverse, radius, field, displacements=None):
    intervals = [Iv.box(x, radius) for x in point]
    n = len(point)
    if min(v.lo for v in intervals) <= 0:
        return False
    center_residual = field(list(map(Iv, point)))
    x = [Jet(v, [Iv(int(i == j)) for j in range(n)]) for i, v in enumerate(intervals)]
    rows = field(x)
    for i, coeffs in enumerate(inverse):
        displacement = sum(a*f for a, f in zip(coeffs, center_residual))
        jac = [Iv(int(i == j))-sum(a*f.d[j] for a, f in zip(coeffs, rows)) for j in range(n)]
        norm = F(sum(v.absupper() for v in jac), D)
        displacement_bound = F(displacement.absupper(), D) if displacements is None else displacements[i]
        if norm >= F(3, 4) or displacement_bound+radius*norm >= radius:
            return False
    return True


def small_four():
    # e = K/k_Z, t = 1/K; the actual odds are et*x.
    cells = [(F(0), F(11, 10), F(0), F(2, 3), F(0), F(1, 21))]
    accepted = 0
    while cells:
        hl, hr, el, er, tl, tr = cells.pop()
        hm, em, tm = (hl+hr)/2, (er+el)/2, (tr+tl)/2
        wh, we, wt = (hr-hl)/2, (er-el)/2, (tr-tl)/2
        if we <= F(1, 24) and wh < F(1, 8):
            fp = lambda v: fields(v, float(hm), float(em), float(em*tm))
            guess = 1/(3*(2-float(hm)))
            e = float(em)
            init = [guess/(1+(k*e)**p) for k,p in
                    ((14,1.35),(8,1.2),(3,1.1),(6.5,1.19))]
            point, inverse = proposal(fp, init)
            h, e, t = Iv.box(hm, wh), Iv.box(em, we), Iv.box(tm, wt)
            interval_field = lambda v: fields(v, h, e, e*t)
            # Larger cells at high scales need a smaller absolute radius because
            # the smallest state coordinate itself decreases there.
            hp, ep, tp = [Jet(v,[Iv(int(i==j)) for j in range(3)])
                          for i,v in enumerate((h,e,t))]
            param = fields(point, hp, ep, ep*tp)
            at_center = fields(point, hm, em, em*tm)
            weights = [(wh,we,wt)[j]*max(
                F(sum(k*f.d[j] for k,f in zip(row,param)).absupper(),D) for row in inverse)
                       for j in range(3)]
            displacements = [abs(sum(k*f for k,f in zip(row,at_center)))+sum(
                width*F(sum(k*f.d[j] for k,f in zip(row,param)).absupper(),D)
                for j,width in enumerate((wh,we,wt))) for row in inverse]
            radius = min(min(point)/6, 3*max(displacements))
            if certify_box(point, inverse, radius, interval_field, displacements):
                accepted += 1
                continue
            split = weights.index(max(weights))
        else:
            split = 1 if we > F(1,24) else 0
        assert wh+we+wt > F(1, 2**16), (hl,hr,el,er,tl,tr)
        if split == 1:
            cells.extend(((hl,hr,el,em,tl,tr), (hl,hr,em,er,tl,tr)))
        elif split == 0:
            cells.extend(((hl,hm,el,er,tl,tr), (hm,hr,el,er,tl,tr)))
        else:
            cells.extend(((hl,hr,el,er,tl,tm), (hl,hr,el,er,tm,tr)))
    return accepted


def triple():
    accepted = 0
    cells = [(F(0), F(1, 21))]
    while cells:
        lo, hi = cells.pop()
        mid, width = (lo+hi)/2, (hi-lo)/2
        t = Iv.box(mid, width)
        def eq(v, scale):
            data = fields([v[0], v[1], 0, v[2]], 0, 1, scale)
            return [data[i] for i in (0, 1, 3)]
        point, inverse = proposal(lambda x:eq(x, float(mid)), [.33, .20, .14])
        radius = width
        if certify_box(point, inverse, radius, lambda x:eq(x,t)):
            x,y,w = [Iv.box(v,radius) for v in point]
            total = x+y+w+t*(x*y+x*w+y*w)+t*t*x*y*w
            joined0 = y+w+t*(-x*y+5*x*w-4*y*w)-t*t*x*y*w
            base = x+y-w
            if ((joined0-F(11,10)*x).hi < 0 and base.lo>0
                    and (F(2,3)*base-total*joined0).lo>0):
                accepted += 1
                continue
        assert width > F(1,2**18)
        cells.extend(((lo,mid),(mid,hi)))
    return accepted


def local_contact():
    t = F(1, 128)
    def eq(v):
        rows = fields([v[0],v[1],0,v[2]], 0, 1, t)
        return [rows[i] for i in (0,1,3)]
    point, inverse = proposal(eq, [.33,.20,.14])
    radius = F(1,10**8)
    assert certify_box(point,inverse,radius,eq)
    a,b,c = [Iv.box(v,radius) for v in point]
    total = a+b+c+t*(a*b+a*c+b*c)+t*t*a*b*c
    j0 = b+c+t*(-a*b+5*a*c-4*b*c)-t*t*a*b*c
    hstar = (j0-(a+b-c)/(125*total))/a
    assert hstar.lo > F(10007,10000)*D and hstar.hi < F(10008,10000)*D

    def determinant(matrix):
        result = 0
        for perm in permutations(range(len(matrix))):
            inversions = sum(j>k for u,j in enumerate(perm) for k in perm[u+1:])
            result += (-1)**inversions * prod(row[col] for row,col in zip(matrix,perm))
        return result

    for extra in (0,20000):
        jets = [Jet(v,[Iv(int(i==j)) for j in range(4)])
                for i,v in enumerate((a,b,Iv(0),c))]
        rows = fields(jets, hstar, 1, t)
        rows[2] = 125*rows[2]-124*(jets[0]+jets[1]-jets[3])
        rows[0] += (extra*t)*jets[1]*jets[2]
        active = (0,1,3)
        M = [v.d for v in rows]
        schur = determinant(M)/determinant([[M[i][j] for j in active] for i in active])
        if extra:
            assert schur.lo > 19*D and schur.hi < 20*D
        else:
            assert schur.lo > -68*D and schur.hi < -67*D
    print('The local four-player branch enters opposite sides at P_X(YZ)=0 and 20000.')


if __name__ == '__main__':
    local_contact()
    print('Quiet-observer triple for h>=11/10 or K/k_Z>=2/3:',triple(),'closed cells.')
    print('Four proper at 0<=h<=11/10, 0<=K/k_Z<=2/3, 0<=1/K<=1/21:',
          small_four(),'closed boxes.')
