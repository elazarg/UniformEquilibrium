"""Cover the positive side of a W9 fold up to the long-period finite calendars.

Run OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_W9_TRANSVERSE_RETURN_AT_NEGATIVE_FIVE_SIXTHS.py.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from math import sqrt
import numpy as np

from CODEX_CLASS_ATTACK__MATCHED_SPLIT_CONTINUATION import certify_box, propose_table, system
from FIN4_W9_COMPLETE_INTERIOR_FOLD_ARC import FoldTile, I, candidate, moving_chart, operation, rational, tube

LOW = -Q(5,6)


def transverse_shape(calibration):
    low,high = float(calibration.low),float(calibration.height)
    origin = np.array(calibration.origin,dtype=float)
    basis = np.array(calibration.basis,dtype=float)
    inverse = np.linalg.inv(basis)
    us = np.linspace(-.06,.085,161)
    powers = np.stack([us**j for j in range(7)])

    def errors(coefficients):
        coefficients = coefficients.reshape(3,7)
        physical = origin[:,None]+basis@np.vstack((us,coefficients@powers))
        image = inverse@(operation(physical,low,high)-origin[:,None])
        return (image[1:]-coefficients@np.stack([image[0]**j for j in range(7)])).ravel()

    coefficients = np.zeros(21)
    for _ in range(4):
        error = errors(coefficients)
        derivative = np.stack([(errors(coefficients+.0001*e)-error)/.0001 for e in np.eye(21)]).T
        coefficients += np.linalg.lstsq(derivative,-error,rcond=None)[0]
    matrix = tube.matrix([[rational(k,10**6) for k in row] for row in coefficients.reshape(3,7)])

    def shape(u,derivative=False):
        power = I(1)
        terms=[]
        for j in range(7):
            if derivative and j==0:
                terms.append(I(0))
            else:
                terms.append(j*power if derivative else power)
                power=power*u
        return tube.matvec(matrix,terms)
    return shape


class TransverseTile(FoldTile):
    normal_radius = Q('.00005')
    entrance_upper = .018
    section_bounds = (Q('.019'),Q('.059'))

    def seed(self, high):
        origin = np.array(self.origin,dtype=float)
        basis = np.array(self.calibration.basis,dtype=float)
        low = float(self.calibration.low+self.mid)

        def shoot(u):
            stable = [a.mid for a in self.shape(I(u))]
            v=origin+basis@np.r_[u,stable]
            unknowns=[u]
            for _ in range(20):
                if max(v[2:])>=0:
                    return 1,None,None,None
                unknowns.extend(v[2:]/(v[2:]-1/3))
                v=operation(v,low,high)
            return v[2],unknowns,stable,v

        left,right=-.044,.060
        assert shoot(left)[0]<0<shoot(right)[0]
        for _ in range(60):
            mid=(left+right)/2
            if shoot(mid)[0]>0:
                right=mid
            else:
                left=mid
        return shoot((left+right)/2)[1:]


def verify():
    for j in range(51):
        calibration=candidate(LOW)
        calibration.height=Q('-.49999') + Q(2*j+1,20000)
        calibration.shape=transverse_shape(calibration)
        tile=TransverseTile(Q(0),Q('.00001'),calibration)
        _,_,v=tile.seed(float(calibration.height))
        x,y,_,z=v
        r=rational((3*y+z)/(1+y),10**7)
        s=rational((x-y)/(1+y),10**7)
        tile.reset=[r-Q('.0015'),r+Q('.0015'),s-Q('.001'),s+Q('.001')]
        tile.verify()
        if (j+1)%10==0:
            print(j+1,'of 51 transverse tiles passed.',flush=True)
    print('The compensated strip from -.499990 to -.494890 passed.')


def outer_candidate(high):
    gap=float(high)+.4999911206
    center=2*round(3.70/(2*sqrt(gap)))
    native=[float(LOW),float(LOW),float(high),float(high)]
    for offset in [0,2,-2,4,-4,6,-6,8]:
        n=center+offset
        if n<2:
            continue
        for rotation in [0,2,1,3]:
            rotated=native[rotation:]+native[:rotation]
            for seed in [[1.326,.033,.65],[1.326,.033,.79],[1.38,-.03,.64]]:
                z=propose_table(native,n,seed,rotation)
                if z is not None and min(system(z,rotated,False)[1])>1e-5:
                    return z,rotation
    return None,None


def verify_exterior():
    stack=[(Q('-.495'),-Q(11,30))]
    counts=Counter()
    while stack:
        low,high=stack.pop()
        center=(low+high)/2
        width=(high-low)/2
        table=[LOW,LOW,center,center]
        widths=[0,0,width,width]
        accepted=False
        if float(width)<=min(.003,2*(float(center)+.49999112)**1.5):
            z,rotation=outer_candidate(center)
            if z is not None:
                accepted=certify_box(z,table[rotation:]+table[:rotation],widths[rotation:]+widths[:rotation])
        if accepted:
            counts[(len(z)-3)//2]+=1
        elif width<Q(1,10**8):
            raise ArithmeticError((low,high))
        else:
            stack.extend([(center,high),(low,center)])
    print(sum(counts.values()),'exact exterior cells with full-date counts',sorted(counts.items()))


if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('--exterior',action='store_true')
    options=parser.parse_args()
    if options.exterior:
        verify_exterior()
    else:
        with moving_chart():
            verify()
