"""Test a uniform positive strip along the entire canonical W9 split fold.

Run OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_W9_COMPLETE_INTERIOR_FOLD_ARC.py.
The floating fit proposes rational charts. Physical orbit, parameter, implicit root and
fold-height checks use the same verified inequalities as the central moving chart.
"""
from fractions import Fraction as Q
import numpy as np

from FIN4_W9_MOVING_INTERIOR_FOLD import (
    Calibration, Exact, FoldTile, I, Jet, SCALE, fold_slope, moving_chart,
    response, tube,
)


def rational(value, scale):
    return Q(round(float(value)*scale),scale)


def fold(low):
    def height(b):
        a = b*((1/3)/(1-b)+(8/3)*(1-b)-1)/(1-(2+low)*b+(8/3)*b*(1-b))
        h = (a+b-a*((1/3)/(1-a)+(8/3)*(1-a)*(1-b)))/(a*b)-2
        return a,h
    lo,hi = .4,.6
    for _ in range(52):
        m=(lo+hi)/2
        if height(m-1e-6)[1] < height(m+1e-6)[1]:
            lo=m
        else:
            hi=m
    b=(lo+hi)/2
    a,h=height(b)
    v=np.array([8*b/3,8*a/3,-b/(3*(1-b)),-a/(3*(1-a))])
    return v,h


def operation(x, low, high):
    a,b,w,z=x
    p,q=w/(w-1/3),z/(z-1/3)
    blank=(1-p)*(1-q)
    return np.array([8*p/3,8*q/3,-1+blank*(1+a)+(1+low)*p*q,-1+blank*(1+b)+(1+high)*p*q])


def candidate(low):
    level=float(low)
    v,h=fold(level)
    d=(fold(level+.0001)[0]-fold(level-.0001)[0])/.0002
    derivative=np.column_stack([operation(v+1e-20j*e,level,h).imag/1e-20 for e in np.eye(4)])
    values,vectors=np.linalg.eig(derivative)
    neutral=np.argmin(abs(values-1))
    stable=np.argmin(abs(values-.5))
    complex_direction=vectors[:,np.argmax(values.imag)]
    complex_direction *= -np.conj(complex_direction[1])/abs(complex_direction[1])
    p=np.stack([vectors[:,neutral].real,vectors[:,stable].real,complex_direction.real,complex_direction.imag]).T
    for j in [0,1]:
        p[:,j]*=np.sign(p[2,j])
    origin=[rational(k,10**8) for k in v]
    basis=[[rational(k,10**6) for k in row] for row in p]
    slope=[rational(k,10**5) for k in d]
    v=np.array(origin,dtype=float)
    p=np.array(basis,dtype=float)
    inv=np.linalg.inv(p)
    us=np.linspace(-.06,.085,161)
    powers=np.stack([us**j for j in range(2,7)])

    def graph_errors(coefficients):
        coefficients=coefficients.reshape(3,5)
        physical=v[:,None]+p@np.vstack((us,coefficients@powers))
        image=inv@(operation(physical,level,h)-v[:,None])
        return (image[1:]-coefficients@np.stack([image[0]**j for j in range(2,7)])).ravel()

    coefficients=np.zeros(15)
    for _ in range(3):
        res=graph_errors(coefficients)
        jac=np.stack([(graph_errors(coefficients+.001*e)-res)/.001 for e in np.eye(15)]).T
        coefficients+=np.linalg.lstsq(jac,-res,rcond=None)[0]
    matrix=tube.matrix([[rational(k,10**5) for k in row] for row in coefficients.reshape(3,5)])
    def shape(u,derivative=False):
        power=u if derivative else u*u
        terms=[]
        for j in range(2,7):
            terms.append(j*power if derivative else power)
            power=power*u
        return tube.matvec(matrix,terms)
    return Calibration(low,rational(h,10**10),origin,basis,slope,[Q(0)]*3,shape,[Q(0)]*4,[Q(0)]*4)


BRACKET=(Q('.485'),Q('.56'))


def verify_height(low, height):
    a,b=BRACKET
    assert response(Jet(a,1),Exact(low))[1].first.lo>0
    assert response(Jet(b,1),Exact(low))[1].first.hi<0
    for _ in range(32):
        m=(a+b)/2
        derivative=response(Jet(m,1),Exact(low))[1].first
        if derivative.lo>0:
            a=m
        elif derivative.hi<0:
            b=m
        else:
            break
    enclosure=response(Jet(Exact(a,b)),Exact(low))[1].v
    assert enclosure.lo>(height-Q('.0000001'))*SCALE
    assert enclosure.hi<(height+Q('.0000001'))*SCALE


def verify_tile(low, radius):
    calibration=candidate(low)
    verify_height(low,calibration.height)
    tile=FoldTile(Q(0),radius,calibration)
    _,_,v=tile.seed(float(calibration.height))
    x,y,_,z=v
    r=rational((3*y+z)/(1+y),10**7)
    s=rational((x-y)/(1+y),10**7)
    tile.reset=[r-Q('.0015'),r+Q('.0015'),s-Q('.001'),s+Q('.001')]
    tile.verify(refine_first=True)


def verify_prices():
    for j in range(3600):
        low=-1+Q(j,10800)
        assert fold_slope(low,low+Q(1,10800),BRACKET)<Q('.006')*SCALE
    print('The full fold has |1+S\'(L)| below .006.',flush=True)


if __name__=='__main__':
    verify_prices()
    with moving_chart():
        for j in range(200):
            center=-1+Q(2*j+1,1200)
            verify_tile(center,Q(1,1200))
            if (j+1)%10==0:
                print(j+1,'of 200 full-arc tiles passed.',flush=True)
    print('All low levels and all prices within .000006 of the fold passed.')
