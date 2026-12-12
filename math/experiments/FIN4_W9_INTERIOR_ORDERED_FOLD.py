"""Certify an ordered return at every point of the rectangular interior W9 fold chart.

Run OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_W9_INTERIOR_ORDERED_FOLD.py.
The interval operations, entrance propagation, and rational implicit checker are shared
with the endpoint proof. The replacement chart is scoped to this standalone replay.
"""
from contextlib import contextmanager
from fractions import Fraction as Q

import numpy as np

import CODEX_CLASS_ATTACK__ORDERED_FOLD_TUBE as tube
from CODEX_CLASS_ATTACK__ORDERED_FOLD_EXIT import check, exitpol
from FIN4_W9_TWO_LEVEL_FOLD_SPECTRUM import Interval as Exact, Jet, response
from FIN4_W9_SPLIT_OBSERVER_SLAB import SCALE

I = tube.Interval
LOW = Q(-5, 6)
LOW_RADIUS = Q('.00001')
HIGH = Q('-.4999825')
HIGH_RADIUS = Q('.0000325')
HIGH_BOX = I(float(HIGH), float(HIGH_RADIUS) + 1e-14)
LOW_INCREMENT = I(float(1 + LOW), float(LOW_RADIUS) + 1e-14)
ETA = .00038
ORIGIN = [Q(x, 10**8) for x in [138574987, 127520785, -36061407, -30548463]]
BASIS = [[Q(x, 10**6) for x in row] for row in [
    [-664770, -739799, 626826, 48594], [-594815, -626481, -702179, 0],
    [360145, 199371, 20537, -241835], [273079, 143073, -1688, 229704]]]
POLYNOMIAL = tube.matrix([[Q(x, 10**5) for x in row] for row in [
    [-85316, 238155, -1257701, 8909425, -34377680], [-206, -3184, 14403, -67136, 192340],
    [7824, -12006, 34102, -194114, 827788]]])
RESET = list(map(Q, ['1.324', '1.327', '.032', '.034']))


@contextmanager
def moving_chart():
    previous = (tube.P, tube.PI, tube.base)
    tube.P = tube.matrix(BASIS)
    tube.PI = tube.matrix(tube.inv(BASIS))
    tube.base = list(map(tube.const, ORIGIN))
    try:
        yield
    finally:
        tube.P, tube.PI, tube.base = previous


def graph(u, derivative=False):
    power = u if derivative else u*u
    terms = []
    for n in range(2, 7):
        terms.append(n*power if derivative else power)
        power = power*u
    return tube.matvec(POLYNOMIAL, terms)


def operation(v):
    return tube.chart(tube.step(tube.physical(v), HIGH_BOX, LOW_INCREMENT))


def jacobian(v):
    return tube.jacobian(tube.physical(v), HIGH_BOX, LOW_INCREMENT)


def centered(v, increment=False):
    mid = [I(w.mid) for w in v]
    values = operation(mid)
    rows = jacobian(v)
    return [value - int(increment)*w +
            sum((a - int(increment)*(j == i))*I(0, t.radius) for j, (a, t) in enumerate(zip(row, v)))
            for i, (value, w, row) in enumerate(zip(values, mid, rows))]


def widened(v, extra):
    return I(v.mid, v.radius + extra + 1e-13)


def check_tube():
    u = tube.mesh([(-.05, .06, 2048)])[0]
    mid = I(u.mid)
    v = [u] + graph(u)
    value = operation([mid] + graph(mid))
    image_slope = graph(centered(v)[0], True)
    direction = tube.matvec(jacobian(v), [1, *graph(u, True)])
    defect = [(value[j+1] - h) + (direction[j+1] - image_slope[j]*direction[0])*I(0,u.radius)
              for j, h in enumerate(graph(value[0]))]
    narrow = [u] + [widened(x, ETA) for x in graph(u)]
    derivative = jacobian(narrow)
    axial_image = centered(narrow)[0]
    assert np.min(axial_image.lo()) > -.05 + 1e-6
    slope = graph(axial_image, True)
    image_width = max(np.max(e.mag() + ETA*sum((x-m*y).mag() for x,y in zip(row[1:],derivative[0][1:])))
                      for e,m,row in zip(defect,slope,derivative[1:]))
    assert image_width < .000320
    broad = [u, I(-.0016, .00215), I(-.00001, .00042), I(.00012, .00057)]
    assert all(np.all(a.lo() > b.lo()+1e-12) and np.all(a.hi() < b.hi()-1e-12)
               for a,b in zip(narrow[1:],broad[1:]))
    assert all(np.all(tube.guard(tube.physical(broad), j)) for j in [0, 1])
    rows = jacobian(broad)
    for j in range(1, 4):
        for sign in [-1, 1]:
            face = [.3*x+sign*y for x,y in zip(rows[0],rows[j])]
            assert np.min(face[0].lo() - .3*sum(x.mag() for x in face[1:])) > .038
    top = [I(.06, 1e-14)] + [widened(w, ETA) for w in graph(I(.06,1e-14))]
    assert centered(top, True)[0].lo() > .0034
    print('Cone, physical guards, top invariant and tube image below .000320.')


def check_entrance():
    r,s,y = tube.mesh([(1.324,1.327,2),(.032,.034,2),(.58,.8,1100)])
    state,ok = tube.enter(r,s,y,HIGH_BOX,26,LOW_INCREMENT)
    assert np.all(ok) and np.min(state[0].lo()) > -.044 and np.max(state[0].hi()) < -.036
    assert all(np.max((x-y).mag()) < .000312 for x,y in zip(state[1:],graph(state[0])))
    drift = centered(state, True)
    assert all(np.min(.3*drift[0].lo() - s.mag()) > .00012 for s in drift[1:])
    r,s = tube.mesh([(1.324,1.327,4),(.032,.034,4)])

    def hull(y,n):
        b,valid = tube.enter(r,s,I(y,1e-14),HIGH_BOX,n,LOW_INCREMENT)
        assert np.all(valid)
        return [I((v.lo().min()+v.hi().max())/2,(v.hi().max()-v.lo().min())/2+1e-13) for v in b]

    difference = [a-b for a,b in zip(hull(.80,26),hull(.58,28))]
    assert min(.3*difference[0].lo()-z.mag() for z in difference[1:]) > .000046
    print('4,400 reset boxes enter after 26 proper visits; strict 26/28 delay.')


def seed(high):
    u = .055076
    basis = np.array([[float(a) for a in row] for row in BASIS])
    origin = np.array(list(map(float, ORIGIN)))
    for _ in range(5):
        z = [a.mid for a in graph(I(u))]

        def shoot(axis):
            v = origin + basis @ np.r_[axis,z]
            out = [axis]
            for _ in range(20):
                x,y,w,h = v
                p,q = w/(w-1/3),h/(h-1/3)
                blank = (1-p)*(1-q)
                out.extend([p,q])
                v = np.array([8*p/3, 8*q/3, -1+blank*(1+x)+p*q/6, -1+blank*(1+y)+(1+high)*p*q])
            return v,out

        v,_ = shoot(u)
        u -= 1e-7*v[2]/(shoot(u+1e-7)[0][2]-v[2])
    v,out = shoot(u)
    return out,z,v


def check_section():
    def equations(x,t):
        return exitpol(x,t,origin=ORIGIN,basis=BASIS,lower_increment=t[4],reset=RESET)

    stable_width = Q('.00065')
    result = check(HIGH,HIGH_RADIUS,stable_width,True,seed=seed,
                   equations=equations,extra_parameters=[(1+LOW,LOW_RADIUS)])
    assert result and result[0]
    _,u,z = result
    assert Q('.054') < u < Q('.056')
    # The common checker encloses the axis within .0007 of u, even on the
    # extended/clipped graph. Every such state in the tube is genuine.
    section_axis = I(float(u),.00070001)
    assert all((s-float(v)).mag()+ETA < float(stable_width)-1e-10
               for s,v in zip(graph(section_axis),z))
    print('The full twenty-visit section nests inside the tube at every root.')


def check_fold_range():
    # The fold height is decreasing in L, as proved from the response envelope.
    for low in [LOW-LOW_RADIUS,LOW+LOW_RADIUS]:
        a,b = Q(1,2),Q(11,20)
        assert response(Jet(a,1),Exact(low))[1].first.lo > 0
        assert response(Jet(b,1),Exact(low))[1].first.hi < 0
        for _ in range(32):
            m = (a+b)/2
            curvature = response(Jet(m,1),Exact(low))[1].first
            if curvature.lo>0:
                a=m
            elif curvature.hi<0:
                b=m
            else:
                break
        height = response(Jet(Exact(a,b)),Exact(low))[1].v
        assert height.lo > Q('-.500002')*SCALE and height.hi < Q('-.499981')*SCALE
    print('The whole fold interval lies strictly between -.500002 and -.499981.')


if __name__ == '__main__':
    with moving_chart():
        check_tube()
        check_entrance()
        check_section()
        check_fold_range()
