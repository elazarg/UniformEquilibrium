"""Certify a connected segment of the W9 split fold using a sheared moving chart.

Run OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_W9_MOVING_INTERIOR_FOLD.py.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from typing import Callable

import numpy as np

from FIN4_W9_INTERIOR_ORDERED_FOLD import (
    BASIS, ETA, I, LOW, ORIGIN, RESET, Exact, Jet, SCALE, check, exitpol,
    graph, moving_chart, response, tube, widened,
)

HEIGHT = Q('-.49999112')
NORMAL_RADIUS = Q('.000012')
SLOPE = list(map(Q, ['-.2945', '.3621', '.1595', '-.1662']))
SHEAR = list(map(Q, ['.143', '.281', '1.104']))
RESET_SLOPE = list(map(Q, ['.155', '.155', '-.20', '-.20']))


@dataclass
class Calibration:
    low: Q
    height: Q
    origin: list
    basis: list
    slope: list
    shear: list
    shape: Callable
    reset: list
    reset_slope: list


CENTRAL = Calibration(LOW, HEIGHT, ORIGIN, BASIS, SLOPE, SHEAR, graph, RESET, RESET_SLOPE)


class FoldTile:
    normal_radius = NORMAL_RADIUS
    tube_width = ETA
    section_width = Q('.00065')
    section_axis_width = Q('.0007')
    use_correlated_delay = False
    entrance_upper = -.025
    section_bounds = (Q('.054'), Q('.056'))

    def __init__(self, mid, radius, calibration=CENTRAL):
        self.calibration = calibration
        self.mid = mid
        self.radius = radius
        self.high_center = calibration.height - mid
        self.high_nominal = tube.const(self.high_center)
        self.high = widened(self.high_nominal, float(self.normal_radius))
        self.low_increment = tube.const(1 + calibration.low + mid)
        self.delta = I(0, float(radius) + 1e-14)
        self.normal = I(0, float(self.normal_radius) + 1e-14)
        self.origin = [a + mid*b for a,b in zip(calibration.origin,calibration.slope)]
        self.reset = [a + mid*b for a,b in zip(calibration.reset,calibration.reset_slope)]
        self.physical_slope = list(map(tube.const,calibration.slope))
        self.inverse_basis = tube.matrix(tube.inv(calibration.basis))
        self.chart_slope = tube.matvec(self.inverse_basis,self.physical_slope)
        self.shear = [tube.const(mid*c) for c in calibration.shear]

    def shape(self, u, derivative=False):
        factor = 1 if derivative else u
        return [a + b*factor for a,b in zip(self.calibration.shape(u,derivative),self.shear)]

    def physical(self, v):
        return [a + self.delta*b for a,b in zip(tube.physical(v),self.physical_slope)]

    def jacobian(self, v):
        return tube.jacobian(self.physical(v),self.high-self.delta,self.low_increment+self.delta)

    def parameter_derivative(self, v, rows=None):
        """Differentiate the conjugated map tangentially along (L,H) -> (L+d,H-d)."""
        x = self.physical(v)
        p,q = [1 + tube.c/(w-tube.c) for w in x[2:]]
        if rows is None:
            rows = self.jacobian(v)
        return [a-b+(row[2]-row[3])*p*q
                for a,b,row in zip(tube.matvec(rows,self.chart_slope),self.chart_slope,tube.PI)]

    def update(self, v):
        nominal = tube.chart(tube.step(tube.physical(v),self.high,self.low_increment))
        return [a+self.delta*b for a,b in zip(nominal,self.parameter_derivative(v))]

    def centered(self, v, increment=False):
        mid = [I(w.mid) for w in v]
        values = self.update(mid)
        rows = self.jacobian(v)
        return [value-int(increment)*center +
                sum((a-int(increment)*(j==i))*I(0,t.radius) for j,(a,t) in enumerate(zip(row,v)))
                for i,(value,center,row) in enumerate(zip(values,mid,rows))]

    def verify_tube(self):
        u = tube.mesh([(-.05,.06,2048)])[0]
        center = I(u.mid)
        nominal = [u]+self.shape(u)
        image = self.update([center]+self.shape(center))
        direction = tube.matvec(self.jacobian(nominal),[1,*self.shape(u,True)])
        slope = self.shape(self.centered(nominal)[0],True)
        defect = [(image[j+1]-h)+(direction[j+1]-slope[j]*direction[0])*I(0,u.radius)
                  for j,h in enumerate(self.shape(image[0]))]
        narrow = [u]+[widened(x,self.tube_width) for x in self.shape(u)]
        rows = self.jacobian(narrow)
        axial_image = self.centered(narrow)[0]
        assert np.min(axial_image.lo()) > -.05 + 1e-6
        slope = self.shape(axial_image,True)
        for e,m,row in zip(defect,slope,rows[1:]):
            assert np.max(e.mag()+self.tube_width*sum((x-m*y).mag() for x,y in zip(row[1:],rows[0][1:]))) < self.tube_width-1e-7

        broad = [u]
        for x in narrow[1:]:
            low,high = np.min(x.lo()),np.max(x.hi())
            broad.append(I((high+low)/2,(high-low)/2+1e-9))
        for phase in [0,1]:
            assert np.all(tube.guard(self.physical(broad),phase))
        def preserves_cone(domain):
            rows = self.jacobian(domain)
            for j in range(1,4):
                for sign in [-1,1]:
                    face = [.3*x+sign*y for x,y in zip(rows[0],rows[j])]
                    if not np.all(face[0].lo()-.3*sum(x.mag() for x in face[1:]) > 1e-5):
                        return False
            return True
        if not preserves_cone(broad):
            ranges = [(-.05,.06,100)] + [(x.lo(),x.hi(),5) for x in broad[1:]]
            assert preserves_cone(tube.mesh(ranges))
        top = I(.06,1e-14)
        assert self.centered([top]+[widened(a,self.tube_width) for a in self.shape(top)],True)[0].lo() > .002

    def enter(self,r,s,y,n,affine=False):
        """Propagate the affine columns for r,s,y, normal price, and tangential price."""
        rm,sm,ym = I(r.mid),I(s.mid),I(y.mid)
        values = [3*ym+(1-ym)*sm,I(0),-ym,(1-ym)*rm-ym]
        initial = tube.chart(values)
        zero = I(0)
        physical_columns = [
            [zero,zero,zero,(1-ym)*r.radius],
            [(1-ym)*s.radius,zero,zero,zero],
            [(3-sm)*y.radius,zero,-y.radius,-(1+rm)*y.radius],
            [zero]*4,[-k*self.delta.radius for k in self.physical_slope],
        ]
        columns = [tube.matvec(tube.PI,c) for c in physical_columns]
        error = [(a.radius+sum(col[i].radius for col in columns) +
                  (tube.PI[i][0].mag()*s.radius+tube.PI[i][3].mag()*r.radius)*y.radius+tube.E)*(1+tube.E)
                 for i,a in enumerate(initial)]
        center = [x.mid for x in initial]
        columns = [[a.mid for a in col] for col in columns]
        valid = True

        def box():
            return [I(z,(error[i]+sum(abs(c[i]) for c in columns)+tube.E)*(1+tube.E))
                    for i,z in enumerate(center)]

        for phase in range(n):
            state = box()
            native = self.physical(state)
            valid = valid & tube.guard(native,phase)
            derivative = self.jacobian(state)
            tangent = self.parameter_derivative(state,derivative)
            p,q = [1+tube.c/(k-tube.c) for k in native[2:]]
            image = tube.chart(tube.step(tube.physical([I(x) for x in center]),
                                         self.high_nominal,self.low_increment))
            new = [tube.matvec(derivative,col) for col in columns]
            new[3] = [w+self.normal.radius*row[3]*p*q for w,row in zip(new[3],tube.PI)]
            new[4] = [w+self.delta.radius*a for w,a in zip(new[4],tangent)]
            error = [(a.radius+sum(col[i].radius for col in new)+sum(v.mag()*e for v,e in zip(row,error))
                      +tube.E)*(1+tube.E) for i,(a,row) in enumerate(zip(image,derivative))]
            center = [a.mid for a in image]
            columns = [[a.mid for a in col] for col in new]
        if affine == 'full':
            return box(),center,columns,error,valid
        if affine:
            independent = [I(a,(error[i]+sum(abs(c[i]) for c in columns[:3])+tube.E)*(1+tube.E))
                           for i,a in enumerate(center)]
            return independent,columns[3:],valid
        return box(),valid

    def verify_entrance(self, refine_first=False):
        r0,r1,s0,s1 = self.reset
        for left,right,count in [(.58,.59,96),(.59,.61,90),(.61,.65,70),(.65,.7,64),(.7,.8,64)]:
            refine = 2 if refine_first and left == .58 else 1
            r,s,y = tube.mesh([(r0,r1,2*refine),(s0,s1,2*refine),(left,right,count*refine)])
            state,ok = self.enter(r,s,y,26)
            assert np.all(ok) and state[0].lo().min()>-.049 and state[0].hi().max()<self.entrance_upper
            assert all((a-h).mag().max()<self.tube_width-1e-6 for a,h in zip(state[1:],self.shape(state[0])))
            drift = self.centered(state,True)
            assert all(np.min(.3*drift[0].lo()-a.mag())>1e-6 for a in drift[1:])
        r,s = tube.mesh([(r0,r1,4),(s0,s1,4)])

        if self.use_correlated_delay:
            hot,hp,h_ok = self.enter(r,s,I(.8,1e-14),26,affine=True)
            cold,cp,c_ok = self.enter(r,s,I(.58,1e-14),28,affine=True)
            assert np.all(h_ok & c_ok)
            differences = []
            for i in range(4):
                hm,cm = hot[i],cold[i]
                diff = I(hm.mid[:,None],hm.radius[:,None])-I(cm.mid[None,:],cm.radius[None,:])
                for v,w in zip(hp,cp):
                    diff = diff + (I(v[i][:,None])-I(w[i][None,:]))*I(0,1)
                differences.append(diff)
            assert all(np.min(.3*differences[0].lo()-v.mag())>1e-6 for v in differences[1:])
            return

        def hull(y,n):
            state,ok = self.enter(r,s,I(y,1e-14),n)
            assert np.all(ok)
            return [I((x.lo().min()+x.hi().max())/2,(x.hi().max()-x.lo().min())/2+1e-13)
                    for x in state]

        delayed = [a-b for a,b in zip(hull(.8,26),hull(.58,28))]
        assert min(.3*delayed[0].lo()-x.mag() for x in delayed[1:]) > 1e-6

    def seed(self, high):
        axis = .0551
        basis = np.array([[float(a) for a in row] for row in self.calibration.basis])
        origin = np.array(list(map(float,self.origin)))
        for _ in range(5):
            stable = [a.mid for a in self.shape(I(axis))]

            def shoot(u):
                v = origin + basis @ np.r_[u,stable]
                unknowns = [u]
                for _ in range(20):
                    x,y,w,z = v
                    p,q = w/(w-1/3),z/(z-1/3)
                    blank = (1-p)*(1-q)
                    unknowns.extend([p,q])
                    v = np.array([8*p/3,8*q/3,-1+blank*(1+x)+float(1+self.calibration.low+self.mid)*p*q,
                                  -1+blank*(1+y)+(1+high)*p*q])
                return v,unknowns

            v,_ = shoot(axis)
            axis -= 1e-7*v[2]/(shoot(axis+1e-7)[0][2]-v[2])
        v,unknowns = shoot(axis)
        return unknowns,stable,v

    def verify_section(self):
        def equations(x,t):
            delta = t[4]
            origin = [k+delta*b for k,b in zip(self.origin,self.calibration.slope)]
            return exitpol(x,[*t[:3],t[3]-delta],origin=origin,basis=self.calibration.basis,
                           lower_increment=1+self.calibration.low+self.mid+delta,reset=self.reset)

        result = check(self.high_center,self.normal_radius,self.section_width,seed=self.seed,
                       equations=equations,extra_parameters=[(Q(0),self.radius)],axis_allowance=self.section_axis_width)
        assert result and result[0]
        _,center,stable = result
        assert self.section_bounds[0]<center<self.section_bounds[1]
        assert float(center-self.section_axis_width)>self.entrance_upper
        assert float(center+self.section_axis_width)<.06
        axial = I(float(center),float(self.section_axis_width)+1e-8)
        assert all((z-float(c)).mag()+self.tube_width<float(self.section_width)-1e-10 for z,c in zip(self.shape(axial),stable))
        r0,_,s0,_ = self.reset
        assert all(t/3+(1-t)*s0>0 and (1-t)*r0-t/10>0 for t in [Q('.58'),Q('.80')])

    def verify(self, refine_first=False):
        tube.P = tube.matrix(self.calibration.basis)
        tube.PI = self.inverse_basis
        tube.base = list(map(tube.const,self.origin))
        self.verify_tube()
        self.verify_entrance(refine_first)
        self.verify_section()


def fold_slope(low, high, bracket=None):
    low_range = Exact(low,high)
    def price_derivative(b):
        return response(Jet(b,1),low_range)[1].first
    left,right = bracket or (Q('.516'),Q('.523'))
    assert price_derivative(left).lo>0 and price_derivative(right).hi<0
    a,b,c,d = left,right,left,right
    for _ in range(20):
        m=(a+b)/2
        if price_derivative(m).lo>0:
            a=m
        else:
            b=m
        m=(c+d)/2
        if price_derivative(m).hi<0:
            d=m
        else:
            c=m
    rate = Exact(a,d)
    mate = response(Jet(rate),low_range)[0].v
    M,C = Q(8,3),Q(1,3)
    denominator = 1-(2+low_range)*rate+M*rate*(1-rate)
    dh = -Exact(1)/(mate*mate) - (Exact(C)/((1-mate)*(1-mate))-M*(1-rate))/rate
    value = 1+dh*mate*rate/denominator
    return max(-value.lo,value.hi)


def verify_fold():
    for j in range(1000):
        lo = LOW+Q(j-500,50000)
        assert fold_slope(lo,lo+Q(1,50000)) < Q('.001')*SCALE
    left,right = Q('.516'),Q('.523')
    for _ in range(30):
        m=(left+right)/2
        derivative = response(Jet(m,1),Exact(LOW))[1].first
        if derivative.lo>0:
            left=m
        elif derivative.hi<0:
            right=m
        else:
            break
    height = response(Jet(Exact(left,right)),Exact(LOW))[1].v
    assert height.lo>(HEIGHT-Q('.0000001'))*SCALE and height.hi<(HEIGHT+Q('.0000001'))*SCALE


if __name__ == '__main__':
    verify_fold()
    with moving_chart():
        for j in range(50):
            tile = FoldTile(Q(2*j-49,5000),Q(1,5000))
            tile.verify()
            if (j+1)%10==0:
                print(j+1,'of 50 moving chart tiles verified.',flush=True)
    print('The whole connected fold segment and both sides pass.')
