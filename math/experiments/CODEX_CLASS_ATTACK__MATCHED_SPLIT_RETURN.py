"""Check a private matched-pair return on a continuous range of reward tables.

Run with Python 3 and NumPy. Run without arguments for the full certificate.
Floating point supplies proposed centers, preconditioners and box sizes only.
Every acceptance test is rational.
"""
from fractions import Fraction as Q
from math import ceil, prod
import sys

import numpy as np


class Polynomial(dict):
    """Terms in the deviations of hazards, reset variables and passive rewards."""

    def __add__(self, other):
        if not isinstance(other, Polynomial):
            other = {(): other}
        ans = Polynomial(self)
        for key, coefficient in other.items():
            ans[key] = ans.get(key, 0) + coefficient
        return ans

    __radd__ = __add__

    def __neg__(self):
        return Polynomial((key, -v) for key, v in self.items())

    def __sub__(self, other):
        return self + -other

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not isinstance(other, Polynomial):
            return Polynomial((key, v * other) for key, v in self.items())
        ans = Polynomial()
        for a, v in self.items():
            for b, w in other.items():
                key = tuple(sorted(a+b))
                ans[key] = ans.get(key, 0) + v*w
        return ans

    __rmul__ = __mul__


def system(z, rewards, exact):
    m = Q(8, 3) if exact else 8/3
    c = Q(1, 3) if exact else 1/3
    d = Q(1, 10) if exact else .1
    r, s, y = z[:3]
    low, high = 3*y+(1-y)*s, 0
    wl, wh = -y, (1-y)*r-y
    equations, positive = [], [y, 1-y]
    for j in range((len(z)-3)//2):
        p, h = z[3+2*j:5+2*j]
        C = (1-p)*(1-h)
        equations.extend(((1-p)*wl+c*p, (1-h)*wh+c*h))
        spread = d*(p-h) if j % 2 == 0 else d*(h-p)
        positive.extend((p,h,1-p,1-h,C*low-spread,C*high+spread))
        observer = 1-j%2
        wl = -1+C*(1+low)+(1+rewards[observer])*p*h
        wh = -1+C*(1+high)+(1+rewards[observer+2])*p*h
        low, high = m*p, m*h

    equations.extend((wl, s*(1+high)-low+high, r*(1+high)-3*high-wh))
    # Solo 0 uses x=high/(1+high). Clear its positive denominator.
    positive.extend((c*high+wh, low+d*high, high-d*high,
                     c*y+(1-y)*s, d*y, (1-y)*r-d*y))
    return equations, positive


def propose(t, n, seed):
    """Backward shooting proposes a point. It is dispensable for soundness."""
    def orbit(q):
        r,s,y = q
        low,high,wl,wh = 3*y+(1-y)*s, 0, -y, (1-y)*r-y
        z = list(q)
        for _ in range(n):
            p,h = wl/(wl-1/3), wh/(wh-1/3)
            z.extend((p,h))
            C = (1-p)*(1-h)
            wl,wh = -1+C*(1+low), -1+C*(1+high)+(1+t)*p*h
            low,high = 8*p/3,8*h/3
        return np.array([wl,(1+high)*s-low+high,(1+high)*r-3*high-wh]),z

    q=np.array(seed,dtype=float)
    for _ in range(30):
        F,z=orbit(q)
        if max(abs(F))<1e-12:
            return z
        J=np.column_stack([(orbit(q+v)[0]-F)/1e-7 for v in 1e-7*np.eye(3)])
        try:
            step=np.linalg.solve(J,F)
        except np.linalg.LinAlgError:
            break
        for k in range(12):
            trial=q-step/2**k
            if max(abs(orbit(trial)[0]))<max(abs(F)):
                q=trial
                break
        else:
            break
    return None


def rational(v):
    return Q(round(float(v)*10**12),10**12)


def linear(polys, indices):
    return np.array([[p.get((j,),0) for j in indices] for p in polys], dtype=object)


def verify(z, t, dt, thickness):
    center = list(map(rational,z)) + [-1,-1,t,t]
    h=len(z)
    xs = [Polynomial({(): v,(i,): 1}) for i,v in enumerate(center)]
    F,G=system(xs[:h],xs[h:],True)
    J=linear(F,range(h))
    L=linear(F,range(h,h+4))
    B=np.vectorize(rational,otypes=[object])(np.linalg.inv(np.array(J,dtype=float)))
    # Parameter displacements are independent in each of the four entries.
    theta=[thickness,thickness,dt+thickness,dt+thickness]
    const=abs(B @ np.array([p[()] for p in F], dtype=object))
    affine=const + abs(B @ L) @ theta
    defect=abs(np.eye(h,dtype=int)-B @ J)
    high=[[(key,abs(v)) for key,v in p.items() if len(key)>=2 and v] for p in F]
    nonlinear=lambda radii: np.array([sum(v*prod(radii[j] for j in key) for key,v in row)
                                      for row in high])
    # Candidate radii, followed by the independent rational checks below.
    lin=np.array(affine,dtype=float)
    H=np.array(abs(B),dtype=float)
    D=np.array(defect,dtype=float)
    rad=lin*1.1+1e-8
    floats=[[(key,float(v)) for key,v in row] for row in high]
    for _ in range(35):
        widths=list(rad)+list(map(float,theta))
        bounds=np.array([sum(v*prod(widths[j] for j in k) for k,v in row) for row in floats])
        err=lin+D @ rad+H @ bounds
        if np.all(err<rad): break
        if max(err)>1: return False
        rad=np.maximum(rad,err*1.1+1e-8)
    rad=np.array([Q(ceil(v*10**12),10**12) for v in rad],dtype=object)
    widths=list(rad)+theta
    if not np.all(affine+defect @ rad+abs(B) @ nonlinear(widths)<rad):
        return False
    return all(p[()]>sum(abs(v)*prod(widths[j] for j in k) for k,v in p.items() if k)
               for p in G)


def covering(a,b,thickness):
    n=6
    stack=[(a,b)]
    accepted=0
    while stack:
        l,u=stack.pop()
        t=(l+u)/2
        start=[1.65,-.4,.63] if t>0 else [1.46,-.06,.72]
        z=propose(float(t),n,start)
        if z is not None and verify(z,t,(u-l)/2,thickness):
            accepted+=1
        else:
            if u-l<Q(1,10**6):
                raise ArithmeticError((l,u,n))
            stack.extend([(t,u),(l,t)])
    return accepted


if __name__=='__main__':
    if len(sys.argv)==1:
        a,b=Q(-1,20),Q(1,3)
    else:
        a,b=map(Q,sys.argv[1:])
        if not Q(-1,20)<=a<=b<=Q(1,3):
            raise ValueError("Subinterval must lie within the theorem range")
    print(covering(a,b,Q(1,2000)), "certified cells on", a, b)
