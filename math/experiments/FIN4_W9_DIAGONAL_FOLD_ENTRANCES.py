"""Check real two-solo reset entrances to the nonsymmetric incoming wedge.

Run OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_W9_DIAGONAL_FOLD_ENTRANCES.py.
The interval arithmetic and affine propagation use the ordered-tube checker.
"""
from fractions import Fraction as Q
import numpy as np
from CODEX_CLASS_ATTACK__ORDERED_FOLD_TUBE import Interval, const, M, c, P, enter, guard, mesh, physical


def features(B):
    X,Y,W,Z = physical([Interval(v.mid) for v in B])
    p,h = 1+c/(W-c),1+c/(Z-c)
    e = (p+h)/2-.5
    values = [e,(X+Y)/(2*M)-(p+h)/2,(h-p)/2,(Y-X)/(2*M)]
    Xb = physical(B)
    # Mean-value form retains cancellation between successive mean survivals.
    for j in range(4):
        dp = -c*P[2][j]/((Xb[2]-c)*(Xb[2]-c))
        dh = -c*P[3][j]/((Xb[3]-c)*(Xb[3]-c))
        de = (dp+dh)/2
        grad = [de,(P[0][j]+P[1][j])/(2*M)-de,(dh-dp)/2,(P[1][j]-P[0][j])/(2*M)]
        values = [v+Interval(0,B[j].radius)*g for v,g in zip(values,grad)]
    return values


class J:
 def __init__(self,v,g=None):self.v=v if isinstance(v,Interval) else Interval(v);self.g=[Interval(0)]*4 if g is None else g
 def __add__(self,a):
  a=jet(a);return J(self.v+a.v,[x+y for x,y in zip(self.g,a.g)])
 __radd__=__add__
 def __neg__(self):return J(-self.v,[-x for x in self.g])
 def __sub__(self,o):return self+-jet(o)
 def __rsub__(self,o):return jet(o)+-self
 def __mul__(self,o):
  o=jet(o);return J(self.v*o.v,[self.v*y+o.v*x for x,y in zip(self.g,o.g)])
 __rmul__=__mul__
 def inv(self):
  t=self.v.inv();return J(t,[-x*t*t for x in self.g])
 def __truediv__(self,o):return self*jet(o).inv()
def jet(a):return a if isinstance(a,J) else J(a)
def step(x,d,z,v):
 e=.5-x;y=x-d;C=x*x-z*z
 E=-8*e*e*e-8*d*x*x+(12-8*y)*z*z
 D=2+4*e+E
 K=64*v*v*C*C;R=E-K/D
 delta=(4*e*e-x*R)/(2+4*e+R)
 zz=-8*C*v/(D*D-K)
 return x+delta,delta,zz,z
def cone_margin(ne=16,nd=4,k=.3):
 from CODEX_CLASS_ATTACK__ORDERED_FOLD_TUBE import mesh
 e,d,z,v=mesh([(0,.012,ne),(0,.00101,nd),(-.00015,.00015,1),(-.00015,.00015,1)])
 def basis(*a):return [Interval(t) for t in a]
 x=J(.5-e,basis(1,-1,0,0));d=J(d,basis(0,1,0,0));z=J(z,basis(0,0,1,0));v=J(v,basis(0,0,0,1))
 x,d,z,v=step(*step(x,d,z,v))
 rows=[(x+d).g,d.g,z.g,v.g]; scores=[]
 for j in range(1,4):
  for sign in [-1,1]:
   a=[k*t+sign*w for t,w in zip(rows[0],rows[j])]
   scores.append(np.min(a[0].lo()-k*sum(p.mag() for p in a[1:])))
 return min(scores)
def delayed_order():
    r,s=mesh([(1.3529,1.3541,4),(-.0001,.0001,3)])
    def enclosure(y,n):
        B,ok=enter(r,s,Interval(y,1e-14),const(Q(-2,3)),n,const(Q(1,3)))
        assert np.all(ok)
        e,d,z,v=features(B)
        def hull(t):
            a,b=t.lo().min(),t.hi().max()
            return Interval((a+b)/2,(b-a)/2+1e-12)
        return [hull(t) for t in (.5-e+d,d,z,v)]
    cold=enclosure(.58,28)
    hot=enclosure(.80,26)
    d=[h-t for h,t in zip(hot,cold)]
    assert min(.3*d[0].lo()-t.mag() for t in d[1:])>8e-5


def main():
    grids=mesh([(1.3529,1.3541,2),(-.0001,.0001,1),(.58,.80,5500)])
    total=0
    for i in range(0,len(grids[0].mid),2000):
        r,s,y=(Interval(q.mid[i:i+2000],q.radius) for q in grids)
        B,ok=enter(r,s,y,const(Q(-2,3)),26,const(Q(1,3)))
        ok = ok & guard(physical(B),26)
        e,d,z,v=features(B)
        e2=e*e
        checks=[e.lo(),.012-e.hi(),(d/e2).lo()-2,7-(d/e2).hi(),
                .75-(z/e2).mag(),1-(v/e2).mag(),np.where(ok,1.,-1.)]
        assert np.all(np.minimum.reduce(checks)>1e-7)
        total+=len(r.mid)
    print(total, "reset boxes enter the incoming wedge after 26 guarded visits.")


if __name__=='__main__':
    main()
    assert cone_margin()>.1
    delayed_order()
    print("Strict two-step cone and delayed comparison verified.")
