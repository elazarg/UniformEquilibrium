"""Exact interval test for the local W9 two-level fold, including its spectrum."""
from fractions import Fraction as Q
import FIN4_W9_SPLIT_OBSERVER_SLAB as arithmetic
from FIN4_W9_SPLIT_OBSERVER_SLAB import Interval, as_interval

C, M = Q(1,3), Q(8,3)


class Jet:
    """Value and first two derivatives with respect to b."""
    def __init__(self, v, first=0, second=0):
        self.v, self.first, self.second = map(as_interval,(v,first,second))

    def __add__(self,o):
        o=as_jet(o)
        return Jet(self.v+o.v,self.first+o.first,self.second+o.second)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.v,-self.first,-self.second)

    def __sub__(self,o):
        return self+(-as_jet(o))

    def __rsub__(self,o):
        return as_jet(o)+(-self)

    def __mul__(self,o):
        o=as_jet(o)
        return Jet(self.v*o.v,self.first*o.v+self.v*o.first,
                   self.second*o.v+2*self.first*o.first+self.v*o.second)

    __rmul__ = __mul__

    def inverse(self):
        if self.v.lo<=0:
            raise ValueError("Denominator needs subdivision")
        w=Interval(1)/self.v
        return Jet(w,-self.first*w*w,(2*self.first*self.first*w-self.second)*w*w)

    def __truediv__(self,o):
        return self*as_jet(o).inverse()


def as_jet(x):
    return x if isinstance(x,Jet) else Jet(x)


def response(b,l):
    a=b*((1-b).inverse()*C+(1-b)*M-1)/(1-b*(2+l)+b*(1-b)*M)
    h=(a+b-a*((1-a).inverse()*C+(1-a)*(1-b)*M))/(a*b)-2
    return a,h


def schur(a,b,l,h):
    p=(b,a)
    t=(l,h)
    surv=(1-b)*(1-a)
    ds=[(1-z)*(1-z)/C for z in p]
    k=[M*surv*z for z in ds]
    d=[ds[i]*((1-p[1-i])*(1+M*p[i])-(1+t[i])*p[1-i]) for i in range(2)]
    r=Q(9,10)
    # Once lambda=1 is known, use the leading, linear and constant
    # coefficients of the quartic to form the cubic after division.
    u=(1-d[0]-d[1])/r
    e=k[0]*k[1]
    v=(d[0]*k[1]+d[1]*k[0]-e)/(r*r)
    w=-e/(r*r*r)
    A=1-w*w
    B=u-w*v
    D=v-w*u
    return min(x.lo for x in (1+w,1-w,A+D,A-D,A+B+D,A-B+D))>0


def local(l0,l1,b0,b1):
    l=Interval(l0,l1)
    b=Interval(b0,b1)
    try:
        a,h=response(Jet(b,1),l)
    except ValueError:
        return False
    if h.second.hi>=0:
        return False
    if b0==Q(1,3) and h.first.lo<=0:
        return False
    if b1==Q(11,16) and h.first.hi>=0:
        return False
    if h.first.lo<=0<=h.first.hi:
        return schur(a.v,b,l,h.v)
    return True


def main():
    stack=[(Q(-1),-Q(2,3),Q(1,3),Q(11,16),0)]
    accepted=0
    max_depth=0
    while stack:
        l,u,b,c,d=stack.pop()
        if local(l,u,b,c):
            accepted+=1
            max_depth=max(d,max_depth)
        elif d>=28:
            raise ArithmeticError((l,u,b,c))
        elif 2*(c-b)>u-l:
            m=(b+c)/2
            stack.extend(((l,u,b,m,d+1),(l,u,m,c,d+1)))
        else:
            m=(l+u)/2
            stack.extend(((l,m,b,c,d+1),(m,u,b,c,d+1)))
    print(accepted,"verified intervals; maximum depth",max_depth)


def endpoint_delay_check():
    # This endpoint certificate makes the dependence of the old cone on L
    # visible without using the floating-point ordered-tube checker.
    arithmetic.SCALE = 1 << 224
    def prefix(y,count):
        r=Interval(Q(677,500))
        y=Interval(y)
        state=[3*y,Interval(0),-y,(1-y)*r-y]
        for j in range(count):
            x,v,w,z=state
            p=(-w)/(C-w)
            h=(-z)/(C-z)
            survival=(1-p)*(1-h)
            gap=(p-h)*Q((-1)**j,10)
            assert all(a.lo>0 for a in (p,h,1-p,1-h,survival*x-gap,survival*v+gap))
            joint=p*h*Q(1,3)
            state=[p*M,h*M,-1+survival*(1+x)+joint,-1+survival*(1+v)+joint]
        return state
    low=prefix(Q(29,50),28)
    high=prefix(Q(4,5),26)
    difference=[x-y for x,y in zip(low,high)]
    from CODEX_CLASS_ATTACK__ORDERED_FOLD_TUBE import inv,Pq
    chart=[sum((v*a for a,v in zip(row,difference)),Interval(0)) for row in inv(Pq)]
    assert chart[0].lo>0
    assert (chart[3]+Q(3,10)*chart[0]+Q(19,100000)).hi<0
    print("Diagonal endpoint violates the prior delayed cone.")


def symmetric_exit_check():
    # After eight increasing full dates, the inverse scalar step excludes
    # every exit not returning strictly inside the stated reset interval.
    def survival(r):
        return 1-Q(3,8)*r/(3-r)
    def exclude(a,b):
        x,y=Interval(a,b),Interval(1)
        for _ in range(8):
            prev=Q(3,2)-Interval(1)/(4*x)-(3-Interval(1)/y)/(8*x*x)
            if prev.hi<Interval(Q(1,2)).lo or prev.lo>x.hi:
                return True
            prev=Interval.raw(max(Interval(Q(1,2)).lo,prev.lo),min(x.hi,prev.hi))
            x,y=prev,x
        return False
    arithmetic.SCALE=1<<44
    stack=[(Q(1,2),survival(Q(677,500)),0),
           (survival(Q(1353,1000)),Q(81,100),0)]
    leaves=0
    while stack:
        a,b,d=stack.pop()
        if exclude(a,b):
            leaves+=1
        elif d<25:
            m=(a+b)/2
            stack.extend(((a,m,d+1),(m,b,d+1)))
        else:
            raise ArithmeticError((a,b))
    print(leaves,"exit intervals exclude all outside resets.")


def diagonal_incoming_wedge():
    e=Interval(0,Q(3,250))
    t=Interval(2,7)
    u2,v2=Interval(0,Q(9,16)),Interval(0,1)
    x=Q(1,2)-e
    survive=x*x-u2*e*e*e*e
    q=-8*e-8*t*x*x+(12-8*(x-t*e*e))*u2*e*e
    D=2+4*e+e*e*q
    A=q-e*e*(64*v2*survive*survive)/D
    R=2+4*e+e*e*A
    j=(4-x*A)/R
    f=1-e*j
    next_t=j/(f*f)
    assert f.lo>0 and j.lo>0
    assert next_t.lo>=Interval(2).hi and next_t.hi<=Interval(7).lo
    assert (f*f).lo>=Interval(Q(3,4)).hi
    print("Verified the whole incoming nonsymmetric mean/skew wedge.")


if __name__=='__main__':
    main()
    endpoint_delay_check()
    symmetric_exit_check()
    diagonal_incoming_wedge()
