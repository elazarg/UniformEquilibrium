"""Verify further split intervals by cyclically relabeled private returns.

The multiple-shooting equations and exact box certificate come from the
eight-date checker. Only the support length and initial physical group vary.
"""
from fractions import Fraction as Q
from math import sqrt, ceil, prod, lcm

import numpy as np
import sys

from CODEX_CLASS_ATTACK__MATCHED_SPLIT_RETURN import Polynomial, linear, rational, system


def propose(t, n, seed, rotation=0):
    """Backward shooting proposes a point. It is dispensable for soundness."""
    return propose_table([-1,-1,t,t], n, seed, rotation)


def propose_table(table, n, seed, rotation=0):
    """Use the original shooting equations at any four observer rewards."""
    table=table[rotation:]+table[:rotation]

    def orbit(q):
        r,s,y = q
        low,high,wl,wh = 3*y+(1-y)*s, 0, -y, (1-y)*r-y
        z = list(q)
        for j in range(n):
            p,h = wl/(wl-1/3), wh/(wh-1/3)
            z.extend((p,h))
            C = (1-p)*(1-h)
            i=1-j%2
            wl,wh = -1+C*(1+low)+(1+table[i])*p*h, -1+C*(1+high)+(1+table[i+2])*p*h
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


def certify_box(z, passive_center, theta, comparisons=system):
    center = list(map(rational,z)) + list(passive_center)
    h=len(z)
    xs = [Polynomial({(): v,(i,): 1}) for i,v in enumerate(center)]
    F,G=comparisons(xs[:h],xs[h:],True)
    J=linear(F,range(h))
    L=linear(F,range(h,h+4))
    B=np.vectorize(rational,otypes=[object])(np.linalg.inv(np.array(J,dtype=float)))
    # Parameter displacements are independent in each of the four entries.
    const=abs(B @ np.array([p[()] for p in F], dtype=object))
    affine=const + abs(B @ L) @ theta
    # Clear the denominators once so the long-period matrix product uses
    # arbitrary-precision Python integers and only reduces its final entries.
    den_b=10**12
    den_j=lcm(*(v.denominator for v in J.flat))
    b_int=np.array([[int(v*den_b) for v in row] for row in B],dtype=object)
    j_int=np.array([[int(v*den_j) for v in row] for row in J],dtype=object)
    denominator=den_b*den_j
    error_int=abs(denominator*np.eye(h,dtype=object)-b_int @ j_int)
    defect=np.array([[Q(v,denominator) for v in row] for row in error_int],dtype=object)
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





def cover(a, b, n, rotation, seed, thickness):
    cells=[(a,b)]
    accepted=0
    while cells:
        l,u=cells.pop()
        t=(l+u)/2
        table=[-1,-1,t,t]
        w=(u-l)/2+thickness
        widths=[thickness,thickness,w,w]
        z=propose(float(t),n,seed,rotation)
        if z is not None and certify_box(z,table[rotation:]+table[:rotation],
                                         widths[rotation:]+widths[:rotation]):
            accepted+=1
        else:
            if u-l<Q(1,10**8):
                raise ArithmeticError((l,u,n,rotation))
            cells.extend(((t,u),(l,t)))
    return accepted


def candidate(t):
    center=2*round(3.7054/(2*sqrt(float(t)+.33319849)))
    for n in [center,center+2,center-2,center+4,center-4,center+6]:
        if n<2:
            continue
        for rot in [0,1,2,3]:
            table=[-1,-1,t,t]
            table=table[rot:]+table[:rot]
            native=list(map(float,table))
            for seed in ([1.3,.07,.65],[1.41,-.04,.64],[1.3,.07,.79]):
                z=propose(float(t),n,seed,rot)
                if z is not None and min(system(z,native,False)[1])>.001:
                    return z,rot
    raise ArithmeticError(("no trial root",t))


def sweep(a,b):
    stack=[(a,b)]
    counts={}
    while stack:
        l,u=stack.pop()
        t=(l+u)/2
        z,rot=candidate(t)
        table=[-1,-1,t,t]
        w=(u-l)/2
        widths=[0,0,w,w]
        if certify_box(z,table[rot:]+table[:rot],widths[rot:]+widths[:rot]):
            n=(len(z)-3)//2
            counts[n]=counts.get(n,0)+1
        else:
            if u-l<Q(1,10**8):
                raise ArithmeticError((l,u,rot))
            stack.extend(((t,u),(l,t)))
    return counts


def six_comparisons(z, table, exact, groups=((0,),(1,),(0,2),(1,3),(0,2),(3,))):
    """Compute both action comparisons between successive mixing visits."""
    n = len(groups)
    rates=[[0]*4 for _ in groups]
    k=0
    for t,group in enumerate(groups):
        for i in group:
            rates[t][i]=z[k]
            k+=1
    m=Q(8,3) if exact else 8/3
    c=Q(1,3) if exact else 1/3
    d=Q(1,10) if exact else .1
    equations=[]
    guards=list(z)+[1-v for v in z]
    for t,group in enumerate(groups):
        for i in range(4):
            u=(t+1)%n
            while i not in groups[u]:
                u=(u+1)%n
            mate=(i+2)%4
            v=m*rates[u][mate]
            u=(u-1)%n
            while u!=t:
                if i%2==u%2:
                    h=rates[u][mate]
                    v=3*h+(1-h)*v
                else:
                    p,h=rates[u][u%2],rates[u][u%2+2]
                    v=-1+(1-p)*(1-h)*(1+v)+(1+table[i])*p*h
                u=(u-1)%n
            if i%2==t%2:
                h=rates[t][mate]
                test=c*h+(1-h)*v
            else:
                w,h=rates[t][(i+1)%4],rates[t][(i-1)%4]
                test=(1-w)*(1-h)*v-d*(w-h)
            (equations if i in group else guards).append(test)
    return equations,guards


def high_split():
    stack=[(Q(2,3),Q(166,213))]
    accepted=0
    while stack:
        a,b=stack.pop()
        t=(a+b)/2
        z=np.array([.6415,.5884,.142,.5361,.4969,.5671,.4028,.6836,.7201])
        table=[-1,-1,float(t),float(t)]
        for _ in range(10):
            F=np.array(six_comparisons(z,table,False)[0])
            if max(abs(F))<1e-12: break
            J=np.column_stack([(six_comparisons(z+dx,table,False)[0]-F)/1e-7
                               for dx in np.eye(9)*1e-7])
            z-=np.linalg.solve(J,F)
        w=(b-a)/2
        if certify_box(z,[-1,-1,t,t],[0,0,w,w],six_comparisons):
            accepted+=1
        else:
            if w<Q(1,10**8):
                raise ArithmeticError((a,b))
            stack.extend(((t,b),(a,t)))
    return accepted


if __name__=='__main__' and sys.argv[1:]==['high']:
    print('six-date exterior extension:',high_split())
elif __name__=='__main__' and len(sys.argv)>1:
    a,b=map(Q,sys.argv[1:])
    print(a,b,sweep(a,b),flush=True)
elif __name__=='__main__':
    print(cover(Q(-1,10),Q(-1,20),8,1,[1.37,.04,.64],Q(1,2000)),
          'certified cells for the ten-date return')
