"""Cover compensated two-level W9 price rectangles by exact private calendar returns.

Usage: OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_W9_TWO_LEVEL_EXTERIOR.py G0 G1
where G=H+L+4/3. The exact acceptance test uses a quadratic price predictor.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from math import ceil, lcm, prod, sqrt

import numpy as np

from CODEX_CLASS_ATTACK__MATCHED_SPLIT_CONTINUATION import Polynomial as P, linear, propose_table, rational, system

DEN = 10**12


def integer_product(left, right):
    da=lcm(*(x.denominator for x in left.flat))
    db=lcm(*(x.denominator for x in right.flat))
    a=np.array([[x.numerator*(da//x.denominator) for x in row] for row in left],dtype=object)
    b=np.array([[x.numerator*(db//x.denominator) for x in row] for row in right],dtype=object)
    return np.array([[Q(x,da*db) for x in row] for row in a@b],dtype=object)


def model(z, low, gap, low_radius, gap_radius, rotation):
    n=len(z)
    centers=list(map(rational,z))
    high=gap-Q(4,3)-low

    def comparisons(x, tangent, normal):
        native=[low+tangent,low+tangent,high-tangent+normal,high-tangent+normal]
        return system(x,native[rotation:]+native[:rotation],True)

    variables=[P({():value,(i,):1}) for i,value in enumerate(centers)]
    f,_=comparisons(variables,P({():0,(n,):1}),P({():0,(n+1,):1}))
    jacobian=linear(f,range(n))
    prices=linear(f,range(n,n+2))
    invert=np.linalg.inv(np.array(jacobian,dtype=float))
    rounding=np.vectorize(rational,otypes=[object])
    inverse=rounding(invert)
    first=rounding(-np.array(inverse,dtype=float)@np.array(prices,dtype=float)@
                   np.diag([float(low_radius),float(gap_radius)]))
    predictor=[P({():value,(0,):row[0],(1,):row[1]}) for value,row in zip(centers,first)]
    tangent,normal=P({():0,(0,):low_radius}),P({():0,(1,):gap_radius})
    first_residual,_=comparisons(predictor,tangent,normal)
    quadratic_keys=[(0,0),(0,1),(1,1)]
    second=rounding(-np.array(inverse,dtype=float)@
                    np.array([[float(p.get(k,0)) for k in quadratic_keys] for p in first_residual]))
    for p,row in zip(predictor,second):
        for k,x in zip(quadratic_keys,row):
            p[k]=x
    # First two indices represent normalized prices; subsequent indices are
    # the physical errors in the proposed 3+2n unknowns.
    actual=[p+P({():0,(j+2,):1}) for j,p in enumerate(predictor)]
    equations,guards=comparisons(actual,tangent,normal)
    return inverse,equations,guards


def bounds(inverse,equations):
    n=len(equations)
    pure_keys=sorted(set(k for p in equations for k in p if not k or k[-1]<2))
    pure=np.array([[p.get(k,0) for k in pure_keys] for p in equations],dtype=object)
    constant=np.sum(abs(integer_product(inverse,pure)),axis=1)
    matrices={():[]}
    remainder=[]
    denominator=1
    for i,p in enumerate(equations):
        terms=[]
        for key,value in p.items():
            if not value or not key or key[-1]<2:
                continue
            if len(key)==1 or key[-2]<2:
                matrices.setdefault(key[:-1],[]).append((i,key[-1]-2,value))
                denominator=lcm(denominator,value.denominator)
            else:
                terms.append(([j-2 for j in key if j>=2],abs(value)))
        remainder.append(terms)

    # Apply the signed inverse separately for each price monomial. All
    # rounded inverse entries have denominator dividing DEN. Sparse column
    # accumulation avoids materializing dozens of dense Fraction products.
    b=np.array([[x.numerator*(DEN//x.denominator) for x in row] for row in inverse],dtype=object)
    identity=np.eye(n,dtype=object)*(DEN*denominator)
    total=np.zeros((n,n),dtype=object)
    for price_key,entries in matrices.items():
        product=np.zeros((n,n),dtype=object)
        for i,j,value in entries:
            product[:,j]+=b[:,i]*(value.numerator*(denominator//value.denominator))
        if not price_key:
            product-=identity
        total+=abs(product)
    defect=np.array([[Q(x,DEN*denominator) for x in row] for row in total],dtype=object)
    return constant,defect,remainder


def remainder_at(terms,radii):
    return np.array([sum(v*prod(radii[j] for j in indices) for indices,v in row) for row in terms])


def certify(z,low,gap,low_radius,gap_radius,rotation):
    inverse,equations,guards=model(z,low,gap,low_radius,gap_radius,rotation)
    base,defect,terms=bounds(inverse,equations)
    floor=np.array(base,dtype=float)
    radii=floor*1.1+1e-9
    bf=np.array(abs(inverse),dtype=float)
    df=np.array(defect,dtype=float)
    trial_terms=[[(key,float(value)) for key,value in row] for row in terms]
    for _ in range(70):
        needs=floor+df@radii+bf@remainder_at(trial_terms,radii)
        if np.all(needs<radii):
            break
        if max(needs)>.2:
            return False
        radii=np.maximum(radii,1.1*needs+1e-9)
    radii=np.array([Q(ceil(x*DEN),DEN) for x in radii],dtype=object)
    if not np.all(base+defect@radii+abs(inverse)@remainder_at(terms,radii)<radii):
        return False
    for p in guards:
        bound=sum(abs(v)*prod(radii[j-2] for j in k if j>=2) for k,v in p.items() if k)
        if p[()]<=bound:
            return False
    return True


def proposal(low,gap):
    high=gap-Q(4,3)-low
    displacement=float(-Q(2,3)-low)
    effective=float(gap)-.0115*displacement**4
    suggested=2*round(3.7/(2*sqrt(effective)))
    native=[float(low),float(low),float(high),float(high)]
    r=1.325+.158*float(low+Q(5,6))+.15*effective
    s=.033-.198*float(low+Q(5,6))+.09*effective
    for shift in [0,2,-2,4,-4,6,-6,8]:
        n=suggested+shift
        if n<2:
            continue
        for rotation in [0,2,1,3]:
            rotated=native[rotation:]+native[:rotation]
            for seed in [[r,s,.65],[r,s,.79],[1.39,-.035,.66]]:
                z=propose_table(native,n,seed,rotation)
                if z is not None and min(system(z,rotated,False)[1])>.00003:
                    return z,rotation
    return None,None


def cover(g0,g1):
    stack=[(Q(-1),-Q(5,8),g0,g1)]
    counts=Counter()
    while stack:
        a,b,c,d=stack.pop()
        if d<2*a+Q(4,3):
            continue
        low,gap=(a+b)/2,(c+d)/2
        rl,rg=(b-a)/2,(d-c)/2
        scale=float(gap)**1.5
        if float(rl)<=.035 and float(rg)<=.24*scale:
            z,rotation=proposal(low,gap)
            if z is not None and certify(z,low,gap,rl,rg,rotation):
                counts[(len(z)-3)//2]+=1
                if sum(counts.values())%100==0:
                    print('Accepted',sum(counts.values()),'cells. Current low/gap',float(low),float(gap),flush=True)
                continue
        if max(rl,rg)<Q(1,10**6):
            raise ArithmeticError((a,b,c,d))
        if float(rl)/.023>=float(rg)/(.15*scale):
            stack.extend([(low,b,c,d),(a,low,c,d)])
        else:
            stack.extend([(a,b,gap,d),(a,b,c,gap)])
    print('Certified',g0,g1,sum(counts.values()),sorted(counts.items()),flush=True)


if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('lower',type=Q)
    parser.add_argument('upper',type=Q)
    options=parser.parse_args()
    cover(options.lower,options.upper)
