"""Verify compensated near-fold price rectangles with moving twenty-visit sections.

Run OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_W9_TWO_LEVEL_NEAR_BAND.py G0 G1.
"""
from argparse import ArgumentParser
from copy import copy
from fractions import Fraction as Q
from math import ceil

import numpy as np

from FIN4_W9_TRANSVERSE_RETURN_AT_NEGATIVE_FIVE_SIXTHS import TransverseTile, transverse_shape
from FIN4_W9_COMPLETE_INTERIOR_FOLD_ARC import I, candidate, moving_chart, rational, tube


class NearTile(TransverseTile):
    tube_width=.0025
    section_width=Q('.0035')
    section_axis_width=Q('.003')


def prepare(low,gap,low_radius,gap_radius):
    calibration=candidate(low)
    calibration.height=gap-Q(4,3)-low
    calibration.shape=transverse_shape(calibration)

    class PriceTile(NearTile):
        normal_radius=gap_radius

    tile=PriceTile(Q(0),low_radius,calibration)
    tube.P=tube.matrix(calibration.basis)
    tube.PI=tile.inverse_basis
    tube.base=list(map(tube.const,tile.origin))
    _,_,out=tile.seed(float(calibration.height))
    x,y,_,w=out
    r=rational((3*y+w)/(1+y),10**7)
    s=rational((x-y)/(1+y),10**7)
    tile.reset=[r-Q('.0015'),r+Q('.0015'),s-Q('.001'),s+Q('.001')]
    return tile


def subbox(tile,tangent,normal,tangent_radius,normal_radius):
    local=copy(tile)
    local.delta=I(0,tangent_radius+1e-14)
    local.normal=I(0,normal_radius+1e-14)
    local.high_nominal=tile.high_nominal-tangent+normal
    local.high=local.high_nominal+local.normal
    local.low_increment=tile.low_increment+tangent
    tube.base=[tube.const(x)+tangent*d for x,d in zip(tile.origin,tile.physical_slope)]
    return local


def joined_mesh(ranges):
    grids=[tube.mesh(items) for items in ranges]
    return [I(np.concatenate([v.mid for v in dim]),
              np.concatenate([np.broadcast_to(v.radius,v.mid.shape) for v in dim]))
            for dim in zip(*grids)]


def repeat(interval,count):
    return I(np.tile(interval.mid,count),np.tile(interval.radius,count))


def verify_drift(local,box,centers,columns,error):
    """Keep the shared price uncertainty in the full increment cone comparison."""
    rows=local.jacobian(box)
    tangent=local.parameter_derivative(box,rows)
    native=local.physical(box)
    p,q=[1+tube.c/(w-tube.c) for w in native[2:]]
    normal=[row[3]*p*q for row in tube.PI]
    out=tube.chart(tube.step(tube.physical([I(z) for z in centers]),local.high_nominal,local.low_increment))
    change=[x-I(y) for x,y in zip(out,centers)]
    for j in range(1,4):
        for sign in [-1,1]:
            row=[.3*(x-(i==0))+sign*(z-(i==j)) for i,(x,z) in enumerate(zip(rows[0],rows[j]))]
            bound=sum(I(a.mag())*I(b) for a,b in zip(row,error))
            for index,column in enumerate(columns):
                term=sum(a*b for a,b in zip(row,column))
                if index==3:
                    term=term+local.normal.radius*(.3*normal[0]+sign*normal[j])
                if index==4:
                    term=term+local.delta.radius*(.3*tangent[0]+sign*tangent[j])
                bound=bound+I(term.mag())
            assert np.all((.3*change[0]+sign*change[j]-bound).lo()>1e-6)


def entrance_batch(tile,prices,tangent_radius,normal_radius,part="both"):
    r0,r1,s0,s1=tile.reset
    intervals=[(.58,.59,192,4),(.59,.61,90,2),(.61,.65,70,2),(.65,.7,64,2),(.7,.8,64,2)]
    grid=joined_mesh([[(r0,r1,rs),(s0,s1,rs),(lo,hi,n)] for lo,hi,n,rs in intervals])
    count=len(prices)
    tangent,normal=np.array(prices).T
    def local(size):
        return subbox(tile,I(np.repeat(tangent,size),1e-14),I(np.repeat(normal,size),1e-14),
                      tangent_radius,normal_radius)
    if part != "delayed":
        current=local(len(grid[0].mid))
        r,s,y=[repeat(v,count) for v in grid]
        state,centers,columns,error,valid=current.enter(r,s,y,26,'full')
        assert np.all(valid)
        assert np.all(state[0].lo()>-.049) and np.all(state[0].hi()<tile.entrance_upper)
        assert all(np.all((v-h).mag()<tile.tube_width-1e-6) for v,h in zip(state[1:],tile.shape(state[0])))
        verify_drift(current,state,centers,columns,error)
    
    if part == "entrance":
        return

    r,s=joined_mesh([[(r0,r1,4),(s0,s1,4)]])
    r,s=repeat(r,count),repeat(s,count)
    current=local(16)
    if part == "delayed":
        _,hot,h_cols,h_error,h_ok=current.enter(r,s,I(.8,1e-14),26,'full')
        _,cold,c_cols,c_error,c_ok=current.enter(r,s,I(.58,1e-14),28,'full')
        assert np.all(h_ok & c_ok)
        def hot_shape(a):
            return I(np.broadcast_to(a,r.mid.shape).reshape(count,16,1))
        def cold_shape(a):
            return I(np.broadcast_to(a,r.mid.shape).reshape(count,1,16))
        for j in range(1,4):
            for sign in [-1,1]:
                value=.3*(hot_shape(hot[0])-cold_shape(cold[0]))+sign*(hot_shape(hot[j])-cold_shape(cold[j]))
                loss=.3*(hot_shape(h_error[0])+cold_shape(c_error[0]))+hot_shape(h_error[j])+cold_shape(c_error[j])
                for index,(h,c) in enumerate(zip(h_cols,c_cols)):
                    left=.3*hot_shape(h[0])+sign*hot_shape(h[j])
                    right=.3*cold_shape(c[0])+sign*cold_shape(c[j])
                    if index<3:
                        loss=loss+I(left.mag())+I(right.mag())
                    else:
                        loss=loss+I((left-right).mag())
                assert np.all((value-loss).lo()>1e-6)
        return
    hot,h_price,h_ok=current.enter(r,s,I(.8,1e-14),26,affine=True)
    cold,c_price,c_ok=current.enter(r,s,I(.58,1e-14),28,affine=True)
    assert np.all(h_ok & c_ok)
    difference=[]
    for i in range(4):
        v=I(hot[i].mid.reshape(count,16,1),hot[i].radius.reshape(count,16,1))
        v=v-I(cold[i].mid.reshape(count,1,16),cold[i].radius.reshape(count,1,16))
        for h,c in zip(h_price,c_price):
            v=v+(I(h[i].reshape(count,16,1))-I(c[i].reshape(count,1,16)))*I(0,1)
        difference.append(v)
    assert all(np.all(.3*difference[0].lo()-v.mag()>1e-6) for v in difference[1:])


def verify_price_piece(tile,dm,nm,rl,rn,depth=0):
    local=subbox(tile,I(dm,1e-14),I(nm,1e-14),rl,rn)
    try:
        local.verify_tube()
        entrance_batch(tile,[(dm,nm)],rl,rn)
        return 1
    except (ArithmeticError,AssertionError):
        if depth>=7:
            raise
    if rl/float(tile.radius)>=rn/float(tile.normal_radius):
        return sum(verify_price_piece(tile,dm+sign*rl/2,nm,rl/2,rn,depth+1) for sign in [-1,1])
    return sum(verify_price_piece(tile,dm,nm+sign*rn/2,rl,rn/2,depth+1) for sign in [-1,1])


def verify_rectangle(a,b,c,d):
    tile=prepare((a+b)/2,(c+d)/2,(b-a)/2,(d-c)/2)
    tile.verify_section()
    rl=float(tile.radius)/2
    rn=float(tile.normal_radius)/2
    total=0
    for v in [-1,1]:
        pair=[(v*rl,-rn),(v*rl,rn)]
        try:
            for dm,nm in pair:
                subbox(tile,I(dm,1e-14),I(nm,1e-14),rl,rn).verify_tube()
            entrance_batch(tile,pair,rl,rn)
            total+=2
        except (ArithmeticError,AssertionError):
            total+=sum(verify_price_piece(tile,dm,nm,rl,rn) for dm,nm in pair)
    return total


def verify_separately(a,b,c,d):
    tile=prepare((a+b)/2,(c+d)/2,(b-a)/2,(d-c)/2)
    tile.verify_section()
    rl=float(tile.radius)/2
    rn=float(tile.normal_radius)/2
    initial=[(i*rl,j*rn) for i in [-1,1] for j in [-1,1]]

    def cover_part(part,centers,tangent_radius,normal_radius,depth):
        try:
            if part == 'tube':
                for dm,nm in centers:
                    subbox(tile,I(dm,1e-14),I(nm,1e-14),tangent_radius,normal_radius).verify_tube()
            else:
                entrance_batch(tile,centers,tangent_radius,normal_radius,part=part)
            return len(centers)
        except (ArithmeticError,AssertionError):
            if depth>=8:
                raise
        if len(centers)>1 and part == 'tube':
            return sum(cover_part(part,[center],tangent_radius,normal_radius,depth) for center in centers)
        split_tangent=tangent_radius/float(tile.radius)>=normal_radius/float(tile.normal_radius)
        if split_tangent:
            tangent_radius/=2
        else:
            normal_radius/=2
        total=0
        for dm,nm in centers:
            children=[(dm+sign*tangent_radius,nm) if split_tangent else (dm,nm+sign*normal_radius)
                      for sign in [-1,1]]
            total+=cover_part(part,children,tangent_radius,normal_radius,depth+1)
        return total

    return sum(cover_part(part,initial,rl,rn,0) for part in ['tube','entrance','delayed'])


def cover(g0,g1,low_min=Q(-1),low_max=-Q(5,8),separate=False):
    # The public subdivisions are rational. Every adaptive physical subtest
    # enlarges its binary endpoints by 1e-14 before applying interval arithmetic.
    cells=pieces=0
    steps=ceil((g1-g0)*2000)
    for j in range(steps):
        c=g0+j*(g1-g0)/steps
        d=g0+(j+1)*(g1-g0)/steps
        pending=[(max(low_min,-1+Q(i,200)),min(low_max,-1+Q(i+1,200)),c,d,0)
                 for i in reversed(range(75)) if -1+Q(i,200)<low_max and -1+Q(i+1,200)>low_min]
        while pending:
            a,b,c0,d0,depth=pending.pop()
            if d0<2*a+Q(4,3):
                continue
            try:
                parts=(verify_separately if separate else verify_rectangle)(a,b,c0,d0)
            except (ArithmeticError,AssertionError):
                if depth>=12:
                    raise ArithmeticError(('Uncertified rectangle',a,b,c0,d0))
                if (b-a)*100>=(d0-c0)*1000:
                    m=(a+b)/2
                    pending.extend([(m,b,c0,d0,depth+1),(a,m,c0,d0,depth+1)])
                else:
                    m=(c0+d0)/2
                    pending.extend([(a,b,m,d0,depth+1),(a,b,c0,m,depth+1)])
                continue
            cells+=1
            pieces+=parts
            if cells%10==0:
                print('Near-band cells',cells,'completed through',float(b),'in gap',float(c0),float(d0),flush=True)
    print('Certified g',g0,g1,'L',low_min,low_max,'with',cells,'genuine returning sections and',pieces,'physical price boxes.',flush=True)


if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('lower',type=Q)
    parser.add_argument('upper',type=Q)
    parser.add_argument('--separate',action='store_true')
    parser.add_argument('--low-min',type=Q,default=Q(-1))
    parser.add_argument('--low-max',type=Q,default=-Q(5,8))
    options=parser.parse_args()
    with np.errstate(all='ignore'),moving_chart():
        cover(options.lower,options.upper,options.low_min,options.low_max,options.separate)
