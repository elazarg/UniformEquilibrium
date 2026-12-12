"""Run python3 math/experiments/FIN4_W7_FOLDED_OBSERVER_CALENDAR.py."""
from fractions import Fraction as F
from math import prod
from CODEX_COORDINATOR__TWO_ROW_HIGH_PERIODIC import D, Iv
from FIN4_W7_FOLDED_BOX_241050261 import REWARD

FLOOR = -F(1311,1100)
OBS = list(REWARD[2])
for pair in (3, 9, 10, 11):
    shift = FLOOR-max(0, OBS[pair|4]-OBS[pair])-OBS[pair]
    OBS[pair] += shift
    OBS[pair|4] += shift


def draw(row, mask, bits, hazards):
    if not bits:
        return row[mask]
    a = draw(row, mask, bits[1:], hazards[1:])
    b = draw(row, mask | bits[0], bits[1:], hazards[1:])
    return a+hazards[0]*(b-a)


def game(chart, p, sol):
    # Roles B,A,C,D in printed bit order. The active row at date III is C.
    # Its contact is reserved for the final observer-price intermediate value.
    c = sol[0]
    s = 0*c if chart == 1 else sol[1]
    u = (s/(1-s)+10*c/(1-c)-100*s*c/((1-s)*(1-c)))/5
    a3 = 8*c-84*s*c
    if chart < 3:
        q = 20*p/(1-p)
        v = (2*u/(1-u)+q-(1-q)*a3)/(3+53*q-(1-q)*a3)
        # D's date-II wait must supply its date-II quit offer -q.
        # Its date-III wait is affine in A's date-III hazard.
        def dw(r):
            return draw(REWARD[3],0,(1,2,4),(s,r,c))-(1-s)*(1-r)*(1-c)*17*p
        d0, d1 = dw(0), dw(1)
        r = (q/(1-q)-d0)/(d1-d0)
    else:
        v = 0*c
        q = (a3-2*u/(1-u))/(1+a3)
        r = 11*c/(631*c-40)
    q3 = -4*r-F(11,10)*c+F(631,10)*r*c
    b1 = -2*p+3*u+2*p*u+(1-p)*(1-u)*v
    b3 = -2*r-c+6*r*c+(1-r)*(1-c)*b1
    d3 = draw(REWARD[3],0,(1,2,4),(s,r,c))-(1-s)*(1-r)*(1-c)*17*p
    if chart == 1:
        eq = [2*v+(1-v)*b3]
    elif chart == 2:
        eq = [2*v+(1-v)*q3, b3-q3]
    else:
        eq = [20*p+(1-p)*(-2*q+(1-q)*d3), b3-q3]
    return eq, (p,u,q,v,s,r,c), b3-q3, -q+(1-q)*d3


def guards(chart, p, sol, observer=OBS):
    _, xx, b_edge, d_edge = game(chart,p,sol)
    p,u,q,v,s,r,c = xx
    phases = (((2,8),(p,u)),((1,8),(q,v)),((1,2,4),(s,r,c)))
    masks = (10, 9 if chart<3 else 1, 6 if chart==1 else 7)
    ans = {}
    for i,row in enumerate(REWARD):
        if i==2:
            row=observer
        values=[]
        for bits,hazards in phases:
            active=[(bit,x) for bit,x in zip(bits,hazards) if bit!=1<<i]
            bb=tuple(bit for bit,_ in active)
            hh=tuple(x for _,x in active)
            values.append((draw(row,0,bb,hh),draw(row,1<<i,bb,hh),prod(1-x for x in hh)))
        for t in range(3):
            if masks[t]>>i&1 and (t,i)!=(2,2):
                continue
            w,offer,h=values[t]
            j=(t+1)%3
            while not masks[j]>>i&1:
                w += h*values[j][0]
                h *= values[j][2]
                j=(j+1)%3
            ans[t,i]=w+h*values[j][1]-offer
    return ans


class Dual:
    def __init__(self,v,d=0):
        self.v,self.d=v,d
    def __add__(self,o):
        if not isinstance(o,Dual): o=Dual(o)
        return Dual(self.v+o.v,self.d+o.d)
    __radd__=__add__
    def __neg__(self):
        return Dual(-self.v,-self.d)
    def __sub__(self,o):
        return self+-o
    def __rsub__(self,o):
        return -self+o
    def __mul__(self,o):
        if not isinstance(o,Dual): o=Dual(o)
        return Dual(self.v*o.v,self.d*o.v+self.v*o.d)
    __rmul__=__mul__
    def __truediv__(self,o):
        if not isinstance(o,Dual): o=Dual(o)
        v=self.v/o.v
        return Dual(v,(self.d-v*o.d)/o.v)
    def __rtruediv__(self,o):
        return Dual(o)/self


def inverse(matrix):
    if len(matrix)==1:
        return [[1/matrix[0][0]]]
    (a,b),(c,d)=matrix
    z=a*d-b*c
    return [[d/z,-b/z],[-c/z,a/z]]


def dot(row,v):
    return sum(x*y for x,y in zip(row,v))


def derivative(chart,p,sol,axis):
    x=[Dual(v,int(k==axis))for k,v in enumerate(sol)]
    return game(chart,Dual(p,int(axis==-1)),x)


def jac(chart,p,sol):
    return list(zip(*[[z.d for z in derivative(chart,p,sol,k)[0]]for k in range(len(sol))]))


def propose(chart,p):
    seeds={1:[.02+4.5*(p-.003)],2:[.07-0.3*(p-.0065),.0008-.135*(p-.0065)],
           3:[.0704+.03*p,.000617+.03*p]}
    y=seeds[chart]
    for _ in range(9):
        mat=inverse(jac(chart,p,y))
        f=game(chart,p,y)[0]
        y=[v-dot(row,f)for v,row in zip(y,mat)]
    den=10**12
    return [F(round(float(v)*den),den) for v in y]


def make_box(chart, m, h):
    center=propose(chart,float(m))
    base=inverse(jac(chart,m,center))
    n=len(center)
    # Narrow the s enclosure to its much smaller variation on the folded branch.
    scale=[12,1] if chart==1 else ([2,F(1,3)] if chart==2 else [F(1,2),F(1,4)])
    radii=[scale[k]*h+F(1,10**11) for k in range(n)]
    pp=Iv.box(m,h)
    wide=[Iv.box(v,r) for v,r in zip(center,radii)]
    jacwide=jac(chart,pp,wide)
    fmid=game(chart,m,center)[0]
    fp=[v.d for v in derivative(chart,pp,[Iv(v) for v in center],-1)[0]]
    err=[];der=[]
    for i,row in enumerate(base):
        e=abs(dot(row,fmid))+F(dot(row,fp).absupper(),D)*h
        err.append(e)
        der.append([Iv(int(i==j))-dot(row,[a[j]for a in jacwide]) for j in range(n)])
        if e+sum(F(d.absupper(),D)*r for d,r in zip(der[-1],radii))>=radii[i]:return
    # This bound also gives uniqueness and a nonsingular residual Jacobian.
    if any(sum(F(d.absupper(),D)*r for d,r in zip(rr,radii)) >= radii[i]/2 for i,rr in enumerate(der)):
        return
    return center,radii,wide,pp


def prove():
    # Parameter p is A's date-I hazard on all three sheets.
    # To prove admissibility at each seam enclose a transverse chart with
    # the same p and use uniqueness in the other chart's cell below.
    ranges={1:('0.0032','0.01249'),2:('0.00648','0.01249'),3:('0','0.00653')}
    graphs={}
    for k,(lo,hi) in ranges.items():
        bounds=[F(lo),F(hi)]
        if k==1: bounds += [F('.01245')]
        if k==2: bounds += [F('.01245'),F('.00653')]
        if k==3: bounds += [F('.00648')]
        bounds=sorted(set(bounds))
        todo=list(zip(bounds,bounds[1:]))[::-1];cells=[]
        while todo:
            l,r=todo.pop();m,h=(l+r)/2,(r-l)/2
            try:
                box=make_box(k,m,h)
                if box:
                    ce,ra,ys,pp=box
                    _,haz,b_edge,d_edge=game(k,pp,ys)
                    obs=guards(k,pp,ys)
                    exempt={(2,2)}
                    if k==1 and l>=F('.01245'):exempt.add((2,0))
                    if k==3 and l>=F('.00648'):exempt.add((1,3))
                    ok=all(w.lo>0 for key,w in obs.items() if key not in exempt)
                    for j,x in enumerate(haz):
                        if (j==3 and k==3) or (j==4 and k==1):continue
                        if x.hi>=D:ok=False
                        if j==0 and k==3:continue
                        if (j==4 and k==2 and l>=F('.01245')) or (j==3 and k==2 and r<=F('.00653')):continue
                        if x.lo<=0:ok=False
                    if ok:
                        cells.append((l,r,ce,ra));continue
            except (ArithmeticError,AssertionError):
                pass
            assert h>F(1,2**34),(k,l,r)
            todo.extend(((m,r),(l,m)))
        graphs[k]=cells
        print('sheet',k,len(cells),'cells',flush=True)
    return graphs

def shared_root(chart,t):
    box=make_box(chart,t,F(0))
    assert box
    return box[2]


def included(point, center, radius):
    return all(Iv.box(c,r).lo<a.lo<=a.hi<Iv.box(c,r).hi
               for a,c,r in zip(point,center,radius))


def unique_on(chart, pbox, ybox):
    mid=F(pbox.lo+pbox.hi,2*D)
    ym=[F(v.lo+v.hi,2*D) for v in ybox]
    J=jac(chart,pbox,ybox)
    inv=inverse(jac(chart,mid,ym))
    # A strict contraction bound on the derivative implies injectivity
    # of the unpreconditioned equations even without a self-map bound.
    scales=[1,F(1,20)] if chart==2 else [1,1]
    for i,row in enumerate(inv):
        assert sum((Iv(int(i==j))-dot(row,[v[j] for v in J])).absupper()*scales[j]
                   for j in range(len(ym)))<D*scales[i], (chart,pbox,ybox,i)


def seams(graphs):
    for k,cells in graphs.items():
        for left,right in zip(cells,cells[1:]):
            assert left[1]==right[0]
            tight=shared_root(k,left[1])
            assert included(tight,*left[2:]) and included(tight,*right[2:])

    for stage,L,R in [(1,'.01245','.01249'),(2,'.00648','.00653')]:
        left,right=F(L),F(R)
        axes=[stage,stage+1]
        boxes={}
        for k in axes:
            ys=[]
            for l,r,cent,rad in graphs[k]:
                if l<right and r>left:
                    assert left<=l and r<=right
                    ys.append([Iv.box(c,w) for c,w in zip(cent,rad)])
            boxes[k]=[Iv(min(a.lo for a in col),max(a.hi for a in col),True)
                      for col in zip(*ys)]
        # Cross-chart injections apply to a zero candidate from either chart.
        if stage==1:
            C1=boxes[1][0];C2,S=boxes[2]
            C=Iv(min(C1.lo,C2.lo),max(C1.hi,C2.hi),True)
            S=Iv(min(0,S.lo),max(0,S.hi),True)
            region={1:[C],2:[C,S]}
        else:
            both=[Iv(min(a.lo,b.lo),max(a.hi,b.hi),True)
                  for a,b in zip(boxes[2],boxes[3])]
            region={2:both,3:both}
        pp=Iv.box((left+right)/2,(right-left)/2)
        for k in axes:
            # Weights account for the different scales of c and s.
            # Subdivide p to keep the inverse center proposal sharp.
            unique_on(k,pp,region[k])
        for x,sgn in ((left,1),(right,-1)):
            if stage==1:
                assert (sgn*game(1,Iv(x),shared_root(1,x))[2]).lo>0
                assert (sgn*shared_root(2,x)[1]).lo>0
            else:
                assert (-sgn*game(2,Iv(x),shared_root(2,x))[1][3]).lo>0
                assert (sgn*game(3,Iv(x),shared_root(3,x))[3]).lo>0
        # The seam coordinate is transverse on the central chart.
        N=32
        for j in range(N):
            p=Iv.box(left+(right-left)*F(2*j+1,2*N),(right-left)/(2*N))
            # Intersect an extra graph enclosure with the common uniqueness box.
            cell=make_box(2,F(p.lo+p.hi,2*D),F(p.hi-p.lo,2*D))
            assert cell
            yy=cell[2]
            assert all(a.lo<=b.lo<=b.hi<=a.hi for a,b in zip(region[2],yy))
            J=jac(2,p,yy)
            jac_inv=inverse(J)
            ft=[z.d for z in derivative(2,p,yy,-1)[0]]
            slope=[-dot(rr,ft)for rr in jac_inv]
            if stage==1:
                assert slope[1].hi<0
            else:
                v=game(2,Dual(p,Iv(1)),[Dual(y,dy)for y,dy in zip(yy,slope)])[1][3]
                assert v.d.lo>0
    print('All within-chart interfaces and both physical support switches certified.')


def endpoints(scale=F(1), cap=F(400)):
    # Fixing the other three observer prices at their sure floors gives the
    # worst honest value for a quiet observer at the stationary child.
    odds=[F(x)for x in ('0.01199001','0.96671945','0.00335542')]
    def residual(owner, clocks, row):
        coalition=[(j,clocks[k])for k,j in enumerate((0,1,3))if j!=owner]
        terms=[]
        for subset in range(1,1<<len(coalition)):
            mask=0; mass=1
            for l,(j,x) in enumerate(coalition):
                if subset>>l&1:
                    mask |= 1<<j;mass*=x
            terms.append((mask,mass))
        return (sum(z*row[s] for s,z in terms)-
                sum(z for s,z in terms)*sum(z*(row[s|1<<owner]-row[s]) for s,z in terms))
    def child(zz): return [residual(i,zz,REWARD[i])for i in (0,1,3)]
    def CJ(zz):
        return list(zip(*[[w.d for w in child([Dual(v,int(j==k))for k,v in enumerate(zz)])]
                          for j in range(3)]))
    from CODEX_ARBITRARY_TOPOLOGY__SIGNED_FIN4_STATIONARY_CHECK import inverse as exact_inverse
    rad=F(1,10**7)
    wide=[Iv.box(v,rad)for v in odds]
    M=exact_inverse(CJ(odds)); JJ=CJ(wide); FF=child(odds)
    for i,rr in enumerate(M):
        norm=sum((Iv(int(i==j))-dot(rr,[w[j]for w in JJ])).absupper()for j in range(3))
        assert norm<D/2 and abs(dot(rr,FF))+F(norm,D)*rad<rad
    lower=scaled_floor(scale)
    observer=list(lower)
    for m in (3,7):observer[m]+=cap
    assert residual(2,wide,observer).lo>0

    # If this stationary child failed, Z_C(AB) is less than 400 above its floor.
    left=F('.0032')
    assert guards(1,Iv(left),shared_root(1,left),lower)[2,2].lo>0
    zero=Iv(0); yy=shared_root(3,F(0))
    _,(_,u,q,v,s,r,c),_,_=game(3,zero,yy)
    final=guards(3,zero,yy,lower)[2,2]
    # With p=v=0 only the final date can have an AB exit. The immediate
    # passive and forced payoff changes cancel; its return coefficient is <=sr.
    assert (final+cap*s*r).hi<0
    print('Stationary upper price cap and both observer continuation signs certified.')



def scaled_floor(k):
    row=OBS.copy()
    for rival in (1,2,8,3,9,10,11):
        d=REWARD[2][rival|4]-REWARD[2][rival]
        row[rival]=k*OBS[rival] if rival.bit_count()>1 else OBS[rival]
        row[rival|4]=row[rival]+k*d
    return row


def bare(c, R):
    Q=(3*R-1+3*c*R)/(2+c*(3*R-1+3*c*R))
    U=(2*R+1-6*c*R)/(3*(1-c*R)*(1-c))
    phi=3*U+(1-c*U)*(-Q+8*(1-c*Q))-10/(1-c)
    return phi,Q,U


def single_pair():
    C=F(23,1000)
    # The scalar required by A is strictly increasing in R on this rectangle.
    todo=[(F(0),C,F(4,5),F(3))]
    while todo:
        l,h,a,b=todo.pop()
        c=Iv.box((l+h)/2,(h-l)/2)
        R=Iv.box((a+b)/2,(b-a)/2)
        slope=bare(Dual(c,Iv(0)),Dual(R,Iv(1)))[0].d
        if slope.lo>0:continue
        assert (h-l)*(b-a)>F(1,10**10)
        if 100*(h-l)>b-a:
            m=(l+h)/2
            todo.extend(((l,m,a,b),(m,h,a,b)))
        else:
            m=(a+b)/2
            todo.extend(((l,h,a,m),(l,h,m,b)))
    todo=[(F(0),C)];n=0
    while todo:
        l,h=todo.pop();m=(l+h)/2;c=Iv.box(m,(h-l)/2)
        a,b=F(4,5),F(3)
        for _ in range(28):
            z=(a+b)/2
            if bare(m,z)[0]>0:b=z
            else:a=z
        pad=90*(h-l)+F(1,10**6)
        a=max(F(4,5),a-pad);b=min(F(3),b+pad)
        R=Iv.box((a+b)/2,(b-a)/2)
        _,Q,U=bare(c,R)
        valid=bare(c,Iv(a))[0].hi<0<bare(c,Iv(b))[0].lo
        r,q,u=c*R,c*Q,c*U
        tests=[Q,U,1-r,1-q,1-u,10/(1-c)-5*U,-Q+8*(1-q),
               4*R+F(11,10)-F(631,10)*c*R,(1-u)*(1-q)*R-F(4,5)*U,
               (1-q)*R-F(2,3)*Q]
        valid=valid and all(v.lo>0 for v in tests)
        if valid:
            n+=1;continue
        assert h-l>F(1,10**8)
        todo.extend(((l,m),(m,h)))
    # On this endpoint the C active residual divided by c at d_C(A)=15/2
    # is negative and decreases as d_C(A) increases.
    x=Iv(C);R=Iv.box(F('2.44448'),F('.00002'))
    assert bare(x,Iv(R.lo,R.lo,True))[0].hi<0<bare(x,Iv(R.hi,R.hi,True))[0].lo
    _,Q,U=bare(x,R);r,q,u=x*R,x*Q,x*U
    end=(1-r)*(-U+(1-u)*(Q+(1-q)*R))-F(15,2)*R*(1-(1-r)*(1-u)*(1-q))
    assert end.hi<0
    print('The D, B, AC continuation with one simultaneous pair passed',n,'closed cells.')


def all_scales(charts):
    for k in (F(47,200),F(3,2)):
        row=scaled_floor(k)
        for chart,cells in charts.items():
            for l,r,cent,rad in cells:
                y=[Iv.box(x,h)for x,h in zip(cent,rad)]
                p=Iv.box((l+r)/2,(r-l)/2)
                gg=guards(chart,p,y,row)
                assert min(gg[0,2].lo,gg[1,2].lo)>0
        endpoints(k,450*k-75)
    assert -1+3*F(47,200) < FLOOR*F(47,200)
    single_pair()
    from FIN4_TWO_FREE_CORE_SURFACE_WORDS import (
        cube, face_events, fan_events, masks, pack_events, residual_count, tree_events,
    )
    edges=cube(4); fixed={}
    for k,(lo,hi) in enumerate(edges):
        i=(hi^lo).bit_length()-1
        if i==2:
            if lo==2:fixed[k]=1
        elif any(not hi&~(mask|1<<i) for mask in (8,1,6)):
            fixed[k]=int(REWARD[i][hi]>REWARD[i][lo])
    baseline=[masks(t)for t in face_events(4,edges,True)]
    baseline += [masks(t)for t in fan_events(4,edges)]
    baseline += [(m,v)for _,_,_,m,v in tree_events(edges)]
    baseline += [e for _,e in pack_events(edges,True)]
    assert len(fixed)==12 and residual_count(edges,fixed,baseline)==37064
    print('Unrestricted observer price/magnitude cone meets 37064 residual refinements.')


if __name__=='__main__':
    charts=prove()
    seams(charts)
    endpoints()
    all_scales(charts)


def ordinal_cells():
    from itertools import permutations,product
    from FIN4_TWO_FREE_CORE_SURFACE_WORDS import (
        EDGES,WITNESSES,cube,face_events,fan_events,masks,pack_events,residual_count,tree_events,
    )
    forced=('02','02','02','123','2','2','02','2','0123','023','013',
            '013','13','01','12','2','12','2','2','12','2')
    edges=cube(4)
    baseline=[masks(t) for t in face_events(4,edges,True)]
    baseline += [masks(t) for t in fan_events(4,edges)]
    baseline += [(m,v)for _,_,_,m,v in tree_events(edges)]
    baseline += [e for _,e in pack_events(edges,True)]
    hits=[]
    for n,w in enumerate(WITNESSES,1):
        G=dict(zip(EDGES,w))
        for A,B,D,C in permutations(range(4)):
            if str(C) not in forced[n-1] or not (G[D,B]<0<G[B,D] and G[A,D]<0<G[A,C]):
                continue
            fixed={}
            for i in (A,B,D,C):
                for j in range(4):
                    if i==j or (i==C and j!=A):
                        continue
                    bit=edges.index((1<<j,(1<<i)|(1<<j)))
                    fixed[bit]=int((i,j) in ((A,C),(C,A)))
            hits.append((n,A,B,D,C,G[C,A]>0,residual_count(edges,fixed,baseline)))
    assert hits==[(4,0,2,1,3,True,29853)]
    print('W4 all-hard large and small single-increment tails:',hits[0][-1],'residual words.')
    A,B,D,C=0,2,1,3
    ix=lambda i,s:edges.index((s,s|1<<i))
    fixed={ix(i,1<<j):int((i,j) in ((C,A),(A,C)))
           for i in range(4) for j in range(4) if i!=j and (i!=C or j==A)}
    total=0;example=19465252;found=False
    child_refusals=0;all_pairs=0;closures=[0,0,0];wide_closures=[0,0,0]
    example25=21583012;example531=21562404;found25=False;found531=False
    for choices in product((1,2,3),repeat=3):
        sub=dict(fixed)
        for j,ch in enumerate(choices):
            for k,i in enumerate(z for z in range(3) if z!=j):
                sub[ix(i,(1<<C)|(1<<j))]=(ch>>k)&1
        total+=residual_count(edges,sub,baseline)
        found |= all((example>>k)&1==v for k,v in sub.items())
        quiet=dict(sub)
        for i in (A,B,D):quiet[ix(i,7^(1<<i))]=0
        child_refusals+=residual_count(edges,quiet,baseline)
        middle_wide=dict(quiet)
        for pair in (3,5,6):quiet[ix(C,pair)]=1
        all_pairs+=residual_count(edges,quiet,baseline)
        plates=[];wide_plates=[]
        for orientation,(b,d) in enumerate(((B,D),(D,B))):
            if not sub[ix(b,9)] or sub[ix(A,8|(1<<b))]:continue
            face={**quiet,ix(d,9|(1<<b)):0}
            closures[orientation]+=residual_count(edges,face,baseline)
            plates.append(face)
            wide={**middle_wide,ix(d,9|(1<<b)):0}
            wide_closures[orientation]+=residual_count(edges,wide,baseline)
            wide_plates.append(wide)
            found531 |= all((example531>>k)&1==v for k,v in wide.items())
            found25 |= all((example25>>k)&1==v for k,v in face.items())
        if len(plates)==2:
            closures[2]+=residual_count(edges,{**plates[0],**plates[1]},baseline)
            wide_closures[2]+=residual_count(edges,{**wide_plates[0],**wide_plates[1]},baseline)

    assert found and all(example&m!=v for m,v in baseline) and total==15617
    print('Same-word compulsory-child-overlap intersection:',total,'including',example)
    assert (child_refusals,all_pairs,closures)==(2102,95,[13,13,1])
    assert found25 and all(example25&m!=v for m,v in baseline)
    print('All-price-transverse middle obstruction and sure-C recovery:',25,'including',example25)
    assert found531 and all(example531&m!=v for m,v in baseline) and wide_closures==[277,277,23]
    print('Two child price increases and sure-C recovery:',531,'including',example531)


if __name__=='__main__':
    ordinal_cells()
