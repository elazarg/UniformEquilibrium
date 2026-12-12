"""Run python3 math/experiments/FIN4_W4_FREE_OBSERVER_AT_THE_DOUBLE_SQUARE.py."""
from fractions import Fraction as F
from itertools import permutations, product
from unittest.mock import patch
from math import comb, prod
from CODEX_COORDINATOR__TWO_ROW_HIGH_PERIODIC import D, Iv, float_inverse
from FIN4_W7_FOLDED_OBSERVER_CALENDAR import Dual, dot, included
from FIN4_SWITCH_NEIGHBORS import EDGES, WITNESSES, cube, differences
from FIN4_W7_FOUR_PRICE_MIDDLE_OBSTRUCTION import actual_fields, kernel, exclude_solo, sure_fields
from FIN4_W7_SINGLE_RATIO_REQUIRES_FOUR_STATIONARY_OWNERS import certify_root

WORD=173626532
MAG=(1,1,10,1,10,6,3,1,6,1,3,1,2,2,2,100000,10,1,1,6,1,2,6,1,6,1,3,10)
ED=cube(4)
INCREMENT=differences(WORD,ED,[10*q for q in MAG])
SINGLETON=dict(zip(EDGES,WITNESSES[3]))
G=[[F(SINGLETON.get((i,j),0)) for j in range(4)]for i in range(4)]
TABLE=[[F(0)]*16 for _ in range(4)]
for i,row in enumerate(TABLE):
    for j in range(4):row[1<<j]=G[i][j]
    for m in range(1,16):
        if not m&(1<<i):row[m|1<<i]=row[m]+INCREMENT[1<<i][m]


def constraints(a,y):
    # True odds in printed order A,D,B,C are a*(1,d,b,c).
    z=[1,*y];ans=[]
    for i in range(3):
        coal=INCREMENT[1<<i]
        msum,jsum=0,0
        for s,inc in coal.items():
            if not s:continue
            term=prod(v for j,v in enumerate(z) if (1<<j)&s)
            fac=(1,a,a*a)[s.bit_count()-1];mass=term*fac
            msum+=mass;jsum+=inc*mass
        ans.append(dot(G[i],z)-a*msum*jsum)
    return ans


def jac(a,y):
    return list(zip(*[[r.d for r in constraints(Dual(a,0),[Dual(v,int(j==k))
                          for k,v in enumerate(y)])] for j in range(3)]))


def proposal(a):
    global seed
    p=seed[:]
    for _ in range(14):
        f=constraints(a,p)
        inv=float_inverse(jac(a,p))
        step=[dot(row,f)for row in inv]
        p=[v-x for v,x in zip(p,step)]
        if max(map(abs,step))<1.e-12:break
    else:return
    den=10**12
    return p,[F(round(v*den),den)for v in p],[[F(round(v*den),den)for v in row]for row in inv]


def proof_box(m,h):
    sample=proposal(float(m))
    if sample is None:return
    p,cen,M=sample
    # Precondition the parameter displacement before bounding each interval.
    aa=Iv.box(m,h)
    base=constraints(m,cen)
    param=constraints(Dual(aa,Iv(1)),[Dual(Iv(v),Iv(0))for v in cen])
    err=[abs(dot(row,base))+h*F(dot(row,[r.d for r in param]).absupper(),D)for row in M]
    rad=max(3*max(err),F(1,10**11))
    box=[Iv.box(v,rad)for v in cen];J=jac(aa,box)
    for i,row in enumerate(M):
        norm=F(sum((Iv(int(i==j))-dot(row,[z[j]for z in J])).absupper()for j in range(3)),D)
        if norm>=F(1,2) or err[i]+rad*norm>=rad:return
    return p,cen,rad,box


def sheets():
    global seed
    seed=[.6,1.2,1.1]
    cuts=[F(0),F('.0804'),F('.081')]
    todo=list(zip(cuts,cuts[1:]))[::-1];cells=[]
    while todo:
        l,r=todo.pop();m,h=(l+r)/2,(r-l)/2
        if h<F('.005'):
            cert=proof_box(m,h)
            if cert:
                p,cen,rad,box=cert
                d,b,c=box
                ok=min(b.lo,c.lo)>0 and (l>=cuts[1] or d.lo>0)
                if l>=cuts[1]:
                    aa=Iv.box(m,h)
                    # Every possible zero-d endpoint lies on the lower-b branch
                    # with the observer odds in this narrow collar.
                    z=aa*c;bb=aa*b
                    ok=ok and F(193,10000)*D<z.lo<=z.hi<F(195,10000)*D and bb.hi<F(1,80)*D
                if ok:
                    cells.append((l,r,cen,[rad]*3));seed=p;continue
        assert h>F(1,2**31),(l,r)
        todo.extend(((m,r),(l,m)))
    for left,right in zip(cells,cells[1:]):
        point=proof_box(left[1],0)[3]
        assert left[1]==right[0]
        assert included(point,*left[2:]) and included(point,*right[2:])
    initial=[Iv(F(v,10)) for v in (7,13,11)]
    final=proof_box(cuts[-1],0)[3]
    assert included(initial,*cells[0][2:]) and included(final,*cells[-1][2:])
    assert final[0].hi<0
    print('Full child response from blank to D=0:',len(cells),'glued closed cells.')


def quiet(c):
    # B's divided indifference, a quadratic in a. Its constant is negative.
    k=10*(1-c)*(1+c)
    l=-1+10*c*(1+c)+10*c*(1-c)
    m=-c+10*c*c
    a=(-l+(l*l-4*k*m).sqrt())/(2*k)
    # A's equality in b: positive leading k2, negative linear term l2.
    # This rationalized lower root remains defined when m2=0.
    k2=60*(1+c)*(1+c)
    l2=-2-100*c*(1+c)+60*c*(1+c)
    m2=c*(3-100*c)
    b=2*m2/(-l2+(l2*l2-4*k2*m2).sqrt())
    # TRUE conditional wait numerator of the quiet D, with zero native passives.
    agg=a+b+c+a*b+a*c+b*c+a*b*c
    inc=-10*a-10*b-10*a*b-10*c+60*a*c+10*b*c-30*a*b*c
    return a,b,-2*a-b+3*c-agg*inc


def quiet_sheet():
    from CODEX_COORDINATOR__TWO_ROW_HIGH_PERIODIC import Jet
    cut=F(195,10000);end=F(3,100)
    todo=[(F(193,10000),cut),(cut,end)];num=0
    while todo:
        l,r=todo.pop();m,h=(l+r)/2,(r-l)/2
        p=Iv.box(m,h)
        try:
            if r<=cut:
                # Use interval differentiation of both quadratic roots.
                # Both remain regular throughout the collar.
                a,b,g=quiet(Jet(p,[Iv(1)]))
                valid=g.d[0].lo>0 and b.v.hi<F(1,80)*D
                # The other root exceeds 1/80 on this whole collar.
                mid=Iv(F(1,80))
                pol=-2*mid+3*p-(mid+p+mid*p)*(-60*mid+100*p-60*mid*p)
                valid=valid and pol.hi<0
            else:
                a,b,g=quiet(p);valid=g.lo>0
            if valid:num+=1;continue
        except AssertionError:
            pass
        assert h>F(1,2**32)
        todo.extend(((l,m),(m,r)))
    a,b,g=quiet(Iv(end))
    assert end*(3-100*end)==0 and b.lo<=0<=b.hi
    assert g.lo>0
    # On C=3/100 and D=B=0 the A equation is exactly zero. D's quiet
    # quadratic has positive leading coefficient and negative discriminant.
    c=end
    lam=F(10)-60*c
    lead=(1+c)*lam
    lin=-2+(1+c)*10*c+c*lam
    const=3*c+10*c*c
    assert lead>0 and lin*lin<4*lead*const
    # B's quiet quadratic has a simple positive root a above; hence all
    # larger odds a make it strictly positive.
    assert -c+10*c*c<0 and 10*(1-c)*(1+c)>0
    print('D-quiet branch into the A,C pair:',num,'closed cells.')


def benchmark():
    with patch.object(kernel,'G',G):
        for i in range(4):exclude_solo(i,TABLE,G)
        sure=sure_fields(TABLE)
        statuses=[s for s in product(range(3),repeat=4) if 1 in s]
        assert sum(kernel.exclude(s,sure)for s in statuses)==375
        ff=actual_fields(TABLE)
        proper=[s for s in product((0,2),repeat=4)if 2<=s.count(2)<=3]
        assert sum(kernel.exclude(s,ff)for s in proper)==418
        certify_root(ff,(1437365921448,825971332827,1698263233328,1454203324547))
    print('Native W4 table:',375,'sure and',418,'proper lower-face nodes; four-proper root.')


def capped_observer():
    # Hold C at hazard 7/57. Real stationary fields from actual_fields are
    # positive for quitting. Drop the designated clock without changing others.
    q=F(7,57)
    def sliced(poly):
        terms={}
        for (a,d,b,c),v in poly.items():
            key=(a,d,b)
            terms[key]=terms.get(key,0)+v*q**c
        return {key:v for key,v in terms.items() if v}
    f=[sliced(p) for p in actual_fields(TABLE)[:3]]
    # B cannot gain by joining, for every pair of A,D hazards.
    coefficients=[]
    for a,d in product(range(3),repeat=2):
        value=sum(v*F(comb(a,i),comb(2,i))*F(comb(d,j),comb(2,j))
                  for (i,j,k),v in f[2].items() if i<=a and j<=d)
        coefficients.append(value)
    assert all(k==0 for i,j,k in f[2])
    assert max(coefficients)==F(-140,3249)
    # Once B waits, D's actual gain is a negative quadratic for all A hazards.
    assert {(i,j):3249*v for (i,j,k),v in f[1].items() if k==0}=={
        (0,0):-1540,(1,0):3530,(2,0):-6550}
    assert 3530**2<4*1540*6550
    assert INCREMENT[2][1]<0 and INCREMENT[4][1]<0
    assert f[0][0,0,0]==F(3850,3249)
    print('At C odds 7/50: B waits on its full square; D waits when B waits.')


def simultaneous_obstruction():
    table=[row[:] for row in TABLE]
    table[2][12]=table[2][8]-5
    table[3][15]=-100000000
    for i,j,k in ((0,1,3),(1,0,3)):
        mask=(1<<j)+(1<<k)
        table[i][mask]+=10000
        table[i][mask+(1<<i)]+=10000
    def inc(i,others):
        mask=sum(1<<j for j in others)
        return table[i][mask+(1<<i)]-table[i][mask]
    possible=[]
    for a,b,d,c in permutations(range(4)):
        if max(inc(b,[a]),inc(d,[a]))>=0:continue
        # Necessary quiet inequalities u+v*odds_C <=0 at deterministic
        # placements of the other children on this lower-clock slice.
        pairs=[(-G[i][c],inc(i,[c])) for i in (b,d)]
        pairs += [(inc(i,js),inc(i,js+[c]))
                  for i,js in ((b,[a]),(d,[a]),(b,[d]),(b,[a,d]))]
        assert all(v for _,v in pairs)
        lower=max([F(0)]+[-F(u,v) for u,v in pairs if v<0])
        uppers=[-F(u,v) for u,v in pairs if v>0]
        if not uppers or 0<min(uppers) and lower<=min(uppers):
            possible.append((a,b,d,c))
    assert possible==[(2,0,1,3),(2,1,0,3)]
    # On both remaining assignments row 0 sees only 2 and C. Its
    # wait field has negative discriminant at physical-2 odds 1/50.
    b=F(1,50)
    def wait(c):return -2*b+3*c-(b+c+b*c)*(-60*b+100*c-60*b*c)
    u=(wait(1)+wait(-1))/2-wait(0);v=(wait(1)-wait(-1))/2
    assert u<0 and v*v-4*u*wait(0)==-F(4363,3125)
    with patch.object(kernel,'G',G):
        sure=sure_fields(table)
        assert sum(kernel.exclude(s,sure) for s in product(range(3),repeat=4) if 1 in s)==335
        ff=actual_fields(table)
        for i in range(4):exclude_solo(i,table,G)
        count=sum(kernel.exclude(s,ff) for s in product((0,2),repeat=4) if 2<=s.count(2)<=3)
        assert count==1560,count
        certify_root(ff,(1006359611610,721652024178,23157424158630,1441167588034))
    print('Joint middle: 335 sure and',count,'lower-face nodes, four proper, no capped placement.')


if __name__=='__main__':
    from FIN4_TWO_FREE_CORE_SURFACE_WORDS import face_events,fan_events,masks,pack_events,residual_count,tree_events
    base=[masks(t) for t in face_events(4,ED,True)]+[masks(t) for t in fan_events(4,ED)]
    base += [(m,v) for _,_,_,m,v in tree_events(ED)]+[e for _,e in pack_events(ED,True)]
    fixed={k:(WORD>>k)&1 for k,(lo,hi) in enumerate(ED) if (lo^hi)!=8}
    assert len(fixed)==21 and residual_count(ED,fixed,base)==15 and all(WORD&m!=v for m,v in base)
    print("Seven free observer joining signs give 15 residual word intersections.")
    capped_fixed={k:(WORD>>k)&1 for k,(lo,hi) in enumerate(ED)
                  if (lo^hi)==4 or (lo^hi)==2 and not (lo&4)}
    assert len(capped_fixed)==10 and residual_count(ED,capped_fixed,base)==23864
    print("Two full recipient rows and D against B meet 23864 residual word refinements.")
    capped_observer()
    simultaneous_obstruction()
    benchmark()
    sheets()
    quiet_sheet()
