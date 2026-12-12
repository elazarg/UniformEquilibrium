"""Exact compact rectangle and local moment-rank checks; run with python3 from the root."""
from fractions import Fraction as Q

from CODEX_COORDINATOR__TWO_ROW_HIGH_PERIODIC import Iv
from FIN4_SINGLETON_SIGN_CLASSES import det

H = (-3, 1, 1, 1, 1, 1, 1)
A = (-5, Q(1,10), 1, 1, 4, 1, 2)
B = (1, 1, -1, 1, 1, 1, 1)
B_MAX, C_MAX = Q(2,5), Q(3,5)


def coefficients(mate, row, b, c, t):
    s = b+c+t*b*c
    u = 1+t*s
    j = row[1]*b+row[3]*c+t*row[5]*b*c
    z = row[0]+t*(row[2]*b+row[4]*c+t*row[6]*b*c)
    return -u*z, mate-u*j-s*z, -b-c-s*j


def mate_root(mate, row, b, c, t):
    k, l, d = coefficients(mate,row,b,c,t)
    assert k.lo>0
    disc = l*l-4*k*d
    return -2*d/(l+disc.sqrt())


def b_wait(b,c,t):
    a = mate_root(3,H,b,c,t)
    h = mate_root(2,A,b,c,t)
    s = h+a+c+t*(h*a+h*c+a*c+t*h*a*c)
    j = h+a+c+t*(-h*a+h*c+a*c+t*h*a*c)
    return -h-a+2*c-s*j


def boundary(side):
    def proves(l,r,u,v):
        t = Iv.box((l+r)/2,(r-l)/2)
        x = Iv.box((u+v)/2,(v-u)/2)
        if side=='c0':
            k,lin,d=coefficients(2,A,x,Iv(0),t)
            return (k+lin+d).lo>0
        b,c=(Iv(B_MAX),x) if side=='b' else (x,Iv(C_MAX))
        return b_wait(b,c,t).hi<0
    upper = C_MAX if side=='b' else B_MAX
    cells=[(Q(0),Q(1),Q(0),upper)]
    n=0
    while cells:
        l,r,u,v=cells.pop()
        try:
            good=proves(l,r,u,v)
        except AssertionError:
            good=False
        if good:
            n+=1
            continue
        assert max(r-l,(v-u)/upper)>Q(1,1<<24)
        if r-l>=(v-u)/upper:
            m=(l+r)/2
            cells.extend(((l,m,u,v),(m,r,u,v)))
        else:
            m=(u+v)/2
            cells.extend(((l,r,u,m),(l,r,m,v)))
    return n


# Degree-three jets at observer odds c=0, with t=1 (K=1).
class Jet:
    def __init__(self, coefficients):
        self.co=list(coefficients) if isinstance(coefficients,(list,tuple)) else [coefficients,0,0,0]
    def __add__(self, other):
        other=other if isinstance(other,Jet) else Jet(other)
        return Jet([a+b for a,b in zip(self.co,other.co)])
    __radd__=__add__
    def __neg__(self):return Jet([-a for a in self.co])
    def __sub__(self,other):return self+-other
    def __rsub__(self,other):return -self+other
    def __mul__(self,other):
        other=other if isinstance(other,Jet) else Jet(other)
        return Jet([sum(self.co[k]*other.co[n-k] for k in range(n+1)) for n in range(4)])
    __rmul__=__mul__


def moment_rank():
    c=Jet([0,1,0,0])
    h,a,b=[Jet(0) for _ in range(3)]
    m=[[0,3,-1],[2,0,-1],[-1,-1,0]]
    for n in range(1,4):
        f=[]
        for mate,row,v in ((3,H,a),(2,A,h)):
            k,l,d=coefficients(mate,row,b,c,1)
            f.append(k*v*v+l*v+d)
        s=(1+h)*(1+a)*(1+c)-1
        j=h+a+c-h*a+h*c+a*c+h*a*c
        f.append(-h-a+2*c-s*j)
        right=[-p.co[n] for p in f]
        for j,v in enumerate((h,a,b)):
            v.co[n]=Q(det([[right[i] if k==j else m[i][k] for k in range(3)] for i in range(3)]),det(m))
    jmat=[(h.co[n],a.co[n],(h*a).co[n])for n in range(1,4)]
    print('Proper-arc first three jet coefficients (h,a,ha):',jmat)
    value=det(jmat)
    assert value!=0
    print('Moment rank determinant at K=1:',value)
    assert h.co[1]+a.co[1]<2*b.co[1]


def native_word():
    from FIN4_SWITCH_NEIGHBORS import excludes_all_sure
    from FIN4_TWO_FREE_CORE_SURFACE_WORDS import cube, face_events, fan_events, masks, pack_events, residual_count, tree_events

    printed=(0,3,1,2)
    rows=(H,A,B,(1000,Q(1,10),1,1,1000,Q(1,10),-4))
    others=((3,1,2),(0,1,2),(0,3,2),(0,3,1))
    gains={1<<j:{0:0}for j in printed}
    for j,row,rivals in zip(printed,rows,others):
        for index,val in enumerate(row,1):
            mask=sum(1<<i for k,i in enumerate(rivals)if index>>k&1)
            gains[1<<j][mask]=int(10*val)
    excludes_all_sure(gains)
    edges=cube(4)
    word=sum(int(gains[high^low][low]>0)<<k for k,(low,high)in enumerate(edges))
    assert word==259457019
    fixed={k:word>>k&1 for k,(lo,hi)in enumerate(edges)if hi^lo != 1<<printed[-1]}
    baseline=[masks(t)for t in face_events(4,edges,True)]+[masks(t)for t in fan_events(4,edges)]
    baseline += [(m,v)for _,_,_,m,v in tree_events(edges)]+[m for _,m in pack_events(edges,True)]
    assert len(fixed)==21 and residual_count(edges,fixed,baseline)==60
    print('All four sure faces excluded on the specified direction; 60 observer refinements.')


if __name__=='__main__':
    # Uniform strict signs of the two quadratic leading coefficients on the
    # entire b,c,t box. The constant term is strictly negative off the origin.
    for row in (H,A):
        assert row[0]+row[2]*B_MAX+row[4]*C_MAX+row[6]*B_MAX*C_MAX<0
    print('Closed boundary cells in 1/K and the edge coordinate:',
          {side:boundary(side)for side in ('b','c','c0')})
    moment_rank()
    native_word()
