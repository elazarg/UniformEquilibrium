"""Run python3 math/experiments/FIN4_THREE_CHILDREN_AT_A_NEGATIVE_GRAND.py."""
from functools import lru_cache
from itertools import combinations, permutations
from FIN4_TWO_FREE_CORE_SURFACE_WORDS import (
    EDGES, WITNESSES, cube, face_events, fan_events, masks, pack_events,
    residual_count, tree_events,
)

POSITIVE_COLUMNS = (
    "02", "02", "02", "123", "2", "2", "02", "2", "0123", "023", "013",
    "013", "13", "01", "12", "2", "12", "2", "2", "12", "2",
)


def joining_conditions(edges, h, a, b, c):
    edge = {(hi ^ lo, lo): k for k, (lo, hi) in enumerate(edges)}
    positive = [(h,[b]),(b,[h]),(b,[a]),(h,[a,b]),(a,[h,b]),
                (h,[a,b,c]),(a,[h,b,c]),(b,[h,a,c]),(c,[h,a])]
    negative = [(h,[a]),(a,[h]),(b,[h,a]),(c,[h,a,b])]
    return {edge[1<<i,sum(1<<j for j in rivals)]: sign
            for sign,entries in ((0,negative),(1,positive)) for i,rivals in entries}


def main():
    edges=cube(4)
    baseline=[masks(x) for x in face_events(4,edges,True)]
    baseline += [masks(x) for x in fan_events(4,edges)]
    baseline += [(m,v) for _,_,_,m,v in tree_events(edges)]
    baseline += [e for _,e in pack_events(edges,True)]
    # Relabeling permutes the baseline. One orientation gives the common count.
    fixed=joining_conditions(edges,2,3,1,0)
    assert len(fixed)==13 and residual_count(edges,fixed,baseline)==22696
    assert all((100400127>>k)&1==v for k,v in fixed.items())
    @lru_cache(maxsize=None)
    def subcube(bits):
        return residual_count(edges,dict(bits),baseline)
    def union(cubes, required=None):
        required = {} if required is None else required
        total=0
        for size in range(1,len(cubes)+1):
            for family in combinations(cubes,size):
                entries=set(required.items()).union(*(p.items() for p in family))
                if len(dict(entries))==len(entries):
                    total+=(-1)**(size-1)*subcube(tuple(sorted(entries)))
        return total
    symmetric = []
    for h,a,b,c in permutations(range(4)):
        if h < a:
            fixed = joining_conditions(edges,h,a,b,c)
            fixed[edges.index((1<<b,(1<<b)|(1<<a)))] = 1
            symmetric.append(fixed)
    symmetric_total = union(symmetric)
    assert symmetric_total == sum(subcube(tuple(sorted(f.items()))) for f in symmetric) == 134928
    counts=[];strong=[];unique=[];strong_unique=[];combined=[]
    for w,forced in zip(WITNESSES,POSITIVE_COLUMNS):
        g=dict(zip(EDGES,w))
        allowed=[(h,a,b,c) for h,a,b,c in permutations(range(4))
                 if max(g[b,h],g[b,a],g[h,b])<0]
        counts.append(len(allowed))
        subset=[o for o in allowed if str(o[3]) in forced]
        strong.append(len(subset))
        cubes = [joining_conditions(edges,*order) for order in allowed]
        unique.append(union(cubes))
        strong_unique.append(union([joining_conditions(edges,*order) for order in subset]))
        # The symmetric family has disjoint residual parts. Sum its intersections.
        shared = sum(union(cubes, required=f) for f in symmetric)
        combined.append(symmetric_total + unique[-1] - shared)
    assert counts==[4,6,4,6,4,2,3,2,8,5,3,3,3,2,1,1,1,1,1,2,1]
    assert strong==[0,0,0,5,0,0,0,0,8,4,2,2,2,0,0,0,0,0,0,0,0]
    assert unique==[79540,113688,79540,113688,79540,45392,68088,45392,136592,90992,
                    56844,56844,56844,45392,22696,22696,22696,22696,22696,45392,22696]
    assert strong_unique==[0,0,0,90992,0,0,0,0,136592,68296,34148,34148,34148,0,0,0,0,0,0,0,0]
    assert combined == [180736,203640,180736,203640,180736,157832,169284,
                        157832,226544,192188,169284,169284,169284,157832,
                        146380,146380,146380,146380,146380,157832,146380]
    price_quadrants = {}
    for column, w in enumerate(WITNESSES, 1):
        singleton = dict(zip(EDGES,w))
        num_orders = 0
        for h,a,b,c in permutations(range(4)):
            if h > a or min(singleton[h,a],singleton[a,h]) < 0:
                continue
            if max(singleton[i,j] for i in (h,a) for j in (b,c)) > 0:
                continue
            if max(singleton[b,h],singleton[b,a]) > 0:
                continue
            num_orders += 1
            adverse = {1<<h:1<<a, 1<<a:1<<h, 1<<b:(1<<h)|(1<<a)}
            fixed = joining_conditions(edges,h,a,b,c)
            for k,(lo,hi) in enumerate(edges):
                if (hi ^ lo) in adverse:
                    fixed[k] = int(lo != adverse[hi ^ lo])
            for high in (h,a):
                extra = edges.index((1<<high,(1<<high)|(1<<c)))
                assert subcube(tuple(sorted((fixed|{extra:1}).items()))) == 16
            for high in (h,a):
                fixed[edges.index((1<<high,(1<<high)|(1<<c)))] = 1
            assert subcube(tuple(sorted(fixed.items()))) == 8
        if num_orders:
            price_quadrants[column] = 8*num_orders
    assert price_quadrants == {4: 8, 9: 32, 10: 8}
    print("Both positive volunteer/observer contacts:",price_quadrants)
    print("Combined 13/14-sign per-column union:", combined)
    print("22696 residual words for each eligible ordered role assignment.")
    print("Eligible orders W1-W21:",counts)
    print("With forced positive observer inverse column:",strong)
    print("At least one order (union):",unique)
    print("At least one positive-column order (union):",strong_unique)


if __name__=="__main__":
    main()
