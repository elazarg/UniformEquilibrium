"""Run python3 math/experiments/FIN4_STATIONARY_PRICE_CURVE_WORDS.py.

At each printed singleton calibration count the union over all eligible
ordered triples. Singleton joining increments are enumerated separately from
the sixteen higher joining increments so baseline tests fit in small bitsets.
"""
from fractions import Fraction as F
from itertools import permutations, product

from FIN4_JOINING_TREE_CENSUS import cube, face_events, fan_events, masks, tree_events
from FIN4_SEVERAL_ADVERSE_CORNERS_CENSUS import pack_events
from FIN4_SINGLETON_SIGN_CLASSES import EDGES, WITNESSES, forbidden_pairs
from SIGN_SELECTED_AXES import column_numerators, matrix, positive_axes


def weights_by_singleton_word(edges):
    small = [i for i, (lo, _) in enumerate(edges) if lo.bit_count() == 1]
    large = [i for i in range(len(edges)) if i not in small]
    assert len(small) == 12 and len(large) == 16

    def project(value, slots):
        return sum(((value>>slot)&1)<<j for j,slot in enumerate(slots))

    baseline = [masks(event) for event in face_events(4, edges, True)]
    baseline.extend(masks(event) for event in fan_events(4, edges))
    baseline.extend((m,v) for _,_,_,m,v in tree_events(edges))
    baseline.extend(event for _,event in pack_events(edges,True))
    universe = (1 << (1 << len(large))) - 1
    positive = [(universe//((1<<(1<<j))+1))<<(1<<j) for j in range(len(large))]
    patterns = {}
    for mask, value in set(baseline):
        key = project(mask,small), project(value,small)
        hit = universe
        for j, slot in enumerate(large):
            if mask & (1<<slot):
                hit &= positive[j] if value & (1<<slot) else universe ^ positive[j]
        patterns[key] = patterns.get(key,0) | hit
    weights = []
    for word in range(1<<len(small)):
        covered = 0
        for (mask, value), hits in patterns.items():
            if word & mask == value:
                covered |= hits
        weights.append((universe ^ covered).bit_count())
    assert sum(weights) == 55534288
    return small, weights


def forced_inverse_signs(g):
    signs = [[(x>0)-(x<0) for x in row] for row in g]
    pivots = positive_axes(signs)
    forced = {(i,h):1 for h in pivots for i in range(4)}
    for pivot in pivots:
        for i,j in forbidden_pairs(signs,pivot):
            omitted = 6-i-j-pivot
            forced[omitted,omitted] = 1
        row_vertices = []
        for i,row in enumerate(signs):
            positives = [j for j,v in enumerate(row) if v>0]
            negatives = [j for j,v in enumerate(row) if v<0]
            if i==pivot:
                negatives.append(None)
            row_vertices.append([[int(j==p)-int(j==n) for j in range(4)]
                                 for p in positives for n in negatives])
        for h in range(4):
            values = zip(*(column_numerators(rows,h) for rows in product(*row_vertices)))
            for i, terms in enumerate(values):
                if min(terms)>=0 and max(terms)>0:
                    assert forced.get((i,h),1)==1
                    forced[i,h] = 1
                if max(terms)<=0 and min(terms)<0:
                    assert forced.get((i,h),-1)==-1
                    forced[i,h] = -1
    return forced


def main():
    edges = cube(4)
    small, weights = weights_by_singleton_word(edges)
    for n, entries in enumerate(WITNESSES,1):
        g = dict(zip(EDGES,entries))
        tests = set()
        forced_tests = set()
        guaranteed_roles = []
        inv = forced_inverse_signs(matrix(entries))
        for a,b,d,c in permutations(range(4)):
            beta = -F(g[d,a],g[d,b])
            omega = -F(g[b,a],g[b,d])
            if beta <= 0 or omega <= 0:
                continue
            alpha = beta*g[a,b]+omega*g[a,d]
            if alpha*g[a,b] >= 0 or beta*g[c,b]+g[c,a]+omega*g[c,d] <= 0:
                continue
            slot = small.index(edges.index((1<<a,(1<<a)|(1<<b))))
            test = (slot,int(g[b,a]>0))
            tests.add(test)
            pair_product = g[d,b]*g[b,d]
            if (pair_product*inv.get((c,a),0)>0 and
                    pair_product*g[a,b]*inv.get((c,c),0)>0):
                forced_tests.add(test)
                guaranteed_roles.append(f"{a}{b}{d}{c}")
        count = sum(weight for word,weight in enumerate(weights)
                    if any(((word>>slot)&1) == sign for slot,sign in tests))
        forced_count = sum(weight for word,weight in enumerate(weights)
                           if any(((word>>slot)&1)==sign for slot,sign in forced_tests))
        print(n, len(tests), count, ",".join(guaranteed_roles) or "-", forced_count)
        if n == 16:
            alternatives = []
            for diagonal_sign in (-1,1):
                branch = set()
                for a,b,d in permutations((0,2,3)):
                    pair = g[b,d]*g[d,b]
                    if (g[b,a]*g[b,d]<0 and g[d,a]*g[d,b]<0
                            and inv.get((1,a),0)*pair>0 and diagonal_sign*g[a,b]*pair>0):
                        slot = small.index(edges.index((1<<a,(1<<a)|(1<<b))))
                        branch.add((slot,int(g[b,a]>0)))
                alternatives.append(branch)
            adaptive_count = sum(weight for word,weight in enumerate(weights)
                                 if all(any(((word>>slot)&1)==sign for slot,sign in branch)
                                        for branch in alternatives))
            assert adaptive_count == 32447804
            print("W16 words covered on both diagonal-sign branches:",adaptive_count)


if __name__ == '__main__':
    main()
