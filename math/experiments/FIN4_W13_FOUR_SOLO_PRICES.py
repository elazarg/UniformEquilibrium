"""Run python3 math/experiments/FIN4_W13_FOUR_SOLO_PRICES.py."""
from fractions import Fraction as Q

from GENERAL_RETURN__W13_COUPLED_DELETION_CHECK import FIRST, SECOND
from FIN4_JOINING_TREE_CENSUS import cube, face_events, fan_events, masks, tree_events
from FIN4_SEVERAL_ADVERSE_CORNERS_CENSUS import pack_events


def times_discount(pair):
    a, b = pair
    return -2*b, a+8*b


def check_prices(rows):
    order = [0, 1, 3, 2]
    masses = [(3,1), (4,-1), (2,3), (0,7)]
    lo, hi = Q(2583426,10**7), Q(2583427,10**7)
    f = lambda t: t*t-8*t+2
    assert f(lo) > 0 > f(hi)
    failed = []
    for k,j in enumerate(order):
        for i in order:
            a = b = 0
            for l,owner in enumerate(order):
                m,n = times_discount(masses[l]) if l < k else masses[l]
                g = rows[i][1<<owner]
                a += g*m
                b += g*n
            if i == j:
                assert (a,b) == (0,0)
                continue
            price = rows[i][(1<<i)|(1<<j)]
            m,n = masses[k]
            mc,nc = times_discount(masses[k])
            a -= price*(m-mc)
            b -= price*(n-nc)
            values = [a+b*lo, a+b*hi]
            if min(values) <= 0:
                assert max(values) < 0
                failed.append((i,j))
    return failed


def main():
    assert check_prices(SECOND) == []
    assert check_prices(FIRST) == [(0,2)]
    edges = cube(4)
    patterns = [masks(e) for e in face_events(4, edges, True)]
    patterns.extend(masks(e) for e in fan_events(4, edges))
    patterns.extend((m,v) for _,_,_,m,v in tree_events(edges))
    patterns.extend(e for _,e in pack_events(edges,True))
    variable = sum(1<<k for k,(s,_) in enumerate(edges) if s.bit_count() >= 2)
    fixed = 264379530 & ~variable
    count = 0
    subset = variable
    while True:
        w = fixed | subset
        count += not any(w & m == v for m,v in patterns)
        if not subset:
            break
        subset = (subset-1) & variable
    print(f"All 12 guards strict; {variable.bit_count()} free joining signs; {count} residual words.")
    assert variable.bit_count() == 16


if __name__ == '__main__':
    main()
