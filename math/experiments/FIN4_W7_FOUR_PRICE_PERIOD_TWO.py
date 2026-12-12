"""Run python3 math/experiments/FIN4_W7_FOUR_PRICE_PERIOD_TWO.py."""
from fractions import Fraction
from math import prod

from CODEX_COORDINATOR__TWO_ROW_HIGH_PERIODIC import D, Iv
from FIN4_W7_FOUR_PRICE_MIDDLE_OBSTRUCTION import REWARD
from FIN4_JOINING_TREE_CENSUS import cube, face_events, fan_events, masks, tree_events
from FIN4_SEVERAL_ADVERSE_CORNERS_CENSUS import pack_events
from FIN4_TWO_FREE_CORE_SURFACE_WORDS import residual_count


def offers(row, owner, hazards):
    passive, quit, blank = 0, 0, 0
    for rivals in range(16):
        if rivals & (1 << owner):
            continue
        weight = prod(hazards[j] if rivals & (1 << j) else 1-hazards[j]
                      for j in range(4) if j != owner)
        passive += weight*row[rivals]
        quit += weight*row[rivals | (1 << owner)]
        if not rivals:
            blank = weight
    return passive, quit, blank


def u_from_v(v, p):
    return (2*p-(1-p)*v-2*v/(1-v)) / (3+2*p-(1-p)*v)


def remainder(v, p, q):
    u = u_from_v(v, p)
    return -q+(3+53*q)*v+5*u*(1-q)*(1-v)-2*u/(1-u)


def check_large_price(p, q):
    # The remaining volunteer waiting guard has the sign of this quadratic.
    edge_guard = lambda v: 17-5205*v+1690*v*v
    left, right = Fraction(3269, 10**6), Fraction(3270, 10**6)
    assert edge_guard(left) > 0 > edge_guard(right)
    assert 2*1690*right < 5205
    u0 = u_from_v(Fraction(0), p)
    assert 2*u0/(1-u0)+q-5*u0*(1-q) > 0
    for j in range(16):
        lo, hi = j*right/16, (j+1)*right/16
        v = Iv.box((lo+hi)/2, (hi-lo)/2)
        u = u_from_v(v, Iv(p))
        assert 0 < u.lo and u.hi < D
        phases = [[0, Iv(p), u, 0], [Iv(q), 0, v, 0]]
        # The B value on the next date II is its forced active offer v.
        passive, quit, blank = offers(REWARD[0], 0, phases[0])
        assert (passive+blank*v-quit).lo > 0
        pairs = [offers(REWARD[3], 3, phase) for phase in phases]
        for k in (0, 1):
            other = 1-k
            next_value = ((pairs[other][0]+pairs[other][2]*pairs[k][0])
                          /(1-pairs[other][2]*pairs[k][2]))
            assert (pairs[k][0]+pairs[k][2]*next_value-pairs[k][1]).lo > 0
    # Enclose the edge price by refining the exact quadratic switch root.
    for _ in range(24):
        mid = (left+right)/2
        if edge_guard(mid) > 0:
            left = mid
        else:
            right = mid
    v = Iv.box((left+right)/2, (right-left)/2)
    u = u_from_v(v, Iv(p))
    z = 2+(2*u/(1-u)+q-3*v-5*u*(1-q)*(1-v))/(q*v)
    assert z.lo*1000 > 27792*D and z.hi*1000 < 27794*D
    print('All z from the quadratic switch price in (27.792,27.794) to infinity')


def main():
    p, q = Fraction(1, 51), Fraction(1, 25)
    assert -17*p == 3*p-10*q*(1-p)
    assert -10*q == -2*q-17*p*(1-q)
    check_large_price(p, q)
    lo, hi = Fraction(17716, 10**7), Fraction(17717, 10**7)
    assert remainder(lo, p, q)*remainder(hi, p, q) < 0
    v = Iv.box((hi+lo)/2, (hi-lo)/2)
    u = u_from_v(v, Iv(p))
    assert 0 < u.lo <= u.hi < D and 0 < v.lo <= v.hi < D
    phases = [[0, Iv(p), u, 0], [Iv(q), 0, v, 0]]
    # Incumbent terminal values are computed directly from the complete
    # absorbing distribution over a two-date cycle, including own quitting.
    expected = []
    for hazards in phases:
        weights = [prod(hazards[j] if s & (1 << j) else 1-hazards[j]
                        for j in range(4)) for s in range(16)]
        expected.append(([sum(prob*r for prob, r in zip(weights, row))
                          for row in REWARD], weights[0]))
    values = [[(expected[k][0][i]+expected[k][1]*expected[1-k][0][i])
               /(1-expected[0][1]*expected[1][1]) for i in range(4)] for k in range(2)]

    lower_millionths = []
    for k, owner in [(0, 0), (1, 1), (0, 3), (1, 3)]:
        passive, quit, blank = offers(REWARD[owner], owner, phases[k])
        guard = passive+blank*values[1-k][owner]-quit
        lower_millionths.append(guard.lo*10**6//D)
    assert min(lower_millionths) > 10000
    reachable = [{mask for mask in range(1, 16) if mask.bit_count() >= 2
                  and any(not mask & ~(support | (1 << i)) for support in (5, 6))}
                 for i in range(4)]
    assert sum(11-len(row) for row in reachable) == 27
    edges = cube(4)
    fixed = {}
    for slot, (lo_mask, hi_mask) in enumerate(edges):
        i = (lo_mask ^ hi_mask).bit_length()-1
        if (lo_mask.bit_count() == 1 or lo_mask in reachable[i]) and hi_mask in reachable[i]:
            fixed[slot] = int(REWARD[i][hi_mask] > REWARD[i][lo_mask])
    baseline = [masks(event) for event in face_events(4, edges, True)]
    baseline.extend(masks(event) for event in fan_events(4, edges))
    baseline.extend((m, v) for _, _, _, m, v in tree_events(edges))
    baseline.extend(event for _, event in pack_events(edges, True))
    assert len(fixed) == 13 and residual_count(edges, fixed, baseline) == 11166
    print('Unrestricted unreachable raw higher coordinates: 27; residual strict words: 11166')
    print('Exact IVT bracket for v:', lo, hi)
    print('Positive quiet guards in millionths:', lower_millionths)
    print('First-date centered payoff intervals in millionths:',
          [(value.lo*10**6//D, -((-value.hi*10**6)//D)) for value in values[0]])


if __name__ == '__main__':
    main()
