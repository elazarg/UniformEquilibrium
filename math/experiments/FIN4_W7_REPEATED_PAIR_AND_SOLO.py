"""Run python3 math/experiments/FIN4_W7_REPEATED_PAIR_AND_SOLO.py from the root."""

from fractions import Fraction as F
from itertools import product
from math import prod

from CODEX_COORDINATOR__TWO_ROW_HIGH_PERIODIC import D, Iv, Jet
from FIN4_JOINING_TREE_CENSUS import cube, face_events, fan_events, masks, tree_events
from FIN4_SEVERAL_ADVERSE_CORNERS_CENSUS import pack_events
from FIN4_TWO_FREE_CORE_SURFACE_WORDS import residual_count
from FIN4_W7_FOUR_PRICE_MIDDLE_OBSTRUCTION import REWARD
from FIN4_W7_FOUR_PRICE_PERIOD_TWO import offers


def chart(p):
    p2 = 20*p/(17*(1-p))
    q = p*(111+629*p)/((17-37*p)*(2-17*p))
    u = 370*p/(357+348*p)
    u2 = 740*p/(1785-110*p)
    return p2, q, u, u2


def passive_b(p, u):
    return -2*p+3*u+2*p*u


def contact(p):
    return 106488*p*p*p-334338*p*p+1452157*p-18207


def check_guards(p, u, p2, u2, q):
    stages = ((0, p, u, 0), (0, p2, u2, 0), (q, 0, 0, 0))
    supports = (6, 6, 1)
    # Explicit candidate values of the three scheduled owners. For C repeat
    # its three all-wait recursions, beginning at each phase in turn.
    values = [[0, 5*u, -17*p, None],
              [passive_b(p2, u2), 5*u2, -17*p2, None],
              [0, -q+5*u*(1-q), -2*q-17*p*(1-q), None]]
    pairs = [offers(REWARD[3], 3, rates) for rates in stages]
    denominator = 1-prod(h for _, _, h in pairs)
    assert denominator.lo > 0
    for t in range(3):
        n, k = (t+1) % 3, (t+2) % 3
        values[t][3] = (pairs[t][0]+pairs[t][2]*(pairs[n][0]+pairs[n][2]*pairs[k][0]))/denominator
    margins = []
    for t, rates in enumerate(stages):
        for i in range(4):
            if not supports[t] & (1 << i):
                passive, quit, blank = offers(REWARD[i], i, rates)
                margin = passive+blank*values[(t+1) % 3][i]-quit
                assert 100*margin.lo > D
                margins.append(margin.lo)
    assert len(margins) == 7


def polynomial(values):
    p, u, p2, u2, q = values
    return (5*u2*(1-u)-2*u, 17*p2*(1-p)-20*p,
            (1-u2)*(-q+5*u*(1-q))-2*u2, (1-p2)*(-2*q-17*p*(1-q))+20*p2,
            passive_b(p, u)+(1-p)*(1-u)*passive_b(p2, u2))


def check_polynomial_box():
    center = [F(k, 1 << 28) for k in (3375350, 3455902, 4021567, 1400390, 13589284)]
    radius = F(1, 1 << 20)
    matrix = [[-198, -129, -207, 125, 190], [-236, -123, -210, 126, 252],
              [-239, -140, -250, 151, 229], [-45, -51, -86, 52, 104],
              [-969, -454, -1013, 464, 929]]
    # If a square matrix times DF at the center is within 1/4 of the
    # identity, the product and therefore the matrix are invertible.
    boxes = [Iv.box(v, radius) for v in center]
    inputs = [Jet(v, [Iv(int(i == j)) for j in range(5)]) for i, v in enumerate(boxes)]
    fields = polynomial(inputs)
    exact = polynomial(center)
    for i, row in enumerate(matrix):
        displacement = sum(F(k, 256)*v for k, v in zip(row, exact))
        assert abs(displacement) < F(1, 1 << 28)
        derivative = [Iv(int(i == j)) - sum(F(k, 256)*v.d[j] for k, v in zip(row, fields))
                      for j in range(5)]
        assert 4*sum(v.absupper() for v in derivative) < D
    check_guards(*boxes)
    print('Independent five-polynomial contraction: radius 2^-20, factor 1/4, correction <2^-28.')


def main():
    check_polynomial_box()
    left, right = F(12574, 10**6), F(12575, 10**6)
    first, last = contact(Iv(left)), contact(Iv(right))
    assert first.hi < 0 < last.lo or last.hi < 0 < first.lo
    p = Iv.box((left+right)/2, (right-left)/2)
    p2, q, u, u2 = chart(p)
    assert all(0 < v.lo <= v.hi < D for v in (p, p2, q, u, u2))
    check_guards(p, u, p2, u2, q)
    supports = (6, 6, 1)
    print('Opposite endpoint signs and seven strict quiet guards, each greater than 1/100.')

    edges = cube(4)
    seen = []
    fixed = {}
    for i in range(4):
        actor = 1 << i
        reached = {s for m in supports for s in range(16) if s.bit_count() >= 2 and not s & ~(m | actor)}
        seen.append(reached)
        for j, (lo, hi) in enumerate(edges):
            if (lo ^ hi) == actor and hi in reached:
                assert lo.bit_count() == 1 or lo in reached
                fixed[j] = int(REWARD[i][hi] > REWARD[i][lo])
    assert seen == [{3, 5, 6, 7}, {3, 6}, {5, 6}, {6, 9, 10, 12, 14}]
    assert len(fixed) == 11
    baseline = [masks(event) for event in face_events(4, edges, True)]
    baseline.extend(masks(event) for event in fan_events(4, edges))
    baseline.extend((m, v) for _, _, _, m, v in tree_events(edges))
    baseline.extend(ev for _, ev in pack_events(edges, True))
    count = residual_count(edges, fixed, baseline)
    assert count == 50768
    print('31/44 raw higher receipts free, 14/16 passive coordinates free.')
    print('Fixed reachable table intersects', count, 'residual words out of', 1 << 17)
    # For the three active equalities only the AD participant receipts of A,D
    # and passive AD of B enter. The sign chart can spend one negative B
    # increment and a high C passive AD to meet all remaining quiet bounds.
    slot = lambda owner, rivals: edges.index((rivals, rivals | (1 << owner)))
    shared = {slot(1, 4): 1, slot(2, 2): 0, slot(2, 1): 0}
    quiet_b = [slot(0, rivals) for rivals in (2, 4, 6)]
    extended = []
    for bits in product((0, 1), repeat=3):
        if all(bits):
            continue
        fixed = shared | dict(zip(quiet_b, bits))
        # Splitting five free bits keeps each temporary assignment mask small.
        split = [j for j in range(len(edges)) if j not in fixed][:5]
        total = sum(residual_count(edges, fixed | dict(zip(split, values)), baseline)
                    for values in product((0, 1), repeat=len(split)))
        extended.append(total)
    assert extended == [646240, 576670, 642448, 572614, 1178424, 995552, 1162332]
    assert sum(extended) == 5774280
    print('With the one-sided entry choices:', sum(extended), 'of', 7*(1 << 22), 'words residual.')



if __name__ == '__main__':
    main()
