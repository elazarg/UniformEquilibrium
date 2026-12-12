"""Run python3 math/experiments/FIN4_W7_RECRUITING_BETWEEN_SURE_FACES.py at the root."""
from fractions import Fraction as F
from math import prod

from CODEX_COORDINATOR__TWO_ROW_HIGH_PERIODIC import D, Iv, Jet, float_inverse
from FIN4_SWITCH_NEIGHBORS import SECOND_SMALL, EDGES, PLAYERS, WITNESSES, cube, differences, excludes_all_sure, surviving_square, three_mixers_excluded


def normalized_child(t, a, b, h):
    return (-2*b+3*h+6*t*b*h-(b+h+t*b*h)*(b-h+10*t*b*h),
            -a+3*h-(a+h+t*a*h)*(a-h-t*a*h),
            -2*a+3*b-(a+b+t*a*b)*(-a+b+t*a*b))


def normalized_observer(t, a, b, h):
    higher = a*b+a*h+b*h+t*a*b*h
    return (a+b-h-F(2, 3)*higher-5*a*h
            -(a+b+h+t*higher)*(-a+b+h+t*(-a*b+5*a*h-4*b*h)-t*t*a*b*h))


def propose_center(t, initial):
    # Floating-point Newton and its inverse only propose dyadic proof data.
    point = initial.copy()
    for _ in range(16):
        r = normalized_child(t, *point)
        columns = []
        for j in range(3):
            delta = 1e-6
            plus, minus = point.copy(), point.copy()
            plus[j] += delta
            minus[j] -= delta
            columns.append([(p-q)/(2*delta) for p, q in
                            zip(normalized_child(t, *plus), normalized_child(t, *minus))])
        inverse = float_inverse(list(zip(*columns)))
        if max(map(abs, r)) < 1e-14:
            break
        point = [v-sum(c*y for c, y in zip(row, r)) for v, row in zip(point, inverse)]
    den = 1 << 30
    return point, [F(round(v*den), den) for v in point], [
        [F(round(c*den), den) for c in row] for row in inverse]


def check_scale_family():
    initial = [.3125, .1875, .131]
    accepted = 0
    pending = [(F(0), F(2))]
    while pending:
        left, right = pending.pop()
        mid, half = (left+right)/2, (right-left)/2
        # For broad candidate intervals continuation has not yet provided a useful proposal.
        if half <= F(1, 128):
            point, center, inverse = propose_center(float(mid), initial)
            radius = 2*half
            interval = Iv.box(mid, half)
            boxes = [Iv.box(v, radius) for v in center]
            hfields = normalized_child(Jet(interval, [Iv(1)]), *center)
            fields = normalized_child(interval, *[Jet(v, [Iv(int(i == j)) for j in range(3)])
                                                  for i, v in enumerate(boxes)])
            exact = normalized_child(mid, *center)
            baseline = normalized_observer(interval, *boxes)
            singleton = boxes[0]+boxes[1]-boxes[2]
            extended = baseline*F(6, 5)-singleton*F(1, 5)
            valid = (min(v.lo for v in boxes) > 0 and 20*baseline.lo > D
                     and 20*singleton.lo > D and 100*extended.lo > D)
            for i, row in enumerate(inverse):
                center_error = abs(sum(c*r for c, r in zip(row, exact)))
                slope = sum(c*r.d[0] for c, r in zip(row, hfields))
                displacement = center_error+half*F(slope.absupper(), D)
                jac = [Iv(int(i == j))-sum(c*r.d[j] for c, r in zip(row, fields)) for j in range(3)]
                norm = F(sum(v.absupper() for v in jac), D)
                if displacement+norm*radius >= radius or norm >= F(1, 2):
                    valid = False
                    break
            if valid:
                accepted += 1
                initial = point
                continue
        assert half > F(1, 1 << 20), (left, right)
        pending.extend(((mid, right), (left, mid)))
    print('All t in [0,2] certified on', accepted, 'closed cells with normalized observer >1/20.')


def check_fourteenth_price():
    new_direction = differences(37002425, cube(4), [8*v for v in SECOND_SMALL])
    new_direction[4][1] = -23
    excludes_all_sure(new_direction)
    # On the sure-H face these are the exact X,Y,Z odds. All conditional
    # gains of Z carry its own free positive factor, which cancels here.
    u = (26+Iv(1092).sqrt())/208
    v = (1+5*u)/(4+u)
    z = (1+u)/(1-2*u)
    owner = -u+v+u*v+z+u*z-3*v*z+u*v*z
    assert 500*owner.lo > -151*D and owner.hi < 0

    def responses(t, c):
        zeta = t*c
        common = 3+c
        k_a, l_a = c*(1-zeta*zeta), 1-2*zeta*c
        k_b, l_b = c*(1+zeta)*(1+10*zeta), 2-6*zeta+9*zeta*c
        if min(l_a.lo, l_b.lo) <= 0 or min(k_a.lo, k_b.lo) < 0:
            return None
        a = 2*common/(l_a+(l_a*l_a+4*k_a*common).sqrt())
        b = 2*common/(l_b+(l_b*l_b+4*k_b*common).sqrt())
        return a, b

    accepted = 0
    pending = [(F(0), F(2), F(0), F(1, 4))]
    while pending:
        lo, hi, start, end = pending.pop()
        t = Iv.box((lo+hi)/2, (hi-lo)/2)
        c = Iv.box((start+end)/2, (end-start)/2)
        pair = responses(t, c)
        if pair is not None:
            a, b = pair
            s = t*c
            higher = a*b+a+b+s*a*b
            base = a+b-1
            slope = (-F(2, 3)*higher-5*a
                     -(a+b+1+s*higher)*(-F(23, 8)*a+b+1+s*(-a*b+5*a-4*b)-s*s*a*b))
            valid = base.lo > D and slope.lo > D
            if valid and end == F(1, 4):
                endpoint = Iv(F(1, 4))
                at_end = responses(t, endpoint)
                if at_end is None:
                    valid = False
                else:
                    a, b = at_end
                    s = t*endpoint
                    numerator = 2*a-3*b+endpoint*(a+b+s*a*b)*(-a+b+s*a*b)
                    bound = endpoint*a*b*(2*t-F(151, 250))
                    valid = (bound-numerator).lo > 0
            if valid:
                accepted += 1
                continue
        assert min(hi-lo, end-start) > F(1, 1 << 19)
        if hi-lo >= 8*(end-start):
            mid = (lo+hi)/2
            pending.extend(((lo, mid, start, end), (mid, hi, start, end)))
        else:
            mid = (start+end)/2
            pending.extend(((lo, hi, start, mid), (lo, hi, mid, end)))
    print('All K, 14 free prices, 2 independent unbounded scales:', accepted, 'closed rectangles.')


def check_fifteenth_price():
    d = differences(37002425, cube(4), [8*v for v in SECOND_SMALL])
    d[4][1], d[2][9], d[8][5] = -40, -2, 11
    excludes_all_sure(d)
    x = (119+Iv(20529).sqrt())/796
    y = (1+5*x)/(4+x)
    z = (1+x/4)/(1-2*x)
    gain = -x+y+x*y+z+F(11, 8)*x*z-3*y*z+x*y*z
    assert 100*gain.lo > -9*D and gain.hi < 0
    assert (21*(gain-x*y*z/200)).lo > -2*D
    # The response rectangle uses t <= 1/21, c <= 1 and B <= 3/2.
    T = F(1, 21)
    assert 1-20*T-10*T*T > 0
    assert 2*(1-T*T) > F(7, 5)**2
    # Lower bound for the slope of the observer price, with A >= 1.
    # It is increasing in A. At A=1 it is a concave quadratic in B.
    k = 5-5*T
    assert 2*k+(k-1)-5-F(2, 3) > 0 and k-1-F(2, 3)*(1+T) > 0
    for b in (0, F(3, 2)):
        value = (2+b)*(k-b-1)-5-F(2, 3)*((1+T)*b+1+b)
        assert value > F(1, 5)
    # All sixteen prices: strict stopping thresholds also verify the open-data variant.
    limit_c, cap_a, ratio = F(201, 100), F(1001, 500), F(67, 100)
    amin, smax = F(99, 100), F(1, 10)
    assert limit_c*T < smax and ratio > F(2, 3) and cap_a > 2
    assert 3-amin-amin*limit_c > 0  # first term at a=amin*c; the quadratic helps
    assert -cap_a+3*limit_c-cap_a*limit_c-(cap_a+limit_c)*(cap_a-limit_c) > 0
    assert -2/cap_a+T*T*cap_a < F(-4, 5)
    assert ratio-1/ratio+T*T/ratio < F(-4, 5)
    k = 5-5*smax
    for edge in (0, ratio):
        quad = (1+edge)*(k-edge)-F(2, 3)*(1+smax)*edge
        linear = k-edge-(1+edge)-5-F(2, 3)*(1+edge)
        assert quad > 0 and 2*quad*amin+linear > 0
        assert quad*amin*amin+linear*amin-1 > F(4, 5)
    assert k*amin-ratio*amin-1 > 0
    perturbed = differences(37002425, cube(4), [200*v for v in SECOND_SMALL])
    perturbed[4][1], perturbed[2][9], perturbed[8][5], perturbed[8][7] = -1000, -50, 275, 199
    excludes_all_sure(perturbed)
    perturbed[2][5] = 202
    excludes_all_sure(perturbed)
    margin_a = F(1001, 1000)
    assert (3-margin_a-2*F(99, 100)*margin_a
            -2*(margin_a+1+2*T*margin_a)*(margin_a-1)) == F(19241, 1500000)
    print('All sixteen higher passive prices, both unbounded scales: three strict stopping faces.')
    print('All K and 15 free prices: endpoint, observer inequalities, strict all-sure obstruction.')


def check_four_independent_row_scales():
    direction = differences(37002425, cube(4), [1000*v for v in SECOND_SMALL])
    direction[4][1], direction[2][9], direction[8][5] = -5000, -250, 1375
    direction[2][8], direction[2][5], direction[8][7] = -1100, 1875, 995
    excludes_all_sure(direction)
    assert sum(direction[2][m] for m in (1, 4, 5)) == -125
    assert sum(direction[8][m] for m in (2, 3, 6, 7)) == -5
    u = (583+Iv(419489).sqrt())/3980
    v, z = (1+5*u)/(4+u), (F(11, 10)+u/4)/(1-2*u)
    gain = -u+v+u*v+z+F(11, 8)*u*z-3*v*z+F(199, 200)*u*v*z
    assert u.lo > 0 and 2*u.hi < D and 100*gain.lo > -9*D and gain.hi < 0
    low = F(1001, 1000)
    assert 3-low > 0 and (1+low)*(F(11, 10)-low)-low/8 > F(7, 100)
    assert 2*low > F(2001, 1000)
    print('All four independent row scales and all 16 prices, including sure-obstructed rays.')


def main():
    check_four_independent_row_scales()
    check_fifteenth_price()
    check_fourteenth_price()
    check_scale_family()
    g = {(1 << i, 1 << j): z for (i, j), z in zip(EDGES, WITNESSES[6])}
    d = differences(37002425, cube(4), [8*v for v in SECOND_SMALL])
    for h in PLAYERS:
        rivals = [j for j in PLAYERS if j != h]
        floor = min(-1, *(g[h, j] for j in rivals))
        d[h][0] = -floor
        for s in range(1, 16):
            if s & h:
                assert any((1 if s & i else -1)*d[i][s & ~i] < 0 for i in PLAYERS)
        assert not surviving_square(d, h, rivals) and three_mixers_excluded(d, h, rivals)
        d[h][0] = 0

    def fields(odds):
        rows = []
        for i in PLAYERS:
            passive = total = joining = 0
            for m in range(1, 16):
                if m & i:
                    continue
                mass = prod(x for j, x in zip(PLAYERS, odds) if m & j)
                if m.bit_count() == 1:
                    passive += mass*g[i, m]
                total += mass
                joining += mass*d[i][m]
            rows.append(passive-total*joining)
        return rows

    pair = fields([0, F(1, 8), F(1, 12), 0])
    assert pair[1] == pair[2] == 0 and pair[0] < 0
    center = [F(x, 10**8) for x in (111359079, 21631883, 32694880, 22026979)]
    radius = F(1, 10**6)
    matrix = [[244, -415, -237, -452], [-111, -28, -12, -73],
              [134, -67, -41, -170], [-17, -19, -53, -30]]
    boxes = [Iv.box(x, radius) for x in center]
    inputs = [Jet(x, [Iv(int(i == j)) for j in range(4)]) for i, x in enumerate(boxes)]
    intervals = fields(inputs)
    values = fields(center)
    for i, row in enumerate(matrix):
        assert abs(sum(F(k, 4096)*v for k, v in zip(row, values))) < radius/50
        identity_error = [Iv(int(i == j))-sum(F(k, 4096)*v.d[j] for k, v in zip(row, intervals))
                          for j in range(4)]
        assert 10*sum(v.absupper() for v in identity_error) < D
    grouped = [F(x, 10**9) for x in (45167136, 26756716, 19399607)]
    reduced_matrix = [[12325, -11702, 12402], [6275, -5958, 7932], [6335, -4789, 6375]]
    radius = F(1, 10**7)
    boxes = [Iv.box(x, radius) for x in grouped]
    jets = [Jet(x, [Iv(int(i == j)) for j in range(3)]) for i, x in enumerate(boxes)]
    active = (0, 1, 3)
    interval_fields = fields([jets[0], jets[1], 0, jets[2]])
    values = fields([grouped[0], grouped[1], 0, grouped[2]])
    for i, row in enumerate(reduced_matrix):
        assert abs(sum(F(c, 4096)*values[k] for c, k in zip(row, active))) < radius/50
        identity_error = [Iv(int(i == j))-sum(F(c, 4096)*interval_fields[k].d[j]
                                              for c, k in zip(row, active)) for j in range(3)]
        assert 10*sum(v.absupper() for v in identity_error) < D
    x, y, w = boxes
    floor = F(-16, 3)
    observer = fields([x, y, 0, w])[2] + floor*(x*y+x*w+y*w+x*y*w)-40*x*w
    assert 10000*observer.lo > 19*D
    print('Proper XYH child pays its quiet observer at the joint four-price lower corner, >0.0019.')
    print('K=8, all passive prices zero: all four sure faces and every stationary pair fail.')
    print('Four proper original odds in a radius 1e-6 box; contraction <1/10, correction <2e-8.')


if __name__ == '__main__':
    main()
