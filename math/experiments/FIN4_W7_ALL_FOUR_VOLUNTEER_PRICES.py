"""Run python3 math/experiments/FIN4_W7_ALL_FOUR_VOLUNTEER_PRICES.py.

Exact one-dimensional continuation, with fixed-point outward rounding.
The switched branch uses two explicit quadratic radicals.
"""

from fractions import Fraction as F
from itertools import product
from unittest.mock import patch

from CODEX_COORDINATOR__TWO_ROW_HIGH_PERIODIC import D, Iv
from FIN4_W7_FOUR_PRICE_MIDDLE_OBSTRUCTION import REWARD, sure_fields
from FIN4_W7_ONE_PASSIVE_STATIONARY_EXCLUSION import actual_fields, exclude_solo
import CODEX_ARBITRARY_TOPOLOGY__SIGNED_FIN4_STATIONARY_CHECK as kernel
from FIN4_W7_FOUR_PRICE_PERIOD_TWO import offers, u_from_v


def box(left, right):
    return Iv.box((left+right)/2, (right-left)/2)


def switched(y):
    # Right (ascending) zero of D's quadratic in B's second-date odds.
    a, b = 20*y, 8+20*y
    l, m = 17*y, 10+1918*y
    quadratic = 20*(1+y)*b+b*m
    linear = 20*(1+y)*(a+b)-(17-a)*m+b*l
    constant = 20*(1+y)*a-(17-a)*l
    x = (-linear+(linear*linear-4*quadratic*constant).sqrt())/(2*quadratic)
    p, q, t = (a+b*x)/17, x/(1+x), y/(1+y)

    # (1-v)u = u0+u1*v, Q_B(II)=s0+s1*v.
    u0, u1 = x/5, (2+x)/5
    s0, s1 = -4*t, 1-2*t
    h0, h1 = 1-u0, -1-u1
    constant = -2*t-s0+(1-t)*(-2*p+(3+2*p)*u0+(1-p)*h0*s0)
    linear = 3+2*t-s1+(1-t)*(2*p+(3+2*p)*u1+(1-p)*(h0*s1+h1*s0))
    quadratic = (1-t)*(1-p)*h1*s1
    denominator = linear+(linear*linear-4*quadratic*constant).sqrt()
    assert denominator.lo > 0
    v = -2*constant/denominator
    u = (u0+u1*v)/(1-v)
    return p, q, t, u, v


def price(q, u, v):
    return (2*u/(1-u)-5*v*(1-q))/(q*v)-2


def quiet_guards(p, q, t, u, v, shift):
    phases = ((0,p,u,0), (q,t,v,0))
    # B waits at date I, then takes its date-II quit offer.
    passive, quit_value, blank = offers(REWARD[0], 0, phases[0])
    next_offer = -4*t+v-2*t*v
    b_guard = passive-quit_value+blank*next_offer

    # C always waits. Keep d_C(AD) fixed as its AD price is increased.
    row = list(REWARD[3])
    row[6] += shift
    row[14] += shift
    a, first_offer, h = offers(row, 3, phases[0])
    b, second_offer, k = offers(row, 3, phases[1])
    denominator = 1-h*k
    assert denominator.lo > 0
    first_guard = (a+h*b)/denominator-first_offer
    second_guard = (b+k*a)/denominator-second_offer
    return b_guard, first_guard, second_guard


def cover(left, right, test, depth=0):
    try:
        test(box(left, right))
        return 1
    except AssertionError:
        if depth >= 45:
            raise ArithmeticError(f"Unverified interval {left} {right}") from None
    midpoint = (left+right)/2
    return cover(left, midpoint, test, depth+1)+cover(midpoint, right, test, depth+1)


def test_switched(y, shift):
    p, q, t, u, v = switched(y)
    assert all(h.lo > 0 and h.hi < D for h in (p, q, u, v))
    assert 0 <= t.lo and t.hi < D
    assert all(g.lo > 0 for g in quiet_guards(p, q, t, u, v, shift))


def test_original(v):
    p, q = Iv(F(1,51)), Iv(F(1,25))
    u = u_from_v(v, p)
    assert 0 < u.lo and u.hi < D
    assert all(g.lo > 0 for g in quiet_guards(p, q, Iv(0), u, v, 0))


def stationary_child(a):
    # b and w are the odds of B and D. The chosen roots avoid cancellation.
    k = 1+a
    coefficient = k*(8+20*a)
    linear = -2-1898*a+a*(8+20*a)+20*a*k
    constant = 3*a+20*a*a
    b = 2*constant/(-linear+(linear*linear-4*coefficient*constant).sqrt())
    coefficient = k*(2+8*a)
    linear = 3*k+a*(2+8*a)+2*a*k
    constant = -2*a+2*a*a
    w = -2*constant/(linear+(linear*linear-4*coefficient*constant).sqrt())
    assert b.lo > 0 and w.lo > 0
    return b, w


def stationary_price(a):
    b, w = stationary_child(a)
    return (b-3*w+(b+w+b*w)*(b+2*w+2*b*w))/(b*w)


def test_middle(a):
    b, w = stationary_child(a)
    weights = (1,b,a,b*a,w,b*w,a*w,b*a*w)
    row = list(REWARD[3])
    row[6] += 155
    row[14] += 155
    passive = sum(weight*row[s] for s, weight in enumerate(weights) if s)
    increment = sum(weight*(row[s+8]-row[s]) for s, weight in enumerate(weights) if s)
    assert (passive-sum(weights[1:])*increment).lo > 0


def raised_table_exclusion():
    rows = list(map(list,REWARD))
    rows[3][6] += 155
    rows[3][14] += 155
    singleton = [[F(row[1 << j]) for j in range(4)] for row in rows]
    sure, stationary = sure_fields(rows), actual_fields(rows)
    sure_nodes = 0
    stationary_nodes = 0
    with patch.object(kernel,'G',singleton):
        for status in product((0,1,2),repeat=4):
            if not any(status):
                continue
            if 1 in status:
                sure_nodes += kernel.exclude(status,sure)
            if 1 not in status and status.count(2) == 1:
                exclude_solo(status.index(2),rows,singleton)
                stationary_nodes += 1
            else:
                stationary_nodes += kernel.exclude(status,stationary)
    assert (sure_nodes,stationary_nodes) == (85,4192)
    print('Raised-price table at z=55, sure/stationary exclusion nodes:',
          sure_nodes,stationary_nodes)


def main():
    p0, q0 = F(1,51), F(1,25)
    assert u_from_v(F(0),p0) == F(2,155)
    u0 = F(2,155)
    assert q0-5*u0*(1-q0)+2*u0/(1-u0) > 0
    p,q,t,u,v = switched(Iv(0))
    assert p.lo <= p0*D <= p.hi and q.lo <= q0*D <= q.hi
    assert 0 < v.lo and v.hi < F(1,300)*D
    low_tail = F(-26958,1925)
    counts = [cover(F(0),F(1,300),test_original)]
    for end, shift, ceiling in ((F(3,5000),0,15),(F(11,20),1000,low_tail)):
        counts.append(cover(F(0),end,lambda y: test_switched(y, shift)))
        p,q,t,u,v = switched(Iv(end))
        assert price(q,u,v).hi < ceiling*D
    left, right = F(239,250), F(481,500)
    middle_count = cover(left, right, test_middle)
    assert stationary_price(Iv(left)).hi < low_tail*D
    assert stationary_price(Iv(right)).lo > 15*D
    print('Stationary middle interval count:',middle_count)
    print('Four arbitrary volunteer prices for C(AD) >=',REWARD[3][6]+155)
    raised_table_exclusion()
    print('Verified interval counts (first, native switch, raised switch):', counts)
    print('Periodic middle alone for C(AD) >=',REWARD[3][6]+1000)
    print('At the native C price the switched upper bound is 15; the sure lower bound is', low_tail)


if __name__ == '__main__':
    main()
