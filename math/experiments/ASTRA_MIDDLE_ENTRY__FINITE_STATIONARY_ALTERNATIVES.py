"""Certify the rational inequalities in the finite-price staggered-return notebook.

Run from the repository root with Python 3 and its standard library:
    python3 math/experiments/ASTRA_MIDDLE_ENTRY__FINITE_STATIONARY_ALTERNATIVES.py

The game, analytic reductions, proof obligations, and limitations are in
math/notes/ASTRA_MIDDLE_ENTRY__TWO_FINITE_GRAND_PRICES_AT_A_STAGGERED_RETURN.md.
This checks bounds for that table. It does not search arbitrary games.
"""

from fractions import Fraction
from itertools import product

SCALE = 2**40

class Interval:
    def __init__(self, lo, hi):
        self.lo = lo
        self.hi = hi

    @classmethod
    def bounds(cls, lo, hi):
        lo = Fraction(lo) * SCALE
        hi = Fraction(hi) * SCALE
        return cls(lo.__floor__(), hi.__ceil__())

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other):
        endpoints = (self.lo * other.lo, self.lo * other.hi,
                     self.hi * other.lo, self.hi * other.hi)
        return Interval(min(endpoints) // SCALE, -(-max(endpoints) // SCALE))


def box(lo, hi=None):
    return Interval.bounds(lo, lo if hi is None else hi)


ZERO, ONE = box(0), box(1)
RAW = [
    '0 3 147/47 -1 -2 278/1175 -897/1175 -1 0 63556/3525 67081/3525 0 -1 0 -1',
    '3 0 147/47 -1 4451/1175 0 5626/1175 -1 -3449/3525 -2 -6974/3525 0 0 -1 -1',
    '-1 -1 -7/5 0 -3 0 3/5 3 0 0 0 -1 -1 9 2500',
    '-1 -1 -1/2 3 0 0 0 0 -101/100 2 -99/50 4 -1 1 -1',
]
REWARDS = [[ZERO, *map(box, row.split())] for row in RAW]


def residual(i, hazards):
    others = [j for j in range(4) if j != i]
    weights = [ONE - hazards[j] for j in others]
    survival = weights[0] * weights[1] * weights[2]
    passive, offer = ZERO, ZERO
    for actions in product((0, 1), repeat=3):
        mass, mask = ONE, 0
        for pos, (j, stop) in enumerate(zip(others, actions)):
            mass = mass * (hazards[j] if stop else weights[pos])
            if stop:
                mask += 1 << j
        passive = passive + mass * REWARDS[i][mask]
        offer = offer + mass * REWARDS[i][mask + (1 << i)]
    return passive - (ONE - survival) * offer


def intervals(lo, hi, count):
    lo, hi = Fraction(lo), Fraction(hi)
    step = (hi-lo)/count
    return [box(lo+k*step, lo+(k+1)*step) for k in range(count)]


def enclose_crossing(i, u, v, ends, rising):
    def test(point):
        z = Interval(point, point)
        val = residual(i, [z,z,u,v])
        return val if rising else ZERO-val

    left, right = box(ends[0]).lo, box(ends[1]).hi
    assert test(left).hi < 0 and test(right).lo > 0
    lo, hi = left, right
    for _ in range(17):
        mid = (lo + hi)//2
        if test(mid).hi < 0:
            lo = mid
        else:
            hi = mid
    lower = lo
    lo, hi = left, right
    for _ in range(17):
        mid = (lo + hi)//2
        if test(mid).lo > 0:
            hi = mid
        else:
            lo = mid
    return Interval(lower, hi)


def stationary_child():
    def enclose(v):
        p = enclose_crossing(1, ZERO, v, ('0.95','0.99'), False)
        q = enclose_crossing(0, ZERO, v, (0,'0.025'), True)
        return [p,q,ZERO,v]

    left, right = '0.043', '0.046'
    assert residual(3, enclose(box(left))).hi < 0
    assert residual(3, enclose(box(right))).lo > 0
    for v in intervals(left, right, 32):
        assert residual(2, enclose(v)).lo > 0


def core_and_arc():
    radius, cut = box('0.30'), box('0.40')
    for u,v in product(intervals(0, '0.30', 16), repeat=2):
        for i in (0,1):
            assert residual(i, [cut,cut,u,v]).lo > 0
    for u in intervals(0, '0.30', 256):
        v = radius-u
        p = enclose_crossing(1, u, v, (0,'0.40'), True)
        q = enclose_crossing(0, u, v, (0,'0.40'), True)
        assert residual(2, [p,q,u,v]).hi < 0


if __name__ == '__main__':
    stationary_child()
    core_and_arc()
    print('Finite stationary child and outer-arc inequalities verified.')
