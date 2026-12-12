"""Run python3 math/experiments/FIN4_W7_FOLDED_BOX_241050261.py at the root."""
from fractions import Fraction

from CODEX_ARBITRARY_TOPOLOGY__SIGNED_FIN4_STATIONARY_CHECK import inverse
from CODEX_COORDINATOR__TWO_ROW_HIGH_PERIODIC import D, Iv
from FIN4_W7_FOUR_PRICE_PERIOD_TWO import offers
from FIN4_JOINING_TREE_CENSUS import cube
from FIN4_SINGLETON_SIGN_CLASSES import EDGES, WITNESSES
from FIN4_TWO_FREE_CORE_SURFACE_WORDS import (
    face_events, fan_events, masks, pack_events, residual_count, tree_events,
)
from FIN4_W7_FOUR_PRICE_MIDDLE_OBSTRUCTION import difference, exclude_table


# Literal W7 printed labels. Rows are centered at each player's raw own reward one.
REWARD = (
    (0, 0, -2, -4, -1, Fraction(-11,10), 3, 58, 3, 1, 3, -5, 1, -19, 35, 38),
    (0, -1, 0, 0, -2, 24, 8, -76, 3, 55, 5, 57, 5, 35, 6, 38),
    (0, 1, 1, -1, 0, -11, 6, -6, -1, -1, -1, 12, 2, 2, 19, 9),
    (0, -2, 3, -1898, -1, 55, 5, 55, 0, -1, -17, -1897, -221, 7, -215, -25),
)


def main():
    g = [[Fraction(row[1 << j]) for j in range(4)] for row in REWARD]
    assert tuple(g[i][j] for i, j in EDGES) == tuple(WITNESSES[6])
    word = sum((difference(REWARD[(hi^lo).bit_length()-1], (hi^lo).bit_length()-1, lo)>0) << k
               for k,(lo,hi) in enumerate(cube(4)))
    assert word == 241050261
    assert min(REWARD[2][s] for s in range(1,16) if not s & 4) == -1
    # Sure C has a unique matching-pennies AB product and D quiet.
    ya, yb = Fraction(1,550), Fraction(1,10)
    assert difference(REWARD[0], 0, 4)+ya*difference(REWARD[0], 0, 6) == 0
    assert difference(REWARD[1], 1, 4)+yb*difference(REWARD[1], 1, 5) == 0
    lower = sum(x*difference(REWARD[2], 2, s) for x,s in ((ya,2),(yb,1),(ya*yb,3)))
    assert lower == Fraction(-1311,1100) < -1
    stats = exclude_table(REWARD, g)
    assert stats == (207, 4034, 3321)
    print('W7 word', word, 'sure, stationary and full-support nodes', stats)



class Dual:
    """One exact or interval directional derivative."""
    def __init__(self, value, slope=0):
        self.value = value
        self.slope = slope

    def __add__(self, other):
        if not isinstance(other, Dual):
            other = Dual(other)
        return Dual(self.value+other.value, self.slope+other.slope)

    __radd__ = __add__

    def __neg__(self):
        return Dual(-self.value, -self.slope)

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return -self+other

    def __mul__(self, other):
        if not isinstance(other, Dual):
            other = Dual(other)
        return Dual(self.value*other.value, self.slope*other.value+self.value*other.slope)

    __rmul__ = __mul__


def calendar(masks, x):
    # Every owner has at least one scheduled action. At its scheduled dates
    # fix its value to the forced offer; intermediate waits lead to the next
    # such date around the physical cycle. No division is used.
    phase = []
    cursor = iter(x)
    for mask in masks:
        phase.append([next(cursor) if mask & (1<<j) else 0 for j in range(4)])
    n = len(masks)
    contact = {}
    for i, row in enumerate(REWARD):
        triples = [offers(row, i, q) for q in phase]
        for t in range(n):
            j = (t+1)%n
            waiting = triples[t][0]
            prefix = triples[t][2]
            while not masks[j] & (1 << i):
                passive, _, blank = triples[j]
                waiting += prefix*passive
                prefix *= blank
                j = (j+1)%n
            contact[t,i] = waiting + prefix*triples[j][1] - triples[t][1]
    active = []
    quiet = []
    for t, mask in enumerate(masks):
        for i in range(4):
            (active if mask & (1<<i) else quiet).append(contact[t,i])
    return active, quiet


def jacobian(masks, points):
    n = len(points)
    columns = []
    for j in range(n):
        contact, _ = calendar(masks, [Dual(x, int(i==j)) for i,x in enumerate(points)])
        columns.append([v.slope for v in contact])
    return list(zip(*columns))


def check_calendar(masks, printed_center, minimum):
    center = [Fraction(x) for x in printed_center.split()]
    n = len(center)
    radius = Fraction(1, 10**8)
    box = [Iv.box(x, radius) for x in center]
    assert all(0 < x.lo <= x.hi < D for x in box)
    contact, _ = calendar(masks, center)
    jac = jacobian(masks, center)
    pre = inverse(jac)
    wide = jacobian(masks, box)
    fmax = max(abs(sum(x*y for x,y in zip(row,contact))) for row in pre)
    lipschitz = 0
    for i, row in enumerate(pre):
        score = 0
        for j in range(n):
            entry = int(i==j)-sum(Iv(p)*r[j] for p,r in zip(row,wide))
            score += Fraction(entry.absupper(), D)
        lipschitz = max(lipschitz, score)
    assert lipschitz < Fraction(1, 100)
    assert fmax + lipschitz*radius < radius
    _, quiet = calendar(masks, box)
    assert all(Fraction(g.lo,D)>minimum for g in quiet)
    reached = []
    for i in range(4):
        reached.append({s for s in range(1,16) if s.bit_count() >= 2 and
                        any(not s & ~(mask | 1<<i) for mask in masks)})
    nfree = 44-sum(map(len,reached))
    print('Masks', masks, 'contraction < 1/100;', len(quiet), 'quiet margins >', minimum,
          '; free raw entries', nfree)
    return reached


def periodic_certificates():
    two = check_calendar((15,7), '''
        0.0022224231888952769 0.0067923958732212858 0.015261954930747799
        0.037391445851784673 0.0061339691582260499 0.032861196962348696
        0.031026706480281833''', Fraction(4))
    three = check_calendar((10,9,6), '''
        0.0057273883221877148 0.066460671943801675 0.1152076051360575
        0.0033723853438794513 0.080422123329041487 0.032161595352936494''', Fraction(1,10))
    assert all(len(row)==11 for row in two)
    assert all(15 not in row for row in three)
    print('Three-date reached nonsingletons:', [sorted(r) for r in three])
    edges = cube(4)
    fixed = {}
    for k, (lo, hi) in enumerate(edges):
        i = (hi ^ lo).bit_length()-1
        if hi in three[i]:
            fixed[k] = int(REWARD[i][hi] > REWARD[i][lo])
    baseline = [masks(t) for t in face_events(4, edges, True)]
    baseline += [masks(t) for t in fan_events(4, edges)]
    baseline += [(m,v) for _,_,_,m,v in tree_events(edges)]
    baseline += [event for _, event in pack_events(edges, True)]
    assert len(fixed) == 18 and residual_count(edges, fixed, baseline) == 600
    print('The three-pair equilibrium intersects 600 residual words of 1024 strict refinements.')


if __name__ == '__main__':
    main()
    periodic_certificates()
