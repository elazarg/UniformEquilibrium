"""Exact one-head retuning checks for W9 word 197577. Run with Python 3."""
from fractions import Fraction as Q
from itertools import product
from math import prod

from FIN4_JOINING_TREE_CENSUS import cube
from FIN4_SINGLETON_SIGN_CLASSES import det
from FIN4_THREE_RATIO_SURE_OBSTRUCTIONS import surviving_square, three_mixers_excluded


WORD = 197577
MAGNITUDES = (10, 4, 20, 10, 20, 4, 2, 2, 1, 1, 1, 10, 1, 100,
              1, 1, 1, 1, 1, 100, 1, 10, 1, 1, 10, 10, 10, 10)
G = ((0, -1, -1, 3), (-1, 0, 2, -1), (-1, 2, 0, -1), (2, -1, -1, 0))
BITS = (1, 2, 4, 8)


def y_of(x):
    return 2*x*(x-12)/(1+x)**2


def first(x):
    y = y_of(x)
    return 10*x+2*y-110*x*y-10*y*y-10*x*y*y


def main():
    rows = {bit: {0: 0} for bit in BITS}
    for e, (s, t) in enumerate(cube(4)):
        rows[s ^ t][s] = MAGNITUDES[e] * (1 if (WORD >> e) & 1 else -1)
    for h in BITS:
        rivals = [i for i in BITS if i != h]
        assert not surviving_square(rows, h, rivals)
        assert three_mixers_excluded(rows, h, rivals)
    left, right = Q(12665, 1000), Q(12666, 1000)
    assert first(left) > 0 > first(right)
    # y' = (28x-24)/(1+x)^3 is positive on this interval.
    assert Q(9, 100) < y_of(left) < y_of(right) < Q(91, 1000)
    for x0, x1, y0, y1 in product((left, right), (left, right),
                                   (Q(9, 100), Q(91, 1000)), (Q(9, 100), Q(91, 1000))):
        odds = (x0, x1, y0, y1)
        b = [[sum(value * prod(odds[k] for k, c in enumerate(BITS) if c != j and s & c)
                  for s, value in rows[i].items() if s & j) for j in BITS] for i in BITS]
        # Each combination is multiaffine, so these bounds hold on the whole box.
        assert abs(b[0][1]) < 1 and -190 < b[2][3] < -180
        assert 20 < b[2][0]+b[3][0] < 27 and 12 < b[2][0]-b[3][0] < 19
        assert -1450 < b[0][2]+b[1][2] < -1380
        assert -1180 < b[0][2]-b[1][2] < -1100
    # In the symmetric and antisymmetric subspaces the determinant is pt-rs,
    # with |pt|<190. The symmetric inverse bound uses both RHS entries <=1.
    assert 20*1380-190 > 0 and 12*1100-190 > 0
    assert Q(190+27, 20*1380-190) < Q(1, 100)
    assert Q(1450+1, 20*1380-190) < Q(6, 100)
    assert all(sum(abs(row[j]) for row in G)*Q(6, 100)<1 for j in range(4))

    joining = [[rows[i].get(j, 0) for j in BITS] for i in BITS]
    assert det(joining) == -380
    ends = (Q(3856, 10000), Q(3857, 10000))
    def pencil(columns):
        return [[G[i][j] - columns[j]*(G[i][j]+joining[i][j])
                 for j in range(4)] for i in range(4)]
    assert det(pencil([ends[0]]*4)) > 0 > det(pencil([ends[1]]*4))
    for columns in product(ends, repeat=4):
        mat = pencil(columns)
        for j in range(4):
            cofactor = (-1)**j * det([[mat[i][k] for k in range(4) if k != j]
                                      for i in (1,2,3)])
            assert cofactor > 1
    print('Four sure faces excluded; regular symmetric head and positive tail certified.')


if __name__ == '__main__':
    main()
