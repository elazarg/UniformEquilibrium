"""Run python3 math/experiments/FIN4_W7_SINGLE_RATIO_REQUIRES_FOUR_STATIONARY_OWNERS.py."""

from fractions import Fraction as F
from itertools import product
from unittest.mock import patch

from CODEX_COORDINATOR__TWO_ROW_HIGH_PERIODIC import D, Iv
from FIN4_SWITCH_NEIGHBORS import EDGES, SECOND_SMALL, WITNESSES, cube, differences
from FIN4_W7_FOUR_PRICE_MIDDLE_OBSTRUCTION import actual_fields, exclude_solo, kernel, sure_fields


def game(changed):
    """Printed X,Y,Z,H labels, 16 zero higher passive prices, original own levels one."""
    bits = (1, 2, 4, 8)
    singleton = dict(zip(EDGES, WITNESSES[6]))
    direction = differences(37002425, cube(4), SECOND_SMALL)
    direction[4][1] = -1 if changed else -5
    direction[2][9] = F(-1, 4)
    direction[8][5] = F(11, 8)
    direction[2][8] = F(-11, 10)
    direction[2][5] = F(15, 8)
    direction[8][7] = F(199, 200)
    scales = (128, 128, 16000, 128)
    g = [[F(singleton.get((i, j), 0)) for j in range(4)] for i in range(4)]
    rewards = [[F(0)] * 16 for _ in bits]
    for i, bit in enumerate(bits):
        for j, rival in enumerate(bits):
            rewards[i][rival] = g[i][j]
        for s in range(1, 16):
            if not s & bit:
                rewards[i][s | bit] = rewards[i][s] + scales[i] * direction[bit][s]
    return rewards, g


def evaluate(poly, point, derivative=None):
    total = 0
    for powers, coefficient in poly.items():
        if derivative is not None:
            coefficient *= powers[derivative]
            if not coefficient:
                continue
        for j, power in enumerate(powers):
            for _ in range(power - (derivative == j)):
                coefficient *= point[j]
        total += coefficient
    return total


def certify_root(fields, center):
    radius = F(1, 10**12)
    center = [F(v, 10**15) for v in center]
    bounds = [Iv.box(v, radius) for v in center]
    assert all(0 < v.lo < v.hi < D for v in bounds)
    inverse = kernel.inverse([[evaluate(f, center, j) for j in range(4)] for f in fields])
    values = [evaluate(f, center) for f in fields]
    wide = [[evaluate(f, bounds, j) for j in range(4)] for f in fields]
    for i, row in enumerate(inverse):
        residual = abs(sum(c*v for c, v in zip(row, values)))
        partials = [Iv(int(i == j)) - sum(c * w[j] for c, w in zip(row, wide))
                    for j in range(4)]
        norm = F(sum(v.absupper() for v in partials), D)
        assert norm < F(1, 100) and residual+radius*norm < radius
    return center


def no_positive_blank_x(v0):
    def numerator(z):
        yn, yd = 1 - F(11, 8)*z, 1 + F(199, 200)*z
        hn, hd = 1 + F(15, 8)*z, F(1, 4) + 2*z
        return -(v0*yd + yn)*hd + hn*(5*yd - yn)

    endpoint = F(8, 11)
    lo, mid, hi = [numerator(z) for z in (0, endpoint/2, endpoint)]
    return lo, 2*mid - (lo+hi)/2, hi


def main():
    assert no_positive_blank_x(5) == (F(5, 2), F(313, 110), F(6873, 1210))
    assert no_positive_blank_x(1) == (F(7, 2), F(1957, 275), F(21093, 1210))
    original, g = game(False)
    changed, _ = game(True)
    assert [(i, s, changed[i][s]-original[i][s]) for i in range(4) for s in range(16)
            if changed[i][s] != original[i][s]] == [(2, 5, 64000)]
    for table in (original, changed):
        word = sum(int(table[(hi ^ lo).bit_length()-1][hi] >
                       table[(hi ^ lo).bit_length()-1][lo]) << k
                   for k, (lo, hi) in enumerate(cube(4)))
        assert word == 37002425
    with patch.object(kernel, 'G', g):
        for table, expected in ((original, 685), (changed, 613)):
            sure = sure_fields(table)
            nodes = sum(kernel.exclude(pat, sure) for pat in product(range(3), repeat=4)
                        if 1 in pat)
            assert nodes == expected
        fields = actual_fields(changed)
        for j in range(4):
            exclude_solo(j, changed, g)
        nodes = {pat: kernel.exclude(pat, fields) for pat in product((0, 2), repeat=4)
                 if 2 <= pat.count(2) <= 3}
        pairs = sum(v for pat, v in nodes.items() if pat.count(2) == 2)
        triples = sum(v for pat, v in nodes.items() if pat.count(2) == 3)
        assert (pairs, triples, nodes[2, 2, 0, 2]) == (262, 1260, 653)
        certify_root(fields, (19004242330, 19484128910, 20287658707, 19699952182))
        certify_root(actual_fields(original),
                     (82469196938, 186698307722, 357995729782, 230517419417))
    print('Sure nodes at d_Z(X)=-5,-1:', 685, 613)
    print('Changed table: six stationary pairs and four triples excluded in', pairs, triples, 'nodes.')
    print('Both tables have four proper hazards: radius 1e-12, contraction below 1/100.')


if __name__ == '__main__':
    main()
