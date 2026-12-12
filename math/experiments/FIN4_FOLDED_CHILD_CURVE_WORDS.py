"""Count residual word intersections of the one-price folded child curve.

Run python3 math/experiments/FIN4_FOLDED_CHILD_CURVE_WORDS.py from the root.
"""
from fractions import Fraction
from itertools import permutations

from FIN4_STATIONARY_PRICE_CURVE_WORDS import forced_inverse_signs
from FIN4_TWO_FREE_CORE_SURFACE_WORDS import (
    EDGES, WITNESSES, cube, face_events, fan_events, masks, pack_events, residual_count,
    tree_events,
)
from SIGN_SELECTED_AXES import matrix


def main():
    edges = cube(4)
    baseline = [masks(e) for e in face_events(4, edges, True)]
    baseline += [masks(e) for e in fan_events(4, edges)]
    baseline += [(m, v) for _, _, _, m, v in tree_events(edges)]
    baseline += [event for _, event in pack_events(edges, True)]
    for label, values in enumerate(WITNESSES, 1):
        g = dict(zip(EDGES, values))
        inv = forced_inverse_signs(matrix(values))
        roles = []
        two_tails = []
        for a, b, d, c in permutations(range(4)):
            beta = -Fraction(g[d, a], g[d, b])
            omega = -Fraction(g[b, a], g[b, d])
            pair_product = g[d, b]*g[b, d]
            if (min(beta, omega) <= 0 or pair_product*inv.get((c, a), 0) <= 0
                    or pair_product*g[a, b]*inv.get((c, c), 0) <= 0):
                continue
            signs = {}
            for owner, coalitions, positive in (
                (b, ((a,), (d,), (a, d)), g[b, d] < 0),
                (d, ((a,),), g[d, b] > 0), (d, ((b,), (a, b)), g[d, b] < 0),
                (a, ((b,),), g[a, b] < 0),
            ):
                for coalition in coalitions:
                    lo = sum(1 << i for i in coalition)
                    signs[edges.index((lo, lo | 1 << owner))] = int(positive)
            assert len(signs) == 7
            role = ''.join(map(str, (a, b, d, c)))
            roles.append((role, residual_count(edges, signs, baseline)))
            if all(inv.get((i,a), 0)*g[a,b] > 0 for i in range(4)):
                two_tails.append(role)
            if label == 7 and role == '1032':
                for first, expected, witness in [(0, 2304, 133525), (1, 2288, 139925)]:
                    additional = [(a, (c,), first), (a, (b,c), 1-first),
                                  (b, (c,), 1-first), (b, (a,c), first)]
                    additional += [(d, group, 0) for group in ((c,), (a,c), (b,c), (a,b,c))]
                    square = signs.copy()
                    for i, coalition, positive in additional:
                        lo = sum(1 << j for j in coalition)
                        square[edges.index((lo, lo | 1 << i))] = positive
                    assert residual_count(edges, square, baseline) == expected
                    assert all((witness >> j) & 1 == v for j, v in square.items())
                    assert all(witness & m != v for m, v in baseline)
                    print('W7 bounded four-observer-price box', expected, 'witness', witness)
        if roles:
            print(label, roles, 'opposite rank-one tail:', two_tails)


if __name__ == '__main__':
    main()
