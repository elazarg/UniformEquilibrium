"""Run python3 math/experiments/FIN4_W7_FOLDED_WORD_133525.py from the root."""
from fractions import Fraction

from CODEX_COORDINATOR__TWO_ROW_HIGH_PERIODIC import D, Iv
from FIN4_SINGLETON_SIGN_CLASSES import EDGES, WITNESSES, det
from FIN4_TWO_FREE_CORE_SURFACE_WORDS import cube


def table():
    g = dict(zip(EDGES, WITNESSES[6]))
    rows = [[0]*16 for _ in range(4)]
    special = {(2, 2): 2, (2, 1): 5, (1, 8): 5}
    for k, (lo, hi) in enumerate(cube(4)):
        i = (hi ^ lo).bit_length()-1
        if lo.bit_count() == 1:
            rows[i][lo] = g[i, lo.bit_length()-1]
        sign = 1 if 133525 >> k & 1 else -1
        rows[i][hi] = rows[i][lo]+sign*special.get((i, lo), 1)
    return rows


def responses(a):
    # Positive response odds on the original B,D rows.
    s = (1+a)*(1+a)
    linear = 3+2*a*(1+a)
    const = a*(2-a)
    w = 2*const/(linear+(linear*linear+4*s*const).sqrt())
    amount = 3*a+a*a
    b = amount/(1+(1+s*amount).sqrt())
    return b, w


def fields(rows, a):
    b, w = responses(a)
    odds = [b, a, 0, w]
    values = []
    for i, row in enumerate(rows):
        passive = joining = total = 0
        for mask in range(1, 16):
            if mask & (1 << i):
                continue
            mass = 1
            for j, x in enumerate(odds):
                if mask & (1 << j):
                    mass *= x
            passive += mass*row[mask]
            joining += mass*(row[mask | (1 << i)]-row[mask])
            total += mass
        values.append(passive-total*joining)
    return values


def main():
    rows = table()
    left, right = Fraction(422, 10000), Fraction(423, 10000)
    first, last = [fields(rows, Iv(x))[1] for x in (left, right)]
    assert first.lo > 0 > last.hi or first.hi < 0 < last.lo
    window = Iv.box((left+right)/2, (right-left)/2)
    b, w = responses(window)
    assert min(b.lo, w.lo) > 0
    assert fields(rows, window)[2].lo*10 > D
    print('Opposite A signs at 0.0422, 0.0423; C wait residual exceeds 1/10.')
    floors = [row[:] for row in rows]
    for mask in (3, 9, 10, 11):
        floors[2][mask] -= 4
        floors[2][mask | 4] -= 4
    assert 100*fields(floors, window)[2].lo > 9*D
    print('C residual at the simultaneous four-price lower corner exceeds 0.09.')
    # The two other ordinally feasible pairs are rejected by B and A.
    for x, omitted in [([0, Fraction(1,2), 2, 0], 0), ([0, 0, 1, 1], 1)]:
        first, second = [i for i in range(4) if x[i]]
        r = rows[omitted]
        terms = [(1<<first, x[first]), (1<<second, x[second]),
                 ((1<<first)|(1<<second), x[first]*x[second])]
        assert sum(v*r[m] for m,v in terms) < (sum(v for _,v in terms)
                *sum(v*(r[m|(1<<omitted)]-r[m]) for m,v in terms))
    print('The AC and CD proper pairs fail a physical outsider comparison.')
    labels = (1, 0, 3, 2)
    v = [Fraction(x) for x in (1, Fraction(1,2), Fraction(3,2), Fraction(1,2))]
    g = [[rows[i][1 << j] for j in labels] for i in labels]
    y = [sum(t*z for t, z in zip(row, v)) for row in g]
    assert y == [3, 2, Fraction(3,2), 0]
    gradient = [[g[i][j]-(y[i]/v[j] if j != i else 0) for j in range(4)] for i in range(4)]
    assert det(gradient) == -4
    print('Exact four-proper outer root, limiting determinant -4.')


if __name__ == '__main__':
    main()
