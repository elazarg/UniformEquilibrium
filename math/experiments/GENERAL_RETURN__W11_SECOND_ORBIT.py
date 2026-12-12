"""Verify all positive row and column scalings of the second W11 shape at rank four.

Run python3 math/experiments/GENERAL_RETURN__W11_SECOND_ORBIT.py. The data contain
integer mixtures of explicit validation words, proposed by unit-flow linear programs
on the rank-four interlacing graph. This verifier uses only integer or rational
arithmetic and enumerates every independent validation draw on every word.
"""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
import json
from pathlib import Path

from FIN4_SINGLETON_SIGN_CLASSES import det, valid_matrix
from GENERAL_RETURN__W11_CHARGED_DEFAULT_ORDER import BASE, PLAYERS, differences

DATA = Path(__file__).with_name('GENERAL_RETURN__W11_SECOND_ORBIT_CERTIFICATES.jsonl')
a, b, c, d, e, f, g, h, i, j, k, l = 5, 12, 7, 5, 8, 13, 7, 19, 3, 18, 10, 8
assert BASE == ((0, -a, b, -c), (d, 0, e, -f), (-g, h, 0, -i), (j, -k, -l, 0))
alpha = tuple(F((-1)**col * det([[BASE[r][s] for s in PLAYERS if s != col]
                                  for r in PLAYERS if r != 1]), det(BASE)) for col in PLAYERS)
P, E, HE = f * alpha[3], F(e, f), F(i * e, h * f)
L = l + k * HE
COUNTS = Counter()


@cache
def score(code, word):
    training = tuple(tuple(i for i in PLAYERS if int(mask, 16) & (1 << i)) for mask in code)
    return differences(word, training)


def check_prior(evidence, lower, upper, box):
    code, words = evidence
    assert all(isinstance(w, int) and w > 0 for w, _ in words)
    scores = [(w, score(code, word)) for w, word in words]
    coeff = [[[sum(w * vector[i][j][r] for w, vector in scores) for j in PLAYERS]
              for r in range(len(code) + 1)] for i in PLAYERS]
    y0, y1, z0, z1 = box
    for i in PLAYERS:
        for row in coeff[i]:
            prices = [v * m for v, m in zip(BASE[i], row)]
            if upper is None:
                assert prices[0] >= 0
            for v, y, z in product((lower,) if upper is None else (lower, upper),
                                    (y0, y1), (z0, z1)):
                assert prices[0]*v + prices[1]*y + prices[2]*z + prices[3] > 0
                COUNTS['vertex tests'] += 1
    COUNTS['priors'] += 1
    COUNTS['weighted words'] += len(words)


def check_leaf(evidence, box):
    y0, y1, z0, z1 = box
    upper_never = ((4-P)/f - alpha[1]/y1 - alpha[2]/z1) / alpha[0]
    if evidence == 'R1':
        assert upper_never < 0
    elif evidence == 'R3':
        assert max(k*y0, l*z0) * (HE/y1 + 1/z1 + E) > 4*L
    else:
        start_text, cutoff_text, heads, tail = evidence
        start, cutoff = F(start_text), F(cutoff_text)
        assert upper_never > 0 and 0 < start <= min(cutoff, 1/upper_never)
        for endpoint, prior in heads:
            end = F(endpoint)
            assert start < end <= cutoff
            check_prior(prior, start, end, box)
            start = end
        assert start == cutoff
        check_prior(tail, cutoff, None, box)
    COUNTS['leaves'] += 1


def main():
    assert valid_matrix(BASE, 2) and min(alpha) > 0 and P < 4
    leaves = {}
    for line in DATA.read_text().splitlines():
        address, evidence = json.loads(line)
        assert address not in leaves and set(address) <= {'0', '1'}
        leaves[address] = evidence
    root = (F(4, 5), F(9, 2), F(17, 10), F(11, 2))
    assert root[0] < f*alpha[1]/(4-P) and 3*L/(k*E) < root[1]
    assert root[2] < f*alpha[2]/(4-P) and 3*L/(l*E) < root[3]

    def visit(address, box):
        if address in leaves:
            check_leaf(leaves.pop(address), box)
            return
        assert any(path.startswith(address) for path in leaves)
        index = 2 * (len(address) % 2)
        left, right = list(box), list(box)
        left[index+1] = right[index] = (box[index] + box[index+1])/2
        visit(address+'0', left)
        visit(address+'1', right)

    visit('', root)
    assert not leaves
    print(dict(COUNTS))


if __name__ == '__main__':
    main()
