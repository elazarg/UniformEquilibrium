"""Exact W11 default and fourth-rank order checks. Run with python3 on this file."""

from fractions import Fraction
from itertools import product

from FIN4_SINGLETON_SIGN_CLASSES import valid_matrix

PLAYERS = range(4)
BASE = ((0, -5, 12, -7), (5, 0, 8, -13), (-7, 19, 0, -3), (18, -10, -8, 0))
SCALES = (100, Fraction(5, 2), Fraction(25, 8), 1)
TRAINING = ((2,), (0, 1, 2, 3), (0, 1, 2, 3), (0, 1, 2, 3), (0, 1, 3))
# Digits are distinct single-owner validation labels. Bars are the five training dates.
WORDS = (
    (45244, "20||11332|32210|3001|"),
    (31703, "20||20113|1332|13002|"),
    (18925, "20||011332|132|13002|"),
    (2675, "20||1332|32011|13002|"),
    (609, "20||1332|3201|003112|"),
    (449, "20|2|0113|1332|13002|"),
    (394, "2||22001133||0033112|"),

)


def differences(word, training=TRAINING):
    dates = [[] for _ in PLAYERS]
    observed = []
    counts = [0] * 4
    for t, char in enumerate(word):
        if char == '|':
            for i in training[len(observed)]:
                counts[i] += 1
            observed.append(t)
        else:
            dates[int(char)].append(t)
        assert all(abs(counts[i] - len(dates[i])) <= 1 for i in PLAYERS)
    assert len(observed) == len(training)
    assert counts == [len(x) for x in dates] == [4] * 4
    cuts = [*observed, len(word)]
    gains = [[[0] * len(cuts) for _ in PLAYERS] for _ in PLAYERS]
    for draw in product(*dates):
        first = min(PLAYERS, key=draw.__getitem__)
        for i in PLAYERS:
            rival = min((j for j in PLAYERS if i != j), key=draw.__getitem__)
            for s, cut in enumerate(cuts):
                gains[i][first][s] += 1
                if draw[rival] < cut:
                    gains[i][rival][s] -= 1
    return gains


if __name__ == '__main__':
    assert valid_matrix(BASE, 2)
    gains = [(w, differences(word)) for w, word in WORDS]
    smallest = min(sum(w * BASE[i][j] * SCALES[j] * f[i][j][s]
                       for j in PLAYERS for w, f in gains) for i in PLAYERS for s in range(6))
    margin = smallest / (256 * sum(w for w, _ in WORDS))
    assert margin == Fraction(106767200, 8 * 256 * 99999)
    print("Exact minimum conditional obedience margin", margin)
