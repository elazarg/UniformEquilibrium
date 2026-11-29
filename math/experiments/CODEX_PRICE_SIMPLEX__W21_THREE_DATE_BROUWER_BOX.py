"""Exact Brouwer-box certificate for the six-price W21 game.

Run with python3 math/experiments/CODEX_PRICE_SIMPLEX__W21_THREE_DATE_BROUWER_BOX.py.
The order of recipients is u, v, a, b. All arithmetic uses rational numbers.
"""

from fractions import Fraction
from itertools import product


N = 10
CENTER = [
    Fraction(n, 10**20)
    for n in (
        2472373251676812391, 6855230802623280394, 28708348695943305,
        1478080663810037196, 224782204385818886, 96030732831943127077,
        25516159556725015, 20740403781892010691, 12614706937675601794,
        36348003097646044,
    )
]
RADIUS = Fraction(1, 10**10)
G = ((0, -8, 8, 3), (-5, 0, -1, 4), (9, 9, 0, -1), (-4, 1, 5, 0))


def reward_table():
    table = [[0] * 16 for _ in range(4)]
    for i, row in enumerate(G):
        for j, reward in enumerate(row):
            table[i][1 << j] = reward
    table[2][0b0111] = 8800
    table[0][0b1010] = 33
    table[2][0b1011] = 17400
    table[0][0b1111] = 10000
    table[1][0b1111] = 6880000
    table[3][0b1111] = 1756000
    return table


REWARDS = reward_table()


def stage(hazards):
    """Rival blank probabilities, passive exit contributions, and forced Quit offers."""
    blanks, passive, offers = [], [], []
    for i in range(4):
        law = {0: 1}
        for j, hazard in enumerate(hazards):
            if j != i and hazard:
                law = {
                    coalition | (quits << j): mass * weight
                    for coalition, mass in law.items()
                    for quits, weight in ((0, 1 - hazard), (1, hazard))
                }
        blanks.append(law[0])
        passive.append(sum(p * REWARDS[i][s] for s, p in law.items()))
        offers.append(sum(p * REWARDS[i][s | (1 << i)] for s, p in law.items()))
    return blanks, passive, offers


def fields(x):
    h0, p0, v0 = stage(x[:4])
    h1, p1, v1 = stage(x[4:8])
    h2, p2, q2 = stage(x[8:] + [0, 0])
    wait2 = [p + h * v for p, h, v in zip(p2, h2, v0)]
    v2 = q2[:2] + wait2[2:]
    f0 = [v0[i] - p0[i] - h0[i] * v1[i] for i in range(4)]
    f1 = [v1[i] - p1[i] - h1[i] * v2[i] for i in range(4)]
    f2 = [q2[i] - wait2[i] for i in range(2)]
    return f0 + f1 + f2, [wait2[i] - q2[i] for i in (2, 3)]


def inverse_jacobian(center):
    # The fixed increment is exact for a multiaffine polynomial.
    value = fields(center)[0]
    rows = [[] for _ in center]
    for j in range(N):
        shifted = center.copy()
        shifted[j] += 1
        shifted_value = fields(shifted)[0]
        for i in range(N):
            rows[i].append(shifted_value[i] - value[i])
    for i, row in enumerate(rows):
        row.extend(Fraction(i == j) for j in range(N))
    for i in range(N):
        pivot = next(j for j in range(i, N) if rows[j][i])
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [a / rows[i][i] for a in rows[i]]
        for j in range(N):
            if i != j:
                coefficient = rows[j][i]
                rows[j] = [a - coefficient * b for a, b in zip(rows[j], rows[i])]
    for i, row in enumerate(rows):
        assert row[:N] == [int(i == j) for j in range(N)]
    return [row[N:] for row in rows]


def main():
    assert all(RADIUS < q < 1 - RADIUS for q in CENTER)
    inverse = inverse_jacobian(CENTER)
    for signs in product((-1, 1), repeat=N):
        point = [q + s * RADIUS for q, s in zip(CENTER, signs)]
        active, quiet = fields(point)
        assert min(quiet) > Fraction(6, 25)
        for i, row in enumerate(inverse):
            correction = sum(a * b for a, b in zip(row, active))
            assert abs(point[i] - correction - CENTER[i]) < RADIUS / 50000
    print("1024 rational vertices passed: image radius < r/50000, both quiet gains > 6/25.")


if __name__ == "__main__":
    main()
