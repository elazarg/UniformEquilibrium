"""Exact E3 contraction check. Run with Python 3 and no third-party dependencies."""
from fractions import Fraction as F
from math import prod

# Original rewards in order of the four-bit exit mask. Entry zero is unused.
R = [None, (1, 5, 0, 0), (4, 1, 0, 0), (1, 1, 1, 1), (0, 0, 1, 4),
     (1, F(-5, 2), 1, 2), (0, 1, 1, 1), (8, -4, 0, 0), (0, 0, 4, 1),
     (1, 0, 1, 1), (2, 1, 16, 1), (0, 7, 0, 0), (1, 1, 1, 1),
     (0, 0, 0, 4), (0, 0, 17, 0), (-1, -1, -1, -1)]
D = 10**16
rows = ((0, 4401973263933020, 961865992576691, 2864997153922470),
        (5012297143562820, 0, 2549658644796770, 2045575357707460),
        (1422605956592910, 1756275483808200, 4159583931489510, 0),
        (958439550570149, 6869246645592580, 2880548013345690, 415993759179618))
phases = range(4)
players = range(4)
active = [(t, i) for t in phases for i in players if rows[t][i]]
q0 = [F(rows[t][i], D) for t, i in active]
radius = F(1, 10**9)
outer = F(1, 10**5)
perturb = F(1, 10**7)


def check(condition):
    if not condition:
        raise ArithmeticError("Failed certificate")


def hazards(x):
    q = [[F(0)] * 4 for _ in phases]
    for (t, i), v in zip(active, x):
        q[t][i] = v
    return q


def endpoints(q, i, v):
    """Pure Quit and Continue against q with v paid to i on a blank."""
    bit = 1 << i
    quit_value = wait_value = F(0)
    for mask in range(16):
        if mask & bit:
            continue
        p = prod(q[j] if mask & (1 << j) else 1 - q[j] for j in players if j != i)
        quit_value += p * R[mask | bit][i]
        wait_value += p * (R[mask][i] if mask else v)
    return quit_value, wait_value


def system(x):
    q = hazards(x)
    values = x[len(active):]
    equalities, margins = [], []
    for t in phases:
        for i in players:
            v = values[4 * t + i]
            a, b = endpoints(q[t], i, values[4 * ((t+1) % 4) + i])
            equalities.append(v - b)
            (equalities if (t, i) in active else margins).append(v - a)
    return equalities, margins


def inverse(matrix):
    n = len(matrix)
    aug = [list(row) + [F(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for j in range(n):
        k = next(i for i in range(j, n) if aug[i][j])
        aug[j], aug[k] = aug[k], aug[j]
        aug[j] = [v / aug[j][j] for v in aug[j]]
        for i in range(n):
            if i != j:
                aug[i] = [a - aug[i][j]*b for a, b in zip(aug[i], aug[j])]
    check(all(row[:n] == [F(i == j) for j in range(n)] for i, row in enumerate(aug)))
    return [row[n:] for row in aug]


def main():
    q = hazards(q0)
    check(all(F(4, 100) < p-outer and p+outer < F(7, 10) for p in q0))
    check(all(prod(1-q[t][j]+outer for t in phases for j in players
                   if j != i and (t, j) in active) < F(1, 10) for i in players))
    values = []
    for t in phases:
        for i in players:
            v = F(0)
            for u in range(t+3, t-1, -1):
                a, b = endpoints(q[u % 4], i, v)
                p = q[u % 4][i]
                v = p*a + (1-p)*b
            survival = prod(1-p for p in q0)
            values.append(F(round(D*v/(1-survival)), D))
    check(all(abs(v) + outer < 18 for v in values))
    center = q0 + values
    residual, margins = system(center)
    n = len(center)
    check(n == len(residual) == 29 and len(margins) == 3)
    columns = []
    for j in range(n):
        shifted = center.copy()
        shifted[j] += 1
        b, _ = system(shifted)
        columns.append([v-u for v, u in zip(b, residual)])
    inv = inverse(list(zip(*columns)))
    bound = max(sum(map(abs, row)) for row in inv)
    error = max(map(abs, residual))
    print("Center values over 10^16", [int(D*v) for v in values])
    print("Inverse norm ceiling", 1 + bound // 1)
    print("Residual upper bound times 10^16", 1 + error*D // 1)
    print("Quiet margin lower bounds times 10000", [v*10000 // 1 for v in margins])
    check(1152*radius*bound < F(1, 2))
    check(bound*error < radius/2)
    check(min(margins) > F(59, 100) + 109*outer + perturb)
    check(bound < 35 and error < F(69, D))
    check(bound*(1152*outer + 6*perturb) < F(1, 2))
    check(bound*(error + perturb) < outer/2)
    print("PASS")


if __name__ == "__main__":
    main()
