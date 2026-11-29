"""Exact exclusion of full stationary indifference for the W21 six-price table.

Run with Python 3.10 or later. All computations use standard-library rationals
or arbitrary-precision integers. The notebook specifies the game and proves
the separately handled faces.
"""

from fractions import Fraction
from itertools import product
from math import lcm, prod


G = (
    (0, -8, 8, 3),
    (-5, 0, -1, 4),
    (9, 9, 0, -1),
    (-4, 1, 5, 0),
)
SCALE = (Fraction(1, 64), 1, Fraction(1, 64), 1)
OWNERS = range(4)
COUNTS = tuple(product(range(3), repeat=4))
INDEX = {c: i for i, c in enumerate(COUNTS)}


def determinant(matrix):
    if not matrix:
        return 1
    return sum(
        (-1) ** j * value * determinant([row[:j] + row[j + 1:] for row in matrix[1:]])
        for j, value in enumerate(matrix[0])
    )


def inverse(matrix):
    det = determinant(matrix)
    return [
        [
            Fraction((-1) ** (i + j) * determinant([
                [matrix[a][b] for b in OWNERS if b != i] for a in OWNERS if a != j
            ]), det)
            for j in OWNERS
        ]
        for i in OWNERS
    ]


def coefficient_rows():
    reward = [[0] * 16 for _ in OWNERS]
    for i, row in enumerate(G):
        for j, value in enumerate(row):
            reward[i][1 << j] = value
    # Four coalition masks, written in binary with b,a,v,u from left to right.
    reward[0][0b1010] = 33
    reward[0][0b1111] = 10000
    reward[1][0b1111] = 6880000
    reward[2][0b0111] = 8800
    reward[2][0b1011] = 17400
    reward[3][0b1111] = 1756000

    fields = [[0] * len(COUNTS) for _ in OWNERS]
    # Enumerate two labeled independent coin tosses per player.
    for first, second in product(range(16), repeat=2):
        counts = tuple(((first >> j) & 1) + ((second >> j) & 1) for j in OWNERS)
        # 16 / product_j binom(2, counts[j]) times the odds-change factor.
        weight = prod(SCALE[j] ** c * (1 if c == 1 else 2) for j, c in enumerate(counts))
        for i in OWNERS:
            rivals = first & ~(1 << i)
            quit_value = reward[i][rivals | (1 << i)] if second & ~(1 << i) else 0
            fields[i][INDEX[counts]] += weight * (reward[i][rivals] - quit_value)

    linear_inverse = inverse([[G[i][j] * SCALE[j] for j in OWNERS] for i in OWNERS])
    combinations = [
        [sum(row[i] * fields[i][k] for i in OWNERS) for k in range(len(COUNTS))]
        for row in linear_inverse
    ]
    rows = fields + combinations + [list(map(sum, zip(*combinations)))]
    denominator = lcm(*(Fraction(value).denominator for row in rows for value in row))
    return [[int(value * denominator) for value in row] for row in rows]


def split_row(row, axis):
    """de Casteljau subdivision at one half, with both results multiplied by 4."""
    stride = 3 ** (3 - axis)
    left = [0] * len(row)
    right = [0] * len(row)
    for start in range(0, len(row), 3 * stride):
        for j in range(start, start + stride):
            a, b, c = row[j], row[j + stride], row[j + 2 * stride]
            middle = a + 2 * b + c
            left[j], left[j + stride], left[j + 2 * stride] = 4 * a, 2 * (a + b), middle
            right[j], right[j + stride], right[j + 2 * stride] = middle, 2 * (b + c), 4 * c
    return left, right


def certify():
    stack = [(coefficient_rows(), 0, True)]
    visited = 0
    max_depth = 0
    while stack:
        rows, depth, at_origin = stack.pop()
        visited += 1
        max_depth = max(depth, max_depth)
        if any(min(row) > 0 or max(row) < 0 for row in rows):
            continue
        if at_origin and rows[-1][0] == 0 and min(rows[-1][1:]) > 0:
            continue
        if depth >= 40:
            raise ArithmeticError("Uncertified box at depth 40")
        left, right = zip(*(split_row(row, depth % 4) for row in rows))
        stack.extend(((right, depth + 1, False), (left, depth + 1, at_origin)))
    if (visited, max_depth) != (20117, 39):
        raise ArithmeticError("Unexpected certificate size")
    print(f"Certified all {visited} boxes, maximum depth {max_depth}.")


if __name__ == "__main__":
    certify()
