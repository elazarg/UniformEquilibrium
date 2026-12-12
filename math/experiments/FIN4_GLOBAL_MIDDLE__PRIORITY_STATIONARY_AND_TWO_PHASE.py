"""Exact bounded stationary and alternating-pair tests for the priority table.

Run python3 math/experiments/FIN4_GLOBAL_MIDDLE__PRIORITY_STATIONARY_AND_TWO_PHASE.py.
The proof, origin bound, and limits of the test are in the priority section of
FIN4_GLOBAL_MIDDLE__A_SIGNED_QUADRATIC_BOUND_ON_AN_UNBOUNDED_W9_FAMILY.md.
"""

from fractions import Fraction
from itertools import combinations, product
from math import lcm, prod

import numpy as np


PLAYERS = tuple(range(4))
CYCLE = (0, 2, 1, 3)
MATE = (1, 0, 3, 2)
GRID = (Fraction(0), Fraction(1, 2), Fraction(1))


def singleton(i, j):
    if i == j:
        return 0
    return 16 if j == MATE[i] else -1


def crossed_factor(i, j):
    k = CYCLE.index(j)
    sign = int(i == CYCLE[(k + 1) % 4]) - int(i == CYCLE[k - 1])
    return Fraction(sign, 1000)


def reward_table():
    rows = []
    for mask in range(16):
        owners = {j for j in PLAYERS if mask & (1 << j)}
        weights = [
            int(j in owners and (j == 2 or MATE[j] not in owners))
            * (1 - sum(crossed_factor(j, k) for k in owners))
            for j in PLAYERS
        ]
        if owners == {0, 1, 2}:
            weights[0] -= 4
        rows.append([sum(singleton(i, j) * weights[j] for j in PLAYERS) for i in PLAYERS])
    return rows


def fields(q, partition, rewards):
    first_phase = []
    other_phase = []
    for i in PLAYERS:
        mate = partition[i] if partition else None
        rivals = [k for k in PLAYERS if k not in (i, mate)]
        wait = quit_now = Fraction(0)
        for actions in product((0, 1), repeat=len(rivals)):
            mask = sum(action << k for k, action in zip(rivals, actions))
            probability = prod(q[k] if action else 1 - q[k] for k, action in zip(rivals, actions))
            wait += probability * rewards[mask][i]
            quit_now += probability * rewards[mask | (1 << i)][i]
        survival = prod(1 - q[k] for k in rivals)
        if partition is None:
            first_phase.append((1 - survival) * quit_now - wait)
        else:
            both = rewards[(1 << i) | (1 << mate)][i]
            solo = singleton(i, mate)
            cycle_survival = (1 - q[mate]) * survival
            first_phase.append(
                (1 - cycle_survival) * both * q[mate]
                - q[mate] * solo - (1 - q[mate]) * wait
            )
            other_phase.append((1 - cycle_survival) * quit_now - wait - survival * q[mate] * solo)
    return first_phase + other_phase


def bernstein_coefficients(partition, rewards):
    values = [fields(q, partition, rewards) for q in product(GRID, repeat=4)]
    tensor = np.array(values, dtype=object).reshape(3, 3, 3, 3, -1)
    for axis in PLAYERS:
        lines = tensor.swapaxes(0, axis)
        lines[1] = (4 * lines[1] - lines[0] - lines[2]) * Fraction(1, 2)
    common = lcm(*(value.denominator for value in tensor.flat))
    return np.array([int(common * value) for value in tensor.flat], dtype=object).reshape(tensor.shape)


def count_boxes(coefficients, support):
    for i in reversed(PLAYERS):
        if i not in support:
            coefficients = np.take(coefficients, 0, axis=i)
    dimension = len(support)
    stack = [(coefficients, 0, (0,) * dimension, (0,) * dimension)]
    count = 0
    while stack:
        box, depth, left, levels = stack.pop()
        count += 1
        if all(16384 * (p + 1) <= (1 << n) for p, n in zip(left, levels)):
            continue
        bounds = box.reshape(-1, box.shape[-1])
        if any(bounds.min(axis=0) > 0) or any(bounds.max(axis=0)[i] < 0 for i in support):
            continue
        if depth >= 192:
            raise AssertionError((support, left, levels))
        axis = depth % dimension
        lo, centre, hi = box.swapaxes(0, axis)
        mid = lo + 2 * centre + hi
        next_levels = levels[:axis] + (levels[axis] + 1,) + levels[axis + 1:]
        for bit, child in (
            (1, (mid, 2 * (centre + hi), 4 * hi)),
            (0, (4 * lo, 2 * (lo + centre), mid)),
        ):
            next_left = left[:axis] + (2 * left[axis] + bit,) + left[axis + 1:]
            stack.append((np.stack(child).swapaxes(0, axis), depth + 1, next_left, next_levels))
    return count


def main():
    rewards = reward_table()
    assert max(abs(x) for row in rewards for x in row) <= 65
    partitions = (None, MATE, (2, 3, 0, 1), (3, 2, 1, 0))
    for partition, expected in zip(partitions, (7817, 5743, 5857, 5793)):
        coefficients = bernstein_coefficients(partition, rewards)
        count = sum(
            count_boxes(coefficients, support)
            for size in (2, 3, 4)
            for support in combinations(PLAYERS, size)
        )
        assert count == expected, (partition, count)
        print(partition if partition else "stationary", count)


if __name__ == "__main__":
    main()
