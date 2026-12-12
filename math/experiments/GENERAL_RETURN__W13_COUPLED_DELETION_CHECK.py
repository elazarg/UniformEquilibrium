"""Run python3 math/experiments/GENERAL_RETURN__W13_COUPLED_DELETION_CHECK.py.

Exact arithmetic for the three finite tables in GENERAL_RETURN__COUPLED_DELETION_VALUES_AT_A_POSITIVE_OPENING.
The cube certificate excludes sure openings on the latter two tables at own singleton levels one.
"""

from fractions import Fraction
from itertools import permutations, product
from math import prod

from FIN4_JOINING_TREE_CENSUS import cube, face_events, fan_events, masks, tree_events
from FIN4_SEVERAL_ADVERSE_CORNERS_CENSUS import pack_events


def matrix(rows):
    return [[Fraction(0), *map(Fraction, row.split())] for row in rows]


FIRST = matrix([
    '0 -1 -.125 -1 -.96 -8 -4 2 -.96 -2.25 -.125 -1.75 1 -2.25 -4',
    '-1 0 -4 2 -1.125 -1.04 -.125 -1 -2.25 -.96 -10 -1.75 -8 1 -4',
    '-2 1 -.25 0 -1.02 -1.02 -1.02 1 9 9 -3 -.00001 1 1 1',
    '1 1 9 -1 -3 -3 -3 0 -.96 -.96 -.96 -.00001 .98 .98 .98',
])
SECOND = matrix([
    '0 -1 -.125 -1 -1.04 -2.25 -10 2 -1.04 -1.125 -4 -1.75 1 -2.25 -.125',
    '-1 0 -10 2 -8 -1.04 -.125 -1 -2.25 -.96 -10 -1.75 -1.125 1 -.125',
    '-2 1 -.25 0 -.96 -.96 -.96 1 9 -.25 -.25 -.00001 .98 .98 1',
    '1 1 -3 -1 -.25 3 9 0 -.96 -.96 -.96 -.00001 .98 1 1',
])


PROTECTED = matrix([
    '0 -1 0 -1 0 -8 -4 2 0 -2.25 -15 -1.75 0 -1.125 1',
    '-1 0 0 2 -1.125 0 -1.04 -1 -1.125 0 -15 -1.75 -2.25 -.001 1',
    '-2 1 -12 0 0 0 -1.02 1 -12 3 9 0 0 0 1',
    '1 1 3 -1 -3 -.25 -.25 0 0 0 -1.02 0 0 0 1',
])


def check_word(rows, edges, events):
    word = 0
    for bit, (low, high) in enumerate(edges):
        i = (low ^ high).bit_length() - 1
        assert rows[i][high] != rows[i][low]
        word += (rows[i][high] > rows[i][low]) << bit
    assert all(word & mask != value for mask, value in events)
    return word


def product_tests(rows, odds):
    premiums, passives, jac = [], [], []
    for i, row in enumerate(rows):
        sets = [s for s in range(1, 16) if not s & (1 << i)]
        def weight(s):
            return prod(z for k, z in enumerate(odds) if s & (1 << k))
        premiums.append(sum(weight(s) * row[s | (1 << i)] for s in sets))
        passives.append(sum(weight(s) * row[s] for s in sets))
        jac.append([
            sum(weight(s ^ (1 << k)) * (row[s | (1 << i)] - row[s])
                for s in sets if s & (1 << k))
            for k in range(4)
        ])
    determinant = 0
    for p in permutations(range(4)):
        inversions = sum(p[i] > p[j] for i in range(4) for j in range(i + 1, 4))
        determinant += (-1)**inversions * prod(jac[i][p[i]] for i in range(4))
    return premiums, passives, determinant


def check_sure_face(rows, h):
    rivals = [i for i in range(4) if i != h]
    row = rows[h]
    passive_floor = min([-1] + [row[s] for s in range(1, 16) if not s & (1 << h)])
    quit_floor = min(row[s] for s in range(1, 16) if s & (1 << h))
    floor = max(passive_floor, quit_floor)
    nodes, max_depth = 0, 0
    for status in product((0, 1, 2), repeat=3):
        free = [i for i, v in zip(rivals, status) if v == 2]
        fixed = (1 << h) + sum(1 << i for i, v in zip(rivals, status) if v == 1)
        corners = [[] for _ in range(4)]
        for mask in range(1 << len(free)):
            coalition = fixed + sum(1 << i for j, i in enumerate(free) if mask & (1 << j))
            for i in range(4):
                s = coalition & ~(1 << i)
                wait = rows[i][s] if s or i != h else floor
                corners[i].append(rows[i][s | (1 << i)] - wait)
        stack = [(corners, 0)]
        while stack:
            values, depth = stack.pop()
            nodes += 1
            max_depth = max(max_depth, depth)
            if max(values[h]) < 0:
                continue
            if any((v != 0 and max(values[i]) < 0) or (v != 1 and min(values[i]) > 0)
                   for i, v in zip(rivals, status)):
                continue
            assert free and depth < 60, (h, status, depth)
            bit = 1 << (depth % len(free))
            for side in (0, 1):
                child = [[2 * a if bool(vertex & bit) == bool(side) else a + coeff[vertex ^ bit]
                          for vertex, a in enumerate(coeff)] for coeff in values]
                stack.append((child, depth + 1))
    return nodes, max_depth


def main():
    edges = cube(4)
    events = [masks(e) for e in face_events(4, edges, True)]
    events.extend(masks(e) for e in fan_events(4, edges))
    events.extend((m, v) for _, _, _, m, v in tree_events(edges))
    events.extend(e for _, e in pack_events(edges, True))
    # Positive rival masks of each entrant in the four-price switch.
    positive_masks = [{4, 10, 12, 14}, {8, 9, 12}, {1, 2, 8}, {1, 2, 4, 5, 6}]
    switch_word = sum(1 << e for e, (s, t) in enumerate(edges)
                      if s in positive_masks[(s ^ t).bit_length() - 1])
    assert switch_word == 187585846
    assert all(switch_word & mask != value for mask, value in events)
    w14_word = 196017634
    assert all(w14_word & mask != value for mask, value in events)
    desired = {(2, 0), (3, 1), (2, 3), (3, 2), (0, 2), (1, 3)}
    for e, (s, t) in enumerate(edges):
        if s.bit_count() == 1:
            assert bool(w14_word >> e & 1) == (((t ^ s).bit_length()-1, s.bit_length()-1) in desired)
        if s == 12:
            assert w14_word >> e & 1
    for rows in (FIRST, SECOND, PROTECTED):
        word = check_word(rows, edges, events)
        small = Fraction(1, 1000)
        q, p, _ = product_tests(rows, (small, small, Fraction(11, 10), Fraction(11, 10)))
        assert min(q[2:]) > 0 and max(q[:2]) < 0 and -p[0]-p[1] > 1
        assert all(max(0, q[i]) - p[i] < max(rows[i][s] for s in range(16) if not s & (1 << i))
                   for i in range(4))
        q, _, det = product_tests(rows, (100,) * 4 if rows is PROTECTED else (small, small, 4, 4))
        assert min(q) > 0 and det > 0
        assert any(rows[i][15] > rows[i][15 ^ (1 << i)] for i in range(4))
        print(word, 'full-support determinant', det)
    for rows in (SECOND, PROTECTED):
        print('sure exclusion (nodes, maximum depth)', [check_sure_face(rows, h) for h in range(4)])


if __name__ == '__main__':
    main()


def role_census():
    from itertools import permutations
    from FIN4_SINGLETON_SIGN_CLASSES import EDGES, WITNESSES
    columns = ['02', '02', '02', '123', '2', '2', '02', '2', '0123', '023', '013',
               '013', '13', '01', '12', '2', '12', '2', '2', '12', '2']
    one_sided, two_sided = [], []
    for label, (singleton, forced) in enumerate(zip(WITNESSES, columns), 1):
        g = dict(zip(EDGES, singleton))
        one, two = [], []
        for a, b, h, k in permutations(range(4)):
            if str(h) not in forced or max(g[a,b], g[b,a], g[h,k]) >= 0:
                continue
            if g[a,h] < 0 < g[a,k]:
                if g[b,k] > 0:
                    one.append((a,b,h,k))
                elif g[b,h] > 0:
                    two.append((a,b,h,k))
        if one:
            one_sided.append(label)
        if two:
            two_sided.append(label)
    assert one_sided == [*range(1,9), *range(10,14), *range(15,22)]
    assert two_sided == [4,9,10,11,13]
    print('one-sided labels', one_sided, 'two-sided labels', two_sided)


if __name__ == '__main__':
    role_census()
