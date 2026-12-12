"""Strict words met by a zero-correction free-row arc at printed singleton matrices.

Run python3 math/experiments/FIN4_FREE_ROW_ARC_WORDS.py. One pivot is selected
per matrix, so these are intersection counts, not a census of all free-row
constructions. No whole-word coverage or chart volume is implied.
"""

from fractions import Fraction
from itertools import chain, combinations

from FIN4_JOINING_ORIENTATION_CENSUS import cube, face_events, fan_events, hexagon_events
from FIN4_JOINING_TREE_CENSUS import masks, tree_events
from FIN4_SINGLETON_SIGN_CLASSES import EDGES, WITNESSES, det


def regular_outsider(matrix):
    """Find first positive inverse column whose quotient needs no correction."""
    for outsider in range(4):
        children = [i for i in range(4) if i != outsider]
        minor = det([[matrix[i][j] for j in children] for i in children])
        if minor == 0:
            continue
        direction = []
        for column in children:
            replaced = [[-matrix[i][outsider] if j == column else matrix[i][j]
                         for j in children] for i in children]
            direction.append(Fraction(det(replaced), minor))
        if min(direction) <= 0:
            continue
        if sum(matrix[outsider][i] * x for i, x in zip(children, direction)) <= 0:
            continue
        determinant = Fraction(-minor)
        for i, x in zip(children, direction):
            determinant *= x / matrix[i][outsider]
        if determinant < 0 or determinant > Fraction(1, 4):
            return outsider
    raise ValueError("No regular zero-correction pivot at this printed matrix")


def locked_edges(matrix, outsider, edges):
    locked = required = 0
    for edge, (lo, hi) in enumerate(edges):
        child = (lo ^ hi).bit_length() - 1
        if child == outsider:
            continue
        if lo.bit_count() == 1:
            sign = -matrix[child][lo.bit_length() - 1]
        elif lo.bit_count() == 2 and not (lo & (1 << outsider)):
            sign = -matrix[child][outsider]
        else:
            continue
        assert sign != 0
        locked |= 1 << edge
        if sign > 0:
            required |= 1 << edge
    assert locked.bit_count() == 12
    return locked, required


def main():
    edges = cube(4)
    prior = [masks(e) for e in chain(face_events(4, edges, True), fan_events(4, edges))]
    prior.extend((mask, value) for _, _, _, mask, value in tree_events(edges))
    hexagons = [masks(e) for triple in combinations(range(4), 3)
                for e in hexagon_events(edges, triple)]
    print("W outsider residual_words of_which_terminal_hexagons")
    for label, entries in enumerate(WITNESSES, 1):
        matrix = [[0] * 4 for _ in range(4)]
        for (i, j), value in zip(EDGES, entries):
            matrix[i][j] = value
        outsider = regular_outsider(matrix)
        locked, required = locked_edges(matrix, outsider, edges)
        free = ((1 << len(edges)) - 1) ^ locked
        compatible = [(mask & free, value & free) for mask, value in prior
                      if (value ^ required) & mask & locked == 0]
        compatible_hex = [(mask & free, value & free) for mask, value in hexagons
                          if (value ^ required) & mask & locked == 0]
        total = inside_hex = 0
        bits = free
        while True:
            if all((bits & mask) != value for mask, value in compatible):
                total += 1
                inside_hex += any((bits & mask) == value for mask, value in compatible_hex)
            if bits == 0:
                break
            bits = (bits - 1) & free
        print(label, outsider, total, inside_hex)


if __name__ == "__main__":
    main()
