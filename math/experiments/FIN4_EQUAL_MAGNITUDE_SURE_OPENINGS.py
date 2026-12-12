"""Replay the common-magnitude obstruction to sure openings in the joining ledger.

Run python3 math/experiments/FIN4_EQUAL_MAGNITUDE_SURE_OPENINGS.py with a C++17
compiler. A full-mix row with four +/-1 increments imposes exact restrictions
on the other rivals' biases from one half. A multilinear bound on the sure
owner screens additional bias boxes. Every exclusion uses the same physical
table on its word, with absolute increments equal and a common scale.
"""
from itertools import combinations, product
from pathlib import Path
import subprocess
import tempfile

from FIN4_JOINING_TREE_CENSUS import cube, face_events, fan_events, hexagon_events, masks, tree_events
from FIN4_SEVERAL_ADVERSE_CORNERS_CENSUS import pack_events
from FIN4_UNIT_FACE_OWNER_COMPARISON import exact_owner_possible


def row_compatible(signs, biases):
    positives = signs.bit_count()
    if positives in (0, 4):
        return False
    if positives in (1, 3):
        exceptional = signs if positives == 1 else 15 ^ signs
        corner = exceptional.bit_length() - 1
        return all(bias == (1 if corner & (1 << axis) else -1)
                   for axis, bias in enumerate(biases))
    if signs in (5, 10):
        return biases[0] == 0
    if signs in (3, 12):
        return biases[1] == 0
    return 0 in biases  # Checkerboard.


def owner_possible(signs, bias):
    # Coordinates are twice a probability. Include every corner of this box.
    endpoints = {0: (1,), -1: (0, 1), 1: (1, 2)}
    values = []
    for twice in product(*(endpoints[b] for b in bias)):
        total = 0
        for coalition in range(1, 8):
            weight = 1
            for j, probability in enumerate(twice):
                weight *= probability if coalition >> j & 1 else 2 - probability
            total += weight if signs >> (coalition - 1) & 1 else -weight
        values.append(total)
    # A biased hazard is strictly inside its interval. A multi-affine function
    # with all vertex values nonpositive has strictly negative interior value
    # unless it is identically zero; all-zero boxes must be retained.
    return max(values) > 0 or min(values) == max(values) == 0


def face_table():
    biases = list(product((-1, 0, 1), repeat=3))
    owner = [[owner_possible(word, b) for word in range(128)] for b in biases]
    allow = [[sum(1 << k for k, b in enumerate(biases)
                  if row_compatible(signs, tuple(b[i] for i in range(3) if i != row)))
              for signs in range(16)] for row in range(3)]
    rows = []
    for word in range(4096):
        admissible = (1 << 27) - 1
        for i in range(3):
            admissible &= allow[i][(word >> (4*i)) & 15]
        indices = [k for k in range(27) if admissible >> k & 1]
        minority = tuple(i for i in range(3) if ((word >> (4*i)) & 15).bit_count() in (1, 3))
        codes = []
        for v in range(128):
            possible = [k for k in indices if owner[k][v]]
            if any(exact_owner_possible(v, biases[k], minority) for k in possible):
                codes.append('3')
            else:
                codes.append('2' if possible else '1' if indices else '0')
        rows.append(''.join(codes))
    return rows


def main():
    edges = cube(4)
    baseline = [masks(e) for e in face_events(4, edges, True)]
    baseline.extend(masks(e) for e in fan_events(4, edges))
    baseline.extend((m, v) for _, _, _, m, v in tree_events(edges))
    switches = sorted({event for _, event in pack_events(edges, True)})
    hexagons = [masks(e) for tri in combinations(range(4), 3) for e in hexagon_events(edges, tri)]
    lines = [f'{a} {b}' for a, b in edges]
    for events in (baseline, switches, hexagons):
        lines.append(str(len(events)))
        lines.extend(f'{m} {v}' for m, v in events)
    lines.extend(face_table())
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work, 'verify')
        subprocess.run(['g++', '-std=c++17', '-O3', str(Path(__file__).with_suffix('.cpp')),
                        '-o', str(exe)], check=True)
        subprocess.run([str(exe)], input='\n'.join(lines) + '\n', text=True, check=True)


if __name__ == '__main__':
    main()
