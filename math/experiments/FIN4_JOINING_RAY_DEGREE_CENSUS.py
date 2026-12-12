"""Run python3 math/experiments/FIN4_JOINING_RAY_DEGREE_CENSUS.py (requires g++).

Classify joining-singleton patterns by universal R0 and intersect these
classes with the complete existing whole-word census and three-ratio words.
"""

from collections import Counter
from itertools import combinations
from pathlib import Path
import subprocess
import tempfile

from FIN4_JOINING_TREE_CENSUS import cube, face_events, fan_events, masks, tree_events
from FIN4_SEVERAL_ADVERSE_CORNERS_CENSUS import pack_events
from FIN4_SINGLE_ADVERSE_THREE_RATIOS import residual_orders
from FIN4_SINGLETON_SIGN_CLASSES import EDGES, WITNESSES


def classify(pattern):
    positive = {(i, j) for slot, (i, j) in enumerate(EDGES) if pattern & (1 << slot)}
    if any(not any((i, j) in positive for i in range(4)) for j in range(4)):
        return 0
    if any(all((i, j) in positive for j in range(4) if i != j) for i in range(4)):
        return 1
    for size in (3, 4):
        for members in combinations(range(4), size):
            active_mixed = all(len({(i, j) in positive for j in members if j != i}) == 2
                               for i in members)
            omitted_can_wait = all(any((i, j) not in positive for j in members)
                                   for i in range(4) if i not in members)
            if active_mixed and omitted_can_wait:
                return 3
    return 2


def main():
    edges = cube(4)
    lookup = {edge: i for i, edge in enumerate(edges)}
    slots = [lookup[1 << j, (1 << i) | (1 << j)] for i, j in EDGES]
    classes = [classify(pattern) for pattern in range(4096)]
    print('singleton masks [sink, positive row, remaining universal R0, possible singularity]')
    print([classes.count(i) for i in range(4)])

    baseline = [masks(event) for event in face_events(4, edges, True)]
    baseline.extend(masks(event) for event in fan_events(4, edges))
    baseline.extend((m, v) for _, _, _, m, v in tree_events(edges))
    baseline.extend(event for _, event in pack_events(edges, True))
    data = [str(len(baseline))]
    data.extend(f'{mask} {bits}' for mask, bits in baseline)
    data.extend(map(str, slots))
    data.extend(map(str, classes))
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / 'census'
        subprocess.run(['g++', '-O3', '-std=c++17', str(Path(__file__).with_suffix('.cpp')),
                        '-o', str(exe)], check=True)
        run = subprocess.run([str(exe)], input='\n'.join(data), text=True,
                             capture_output=True, check=True)
    data = list(map(int, run.stdout.split()))
    counts, histogram = data[:4], data[4:]
    assert len(histogram) == 4096 and sum(histogram) == sum(counts)
    assert counts == [0, 28027422, 5856324, 21650542]
    print('residual strict words', counts)
    _, _, three_ratios = residual_orders(edges)
    restricted = Counter(classes[sum(((w >> edge) & 1) << k for k, edge in enumerate(slots))]
                         for w in three_ratios)
    assert restricted == {1: 62592, 2: 1152, 3: 16128}
    print('three-ratio words', [restricted[i] for i in range(4)])

    selectors = [sum(1 << slot for slot, (i, _) in enumerate(EDGES) if active & (1 << i))
                 for active in range(1, 16)]
    print('W, masks and residual words allowing all nonempty high-row subsets,'
          ' residual allowing all subsets of three or four')
    for column, entries in enumerate(WITNESSES, 1):
        low = sum(1 << slot for slot, value in enumerate(entries) if value < 0)
        all_masks = all_words = max_three = 0
        for direction, number in enumerate(histogram):
            valid = [classes[(direction & selected) | (low & ~selected)] in (1, 2)
                     for selected in selectors]
            if all(valid):
                all_masks += 1
                all_words += number
            if all(v for selected, v in zip(selectors, valid) if selected.bit_count() >= 9):
                max_three += number
        print(column, all_masks, all_words, max_three)


if __name__ == '__main__':
    main()
