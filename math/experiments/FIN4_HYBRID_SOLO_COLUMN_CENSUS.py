"""Count the hybrid degree-or-solo criterion. Run with python3 from the root."""

from pathlib import Path
import subprocess
import tempfile

from FIN4_JOINING_RAY_DEGREE_CENSUS import classify
from FIN4_JOINING_TREE_CENSUS import cube, face_events, fan_events, masks, tree_events
from FIN4_SEVERAL_ADVERSE_CORNERS_CENSUS import pack_events
from FIN4_SINGLETON_SIGN_CLASSES import EDGES, WITNESSES


def residual_histogram(baseline, slots, classes):
    data = [str(len(baseline))]
    data.extend(f'{m} {v}' for m, v in baseline)
    data.extend(map(str, slots))
    data.extend(map(str, classes))
    source = Path(__file__).with_name('FIN4_JOINING_RAY_DEGREE_CENSUS.cpp')
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / 'census'
        subprocess.run(['g++', '-O3', '-std=c++17', str(source), '-o', str(exe)], check=True)
        run = subprocess.run([str(exe)], input='\n'.join(data), text=True,
                             capture_output=True, check=True)
    counts, histogram = run.stdout.splitlines()[:4], run.stdout.splitlines()[4:]
    assert list(map(int, counts)) == [0, 28027422, 5856324, 21650542]
    assert len(histogram) == 4096
    return list(map(int, histogram))


def first_example(direction, slots, baseline):
    locked = sum(1 << e for e in slots)
    bits = sum(((direction >> k) & 1) << e for k, e in enumerate(slots))
    free = ((1 << 28) - 1) ^ locked
    excluded = [(m & free, v & free) for m, v in baseline if not (v ^ bits) & m & locked]
    sub = 0
    while True:
        if not any(sub & m == v for m, v in excluded):
            return sub | bits
        if sub == free:
            raise AssertionError('mask with positive residual count has no example')
        sub = (sub - free) & free


def main():
    edges = cube(4)
    lookup = {edge: i for i, edge in enumerate(edges)}
    slots = [lookup[1 << j, (1 << i) | (1 << j)] for i, j in EDGES]
    classes = [classify(pattern) for pattern in range(4096)]
    baseline = [masks(e) for e in face_events(4, edges, True)]
    baseline.extend(masks(e) for e in fan_events(4, edges))
    baseline.extend((m, v) for _, _, _, m, v in tree_events(edges))
    baseline.extend(e for _, e in pack_events(edges, True))
    histogram = residual_histogram(baseline, slots, classes)
    row_masks = [sum(1 << k for k, (i, _) in enumerate(EDGES) if S & (1 << i))
                 for S in range(1, 16)]
    print('W  old masks/words  enlarged masks/words  added words  example  >=3 rows words')
    common = set(range(4096))
    old_common = set(range(4096))
    word_197577 = sum(((197577 >> e) & 1) << k for k, e in enumerate(slots))
    word_columns, old_word_columns = [], []
    for column, entries in enumerate(WITNESSES, 1):
        low = sum(1 << k for k, g in enumerate(entries) if g < 0)
        old = new = old_words = new_words = triple_words = 0
        example = None
        for direction, number in enumerate(histogram):
            values = [classes[(direction & m) | (low & ~m)] for m in row_masks]
            if all(v in (1, 2) for v in values):
                old += 1
                old_words += number
                if direction == word_197577:
                    old_word_columns.append(column)
            else:
                old_common.discard(direction)
            if all(v in (0, 1, 2) for v in values):
                new += 1
                new_words += number
                if example is None and 0 in values and number:
                    example = first_example(direction, slots, baseline)
                if direction == word_197577:
                    word_columns.append(column)
            else:
                common.discard(direction)
            if all(v != 3 for S, v in enumerate(values, 1) if S.bit_count() >= 3):
                triple_words += number
        assert example is not None and new_words >= old_words
        print(column, old, old_words, new, new_words, new_words-old_words,
              example, triple_words)
    assert word_columns == list(range(1, 22)) and old_word_columns == list(range(9, 15))
    print('Common printed-column masks and residual words, old and enlarged:',
          len(old_common), sum(histogram[d] for d in old_common),
          len(common), sum(histogram[d] for d in common))
    print('Residual words sharing the 197577 singleton increment mask:', histogram[word_197577])
    direction = sum(((61845494 >> e) & 1) << k for k, e in enumerate(slots))
    low = sum(1 << k for k, g in enumerate(WITNESSES[13]) if g < 0)
    class_list = [classes[(direction & m) | (low & ~m)] for m in row_masks]
    assert class_list == [0, 0, 0] + [1] * 12
    print('W14, word 61845494, subset classes:', class_list)


if __name__ == '__main__':
    main()
