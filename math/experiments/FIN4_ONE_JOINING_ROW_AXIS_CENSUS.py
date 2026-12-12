"""Run python3 math/experiments/FIN4_ONE_JOINING_ROW_AXIS_CENSUS.py at the repo root."""
from functools import cache
from itertools import combinations, product

from FIN4_TWO_FREE_CORE_SURFACE_WORDS import (
    cube, face_events, fan_events, masks, pack_events, tree_events,
)
from FIN4_SINGLETON_SIGN_CLASSES import EDGES, WITNESSES


def main():
    edges = cube(4)
    baseline = [masks(event) for event in face_events(4, edges, True)]
    baseline.extend(masks(event) for event in fan_events(4, edges))
    baseline.extend((m, v) for _, _, _, m, v in tree_events(edges))
    baseline.extend(event for _, event in pack_events(edges, True))
    half = 14
    size = 1 << half
    full = (1 << size) - 1
    low_mask = size - 1
    positive = [(full // ((1 << (1 << j)) + 1)) << (1 << j) for j in range(half)]

    @cache
    def low_assignments(mask, bits):
        values = full
        for j in range(half):
            if mask & (1 << j):
                values &= positive[j] if bits & (1 << j) else full ^ positive[j]
        return values

    residual = [full] * size
    for mask, bits in baseline:
        fixed, high = mask >> half, bits >> half
        free = low_mask ^ fixed
        remaining = full ^ low_assignments(mask & low_mask, bits & low_mask)
        assignment = free
        while True:
            residual[high | assignment] &= remaining
            if not assignment:
                break
            assignment = (assignment-1) & free

    # A row has three positive singleton joins and a rival who strictly gains
    # at every one of the four corners containing that owner.
    tests = []
    for h in range(4):
        choices = []
        for j in range(4):
            if j == h:
                continue
            m = sum(1 << slot for slot, (lo, hi) in enumerate(edges)
                    if ((hi ^ lo) == 1 << h and lo.bit_count() == 1)
                    or ((hi ^ lo) == 1 << j and lo & (1 << h)))
            assert m.bit_count() == 7
            choices.append((m >> half, low_assignments(m & low_mask, m & low_mask)))
        tests.append(choices)
    counts = [0] * 5
    for high, words in enumerate(residual):
        # State k contains assignments having k eligible owners so far.
        distribution = [words, 0, 0, 0, 0]
        for h, choices in enumerate(tests):
            eligible = 0
            for req, local in choices:
                if high & req == req:
                    eligible |= local
            for k in reversed(range(h+1)):
                moving = distribution[k] & eligible
                distribution[k] ^= moving
                distribution[k+1] |= moving
        for k, group in enumerate(distribution):
            counts[k] += group.bit_count()
    assert counts == [49962652, 5410860, 159624, 1152, 0]
    assert sum(counts) == 55534288
    print("Residual words with exactly 0, 1, 2, 3, 4 eligible owners:", counts)
    print("At least one eligible owner:", sum(counts[1:]))
    print("Each fixed owner:", sum(k*n for k, n in enumerate(counts)) // 4)

    # The principal sharper test uses only positive singleton comparisons of
    # the recipient. The sign word still has to allow increases in those slots.
    singletons = {(h, j): edges.index((1 << j, (1 << h) | (1 << j)))
                  for h, j in EDGES}
    all_faces = {(h, j): sum(1 << slot for slot, (lo, hi) in enumerate(edges)
                             if (hi ^ lo) == 1 << j and lo & (1 << h))
                 for h, j in EDGES}
    @cache
    def selected_rows(marked_rows, protected, unique_invader=False):
        clauses = []
        for h, donors in marked_rows:
            marked = sum(1 << singletons[h, j] for j in donors)
            negative = 0
            if unique_invader:
                f, = donors
                negative = sum(1 << singletons[j, f] for j in range(4) if j not in (h, f))
            if protected:
                clauses.extend((marked | all_faces[h, j], negative)
                               for j in range(4) if j != h)
            else:
                clauses.append((marked, negative))
        by_upper_bits = [((positive | negative) >> half, positive >> half,
                          low_assignments((positive | negative) & low_mask, positive & low_mask))
                         for positive, negative in clauses if not positive & negative]
        total = 0
        for high, words in enumerate(residual):
            eligible = 0
            for mask, required, local in by_upper_bits:
                if high & mask == required:
                    eligible |= local
            total += (words & eligible).bit_count()
        return total

    print("W, sole-favorite rows, protected and local-cap unions (all / sole-favorite),")
    print("then sole-favorite unique-invader intervals (protected / local)")
    for column, values in enumerate(WITNESSES, 1):
        singleton = dict(zip(EDGES, values))
        marked = tuple((h, tuple(j for j in range(4) if j != h and singleton[h,j] > 0))
                       for h in range(4))
        assert all(donors for _, donors in marked)
        one = tuple(row for row in marked if len(row[1]) == 1)
        print(column, len(one), selected_rows(marked, True), selected_rows(one, True),
              selected_rows(marked, False), selected_rows(one, False),
              selected_rows(one, True, True), selected_rows(one, False, True))

    players = tuple(range(4))
    mate = (1, 0, 3, 2)
    pairs = [tuple(combinations((j for j in players if j != i), 2)) for i in players]
    marks_count = [0] * 7
    for marks in product(*pairs):
        reciprocal = marks[2] == marks[3] == (0, 1)
        recruited = (marks[1] == (0, 2) and marks[0] != (1, 2) and marks[2] != (0, 1)
                     or marks[0] == (1, 3) and marks[1] != (0, 3) and marks[3] != (0, 1))
        small = False
        for i in players:
            k, l = (u for u in players if u not in (i, mate[i]))
            if (marks[i] == (k, l) and marks[k] != tuple(sorted((i, l)))
                    and marks[l] != tuple(sorted((i, k)))):
                small = True
        alternating_pairs = all(mate[i] in marks[i] for i in players)
        solo_and_pair = (0, 1) in marks[2:]
        double_volunteer = marks[0] == marks[1] == (2, 3) and (0, 1) not in marks[2:]
        choices = (reciprocal, recruited, small, alternating_pairs, solo_and_pair, double_volunteer)
        for i, passes in enumerate((*choices, any(choices))):
            marks_count[i] += passes
    assert marks_count == [9, 20, 33, 16, 45, 4, 75]
    print("Calibrated 1639724 pair-mark families and their union:", marks_count)


if __name__ == '__main__':
    main()
