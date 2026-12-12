"""Run python3 math/experiments/FIN4_CYCLIC_CHILD_DATE_WORDS.py at the root."""

from itertools import permutations

from FIN4_TWO_FREE_CORE_SURFACE_WORDS import (
    EDGES, WITNESSES, cube, face_events, fan_events, masks, pack_events,
    residual_count, tree_events,
)


def main():
    edges = cube(4)
    baseline = [masks(event) for event in face_events(4, edges, True)]
    baseline += [masks(event) for event in fan_events(4, edges)]
    baseline += [(mask, value) for _, _, _, mask, value in tree_events(edges)]
    baseline += [event for _, event in pack_events(edges, True)]
    hits = []
    for column, entries in enumerate(WITNESSES, 1):
        singleton = dict(zip(EDGES, entries))
        for outsider, *children in permutations(range(4)):
            if children[0] != min(children):
                continue
            if not all(singleton[i, outsider] < 0
                       and singleton[i, children[(t + 1) % 3]] < 0
                       and singleton[i, children[t - 1]] > 0
                       for t, i in enumerate(children)):
                continue
            required = {}
            for t, i in enumerate(children):
                for donor, positive in ((outsider, 1), (children[t - 1], 0)):
                    lo = 1 << donor
                    required[edges.index((lo, lo | 1 << i))] = positive
            count = residual_count(edges, required, baseline)
            hits.append((column, outsider, tuple(children), count))
            print(column, outsider, children, sorted(required.items()), count)
    assert hits == [(1, 0, (1, 2, 3), 626355), (15, 1, (0, 2, 3), 626355)]


if __name__ == '__main__':
    main()
