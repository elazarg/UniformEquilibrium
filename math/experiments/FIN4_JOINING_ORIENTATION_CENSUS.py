"""Exact labeled census of inward faces of the nonempty Fin4 quitting cube.

Run from the repository root:
    python3 math/experiments/FIN4_JOINING_ORIENTATION_CENSUS.py

A vertex is a nonempty first-quitter coalition. Each edge tests one owner's
payoff for joining a nonempty rival coalition. The arrows point toward the
strictly preferred endpoint. A tie has no strict outgoing arrow. Each sign
can be set independently at fixed singleton data: the two receipts in a given
recipient row are paired by toggling precisely that recipient, so distinct
comparisons have disjoint cells. Where the passive singleton is fixed the
participating pair receipt is free. Hence a labeled strict (resp. weak) sign
table is one of 2^28 (resp. 3^28) equally *counted* realizable orientations.
No distribution of monetary rewards or equilibrium verdict on residual cells
is implied.

A sure face fixes at least one owner to quit, may fix others to wait, and
leaves the rest free. It certifies a one-date equilibrium with a possible
punishment precisely under the sufficient test that no boundary edge points
outwards. Mixed Nash on the free coordinates then respects every fixed
owner's comparison. At a sole volunteer i, following a blank disperse one
hostile donor j over L subsequent dates, with the other owners deferring.
Upon refusal i earns at most max(0,Z_i(ij))/L in centered units against the
negative passive singleton. All prescribed and deviating trials absorb in
bounded time, restoring arbitrary signed own levels. This argument uses the
hard masks' negative foreign entry in every recipient row. The graph omits
the empty vertex. A vertex with no outgoing arrow is a pure sink. A closed
one-dimensional face necessarily contains a pure sink even with ties.

For strict orientations the last line also counts the additional terminal
fans in the note "A sure opening from directed squares with a common edge".
Each of two or three squares must be a directed cycle around the same
oriented edge and the whole union must have no exit.
The theorem selects a mixed square by comparing its leaves' indifference
probabilities and uses the same sole-volunteer punishment. No fan count
is included in the weak-orientation baseline.

The open-target line counts cyclic terminal hexagons through the three
singletons and three pairs of a specified triple, after removing both
certificates. This line does not add to the certified equilibrium count.
"""

from argparse import ArgumentParser
from collections import defaultdict
from itertools import combinations, product


def cube(n):
    """Edges in binary vertex order, with bit 0 the first named owner."""
    return [(s, s | (1 << i)) for s in range(1, 1 << n)
            for i in range(n) if not s & (1 << i)]


def face_events(n, edges, include_mixed):
    """A face event requires the stated endpoint on each of its boundary edges.

    Each fixed word uses -1 for free, 0 for fixed Wait and 1 for fixed Quit.
    Each boundary pair is (edge index, preferred endpoint index). A tie also
    meets each weak inequality. The missing empty edge requires no comparison.
    """
    events = []
    for fixed in product((-1, 0, 1), repeat=n):
        dimension = fixed.count(-1)
        if 1 not in fixed or dimension == 1 or (dimension and not include_mixed):
            continue
        sure = sum(1 << i for i, bit in enumerate(fixed) if bit == 1)
        wait = sum(1 << i for i, bit in enumerate(fixed) if bit == 0)
        face = {s for s in range(1, 1 << n) if s & sure == sure and not s & wait}
        events.append([(e, int(hi in face)) for e, (lo, hi) in enumerate(edges)
                       if (lo in face) != (hi in face)])
    return events


def count_avoiding(edges, events, include_ties):
    """Count assignments satisfying none of the listed conjunctions.

    Each surviving mask records all conjunctions still possible. Once the
    last boundary edge of one surviving conjunction has been assigned, all
    continuations already have a certificate and can be discarded. This is
    a finite ordered decision diagram with equal-width states merged.
    """
    if any(not event for event in events):
        return 0
    kill = [[0, 0] for _ in edges]
    finished = [0] * len(edges)
    for index, event in enumerate(events):
        bit = 1 << index
        for edge, inward in event:
            kill[edge][1 - inward] |= bit
        finished[max(edge for edge, _ in event)] |= bit
    counter = {(1 << len(events)) - 1: 1}
    for (remove_low, remove_high), done in zip(kill, finished):
        next_counter = defaultdict(int)
        for alive, ways in counter.items():
            low = alive & ~remove_low
            high = alive & ~remove_high
            if not low & done:
                next_counter[low] += ways
            if not high & done:
                next_counter[high] += ways
            if include_ties and not alive & done:
                next_counter[alive] += ways
        counter = next_counter
    return sum(counter.values())


def direct_small(n, edges, signs):
    """Independent brute force via outgoing arrows on vertices, all face sizes."""
    total = sinks = faces = 0
    for preference in product(signs, repeat=len(edges)):
        outgoing = [0] * (1 << n)
        for (lo, hi), sign in zip(edges, preference):
            if sign == 0:
                outgoing[hi] |= lo ^ hi
            elif sign == 1:
                outgoing[lo] |= lo ^ hi
        total += 1
        if any(not mask for mask in outgoing[1:]):
            sinks += 1
            faces += 1
            continue
        for sure in range(1, 1 << n):
            if any(not sure & wait and all(not (outgoing[s] & (sure | wait))
                   for s in range(1, 1 << n) if s & sure == sure and not s & wait)
                   for wait in range(1 << n)):
                faces += 1
                break
    return total, sinks, faces - sinks, total - faces


def sinkless_inclusion_exclusion(n, edges, ties):
    """Independent vertex-subset inclusion-exclusion, at most 2^15 terms.

    If both endpoints of an edge are required sinks it must tie. With just
    one required sink it must point inwards or tie. Other edges are free.
    """
    incident = [0] * (1 << n)
    for e, (lo, hi) in enumerate(edges):
        incident[lo] |= 1 << e
        incident[hi] |= 1 << e
    edge_count = len(edges)
    total = 0
    for vertices in range(1 << ((1 << n) - 1)):
        union = interior = 0
        selected = vertices
        while selected:
            bit = selected & -selected
            mask = incident[bit.bit_length()]
            interior |= mask & union
            union |= mask
            selected ^= bit
        if interior and not ties:
            continue
        free = edge_count - union.bit_count()
        count = (3 if ties else 2) ** free
        if ties:
            count <<= (union ^ interior).bit_count()
        total += -count if vertices.bit_count() % 2 else count
    return total


def census(n, ties):
    edges = cube(n)
    total = (3 if ties else 2) ** len(edges)
    sinkless = count_avoiding(edges, face_events(n, edges, False), ties)
    assert sinkless == sinkless_inclusion_exclusion(n, edges, ties)
    residual = count_avoiding(edges, face_events(n, edges, True), ties)
    result = total, total - sinkless, sinkless - residual, residual
    if n <= 3:
        assert result == direct_small(n, edges, range(3 if ties else 2))
    return result


def fan_events(n, edges):
    """Enumerate complete directed cycles and an inward boundary on their union."""
    lookup = {edge: e for e, edge in enumerate(edges)}
    for lo, hi in edges:
        other = [1 << i for i in range(n) if (1 << i) != (lo ^ hi)]
        for size in (2, 3):
            for leaves in combinations(other, size):
                vertices = {lo, hi, *(lo ^ i for i in leaves), *(hi ^ i for i in leaves)}
                if 0 in vertices:
                    continue
                boundary = [(e, int(head in vertices)) for e, (tail, head) in enumerate(edges)
                            if (tail in vertices) != (head in vertices)]
                for tail, head in ((lo, hi), (hi, lo)):
                    arrows = [(tail, head)]
                    for i in leaves:
                        arrows.extend([(head, head ^ i), (head ^ i, tail ^ i), (tail ^ i, tail)])
                    cycles = [(lookup[tuple(sorted((a, b)))], int(a < b)) for a, b in arrows]
                    yield boundary + cycles


def strict_completions_avoiding(edges, required_events, excluded_events):
    """All strict orientations meeting a required event and no excluded event."""
    def masks(event):
        return sum(1 << e for e, _ in event), sum(sign << e for e, sign in event)

    exclusions = [masks(event) for event in excluded_events]
    orientations = set()
    for event in required_events:
        locked, required = masks(event)
        free = ((1 << len(edges)) - 1) ^ locked
        compatible = [(mask & free, value & free) for mask, value in exclusions
                      if not ((value ^ required) & mask & locked)]
        if any(not mask for mask, _ in compatible):
            continue
        extra = free
        while True:
            if all((extra & mask) != value for mask, value in compatible):
                orientations.add(required | extra)
            if not extra:
                break
            extra = (extra - 1) & free
    return orientations


def hexagon_events(edges, triple):
    """Both directions of the singleton/pair six-cycle, with an inward boundary."""
    a, b, c = (1 << i for i in triple)
    cycle = (a, a | b, b, b | c, c, c | a)
    arcs = set(zip(cycle, cycle[1:] + cycle[:1]))
    for reverse in (False, True):
        event = []
        for e, (lo, hi) in enumerate(edges):
            if (lo in cycle) != (hi in cycle):
                event.append((e, int(hi in cycle)))
            elif lo in cycle:
                assert ((lo, hi) in arcs) != ((hi, lo) in arcs)
                event.append((e, int(((lo, hi) in arcs) != reverse)))
        yield event


def main():
    parser = ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--small-only', action='store_true',
                        help='run the exhaustive independent checks for n=2,3 only')
    args = parser.parse_args()
    print('players orientations total pure_sink closed_face_without_sink residual')
    for n in range(2, 4 if args.small_only else 5):
        strict = census(n, False)
        weak = census(n, True)
        tied = tuple(b - a for a, b in zip(strict, weak))
        for label, counts in [('strict', strict), ('at_least_one_tie', tied),
                              ('including_ties', weak)]:
            assert sum(counts[1:]) == counts[0]
            print(n, label, *counts, flush=True)
        if n == 4:
            edges = cube(n)
            faces = face_events(n, edges, True)
            fan_tests = list(fan_events(n, edges))
            fans = len(strict_completions_avoiding(edges, fan_tests, faces))
            print('4 strict fan_without_closed_face', fans,
                  'residual_after_closed_faces_and_fans', strict[-1] - fans)
            triples = list(combinations(range(n), 3))
            hexagons = [strict_completions_avoiding(edges, hexagon_events(edges, triple),
                                                    faces + fan_tests) for triple in triples]
            fixed = len(hexagons[0])
            combined = len(set.union(*hexagons))
            # Two distinct triples share a singleton. Their strongly connected
            # closed vertex sets would have to be the same terminal component.
            assert all(len(group) == fixed for group in hexagons)
            assert combined == len(triples) * fixed
            print('4 strict OPEN_target_post_fan_hexagon_012', fixed,
                  'OPEN_target_union_over_four_triples', combined)


if __name__ == '__main__':
    main()
