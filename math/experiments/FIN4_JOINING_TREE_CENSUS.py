"""Count new strict joining words from protected trees of directed squares.

Run python3 math/experiments/FIN4_JOINING_TREE_CENSUS.py from the repository
root. Counts use the positional order and legacy events of the joining census.
This computes combinatorial chamber counts, independently of singleton data.
"""

from collections import Counter
from itertools import combinations, permutations

from FIN4_JOINING_ORIENTATION_CENSUS import cube, face_events, fan_events, hexagon_events


def tree_events(edges):
    """List non-star induced trees; stars already satisfy the legacy tests."""
    for pivot in (1, 2, 4, 8):
        possible = [v for v in range(1, 16) if not (v & pivot)]
        for n in range(4, 8):
            for vertices in combinations(possible, n):
                vertex_set = set(vertices)
                neighbors = {v: [w for w in vertices if (v ^ w).bit_count() == 1]
                             for v in vertices}
                if sum(map(len, neighbors.values())) != 2 * (n - 1):
                    continue
                if max(map(len, neighbors.values())) == n - 1:
                    continue
                seen = {vertices[0]}
                for _ in range(n):
                    seen |= {w for v in seen for w in neighbors[v]}
                if len(seen) < n:
                    continue
                for polarity in (0, 1):
                    quit_at = {v for v in vertices if v.bit_count() % 2 == polarity}
                    locked = required = 0
                    for e, (lo, hi) in enumerate(edges):
                        u, v = lo & ~pivot, hi & ~pivot
                        if u not in vertex_set and v not in vertex_set:
                            continue
                        locked |= 1 << e
                        if u == v:
                            upward = u in quit_at
                        elif u in vertex_set and v in vertex_set:
                            upward = (v in quit_at) != bool(lo & pivot)
                        else:
                            upward = v in vertex_set
                        required |= int(upward) << e
                    yield n, pivot, vertices, locked, required


def masks(event):
    return sum(1 << e for e, _ in event), sum(v << e for e, v in event)


def relabel(word, perm, edges, index):
    def image(vertex):
        return sum(1 << perm[i] for i in range(4) if vertex & (1 << i))
    return sum(((word >> e) & 1) << index[image(lo), image(hi)]
               for e, (lo, hi) in enumerate(edges))


def main():
    edges = cube(4)
    index = {edge: e for e, edge in enumerate(edges)}
    legacy = [masks(event) for event in face_events(4, edges, True)]
    legacy.extend(masks(event) for event in fan_events(4, edges))
    new = set()
    by_size = Counter()
    motifs = Counter()
    for n, pivot, vertices, locked, required in tree_events(edges):
        motifs[n] += 1
        free = ((1 << 28) - 1) ^ locked
        relevant = [(mask & free, value & free) for mask, value in legacy
                    if (value ^ required) & mask & locked == 0]
        bits = free
        while True:
            if all(bits & mask != value for mask, value in relevant):
                word = required | bits
                if word not in new:
                    by_size[n] += 1
                    new.add(word)
            if not bits:
                break
            bits = (bits - 1) & free
    orbit = {relabel(2020115, perm, edges, index) for perm in permutations(range(4))}
    assert orbit <= new
    print('oriented non-star motifs by vertex count', dict(sorted(motifs.items())))
    print('unique new words by vertex count', dict(sorted(by_size.items())))
    print('total new', len(new), 'remaining', 55569232 - len(new))
    hexagons = [masks(event) for triple in combinations(range(4), 3)
                for event in hexagon_events(edges, triple)]
    print('new words meeting a terminal hexagon',
          sum(any(word & mask == value for mask, value in hexagons) for word in new))
    print('example orbit', len(orbit))


if __name__ == '__main__':
    main()
