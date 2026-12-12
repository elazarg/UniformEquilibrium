"""Run python3 math/experiments/FIN4_RETURN_TO_A_SURE_FACE_CENSUS.py.

Count strict words under the two-owner threshold alternative, after removing
the preceding sink, face, star and tree criteria. The proof uses real reward
magnitudes but the hypotheses of this count use only edge directions.
"""

from collections import Counter
from itertools import combinations, permutations, product

from FIN4_JOINING_TREE_CENSUS import cube, face_events, fan_events, hexagon_events, masks, tree_events


def return_events(edges):
    lookup = {edge: e for e, edge in enumerate(edges)}
    for h, a, b, c in permutations((1, 2, 4, 8)):
        for b_base, c_base in product((0, 1), repeat=2):
            base = b_base*b + c_base*c
            flipped = base ^ c
            away = base ^ b
            event = []
            for v in range(1, 16):
                if not v & h:
                    event.append((lookup[v, v | h], int(v != a | base)))
                if v & a and not v & b:
                    event.append((lookup[v, v | b], b_base))
            for v in (base, flipped):
                if v:
                    event.append((lookup[v, v | a], 1))
            for i, v, sign in [(c, a | (base & ~c), 1-c_base),
                               (c, a | h | (base & ~c), c_base),
                               (a, h | base, 0), (a, h | flipped, 1),
                               (a, h | away, 0), (a, h | (away ^ c), 0)]:
                event.append((lookup[v, v | i], sign))
            yield masks(event)


def face_possible(word, edges):
    """Some sure owner passes both the rival and owner sign screens."""
    for h in (1, 2, 4, 8):
        if not any(word & (1 << e) for e, (u, v) in enumerate(edges) if u ^ v == h):
            continue
        if all(len({(word >> e) & 1 for e, (u, v) in enumerate(edges)
                    if u & h and u ^ v == j}) == 2 for j in (1, 2, 4, 8) if h != j):
            return True
    return False


def main():
    edges = cube(4)
    previous = [masks(e) for e in face_events(4, edges, True)]
    previous.extend(masks(e) for e in fan_events(4, edges))
    previous.extend((m, v) for _, _, _, m, v in tree_events(edges))
    hexagons = [masks(e) for tri in combinations(range(4), 3)
                for e in hexagon_events(edges, tri)]
    multiplicity = Counter()
    for locked, values in return_events(edges):
        free = ((1 << 28) - 1) ^ locked
        bits = free
        while True:
            multiplicity[values | bits] += 1
            if not bits:
                break
            bits = (bits - 1) & free
    new = {word for word in multiplicity if not any(word & m == s for m, s in previous)}
    assert 29816234 in new
    assert all(face_possible(word, edges) for word in new)
    assert not any(word & m == s for word in new for m, s in hexagons)
    print('distinct words before previous tests', len(multiplicity))
    print('motif multiplicities (placements, number of words)', dict(sorted(Counter(multiplicity.values()).items())))
    print('previously covered', len(multiplicity) - len(new), 'new', len(new))
    print('prior residual minus new', 55550032 - len(new))
    print('overlap with all-sure obstruction union', 0)


if __name__ == '__main__':
    main()
