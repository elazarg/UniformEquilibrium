"""Run python3 math/experiments/FIN4_SEVERAL_ADVERSE_CORNERS_CENSUS.py.

Enumerate disjoint guard pairs on a sure face. Each adverse owner increment
is paired with a different positive increment and has an alternative volunteer
square. The earlier one-corner census is reproduced as the size-one subset.
"""

from collections import defaultdict
from itertools import combinations, product

from FIN4_RETURN_TO_A_SURE_FACE_CENSUS import face_possible, return_events
from FIN4_JOINING_TREE_CENSUS import cube, face_events, fan_events, hexagon_events, masks, tree_events

BITS = (1, 2, 4, 8)


def pack_events(edges, allow_quiet):
    lookup = {edge: e for e, edge in enumerate(edges)}

    def term(i, rivals, sign):
        return lookup[rivals, rivals | i], sign

    for h in BITS:
        rivals = [i for i in BITS if i != h]
        corners = [v for v in range(1, 16) if not v & h]
        for count in range(1, 4):
            for bad in combinations(corners, count):
                choices = []
                for t in bad:
                    options = []
                    for a in rivals:
                        on = bool(t & a)
                        if not on and not allow_quiet:
                            continue
                        for c in rivals:
                            if c == a or t ^ c in bad or not t ^ c:
                                continue
                            b = 15 ^ h ^ a ^ c
                            if not on and not t & b:
                                continue
                            base = t & ~a
                            alt = base ^ c
                            event = [term(b, v, int(bool(t & b))) for v in range(1, 16)
                                     if bool(v & a)==on and not v & b]
                            event += [term(a, v, int(on)) for v in (base, alt) if v]
                            event += [term(c, t & ~c, int(not(t & c))),
                                      term(c, (t & ~c) | h, int(bool(t & c))),
                                      term(a, h | base, int(not on)), term(a, h | alt, int(on)),
                                      term(a, h | (base ^ b), int(not on)), term(a, h | (alt ^ b), int(not on))]
                            options.append((t ^ c, event))
                    choices.append(options)
                owner = [term(h, v, int(v not in bad)) for v in corners]
                for assignment in product(*choices):
                    if len({target for target, _ in assignment}) < count:
                        continue
                    entries = set(owner)
                    for _, event in assignment:
                        entries.update(event)
                    if len({edge for edge, _ in entries}) == len(entries):
                        yield count, masks(entries)


def main():
    edges = cube(4)
    baseline = [masks(e) for e in face_events(4, edges, True)]
    baseline.extend(masks(e) for e in fan_events(4, edges))
    baseline.extend((m, v) for _, _, _, m, v in tree_events(edges))
    hexagons = [masks(e) for tri in combinations(range(4), 3)
                for e in hexagon_events(edges, tri)]
    new = set()
    covered = set()
    for allow_quiet in (False, True):
        packs = defaultdict(set)
        for count, event in pack_events(edges, allow_quiet):
            packs[count].add(event)
        if not allow_quiet:
            assert packs[1] == set(return_events(edges))
        for count in range(1, 4):
            words = set()
            for locked, required in packs[count]:
                free = ((1 << 28) - 1) ^ locked
                bits = free
                while True:
                    words.add(required | bits)
                    if not bits:
                        break
                    bits = (bits - 1) & free
            extra = {w for w in words - covered if not any(w & m == s for m, s in baseline)}
            assert all(face_possible(w, edges) for w in extra)
            assert not any(w & m == s for w in extra for m, s in hexagons)
            covered.update(words)
            new.update(extra)
            print('quiet fixed action allowed', allow_quiet, 'adverse corners', count,
                  'events', len(packs[count]), 'distinct words', len(words),
                  'additional after preceding criteria', len(extra))
            if not allow_quiet and count == 1:
                assert len(extra) == 9216 and 35953849 not in new
            if not allow_quiet and count == 2:
                assert 35953849 in extra
    print('total new relative to pre-switch residual', len(new), 'remaining', 55550032-len(new))


if __name__ == '__main__':
    main()
