"""Run python3 math/experiments/FIN4_SINGLE_ADVERSE_THREE_RATIOS.py.

Enumerate a sure-quitter switch with one further favorable guard corner.
The ratios are pairs of indices of absolute increments, not samples.
"""

from collections import Counter, defaultdict
from itertools import permutations

from FIN4_JOINING_TREE_CENSUS import cube, face_events, fan_events, masks, tree_events
from FIN4_RETURN_TO_A_SURE_FACE_CENSUS import face_possible
from FIN4_SEVERAL_ADVERSE_CORNERS_CENSUS import pack_events


def ratio_events(edges):
    index = {edge: position for position, edge in enumerate(edges)}

    def edge(player, rivals):
        return index[rivals, rivals | player]

    for h, a, b, c in permutations((1, 2, 4, 8)):
        for adverse in range(1, 16):
            if adverse & h or not adverse & (a | b):
                continue
            a_quits = bool(adverse & a)
            b_quits = bool(adverse & b)
            c_quits = bool(adverse & c)
            base = adverse & ~a
            target = adverse ^ c
            for extra in (adverse ^ b, adverse ^ b ^ c):
                if not extra:
                    continue
                requirements = {}

                def require(player, rivals, upward):
                    if rivals:
                        position = edge(player, rivals)
                        desired = int(upward)
                        assert requirements.get(position, desired) == desired
                        requirements[position] = desired

                for rivals in range(1, 16):
                    if not rivals & h:
                        require(h, rivals, rivals != adverse)
                    if not rivals & b and bool(rivals & a) == a_quits:
                        require(b, rivals, b_quits)

                for rivals in (base, base ^ c):
                    require(a, rivals, a_quits)
                for corner in (adverse, target, adverse ^ b, adverse ^ b ^ c):
                    favorable = corner in (target, extra)
                    require(a, h | (corner & ~a), a_quits if favorable else not a_quits)
                require(c, adverse & ~c, not c_quits)
                require(c, h | (adverse & ~c), c_quits)
                order = tuple((edge(h, x), edge(a, h | (x & ~a)))
                              for x in (extra, adverse, target))
                yield masks(requirements.items()), order


def residual_orders(edges):
    prior = [masks(event) for event in face_events(4, edges, True)]
    prior.extend(masks(event) for event in fan_events(4, edges))
    prior.extend((mask, value) for _, _, _, mask, value in tree_events(edges))
    prior.extend(event for _, event in pack_events(edges, True))

    placements = defaultdict(set)
    for event, order in ratio_events(edges):
        placements[event].add(order)
    all_words = set()
    extra_orders = defaultdict(set)
    for (mask, value), orders in placements.items():
        free = ((1 << len(edges)) - 1) ^ mask
        compatible = [(m & free, v & free) for m, v in prior if not (v ^ value) & m & mask]
        assignment = free
        while True:
            word = value | assignment
            all_words.add(word)
            if not any(assignment & m == v for m, v in compatible):
                extra_orders[word].update(orders)
            if not assignment:
                break
            assignment = (assignment - 1) & free
    return len(placements), len(all_words), extra_orders


def main():
    edges = cube(4)
    placements, all_words, extra_orders = residual_orders(edges)
    multiplicities = Counter(map(len, extra_orders.values()))
    blocked = {word for word in extra_orders if not face_possible(word, edges)}
    assert placements == 240 and multiplicities == {1: 79872}
    assert min(extra_orders) == 3392932 and min(blocked) == 5362356 and len(blocked) == 1536
    print('placements', placements, 'distinct words', all_words)
    print('residual words by number of distinct orders', dict(multiplicities))
    print('residual words failing the rival/owner screens', len(blocked))
    for word in (min(extra_orders), min(blocked)):
        print('word', word, 'exceptional order by edge indices', next(iter(extra_orders[word])))


if __name__ == '__main__':
    main()
