"""Run python3 math/experiments/FIN4_FOUR_VOLUNTEER_PRICES.py at the repository root."""

from itertools import combinations

from FIN4_JOINING_TREE_CENSUS import cube, face_events, fan_events, masks, tree_events
from FIN4_SEVERAL_ADVERSE_CORNERS_CENSUS import pack_events
from FIN4_SINGLETON_SIGN_CLASSES import EDGES, WITNESSES


def main():
    edges = cube(4)
    slot = {edge: i for i, edge in enumerate(edges)}
    baseline = [masks(e) for e in face_events(4, edges, True)]
    baseline.extend(masks(e) for e in fan_events(4, edges))
    baseline.extend((m, v) for _, _, _, m, v in tree_events(edges))
    baseline.extend(e for _, e in pack_events(edges, True))
    checked = {}
    for n, entries in enumerate(WITNESSES, 1):
        g = {(1 << i, 1 << j): v for (i, j), v in zip(EDGES, entries)}
        total = set()
        for i, j in combinations((1, 2, 4, 8), 2):
            b, c = sorted({1, 2, 4, 8} - {i, j})
            if not (g[i, j] > 0 and g[j, i] > 0
                    and all(g[h, k] < 0 for h in (i, j) for k in (b, c))):
                continue
            for a, d in ((i, j), (j, i)):
                if g[b, c] * g[b, d] >= 0 or g[c, b] * g[c, d] >= 0:
                    continue
                fixed = {k: int((lo ^ hi) == a and lo != b | c)
                         for k, (lo, hi) in enumerate(edges) if lo ^ hi in (a, d)}
                def put(owner, others, positive):
                    fixed[slot[others, others | owner]] = int(positive)

                sb, sc = g[b, c] > 0, g[c, b] > 0
                put(b, c, not sb)
                put(b, d, sb)
                put(c, b, not sc)
                put(c, d, sc)
                mask = sum(1 << k for k in fixed)
                value = sum(s << k for k, s in fixed.items())
                free = ((1 << 28) - 1) ^ mask
                excludes = [(m & free, v & free) for m, v in baseline if not (v ^ value) & m & mask]
                words = set()
                bits = free
                while True:
                    w = bits | value
                    def positive(h, s):
                        return bool((w >> slot[s, s | h]) & 1)

                    child = positive(b, c | d) == sb or positive(c, b | d) == sc
                    blank = (positive(b, a) != positive(b, a | c)
                             and positive(c, a) != positive(c, a | b))
                    if child and blank and not any(bits & m == v for m, v in excludes):
                        words.add(w)
                    if not bits:
                        break
                    bits = (bits - 1) & free
                assert not total & words
                total |= words
                print('W', n, 'A,D', a.bit_length()-1, d.bit_length()-1,
                      'words', len(words), 'sample', min(words))
        if total:
            checked[n] = len(total)
    print('Distinct words per singleton class', checked)
    assert checked == {4: 48, 7: 48, 9: 384, 10: 96}


if __name__ == '__main__':
    main()
