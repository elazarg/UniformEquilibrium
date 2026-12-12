"""Run python3 math/experiments/FIN4_SURE_FACE_ADVERSE_CORNER.py.

Exact exhaustion for the adverse-corner theorem. One rival action corner is
excluded; each of the other seven is independently allowed or excluded. Permuting or flipping binary action
coordinates places the excluded corner at 7. This computes no UE census.
"""

from itertools import combinations, product

PLAYERS = range(3)
EDGES = [(v, i) for v in range(8) for i in PLAYERS if not v & (1 << i)]


def classify(word, safe=127):
    direction = {(v, i): 1 if word & (1 << e) else -1
                 for e, (v, i) in enumerate(EDGES)}

    def exits(v, i):
        base = v & ~(1 << i)
        return direction[base, i] * (1 if base == v else -1) > 0

    def closed(vertices):
        return all(not exits(v, i) for v in vertices for i in PLAYERS
                   if (v ^ (1 << i)) not in vertices)

    if any(closed({v}) for v in range(7) if safe & (1 << v)):
        return 'pure'
    faces = [{v for v in range(8) if not v & (1 << k)} for k in PLAYERS]
    faces = [face for face in faces if all(safe & (1 << v) for v in face)]
    if any(closed(face) for face in faces):
        return 'face'
    for left, right in combinations(faces, 2):
        if not closed(left | right):
            continue
        if all(all(sum(exits(v, i) for i in PLAYERS if (v ^ (1 << i)) in face) == 1
                   for v in face) for face in (left, right)):
            return 'fan'

    tests = []
    for k in PLAYERS:
        if any(not safe & (1 << v) for v in range(8) if not v & (1 << k)):
            continue
        i, j = [p for p in PLAYERS if p != k]
        if (direction[0, i] == direction[1 << j, i]
                or direction[0, j] == direction[1 << i, j]):
            continue
        if direction[(1 << i) | (1 << j), k] < 0:
            tests.append((i, j, k))

    # Store each shared ratio as a numerator and denominator, using integers
    # throughout the three-term inequality after clearing denominators.
    choices = [(1, 100), (1, 2), (1, 1), (2, 1), (100, 1)]
    for values in product(choices, repeat=3):
        ratios = dict(zip([(0, 1), (1, 2), (2, 0)], values))
        ratios.update({(j, i): (b, a) for (i, j), (a, b) in list(ratios.items())})
        for i, j, k in tests:
            a, b = ratios[k, j]
            c, d = ratios[k, i]
            if (direction[0, k] * b * d + direction[1 << i, k] * a * d
                    + direction[1 << j, k] * c * b <= 0):
                break
        else:
            return 'adverse corner unavoidable'
    raise AssertionError(word)


if __name__ == '__main__':
    from collections import Counter

    for choices in ([127], range(128)):
        counts = Counter(classify(word, safe) for word in range(4096) for safe in choices)
        print(dict(sorted(counts.items())))
