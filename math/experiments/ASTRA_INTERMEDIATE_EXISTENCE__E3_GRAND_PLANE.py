"""Exact integer boundary certificates. Run from the root with Python 3."""
from functools import lru_cache
from itertools import product

# Twice raw rewards. Empty dummy sets passive centered receipts to zero.
REWARDS = (
    (2, 2, 2, 2), (2, 10, 0, 0), (8, 2, 0, 0), (2, 2, 2, 2),
    (0, 0, 2, 8), (2, -5, 2, 4), (0, 2, 2, 2), (16, -8, 0, 0),
    (0, 0, 8, 2), (2, 0, 2, 2), (4, 2, 32, 2), (0, 14, 0, 0),
    (2, 2, 2, 2), (0, 0, 0, 8), (0, 0, 34, 0),
)
D = 2**18
V = D**3


@lru_cache(None)
def vertex(i, rivals, price):
    # P and Q scaled by 2V, H scaled by V.
    rewards = REWARDS + ((2 * price,) * 4,)
    p = q = 0
    for s, actions in enumerate(product((0, 1), repeat=3)):
        mask = 0
        weight = 1
        for k, action in enumerate(actions):
            mask |= action << (k if k < i else k + 1)
            weight *= rivals[k] if action else D - rivals[k]
        if s == 0:
            blank = weight
        p += weight * (rewards[mask][i] - 2)
        q += weight * (rewards[mask | (1 << i)][i] - 2)
    return p, q, blank


def bounds(i, box, price):
    vertices = product(*(box[:i] + box[i+1:]))
    p, q, h = zip(*(vertex(i, rivals, price) for rivals in vertices))
    products = [v * (V - w) for v in (min(q), max(q)) for w in (min(h), max(h))]
    return min(p)*V - max(products), max(p)*V - min(products)


def check(box, tests):
    for i, low, high in tests:
        if bounds(i, box, low)[1] < 0:
            return 1
        if high is not None and box[i][0] > 0 and bounds(i, box, high)[0] > 0:
            return 1
    k = max(range(4), key=lambda i: box[i][1] - box[i][0])
    a, b = box[k]
    if b - a <= 1:
        raise ArithmeticError(box)
    mid = (a + b) // 2
    return sum(check(box[:k] + (sub,) + box[k+1:], tests)
               for sub in ((a, mid), (mid, b)))


def certify(sixteenths, tests):
    box = tuple((0, t * (D // 16)) for t in sixteenths)
    counts = [check(box[:i] + ((box[i][1],)*2,) + box[i+1:], tests)
              for i in range(4)]
    print(tests[-1][0], "leaf counts", counts)


if __name__ == "__main__":
    for i, price in ((2, 88), (3, 89)):
        certify((10, 12, 8, 8), [(0, -7, None), (1, -7, None), (i, price, None)])
    certify((4, 12, 6, 5), [(1, -3, 7), (3, -3, 7), (0, 28, None)])
