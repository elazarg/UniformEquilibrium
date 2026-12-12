"""Exact boundary signs on the residual stationary part of the E3 crossed plane."""
from ASTRA_INTERMEDIATE_EXISTENCE__E3_GRAND_PLANE import D, V, bounds


def absorption(i, box):
    a, b, c = box[:i] + box[i+1:]
    return tuple(V - (D-a[k])*(D-b[k])*(D-c[k]) for k in (0, 1))


def exclude(box):
    for i in (1, 3):
        lo, hi = bounds(i, box, -1)
        if hi < 0 or (lo > 0 and box[i][0] > 0):
            return True
    _, hi2 = bounds(2, box, 0)
    low2, _ = absorption(2, box)
    if hi2 < 2 * 88 * low2 * box[0][0] * box[1][0] * box[3][0]:
        return True
    lo0, hi0 = bounds(0, box, 0)
    if lo0 > 0 and box[0][0] > 0:
        return True
    _, high0 = absorption(0, box)
    return hi0 < 0 and -5 * hi0 * low2 * box[0][0] > 7 * hi2 * high0 * box[2][1]


def check(box):
    if exclude(box):
        return 1
    k = max(range(4), key=lambda i: box[i][1] - box[i][0])
    a, b = box[k]
    if b - a <= 1:
        raise ArithmeticError(box)
    m = (a+b)//2
    return sum(check(box[:k] + (sub,) + box[k+1:]) for sub in ((a, m), (m, b)))


if __name__ == "__main__":
    domain = tuple((0, t) for t in (120586, 196608, 73400, 99615))
    print("Leaf counts", [check(domain[:k] + ((domain[k][1],)*2,) + domain[k+1:])
                          for k in range(4)])
