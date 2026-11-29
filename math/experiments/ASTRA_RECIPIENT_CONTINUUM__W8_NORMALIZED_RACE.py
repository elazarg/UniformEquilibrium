"""Bound the two transformed race coordinates by rational interval arithmetic."""

from fractions import Fraction as F

from ASTRA_TRIPLE_ARM__ONE_ROW_PRICE_BOX import Interval, as_interval


UPPER_P = F(7, 50)
UPPER_R = F(2, 5)


def initial(p, t, leg):
    s_max = 4 * p / (5 + 4 * p)
    if leg == 0:
        s = t * s_max
        return 2 * p * (1 - t), p - (p + F(2, 3)) * s, 4 * s, as_interval(0)
    solo = t * 7 * p / (15 + 19 * p)
    return (as_interval(0), (1 - t) * 7 * p / (3 * (5 + 4 * p)),
            solo + (1 - solo) * 4 * s_max, solo)


def verifies(p, t, leg, upper_face):
    a, b, z, u = initial(p, t, leg)
    phi = z + b - F(6, 5) * a - F(7, 25) * a * b
    psi = u + b + 3 * a + F(14, 5) * a * b
    for r in (0, UPPER_R):
        d = (F(7, 5) / (1 - r) - b * (F(12, 5) - F(7, 5) * r) / (1 - 2 * r)
             - F(7, 20) * a - F(14, 25) * (2 - r) * a * b)
        if d.lower <= 0 or phi.upper >= UPPER_R * d.lower:
            return False
        if upper_face and phi.upper >= 0:
            base = (psi / ((1 + a) * (1 + b))).upper
            budget = phi.upper / d.lower
            ceiling = base / (1 + 3 * budget) + 2 * (1 + F(3, 2)*a + b).upper * budget
            if max(base, ceiling) >= 5 * UPPER_P / (1 - UPPER_P):
                return False
    return True


def cover(p, t, leg, upper_face, depth=0):
    if verifies(p, t, leg, upper_face):
        return 1
    assert depth < 32, (p, t, leg)
    if (p.upper - p.lower) / UPPER_P > t.upper - t.lower:
        mid = (p.lower + p.upper) / 2
        return sum(cover(sub, t, leg, upper_face, depth + 1) for sub in
                   (Interval(p.lower, mid), Interval(mid, p.upper)))
    mid = (t.lower + t.upper) / 2
    return sum(cover(p, sub, leg, upper_face, depth + 1) for sub in
               (Interval(t.lower, mid), Interval(mid, t.upper)))


if __name__ == '__main__':
    axis = Interval(F(0), F(1))
    for leg in (0, 1):
        volume = cover(Interval(F(0), UPPER_P), axis, leg, False)
        face = cover(as_interval(UPPER_P), axis, leg, True)
        print(f'Leg {leg + 1}: {volume} closed boxes, {face} upper-face intervals.')
