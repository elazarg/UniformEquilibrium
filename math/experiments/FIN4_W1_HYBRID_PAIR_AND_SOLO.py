"""Run python3 math/experiments/FIN4_W1_HYBRID_PAIR_AND_SOLO.py from the repo root."""
from fractions import Fraction


def response_bounds(interval, gain):
    """Enclose the zero in the favorable odds throughout one adverse-odds interval."""
    left, right = interval

    def bisect(upper):
        lo, hi = Fraction(0), Fraction(70)
        passive_arg, cost_arg = (right, left) if upper else (left, right)
        for _ in range(14):
            y = (lo + hi) / 2
            p = passive_arg
            mean = (-p + 2 * y + p * y) / (p + y + p * y)
            residual = gain * p - (1 + cost_arg) * y / 10 - mean
            if residual > 0:
                lo = y
            else:
                hi = y
        return hi if upper else lo

    return bisect(False), bisect(True)


def main():
    for i in range(1, 100):
        start = Fraction(i, 10)
        interval = (start, Fraction(i + 1, 10))
        for gain in (Fraction(110, 19), Fraction(1, 100), Fraction(1, 100)):
            interval = response_bounds(interval, gain)
        assert interval[1] < start
    print("99 closed rational intervals verified")


if __name__ == "__main__":
    main()
