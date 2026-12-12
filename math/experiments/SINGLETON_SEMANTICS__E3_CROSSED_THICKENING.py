"""Run with python3 -B. Requires GCC C++20 and the two adjacent crossed checkers."""
from fractions import Fraction
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from ASTRA_INTERMEDIATE_EXISTENCE__E3_CROSSED_DEGREE import D, absorption, bounds, V


def exclude(box):
    for i in (1, 3):
        lo = bounds(i, box, Fraction(-1, 2))[0]
        hi = bounds(i, box, Fraction(-3, 2))[1]
        if hi < 0 or (lo > 0 and box[i][0] > 0):
            return True
    hi2 = bounds(2, box, 0)[1]
    low2 = absorption(2, box)[0]
    if hi2 < 2 * 88 * low2 * box[0][0] * box[1][0] * box[3][0]:
        return True
    lo0, hi0 = bounds(0, box, 0)
    if lo0 > 0 and box[0][0] > 0:
        return True
    high0 = absorption(0, box)[1]
    return hi0 < 0 and -5 * hi0 * low2 * box[0][0] > 7 * hi2 * high0 * box[2][1]


def check(box):
    if exclude(box):
        return 1
    k = max(range(4), key=lambda i: box[i][1] - box[i][0])
    a, b = box[k]
    if b - a <= 1:
        raise ArithmeticError(box)
    m = (a + b) // 2
    return sum(check(box[:k] + (sub,) + box[k+1:]) for sub in ((a, m), (m, b)))


def return_test():
    # Preserve the original masks, predictor and arithmetic. Only the four
    # affected offers change. The two interval coefficients are independent.
    original = Path(__file__).with_name(
        "ASTRA_INTERMEDIATE_EXISTENCE__E3_CROSSED_RETURN.cpp").read_text()
    anchor = "  // on quiet date for 0 check its offer at R0=0, an upper bound"
    if original.count(anchor) != 1:
        raise ValueError("Crossed checker changed")
    additions = """  if constexpr (is_same_v<T, I>) {
    E C(I(-U / 2, U / 2));
    Q[0][1] = Q[0][1] + C * z[0] * z[2] * z[3];
    Q[0][3] = Q[0][3] + C * z[0] * z[1] * z[2];
  }
  Q[1][1] = Q[1][1] + E(32) * q[1][0] * q[1][2] * q[1][3];
  Q[2][3] = Q[2][3] + E(90) * q[2][0] * q[2][1] * q[2][2];
"""
    with TemporaryDirectory() as tmp:
        source = Path(tmp) / "thick.cpp"
        exe = Path(tmp) / "thick"
        source.write_text(original.replace(anchor, additions + anchor))
        run(["g++", "-std=c++20", "-O3", "-ftrapv", "-ffp-contract=off",
             source, "-o", exe], check=True)
        run([exe], check=True)


if __name__ == "__main__":
    if D != 2**18 or V != D**3:
        raise ValueError("Unexpected hazard scale")
    domain = tuple((0, t) for t in (120586, 196608, 73400, 99615))
    print("Leaf counts", [check(domain[:k] + ((domain[k][1],)*2,) + domain[k+1:])
                          for k in range(4)], flush=True)
    return_test()
