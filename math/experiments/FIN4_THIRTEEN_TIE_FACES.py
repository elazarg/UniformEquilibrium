"""Classify thirteen-tie faces by strict refinements. Run this file with Python 3 and C++17."""
from functools import cache
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from FIN4_THREE_CHILDREN_AT_A_NEGATIVE_GRAND import (
    cube, face_events, fan_events, masks, pack_events, tree_events,
)


def main():
    edges = cube(4)
    baseline = [masks(e) for e in face_events(4, edges, True)]
    baseline += [masks(e) for e in fan_events(4, edges)]
    baseline += [(m, v) for _, _, _, m, v in tree_events(edges)]
    baseline += [event for _, event in pack_events(edges, True)]
    baseline = sorted(set(baseline))
    assert len(baseline) == 597
    # The 12 selected vertices below have no adverse boundary edge. Give all
    # boundary edges the inward sign and the remaining edge the sign 15 -> 14.
    successor = [0, 0, 6, 11, 12, 7, 4, 3, 10, 13, 2, 9, 8, 5, 0, 0]
    strict = positive = 0
    for k, (lo, hi) in enumerate(edges):
        if successor[lo] and successor[hi]:
            if successor[lo] != hi and successor[hi] != lo:
                continue
            upward = successor[lo] == hi
        else:
            upward = bool(successor[hi])
        strict |= 1 << k
        positive |= int(upward) << k
    assert (strict, positive) == (249487095, 1182871)
    assert strict.bit_count() == 22
    assert all((positive ^ v) & (strict & m) for m, v in baseline)
    @cache
    def matching_sum(vertices):
        if not vertices:
            return 1
        bit = vertices & -vertices
        v = bit.bit_length() - 1
        rest = vertices ^ bit
        degree = 4 - int(v.bit_count() == 1)
        total = degree * matching_sum(rest)
        for j in range(4):
            w = v ^ (1 << j)
            if w and rest & (1 << w):
                total -= matching_sum(rest ^ (1 << w))
        return total

    assert matching_sum((1 << 16) - 2) == 20_901_168
    data = [str(len(baseline)), *(f"{m} {v}" for m, v in baseline)]
    source = Path(__file__).with_suffix(".cpp")
    with TemporaryDirectory() as work:
        binary = Path(work) / "count"
        run(["c++", "-O3", "-std=c++17", str(source), "-o", str(binary)], check=True)
        run([str(binary)], input="\n".join(data) + "\n", text=True, check=True)


if __name__ == "__main__":
    main()
