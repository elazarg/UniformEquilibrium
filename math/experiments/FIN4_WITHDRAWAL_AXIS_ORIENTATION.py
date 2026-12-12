"""Run python3 math/experiments/FIN4_WITHDRAWAL_AXIS_ORIENTATION.py (C++17)."""
from itertools import permutations, product
from math import prod
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from FIN4_THREE_CHILDREN_AT_A_NEGATIVE_GRAND import (
    cube, face_events, fan_events, masks, pack_events, tree_events,
)


def determinant(rows):
    size = len(rows)
    total = 0
    for perm in permutations(range(size)):
        inversions = sum(
            perm[i] > perm[j] for i in range(size) for j in range(i + 1, size)
        )
        total += (-1)**inversions * prod(rows[i][perm[i]] for i in range(size))
    return total


def corner_masks(edges, owner, active, sure):
    return [
        (j, lower) for j, (lower, upper) in enumerate(edges)
        if (upper ^ lower) == (1 << owner)
        and not lower & ~active
        and not (sure & ~(1 << owner)) & ~lower
    ]


def templates(edges):
    for sure in range(4):
        for active in range(1, 16):
            if not active >> sure & 1 or active.bit_count() < 3:
                continue
            owners = [i for i in range(4) if active >> i & 1]
            mixed = [i for i in owners if i != sure]
            corners = [corner_masks(edges, i, active, 1 << sure) for i in range(4)]
            for debtor in owners:
                negative = [
                    sum(1 << j for j, _ in corners[i])
                    for i in range(4) if i not in owners or i == debtor
                ]
                choices = []
                for i in owners:
                    if i != debtor:
                        choices.append([
                            (p, n, tuple((lo >> k & 1) - (hi >> k & 1) for k in mixed))
                            for p, hi in corners[i] for n, lo in corners[i] if p != n
                        ])
                orientation = (-1)**(owners.index(sure) + owners.index(debtor))
                terms = {
                    (sum(1 << p for p, _, _ in combo), sum(1 << n for _, n, _ in combo))
                    for combo in product(*choices)
                    if orientation * determinant([v for _, _, v in combo]) > 0
                }
                yield sure, debtor, negative, sorted(terms)


def main():
    edges = cube(4)
    baseline = [masks(x) for x in face_events(4, edges, True)]
    baseline += [masks(x) for x in fan_events(4, edges)]
    baseline += [(m, v) for _, _, _, m, v in tree_events(edges)]
    baseline += [e for _, e in pack_events(edges, True)]
    candidates = list(templates(edges))
    assert len(candidates) == 52 and sum(len(t[3]) for t in candidates) == 22424
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        binary = directory / "scan"
        data = directory / "input"
        with data.open("w") as out:
            print(len(baseline), file=out)
            for mask, value in baseline:
                print(mask, value, file=out)
            for sure in range(1, 16):
                print(*[sum(1 << j for j, _ in corner_masks(edges, i, 15, sure))
                        for i in range(4)], file=out)
            print(len(candidates), file=out)
            for sure, debtor, negative, terms in candidates:
                print(sure, debtor, len(negative), len(terms), *negative, file=out)
                for positive, neg in terms:
                    print(positive, neg, file=out)
        run(["c++", "-std=c++17", "-O3", str(Path(__file__).with_suffix(".cpp")),
             "-o", str(binary)], check=True)
        with data.open() as inp:
            run([str(binary)], stdin=inp, check=True)


if __name__ == "__main__":
    main()
