"""Replay with python3 math/experiments/FIN4_NONSURE_DEGREE.py [--witnesses].

The optional flag prints a reproducible certificate index for each orbit.
"""

import argparse
from pathlib import Path
import subprocess
import tempfile

from FIN4_JOINING_RAY_DEGREE_CENSUS import classify
from FIN4_THREE_CHILDREN_AT_A_NEGATIVE_GRAND import (
    cube, face_events, fan_events, masks, pack_events, tree_events,
)


def weights(path, expected_count):
    rows = [list(map(int, line.split())) for line in path.read_text().splitlines()]
    assert len(rows) == expected_count
    assert all(len(row) == 28 and max(map(abs, row)) < 10**12 for row in rows)
    return [" ".join(map(str, row)) for row in rows]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witnesses", action="store_true")
    args = parser.parse_args()
    folder = Path(__file__).resolve().parent
    edges = cube(4)
    baseline = [masks(event) for event in face_events(4, edges, True)]
    baseline.extend(masks(event) for event in fan_events(4, edges))
    baseline.extend((mask, value) for _, _, _, mask, value in tree_events(edges))
    baseline.extend(event for _, event in pack_events(edges, True))
    extra = weights(folder / "FIN4_ALL_SURE_ADDITIONAL_WEIGHTS.txt", 82)
    extra.extend(weights(folder / "FIN4_NONSURE_DEGREE_WEIGHTS.txt", 5))
    types = [classify(mask) for mask in range(4096)]
    assert types.count(3) == 758
    lines = [str(len(baseline)), *(f"{m} {v}" for m, v in baseline),
             str(len(extra)), *extra, " ".join(map(str, types))]
    with tempfile.TemporaryDirectory() as directory:
        binary = Path(directory) / "verify"
        subprocess.run(["c++", "-O3", "-std=c++17",
                        str(folder / "FIN4_NONSURE_DEGREE.cpp"), "-o", str(binary)],
                       check=True)
        command = [str(binary)]
        if args.witnesses:
            command.append("--witnesses")
        subprocess.run(command, input="\n".join(lines) + "\n", text=True, check=True)


if __name__ == "__main__":
    main()
