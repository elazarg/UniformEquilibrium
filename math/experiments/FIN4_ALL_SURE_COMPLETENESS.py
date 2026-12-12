"""Replay the complete sure-opening obstruction. Run this file with Python 3 and C++17."""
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
    source = Path(__file__).with_suffix(".cpp")
    extra = source.with_name("FIN4_ALL_SURE_ADDITIONAL_WEIGHTS.txt").read_text().splitlines()
    assert len(extra) == 82 and all(len(row.split()) == 28 for row in extra)
    data = [str(len(baseline)), *(f"{mask} {value}" for mask, value in baseline),
            str(len(extra)), *extra]
    with TemporaryDirectory() as work:
        binary = Path(work) / "check"
        run(["c++", "-O3", "-std=c++17", str(source), "-o", str(binary)], check=True)
        run([str(binary)], input="\n".join(data) + "\n", text=True, check=True)


if __name__ == "__main__":
    main()
