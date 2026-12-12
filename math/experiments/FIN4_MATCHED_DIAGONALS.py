"""Run python3 math/experiments/FIN4_MATCHED_DIAGONALS.py using Python and C++17."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from FIN4_THREE_CHILDREN_AT_A_NEGATIVE_GRAND import (
    cube, face_events, fan_events, masks, pack_events, tree_events,
)


def main():
    edges = cube(4)
    events = {masks(e) for e in face_events(4, edges, True)}
    events.update(masks(e) for e in fan_events(4, edges))
    events.update((m, v) for _, _, _, m, v in tree_events(edges))
    events.update(e for _, e in pack_events(edges, True))
    data = [str(len(events)), *(f"{m} {v}" for m, v in sorted(events))]
    with TemporaryDirectory() as work:
        executable = Path(work) / "count"
        run(["c++", "-O3", "-std=c++17", str(Path(__file__).with_suffix(".cpp")),
             "-o", str(executable)], check=True)
        run([str(executable)], input="\n".join(data) + "\n", text=True, check=True)


if __name__ == "__main__":
    main()
