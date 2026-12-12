"""Run python3 math/experiments/FIN4_PIVOT_SWEEP_CENSUS.py (requires g++).

Compute an ordinal sufficient condition for one specific pivot. Each of three
other players' binary comparisons interpolates between its two pivot layers.
At any positive pivot probability, a move against only the pivot has the sign
at the upper layer, treating the sole-quitter refusal baseline as its own
singleton. Enumerate every possible ordering of interior threshold crossings
until a switch of two leaf endpoints protects all *other* incident edges at
both endpoints, and the pivot prefers opposite actions at those endpoints.
If there is an order avoiding such a switch, the test fails. It certifies no
other kind of mixed equilibrium. The 28-bit input word and previous events
come from the original ledger and the separate tree census.
"""

from pathlib import Path
import subprocess
import tempfile

from FIN4_JOINING_TREE_CENSUS import cube, face_events, fan_events, masks, tree_events


def main():
    edges = cube(4)
    events = [masks(item) for item in face_events(4, edges, True)]
    events.extend(masks(item) for item in fan_events(4, edges))
    events.extend((mask, bits) for _, _, _, mask, bits in tree_events(edges))
    data = ''.join(f'{a} {b}\n' for a, b in edges + events)
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work, 'sweep')
        source = Path(__file__).with_suffix('.cpp')
        subprocess.run(['g++', '-O3', '-std=c++20', str(source), '-o', str(exe)], check=True)
        subprocess.run([str(exe)], input=data, text=True, check=True)


if __name__ == '__main__':
    main()
