"""Run python3 math/experiments/FIN4_TWO_MIXER_COMPLETENESS.py (requires g++).

Check all 2^28 strict words. Each word outside the sink/closed-face/fan/tree
union must have one common magnitude witness defeating all two-mixer sure
openings. Every comparison is integer arithmetic. The C++ verifier first
uses a fixed sequence of mt19937 weight vectors, then 26 additional integer
vectors originally found by linear feasibility and reduced by set cover.
The supplementary data carry no trust: the checker verifies their coverage.
No numerical bound on original reward magnitudes or regret is asserted.
"""

from itertools import combinations
from pathlib import Path
import subprocess
import tempfile

from FIN4_JOINING_TREE_CENSUS import cube, face_events, fan_events, hexagon_events, masks, tree_events


def main():
    edges = cube(4)
    baseline = [masks(e) for e in face_events(4, edges, True)]
    baseline.extend(masks(e) for e in fan_events(4, edges))
    baseline.extend((mask, bits) for _, _, _, mask, bits in tree_events(edges))
    source = Path(__file__).with_suffix('.cpp')
    extra = source.with_name('FIN4_TWO_MIXER_ADDITIONAL_WEIGHTS.txt').read_text().splitlines()
    assert len(extra) == 26 and all(len(row.split()) == 28 for row in extra)
    data = ''.join(f'{u} {v}\n' for u, v in edges)
    data += f'{len(baseline)}\n' + ''.join(f'{u} {v}\n' for u, v in baseline)
    hexagons = [masks(e) for tri in combinations(range(4), 3) for e in hexagon_events(edges, tri)]
    data += f'{len(hexagons)}\n' + ''.join(f'{u} {v}\n' for u, v in hexagons)
    data += f'{len(extra)}\n' + '\n'.join(extra) + '\n'
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work, 'verify')
        subprocess.run(['g++', '-O3', '-std=c++17', str(source), '-o', str(exe)], check=True)
        subprocess.run([str(exe)], input=data, text=True, check=True)


if __name__ == '__main__':
    main()
