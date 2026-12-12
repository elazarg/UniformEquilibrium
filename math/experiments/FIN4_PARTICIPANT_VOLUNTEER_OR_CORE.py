"""Replay the one-order participant-tail certificate for every surviving Fin4 face.

Run python3 math/experiments/FIN4_PARTICIPANT_VOLUNTEER_OR_CORE.py.
Coordinates in each tuple are marked recipient, donor, other core player, observer.
The same order is used on both tails. This checks sign and minor certificates.
"""

from itertools import permutations

from FIN4_SINGLETON_SIGN_CLASSES import EDGES, I, WITNESSES, boundary_faces, canonical
from SIGN_SELECTED_AXES import column_numerators, matrix, refined_sets


def tail_modes(face):
    source = matrix(face)
    modes = set()
    for order in permutations(I):
        rows = [[source[i][j] for j in order] for i in order]
        signs = tuple(rows[i][j] for i, j in EDGES)
        positive, _ = refined_sets(signs)
        witness = [[(i + 1) ** j if rows[i][j] else 0 for j in I] for i in I]
        forced = {i for i in positive if all(column_numerators(witness, i))}
        if 0 not in forced:
            continue
        if rows[2][1] > 0 and rows[3][1] > 0:
            modes.add("volunteer")
        if (3 in forced and rows[1][0] * rows[1][2] < 0
                and rows[2][0] * rows[2][1] < 0 and rows[1][2] * rows[2][1] > 0):
            modes.add("negative core")
    return modes


def main():
    strict = {canonical(matrix(w)) for w in WITNESSES}
    for ties, faces in boundary_faces(strict):
        counts = [0, 0]
        for face in faces:
            modes = tail_modes(face)
            assert modes, (ties, face)
            counts["volunteer" not in modes] += 1
        assert (len(faces), counts[0]) == [(21, 20), (46, 45), (39, 36), (10, 9)][ties]
        print(f"{ties} ties: {counts[0]} volunteer, {counts[1]} additional negative core")


if __name__ == "__main__":
    main()
