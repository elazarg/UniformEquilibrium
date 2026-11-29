"""Check one dense W1 table with an original 02,3,1 equilibrium.

Run from the repository root with Python 3.10 or later, without -O:
    python3 math/experiments/ASTRA_COALITION_MASS__W1_DIFFERENT_PAIR.py

The output certifies the absence of nonblank stationary comparison roots and
all physical sure openings on this single table, using exact rational
Bernstein subdivision. The proof of the uniform-equilibrium payoff, the
unbounded family and the stationary regret gap are in the associated W1 note.
The table includes every centered receipt; the original own levels are one.
"""
from fractions import Fraction as Q
from itertools import product

import CODEX_ARBITRARY_TOPOLOGY__SIGNED_FIN4_STATIONARY_CHECK as certificate


if not __debug__:
    raise RuntimeError("The certificate requires assertions. Run without -O.")

# Columns are coalition bitmasks from zero to fifteen. A positive mask pays
# one plus its displayed native receipt. Live and Never pay zero.
rewards = [
    [0, 0, -1, Q(-21, 20), -1, 0, -2, 0, 3, 0, 1, 0, 1, 0, -1, Q(1, 10)],
    [0, -1, 0, 1, -1, 2, -3, Q(-1, 5), 3, -2, 0, 0, -1, -4, 0, Q(1, 10)],
    [0, -1, 2, 4, 0, 0, Q(-1, 5), Q(-1, 5), -1, 2, -2, -2, 0, Q(1, 5), 0, Q(1, 10)],
    [0, -1, -1, 2, 2, -1, 2, 4, 0, 0, 0, 0, 0, 0, 0, Q(1, 10)],
]
rewards = [[Q(entry) for entry in row] for row in rewards]
players = range(4)


def comparison_fields():
    stationary, sure = [], []
    for i, row in enumerate(rewards):
        passive, quit_offer = {}, {}
        for mask in range(16):
            if mask & (1 << i):
                continue
            probability = certificate.one
            for j in players:
                if j != i:
                    factor = certificate.xs[j] if mask & (1 << j) else certificate.cs[j]
                    probability = certificate.mul(probability, factor)
            if mask == 0:
                blank = probability
            passive = certificate.add(passive, certificate.scale(probability, row[mask]))
            joining = row[mask | (1 << i)]
            quit_offer = certificate.add(quit_offer, certificate.scale(probability, joining))

        exit_probability = certificate.add(certificate.one, certificate.scale(blank, -1))
        stationary_quit = certificate.mul(exit_probability, quit_offer)
        stationary.append(certificate.add(stationary_quit, certificate.scale(passive, -1)))
        floor = min(row[mask] for mask in range(16) if mask & (1 << i))
        wait_floor = certificate.add(passive, certificate.scale(blank, floor))
        sure.append(certificate.add(quit_offer, certificate.scale(wait_floor, -1)))
    return stationary, sure


def main():
    # The reused checker reads these two data arrays for its near-origin bound,
    # one-mover tests and equality-row preconditioning. Supply the new fields
    # explicitly on every call. Its parameter-relaxation mode is disabled.
    certificate.Z = rewards
    certificate.G = [[row[1 << j] for j in players] for row in rewards]
    assert not certificate.uniform_k
    stationary, sure = comparison_fields()
    patterns = list(product((0, 1, 2), repeat=4))
    stationary_nodes = sum(certificate.exclude(p, stationary) for p in patterns if any(p))
    sure_nodes = sum(certificate.exclude(p, sure) for p in patterns if 1 in p)
    assert (stationary_nodes, sure_nodes) == (2464, 235)
    print(f"80 nonzero stationary patterns excluded in {stationary_nodes} boxes")
    print(f"65 sure-opening patterns excluded in {sure_nodes} boxes")


if __name__ == "__main__":
    main()
