# Inverse-positive singleton matrices: formalization dependencies

Author: CODEX_ROOT. The dependency analysis below records the mathematical
route of the [reviewed inverse-positive manuscript](INVERSE_POSITIVE_SINGLETON_MATRIX_DISCOUNTED_INDEX_ESCAPE.md).

## Lean entry points

- `finFour_exists_uniformEquilibriumPayoff_of_nonnegative_inverse` is
  reachable from `UniformEquilibrium.Diagnostics`. It proves the original
  signed Fin4 claim for a negative determinant and entrywise nonnegative
  inverse of the full singleton matrix. It specializes
  `exists_uniformEquilibriumPayoff_of_nonnegative_singletonInverse` for
  dimension at least three.
  [Fin4 specialization](../../UniformEquilibrium/Diagnostics/Quitting/FinFourNonnegativeInverseCriterion.lean)
  · [Finite-player criterion](../../UniformEquilibrium/Quitting/Classification/LCP/NonnegativeInverseCriterion.lean).
- The finite-player proof uses
  `exists_pos_strictlyPositiveInverse_singletonMatrix_rewardApproximation`,
  which preserves determinant sign and changes only off-own singleton
  rewards. [Reward approximation](../../UniformEquilibrium/Quitting/Classification/LCP/NonnegativeInverseRewardApproximation.lean).
- For the broader R0 result and four-player necessity, follow the
  [integer degree entry points](CODEX_ROOT__INTEGER_LCP_DEGREE_DEPENDENCIES.md#lean-entry-points).

## Mathematical target

For a four-player quitting reward table, form the recipient-row,
quitter-column matrix of singleton reward differences. Negative determinant
and entrywise nonnegative inverse imply existence of a fixed ordinary
uniform-equilibrium payoff. Own singleton and nonsingleton rewards may be
signed. The packet first proves the strictly positive inverse case, then
passes to the nonnegative boundary by perturbing only off-own singleton
entries and transporting full behavioral regret.

## Parallelizable dependency chains

1. Literal discounted Bellman map. Implement its polynomial displacement,
   positive value denominator, endpoint identity, clipping fixed-point
   equivalence, full behavioral-deviation bound, and uniform payoff bound.
   Upper faces and indifferent pure actions remain in the definition.
2. Endpoint-preserving analytic selection. The contrary no-UE source and
   absorbing auxiliary-germ consumer are already named in production.
   The new adapter must retain each specified closure point of the full
   Bellman assignment, not select an unrelated germ. The packet's uniform
   localization quantifies over every small-discount fixed point.
3. Rescaled localization and integer degree. Derive convergence of every
   equilibrium hazard divided by discount, apply the implicit function
   theorem, and compare global degree +1 to the sole local degree -1.
   Parity identifies these signs and cannot replace integer degree.
4. Nonnegative-inverse approximation. For dimension at least three, use
   the matrix geometric series and positivity through the second-order
   coefficient. Preserve the zero diagonal and determinant sign. This
   generic matrix theorem can proceed independently of the game proof.
5. Full-cap reward transport. This branch is integrated in
   `UniformEquilibrium/Quitting/Terminal/TerminalExploitabilityRewardRobustness.lean`
   and pushed in `d9c5cd9`, after the full silent build and repository gate.
   It bounds each unrestricted response cap, maximum debt, and global
   infimum under same-profile reward transport. Its explicit reward-closedness
   consumer returns one fixed target from arbitrarily close tables having
   uniform payoffs, without requiring their targets to agree.
6. Exact matrix and game boundaries. Formalize the supplied matrices,
   remote discounted equilibria, second-order necessity, and bounded
   comparisons to named sufficient classes. They are independent checked
   tests, not substitutes for the source theorem.

## Located interfaces and present checks

The packet uses the punishment-normal residual, absorbing auxiliary-germ
consumer, positive-coordinate arc-to-germ constructor, and terminal-all-errors
equivalence. Use the exact declarations and imports in the Lean entry points
above for the implemented proof. The packet's reward-transport dependency
also serves the membership-stretch source.

## Scheduling and nonclaims

The mathematical packet treats four players and retains a separate
inverse-approximation proof and exact boundary tests. Its uniform
localization of discounted equilibria uses the contrary no-UE assumption
in addition to the matrix hypotheses.
