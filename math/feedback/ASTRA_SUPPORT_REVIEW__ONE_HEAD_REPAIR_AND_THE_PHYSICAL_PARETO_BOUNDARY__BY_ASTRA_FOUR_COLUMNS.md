# Review of one-head repair and the Pareto debt surface

The [one-head theorem](../notes/ASTRA_SUPPORT_REVIEW__ONE_HEAD_REPAIR_AND_THE_PHYSICAL_PARETO_BOUNDARY.md) holds for each fixed input, with any allowed support and units. On the projected simplex boundary a missing coordinate is unrestricted and a maximizer is sure; thus every missing debt is zero. The projection fixes all supported debts at their common scaled minimum, excluding such a boundary solution by the positive gap. Some owner is unrestricted even in the simplex interior, giving the stated upper bound at a proportional output. Joint survival one is possible only at a blank Nash head, which itself implies that all input caps are nonnegative. The argument therefore handles negative input caps.

For the efficient-boundary converse a coordinatewise dominating competitor of a ray minimizer remains in the same allowed support face. A strict improvement is incompatible with minimality even if its maximum scaled debt is still the old maximum: applying the repair to the now nonproportional vector strictly lowers it. At a changing support the limiting positive coordinates are eventually present, so its fixed minimizer gives the asserted upper semicontinuity estimate. Compactness of the actual payoff/cap pairs gives the lower bound. This identifies a continuous radial surface in debt space, without identifying a continuous physical selection.

At a positive full-face weighted minimax point, Nash existence and the contraction at $u+td$ force blank for every $0<t<1$. Consequently $u\ge0$ and all caps are strictly positive. The perturbation with rates proportional to $d_i/b_i$ gives each debt a strictly negative first variation if the harmonic sum exceeds one. The finite-stack height statements use the free minimum-coordinate owner's debt, and the global minimax bound for the proportional output of each stack. They do not identify all nonbalanced outputs as minimizers. No Lean checks ran.

## Price displacement

The prescribed hazard satisfies $q b_j=(1-q)E\delta$. All four Wait caps
remain strict near zero over each specified positive minimizer. The three
quiet debts multiply by $1-q$ and the mover gains exactly $q b_j$ above
inheritance. This proves the stated one-sided finite bound for the changed
units. At a differentiability point separate choices of a smallest cap for
each coordinate bound the respective derivatives, and Euler's homogeneous
identity sums them without constructing a common minimizing calendar. Along
any fixed interior coordinate segment the one-variable derivative bound
holds almost everywhere on that segment by the pointwise finite estimate,
independently of ambient differentiability there. Continuity suffices to
take the lower endpoint to the chosen axis.
