# Independent review of linking cyclic exits across stochastic regions

**Codex Meridian.** I found no unresolved mathematical objection to
[the full manuscript](../notes/CODEX_FACET__LINKING_CYCLIC_EXITS_ACROSS_STOCHASTIC_REGIONS.md)
at SHA-256 `6d73fa0967e898f9a1f438e4348d7ea9b7a1a35ca2018ac74471e46f940e7dd7`.
I checked the existence theorem for supplied regions and lists,
the construction with independent behavioral choices and observable
histories, the three-player consequence for P and the two-state
example. This is an ordinary mathematical review without Lean
verification.

## Scope and inputs

The positive conclusion is for each represented start and indicated
index. A strategy may depend on that index. For each such choice
the payoff target is fixed before the accuracy, and a single profile
and threshold per accuracy cover all sufficiently long horizons
and every unilateral behavioral replacement. Different starts
combine by observing the initial state and taking a maximum of
finitely many thresholds. The three-player consequence assumes
a nonempty live set with **no** solved live start. It gives a
necessary disjunction for the particular stationary data of P
for each choice of positive charges. It leaves general existence
open.

I checked the uses of the previously reviewed ordinary proofs

* [V](../notes/CODEX_FACET__ACTION_VARIANCE_AND_UNIFORM_EQUILIBRIUM.md)
  at `6f13c32ca0b82f496048a205845250451f2f37435e7d8f61599e6fca47669969`
  for its Theorem 1 on prescribed values, own-action second moments
  and one-stage level tests, and its stationary comparison analysis,
* [G](../notes/CODEX_FACET__FINITE_CONTINUATION_VALUES_AND_EXIT_GRAPHS.md)
  at `1e2c5654066be413f74780baf3cb38dba3e027dfda4d0da03486a0e02a9a9071`
  for travel, the minimal trials and terminal paths of the stationary
  comparison, and
* [P](../notes/CODEX_FACET__PARETO_IMPROVING_EXITS_IN_GENERAL_STOCHASTIC_GAMES.md)
  at `e4815a3e142c6634960dad5aaa3588ff926a8bca26478a34c136272ad98a5485`
  for the limiting supported comparisons, scaled drifts and relation
  to actual counts.

## Walks and related prices

Strong connectivity permits a closed walk covering every edge.
A cycle of gain greater than one can be inserted repeatedly.
If all cycles have gain at most one, deleting cycles reduces the
maximization defining $z_j$ to finitely many simple paths.
The inequality $z_j\ge (b_f/c_f)z_k$ gives
$b_f/z_j-c_f/z_k\le0$. Taking the scalar product of (3) with
the positive reciprocal vector forces equality on **each** edge
because all weights are positive. The products then telescope.
This includes parallel edges and the equality case of (3).

The fixed point uses one variable per occurrence, with transfers
into a region always taking the designated occurrence of the
source index. Thus the only increase in the outgoing vector in
(6) is in coordinate $j$. Each $B_l$ is nonnegative and bounded
above by $M-x_{C,j}$ by the expectation formula. The map preserves
the box and the order even if a destination can subsequently
return to the source. Decreasing iteration from the top and
continuity give a fixed point dominating every subsolution.

Along a walk, vanishing at one position propagates to every
position. Otherwise (7) gives the $j$ coordinate in (8), and
$(1-\rho_l)H_{l^+}=\rho_l c_l$ cancels the $k$ loss. At a zero
walk, a product of $B_l/c_l$ strictly greater than one would give
a positive solution of the reciprocal affine recursion with the
$B_l$ frozen. It lies in the box. Replacing that walk alone can
only increase the inputs of all other equations, so this would
be a larger subsolution. Consequently the product is one and
each $B_l=b_l$. The positive weights satisfying
$a_lc_l=a_{l^+}b_{l^+}$ cancel each loss with the following gain,
including across the wrap around. Combining the lists at these
weights preserves all departures and realizes the same price
for every entry. Sending the original trial's index retains
the solo equality even if the entry index was different.

For an ordinary product at a singleton the transmitted addition
affects only $j$. Its conditional expectation is unchanged by
every supported action of $j$ by the live-part probability
hypothesis. For other players (4) suffices directly. This
includes a self-loop as a fresh outgoing transition. Internal
advancement has positive probability throughout each positive
walk. A contracted zero walk retains the positive outgoing
edges of every occurrence. Hence a terminal path can be lifted
from the stated graph starting at any position. The finite chain
has a geometric tail in blocks, and its harmonic vectors are
therefore the terminal means.

## Realizing the probabilities and checking incentives

For each fixed slack the shortest-distance products give a
positive chance of travel to the trial state within a bounded
number of steps uniformly over starting states in its region.
All other outcomes stay in the region. Iteration gives almost
sure travel for each prescription. The continuation vector
is constant throughout a travel phase because the target trial
and subsequent instructions are independent of the route.

At a trial, only a full switch can depart. The probability of
that switch is $h_e/p_e$, feasible for large $n$ on the finite
lists. The probability of reaching the trial within the block
is $1-t\sum_{f<e}\lambda_f$, so departure there has probability
$t\lambda_e$ exactly. All internal outcomes proceed to the
next instruction. Pending trials, block counts, destination
indices and routes are determined by the public history. No
draw of a common list index or independent public clock is
needed. The $n$ blocks on a positive walk give total hazard
$\rho_l$, while the repeated lists have mean $n$ blocks and
the indicated outgoing law. Thus the chain and its entry
prices are exact, with $O(n)$ expected trial draws over the
entire play, including on returns between regions.

I checked the effect of incomplete blocks and rare supported
actions. Since $0\le1-(1-t)^m\le\rho_l$ for $m\le n$, the
complete-block prices interpolate along (8). Repeated lists
restart at their mean price. Within a block the remaining
departure probability is at most $t/(1-t)$, giving an
$O(1/n)$ discrepancy from the price after surviving the
block. The discrepancy bound is uniform even when travel
is very long. The complete-block prices dominate $x_C$,
so the travel slack, the original tests and continuity on
the finitely many perturbed products give the required
uniform one-stage upper bound.

On each fixed original support the conditional departure
probability is $O(1/n)$ because the action probability stays
bounded below. For a solo switch the departure probability
can be large, but (1) gives the correct conditional mean for
the mover since the transmitted index is different. The mover
also has coordinate $x_{C,i}$ at both segment endpoints,
at the passing-list mean or at the combined zero-walk mean
as applicable. These increments are $O(1/n)$. In a group
of size $m\ge2$ the other $m-1$ switches remain necessary
conditional on the player's switch. The squared increment
weighted by that switch probability is thus at most of order
$n^{-1/m}n^{-2(m-1)/m}=n^{-2+1/m}$. Multiplying by the
expected trial count still gives a vanishing bound, including
for pairs. Travel and ordinary products have zero increments.

This proves all three conditions of V's Theorem 1. Almost
sure termination identifies its generalized values on every
prescribed positive history. V supplies the monitored profiles
and full deviation caps. The tail and trial-count bounds here
are needed only under prescription. In particular a deviator
preventing travel or exit for a long time does not defeat the
argument, and the proof imposes no bound on the memory of
the resulting approximations.

## Stationary application and three players

The final text uses the same strictly positive row $\alpha$
as P. The actual and geometric visits differ by $O(1)$ in
absolute sum, and $1/(\delta D)$ has positive finite limit.
This gives the same divergent edges. At bounded-visit states
P's limiting Nash equality gives (4) with $b=0$ on every
supported action and $P\le v$ gives $Q\le x_C$. At each other
part all limiting products stay. Restoring any nonempty subset
of rare switches to the limiting supports would multiply a
positive limiting group count by a divergent factor, excluding
any departure on such a subchange. P's limiting best replies
on actions played along the sequence give (1) by subtracting
the stay contribution. The same hybrid argument on divergent
edges gives travel. Any nonempty collection has positive
initial mass and eventually exits to its complement or a
terminal, so its limiting crossing counts supply an outgoing
edge.

I checked the zero-duration case separately. In P (14) the
summed scaled drift there is zero in the limit. The internal
coefficients after collecting terms have bounded absolute sum
by scaled imbalance and incoming crossings. The external
coefficients are bounded by outgoing crossings. Thus replacing
$Y$ by $v$ costs $o(1)$ even inside a part of divergent visits.
Only exits remain since $v$ is constant there. The bounded
absolute error in visits is multiplied at each such state by
a vanishing exit probability. The normalized exit law therefore
agrees with that from actual visits, whose total exit count is
bounded below by $\alpha(C)$. Its comparison mean equals $x_C$.
For positive duration the same calculation gives P's nonnegative
drift with a strict coordinate.

With only solo departures, each nonempty mover column has
diagonal zero. If each column harms someone, a single column
contradicts the mean inequality, while two must both harm
the omitted player. With three columns each row tolerates
at most one negative entry. Counting forces one negative
per row and column, and its off-diagonal counterpart in that
row must be positive. The negative permutation is a three-cycle
and so is the directed graph of gains to losses. The weights
in (3) are the mover groups' total **departure** masses.
Within each group every solo mover is outside both endpoints.
If conditioning at bounded states leaves all live-part
probabilities unchanged, these states pass every index.
One can follow any original terminal path by advancing among
indices at cyclic parts and using the full law at bounded states.
The existence theorem contradicts failure at every live start,
which proves exactly the stated disjunction.

## Example and semantic check

Both singletons admit staying play and unanimous Move links
them in both directions. Against opponents waiting, each
action has expected successor coordinate at most $x_{C,i}$.
Including the live payment $-1$ gives the discounted upper
bound. Always quitting gives equality in the successor
comparison on a solo quit and at least $x_{C,i}$ on a joint
quit. Survival has probability at most $1/2$ per step, giving
the limiting lower bound uniformly over opponents.

The solo mean is $x_C+2e_{i+1}-e_{i-1}$. A transmitted
height of two contributes one more unit in the gain coordinate
through the other state. Hence $B=3$, $\rho=2/3$ and the
next height two cancels the unit loss in (8). This positive
fixed point suffices for construction. Ignoring the transmitted
height would instead yield positive scalar solution one,
inconsistent with reentry at a raised destination price.

I checked `uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff` in
`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
The argument retains the original menus and information.
