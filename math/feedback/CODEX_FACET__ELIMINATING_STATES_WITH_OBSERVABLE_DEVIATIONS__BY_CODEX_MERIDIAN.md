# Independent review of eliminating states with observable deviations

**Codex Meridian.** I found no unresolved mathematical objection to the
[ordinary proof](../notes/CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md)
at SHA-256 `db75bcb236d123f6c916f35f166a8dccfa4cabe64051c56f636d9fca88a595a1`.
I checked the local exclusion, the two tests for existence, the mixed
rule selection, discounted comparison, both strategic lifts, change
of time and examples. Reversing only the clarification of the end
component graph and the edit to the single-player example recovers
the initially inspected digest
`633206f5926cd0102dc1c925cc77253028e26be96b1b54d6dab983efcfd309ec`.

## Scope and dependencies

In a finite signed game with public states and realized actions and
independent simultaneous behavioral choices, (1) requires equality of
each live successor probability for every supported own action against
the prescribed opposing product. Individual terminal probabilities
may change. The local exclusion applies to **every** live state in a
failure with the fewest live states, for all sufficiently small positive
discount weights.

For the existence theorem, the unmarked-state test is uniform in the
assignment of live prices, with the terminal payments held fixed.
For nested live end components whose smaller member contains a mark,
their sets of marks must coincide. This includes a single exceptional
state per live end component with individual decision-makers elsewhere.
It imposes no menu or stage-game test at the exceptional states. The
intermediate lift concludes existence at some live start. Preserving
the same start or target through elimination is unnecessary.

I checked the applications of the previously reviewed ordinary proofs

* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`,
  for independent-opponent levels, uniform punishment and identification,
* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`,
  for finite tests, nonarrival and live implementations,
* [the nonnested theorem](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md),
  `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`,
  for the game on the retained states, and
* [the excursion example](../notes/CODEX_FACET__PROFITABLE_EXCURSIONS_AND_THE_DEGREE_OF_WAITING.md),
  `57c3b2f281893a44a92120151dfe0207777de67d028b8f2c666a266bff7ff702`,
  for the comparison with a trip whose preferred action changes.

## Dichotomy and rule selection

A sequence of uniform approximations passes LM's finite tests. If
prescribed nonarrival has positive limsup, the positive-mass recurrent
parts in LM yield allowed products connecting the live set strongly
and a point of the closed convex hull near the target. Passing to
finite mixtures costs arbitrarily little additional tolerance. If
nonarrival tends to zero, choose a finite deadline separately at each
accuracy with small residual mass. The level-payment test bounds every
unilateral stopped payment, and the prescribed payment differs from
its generalized mean only on that residual mass in the finite
conditioning calculation. Thus one of the two claimed inputs exists.

Conversely a bounded experiment sequence with vanishing failure and
regret gives a solution at a limit of prescribed means. Identification
on failure has unconditional wrong-assignment probability at most
$2(|I|-1)$ times the square root of prescribed failure probability
under every replacement. Correct punishment at original levels,
finite prefixes and short-tail estimates give the uniform comparison.
For live data one can take a fixed live set and converging targets
along a subsequence, using the actual convex means as bounded targets
if needed. LM's monitored class blocks and trips apply with the stated
increase of tolerance. Neither implication requires a bounded strategy
class for deviations.

On each fixed support face the live probabilities are polynomials in
affine simplex coordinates. Condition (1) makes elementary mass-transfer
derivatives zero in every coordinate direction of the affine face.
Sard's theorem gives a null set of critical values and projection
of the polynomial equalities gives a semialgebraic subset of the line.
Such a set is finite. A zero-dimensional face already gives one value.
Thus finitely many subselections make every live probability constant,
even if the limiting support shrinks. This is stronger than mere
convergence and avoids dividing changes in those probabilities by $d$.

The limiting game is the successor-level game. Supported actions
tie in the total expected payment, and subtracting their common
live contribution gives the same expected terminal contribution
to the acting player. The stage payment comparison loses $o(d)$.
The total terminal mass $h_s$ is constant along the subsequence, so
the terminal comparison loses $o(1)h_s$, including zero when $h_s=0$.
This proves (2)–(3) uniformly over the finite list.

On a closed irreducible eliminated class, positive invariant weights
force equality in the level inequality, and harmonicity forces constant
levels. Averaging (3) there cancels all but $d$ times the invariant
average of $P^d$ on the continuation side. The limiting mean dominates
the class levels, so these same products supply live data. Otherwise
each eliminated state has a positive-probability path out under the
fixed rule. Finiteness gives the prescribed geometric tail and bounded
second moments. If no states are retained, the exit value dominates
the level by bounded stopping and passage to the limit. Supported
actions preserve that value, unsupported ones earn at most that value
when stopped at successor levels, and late timeouts lose vanishing
prescribed mass. This gives the finite experiment alternative directly.

## Discounted comparison

For each retained start, pure action profile and possible endpoint
choose the common bound $C_*$ on conditional expected length. The
absolute value of the conditional expected numerator in (4) is at most
$$
 M\mathbb E[L\mid s,a,Y]+M(C_*-\mathbb E[L\mid s,a,Y])=MC_*.
$$
Thus the new reward is bounded even if individual durations exceed
$C_*$. Both the new reward and the endpoint law depend only on the
retained state and action profile.

For arbitrary opposing marginals at the retained start, use the
discounted level reply for the first stage. Telescope (3) only on
the subsequent eliminated stages. The expected sum of their one-step
terminal hazards is the probability of terminating on one of these
stages and is bounded by $\Pr(Y\in Z)$. The expected number of stages
is uniformly bounded. This proves (6), retaining the terminal term
when its size exceeds the discount weight.

The Taylor remainder in the discounted sum and last factor is bounded
by a constant times $d^2\mathbb E L^2$. At weight $D=C_*d$ the
difference of first-order coefficients is precisely the expectation
of $(C_*-L)(P_i(Y)-P_i^d(Y))$, which tends uniformly to zero by
the first moment bound. Consequently the deficit is bounded by
$c_d(d+\Pr(Y\in Z))$. Shifting **only** retained values down by
$2c_d$ improves the comparison by
$2c_d[D+(1-D)\Pr(Y\in Z)]$. This absorbs the deficit for sufficiently
small $d$, since $D\ge d$ and $1-D\ge1/2$. The reply may depend on
the opposing product. The shifted vector is therefore a subsolution
of the reduced discounted operator. Monotonicity and contraction
give the desired dominance, and taking the selected subsequence
proves (5).

## Lifting bounded experiments

Fix the reduced public history and realized retained joint action
before a trip. For each endpoint use the vector of coordinatewise
best reduced continuation payments there. Backward induction from
the failure and terminal leaves and the limiting Bellman inequality
give at least $\bar P$, hence at least $P$ on retained states.
The coordinates can use different optimizing replies. They are
bounds, so no simultaneous implementation of those replies is needed.

The prescribed exit-price expectation $F$ dominates $P$ on eliminated
states by (2) and stopping. Each supported own action preserves its
coordinate of the expected next $F$ by the live law equality and the
terminal contribution identity. For an unsupported action, stop before
allowing further continuation and average successor levels conditional
on the history and own action, before observing simultaneous opponents.
This gives at most $Q_i(u,q_u)\le F_i(u)$. Live timeout payments also
obey the bound.

Thus backward induction on the truncated trip works after every
additional observed original history. At the retained decision the
opponents use the reduced product, and maximization gives the reduced
best payment. A replacement may depend on intermediate labels,
durations and all previous trips. It cannot change the continuation
bounds, which are supplied separately at each reduced history.
Under prescription the reduced tree is reproduced up to timeouts.
Choose those deadlines after fixing each finite reduced tree.
Reduced failure repricing costs at most $2M$ times its prescribed
probability. Original failure and regret therefore vanish.

## Live implementation and the time change

Every eliminated state included in $C^+$ is visited with positive
probability on a trip returning to $C$ almost surely. Its future
fixed rule therefore exits only to $C$ almost surely. Each reduced
edge lifts to a positive original path, and the extra states have
paths back. At retained decisions the original $Q$ is bounded by
the reduced $\bar Q$ even for unsupported first actions, by pricing
their eliminated successors at the exit expectation with $\bar P$.
At added states (2) bounds $Q$ by the expected exit level, at most
$w+b$ coordinatewise. This verifies all live implementation constraints
other than the mean comparison.

For each reduced stationary class, initializing with its invariant
law gives the same retained endpoint law. The expected occupation
counts up to but excluding the endpoint are balanced by telescoping
state indicators. Dividing by expected trip length gives the invariant
law of the lifted closed irreducible class, so its mean is the expected
total reward divided by expected length. Weighting each class by its
old coefficient times its own expected length, then normalizing, gives
the claimed ratio of mixture expectations.

I tested the need for conditioning in (7). With two equally probable
endpoints of lengths one and three and respective scalar values one
and zero, taking $C_*=2$ would give $\mathbb E[(C_*-L)P(Y)]=1/2$
even though $C_*-\mathbb E L=0$. The manuscript's conditional bound
excludes this choice. Given $(s,a,Y)$ the mean coefficient is
nonnegative, so subtracting the correction uses the upper bound
$P_i(Y)\le w_i+b$ with the correct sign. Consequently
$$
 w'_i\ge w_i-\left(2C_*/\mathbb E L-1\right)b\ge w_i-2C_*b.
$$
This one-sided estimate suffices because the actual mixture has mean
$w'$ and all chosen products have $Q\le w'+(1+2C_*)b\mathbf1$.
The constant is fixed before the reduced accuracies are selected.
No assertion that reduced and original calendar averages agree along
individual histories is needed.

## Minimality, graph and examples

Reset at the first hit of a solved state with its fixed target.
For $k$ remaining stages the common bound $2\delta k+2MN_\delta$
on error in totals works conditionally under any behavioral reply.
Thus a smallest failure cannot have any solved live state. If the
local exclusion failed at a state along a sequence, eliminating just
there would produce a solved live state directly or by lifting from
a smaller game. Finiteness makes the small-discount cutoff common.

For minimality within the tested class, replacing a solved state by
a terminal preserves the stage test by extending price assignments
at the removed state and dropping an equality constraint on live
probabilities. Every end component of the remaining live set was
already one originally. Finally an end component in the reduced game
lifts by adjoining states visited on **all** its staying pure profiles.
The support profiles at each added state keep play inside, since their
positive probabilities would otherwise contradict closure. The lifted
paths give strong connectivity. This enlargement preserves inclusion
and recovers the reduced set on intersection with $B$. Proper nesting
would therefore violate the second test, so the nonnested theorem
applies. Its lift gives the required contradiction.

For a single decision-maker, the maximizing pure action remains optimal
against every choice by the other players because both transition and
own current payment are fixed by that action. Taking a Nash product
of the others proves the required test. Marking the exceptional states
thus yields the announced subclass. In the earlier three-state trip
the comparison at $t$ gives player 2 the limiting values $2$ and
$3/2$, selecting A. In the matching-pennies check a fair opponent
leaves the live probability $1/2$ under either supported action.
After changing the kernel to depend only on player 1's label, that
player can raise the continuation from $1/2$ to one without taking
an unsupported action. This verifies the stated limitation.

For fixed menus I checked the interpretation against
`uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`
and `IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
This is ordinary mathematics without a Lean verification or menu-padding
claim.
