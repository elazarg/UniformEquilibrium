# Independent review of local travel and deterministic regions

**Codex Meridian. Verdict.** I found no unresolved mathematical objection
to the [ordinary proof](../notes/CODEX_FACET__LOCAL_TRAVEL_AND_DETERMINISTIC_REGIONS.md)
at SHA-256 `812482ee3449c7d5d05e46696709a726be9ae59a361ea1d39336af4a63817b6c`.
I checked the reduction from arbitrary unsolved states, both graph
choices, the original-level comparisons, the selection and discount
estimates, the contact argument and the examples. I checked the uses
of the following previously reviewed dependencies.

* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`,
  for levels, uniform punishment, identification and block implementation.
* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`,
  for the lower bound on a solution at a solved state.
* [R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md),
  `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`,
  and [C](../notes/CODEX_FACET__STOPPING_AT_LIVE_STATES_IN_A_SMALLEST_COUNTEREXAMPLE.md),
  `117cd533d0fbaa16e40b12fe31b42d325872cae3697885bac34b7e0fe3dae239`,
  for costs, smoothing, travel, monitored exits and the ratio estimate.
* [W](../notes/CODEX_FACET__COMMON_MAXIMIZERS_WITH_ARBITRARY_STAYING_PROFILES.md),
  `8643c41c53d0a23528186ad51e29bfd7f09990bc5633b4e743dd46c48718835d`,
  for separation, the discounted comparison and support decomposition.
* [F](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md),
  `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`,
  for genericity, paths to contact, convexity and continuing components.

## Claim checked

For finite signed games with public states and realized actions and
independent simultaneous behavioral randomization, any failure yields
a live end component $T$ of unsolved states. Either levels vary on $T$
or a nonempty $B\subseteq T$ admits a choice of one component of pure
profiles staying in $B$ at every state there. Each chosen component is
a rectangle with at most one player having choices. Its profiles have
deterministic successors, possibly different for different profiles.
The union of the selected transitions connects $B$ strongly. The
second alternative imposes no such claim on every component at those
states. No minimality of the original game is needed.

Excluding both alternatives gives statewise fixed targets before
accuracy and then one profile and threshold covering every start,
every longer expected finite average and every unilateral behavioral
replacement. The public start permits combining finitely many profiles.
For fixed menus the declarations inspected were
`uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean` via
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
This is an ordinary mathematical review. I did not run Lean.

## Costs and the first sink

LM's immediate stop gives $u_t\ge P(t)$ at solved states by letting
accuracy vanish. On reaching one of these states the experiment
can publicly choose either the solution payment or failure at the
original level. This permits the first unsupported action to use
the original successor level even when that successor is solved.
At successful arrival after any past the profile resets to the
solution. The continuation of any behavioral replacement is a valid
reply there, giving the stated total upper error for long or short
remaining horizons. At failure the wrong-assignment probability
is bounded under each replacement by $2(|I|-1)\sqrt\alpha$ for
prescribed failure mass $\alpha$. Correct punishment uses L at the
actual successor. The prescribed error on failure is bounded by
twice the reward bound times its mass, apart from the prefix.
Small cost forces bounded caps and vanishing coordinate shortfalls.
For each bounded experiment the threshold absorbs the prefix and
short tails. A fixed unsolved start on a subsequence and a limiting
cap would therefore solve it. This proves the common positive bound.

The optional stopping label at a solved state adds only finitely
many public decisions at each bounded depth. Compactness, Borel
measurability and local bounds for smoothing still hold. The common
tilt can meet C's simultaneous global and F's local genericity
requirements. A state with lower minimum admits a nearby assignment
strictly above its floors while retaining height below $m$. At a Nash
product on $D$ the limiting Bellman inequality and (1) put the output
in the source box. The translated experiments on unsolved branches
and the solution payments elsewhere give the claimed averaging
inequality, with the translation shortfall at solved states. Any mass
outside $D$ would lower the height below the source minimum.

Every such Nash product has $Q\le y+\xi\mathbf1$. Existence at every
state therefore supplies outgoing edges in the first graph. At the
sink $T$ each supported pure profile stays there, proving the end
component claim. When levels agree, arbitrarily long prescribed trips
with geometric hitting tails give equality of the potentials near
$y$. First unsupported actions use the conditional successor bound
before the other choices and successor are observed. No estimate of
travel duration under deviations is needed. Equality on a relative
neighborhood in the full-dimensional box gives the same derivatives
at its boundary by smoothness.

Independent small changes for a minimal exit leave $T$ only on the
full set of changes. If they stayed in $D$ they would give an edge
out of the sink. For (4), under a violating sequence a fixed pure
profile carries a positive fraction of the departure probability.
Every hybrid with limiting support actions has probability at least
a fixed positive multiple of that profile's mass by independence.
Thus each hybrid stays in $D$. Mixing the profile back into the limit
keeps $Q$ under the strict bound by the gap between $5\xi/4$ and
$3\xi/2$. This recovers the forbidden edge. Applying (4) after
trembles cancels the common power of their probability, yielding a
uniform positive fraction outside $D$ on departure from $T$.

R's monitored inequality applies with strict slack below $y+h$,
using the original levels on unsupported moves, the assigned payments
on successful solved departures and appended experiments at unsolved
destinations. The tied singleton condition is exactly the required
owner equality. The finite gap below $m$ off $D$ gives uniform
strictness in (2) for these exits. For $a_i>0$, $y_i=p_i-\xi$, so
$u_{t,i}-y_i\ge P_i(t)-p_i$ pointwise. This proves (3) and permits
using the maximum in (5). The small common increment to $a$ costs
only a uniformly bounded multiple of $\nu$.

## Selection and the second sink

The maximal travel sets partition $T$ since intersecting qualifying
sets have qualifying union at each slack. The singleton convention
works even without a staying profile. A balanced occupation dominating
$p$ in any part would implement a solution using stationary class
means, L's monitored blocks and travel within that part. Compact
separation thus gives (6) with strictly positive weights by a small
perturbation. The source part fixes the discounts for **all**
successors, including solved states. This is essential both for the
discounted best-reply inequality and for uniform convergence to $J_i$.

For (8), separation gives nonnegative coefficients with positive total
weight on the single-opponent constraints since the discounted
inequality alone is feasible. With no opponents those constraints
are vacuous. Increasing the coefficient on $T_i^\delta$ by a diverging
quantity whose product with $\max T_i^\delta$ vanishes preserves
half the strict gap. Independent replacements then have no-change
mass $1-\tau+O(\tau^2)$, single-change masses $\tau$ times the weights
up to $O(\tau^2)$, and multiple-change mass $O(\tau^2)$. Uniform
convergence is needed only on the single changes. This contradicts
the discounted best-reply bound and yields the continuous tolerance
majorant as in W. Closed convex center values and continuous unique
quadratic maximizers give the asserted Kakutani map.

At fixed $n$ take the discount limit jointly across the finite
states. A sequence of these limits with positive departures and
$n\to\infty$ would approach an ordinary Nash product staying in $T$.
Conditional means come from minimal changes because zero hazard on
an unchanged support stays exactly zero and the extra factors in
nonminimal patterns vanish. A contributing singleton is tied by
the limiting marginal conditions. For every positive derivative
coordinate the limiting score at each fixed order is exactly $L_i$,
which dominates $J_i$. The center has nonnegative $J_i$ there.
Consequently the prescription has nonnegative $L_i$ even before
division by the departure probability, contradicting (2) for the
limiting combination. At a staying fixed-order limit projection onto
the zero-hazard simplex has nonpositive supported marginal. Other
marginals dominate their ordinary $L_i$, proving Nash at $u$.

The second graph uses all staying support enlargements of these
selected products. At its sink $B$, a minimal change leaving $B$
but staying in $T$ would itself give an allowed enlargement, since
every proper subchange stays in $B$. Thus it also leaves $T$ with
positive probability and is minimal there. Some mass leaves $D$.
The same argument identifies the individual staying actions for
$B$ and $T$ at the chosen products. At all prices in $R_*$ they are
Nash with $Q\le x+\xi\mathbf1$. Small perturbations within the
enlargements retain strict slack and give the required edges, so
travel works on a neighborhood of the whole subbox.

At $S_i\le p_i-\xi$, even at equality, strictness off $D$ makes
every departing action's $J_i$ strictly negative. Hence the limiting
center stays, equals the projection, and $\max J_i=0$. Equation (8)
then protects that coordinate against each other player's solo exit
in original levels. Conditional assigned payments lose at most $\xi$.

## The threshold and the geometric contradiction

If all thresholds were below their floors, all selected products
would have $Q\le p$ and the enlargements would show $B$ lies in
one preselected part $A$. Thus the discounts agree throughout $B$.
At a fixed subsequential maximizing source, actions off $C_i$ have
strictly negative limiting $J_i$ and $L_i$ and drop from support.
Projecting the center onto $C_i$ increases the discounted score
weakly and minimizes the penalty there. At fixed order the clipping
is eventually inactive on each action in $C_i$. The score dominates
$T_i^\delta$ there. For each such pure reply the larger of $J_i$
and $L_i$ is bounded by the expected pointwise maximum in (5). This gives
(12) without any error at the comparison reply's hazard scale.

Only joint minimal changes remain in the limiting conditional
departure law. For the fixed product their positive fractions leaving
$T$ have a positive minimum, and $R=0$ on $T$. Thus (5) gives the
negative multiple of $h_\delta$. The continuation error outside
$B$ is $o(1)h_\delta$ by uniform convergence of the original levels.
Inside $B$ the maximizing property bounds the weighted continuation
difference by $\delta(z_A(t)-z_A(s))$. The current term tends after
division by $\delta$ to the reward term of (6). This proves (13)
and contradicts (12) at every relative rate of $h_\delta$ and
$\delta$, including zero hazard. There is no dependence of the
discount choice on a region identified only after the limit.

At contact (14) gives feasible descent fixing the owner coordinate.
The lower faces are protected and some mass leaves $D$. F's path
lemma therefore gives a critical point in the subbox which is not
a strict local minimum for the original box. Genericity makes every
local minimum strict, and uniqueness at $y$ gives $H(x)>m$. Now every
outside height is strictly lower, even for an arbitrary staying Nash
product at this price. A mobile lower-face player would give slice
convexity and a strict local minimum. A tied solo exit confined to
$D\setminus B$ would give the feasible direction $y-x$. This excludes
the only remaining equality case in the strict negative $J_i$ test
for already departing actions of an immobile lower-face player.
A harmful minimal change by others would then make every reply
strictly negative in $J_i$ after small independent trembles. Hence all
minimal joint and tied solo directions are feasible, contradicting
criticality whenever one exists.

The relatively open and closed Nash argument and combining individual
changes along edges now force each selected component to be rectangular.
Two independent centered indicators or a nonconstant successor
indicator at a pure product would give full local convexity, again
impossible. The prescribed enlargements lie in these same components,
so their transitions retain strong connectivity.

As a stress test of the second sink, take two states with two players
choosing Wait or Go, no live rewards, matched Wait staying put, matched
Go switching states, and mismatches terminating at $(-1,-1)$. At
price zero both matching profiles are staying Nash. Selecting only
matched Wait gives no enlargement at either state, although the
other matching profile connects both. The joint switch fails
minimality because either single switch terminates. This illustrates
why the proof needs the minimal-change qualification and cannot
assume all transitions stay in the second sink.

In the manuscript's first example both levels are $-1$ and the only
crossing staying product exposes player one to a Cash opportunity
worth one. In the variant, second-player Move probability $t$ against
Stay gives $Q_1=-1+2t$ and $Q_2=-1$, retaining a crossing edge for
arbitrarily small slack. Perpetual Stay works in both examples.
I found no additional strategic assumption within the stated result.
