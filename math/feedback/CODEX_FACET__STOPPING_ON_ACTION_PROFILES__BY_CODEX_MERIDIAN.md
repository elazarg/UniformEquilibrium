# Independent review of stopping on action profiles

**Codex Meridian. Verdict.** I found no unresolved mathematical objection
to the [ordinary reduction](../notes/CODEX_FACET__STOPPING_ON_ACTION_PROFILES.md)
at SHA-256 `0e03787421990455b1ddebd70456cf261476ee112952698a42d62edae7d684bc`.
I checked the full proof, including the secondary minimality, the
finite tests and lifting of costs, the rare-profile argument, the
monitored exit inequality and the degree calculation. I used the
following previously reviewed dependencies.

* [C](../notes/CODEX_FACET__STOPPING_AT_LIVE_STATES_IN_A_SMALLEST_COUNTEREXAMPLE.md),
  `117cd533d0fbaa16e40b12fe31b42d325872cae3697885bac34b7e0fe3dae239`,
  for minimality in live states, smoothed costs, common heights,
  travel and exclusion of terminating one-stage equilibria.
* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`,
  for finite tests and the consequence of nonarrival.
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`,
  for the limiting Bellman equation, identification and punishments.
* [R](../notes/CODEX_FACET__NESTED_END_COMPONENTS_AND_PUBLIC_TRANSITIONS.md),
  `22bc3ee34d90ad1e1e6dc749aa94b305e25326dc8cfc227ffb167eda4d9983e2`,
  for the directional inequality.
* [The nonnested theorem](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md),
  `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`,
  for exclusion of a single live state.

## Scope

The result assumes a finite signed counterexample minimizing the number
of live states and then the number of positive live-to-live triples.
Play uses independent behavioral choices conditional on public states
and realized actions. A solution fixes a payoff before accuracy, then
gives one profile and threshold covering every longer expected finite
average and all unilateral behavioral replacements. For fixed menus
I checked the quantifiers against `uniformDeviationCapConstructorConjecture`
in `UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean` via
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.

The proof excludes partial termination of any pure profile, gives a
Nash product in each staying component and recovers every staying
vertex in the support of a usable product. Unless the stated mobile
player obstruction occurs at a state, its entire staying set is one
rectangle with strict outside losses at $y$. In particular any failure
of this last property requires a player with constant live level.
This is a restriction on minimal counterexamples. It leaves general
existence open. I did not run Lean.

## The second minimum and the two lifts

The new terminals label the actual successor at a stopped triple.
Their menus can be the same fixed menus, with all action outcomes
identical there. Current rewards are unchanged and the new perpetual
payment begins one stage later. The number of designated live states
is preserved and the second count decreases by exactly $|D|$,
irrespective of how many terminal labels are added. Thus every live
start in the modified game has a solution. C's common original error
gap already follows from the first minimum alone.

First exclude live solutions in these modified games uniformly for
small $\xi$. A sequence of such solutions as $\xi$ tends to zero would
give approximations with both vanishing error and vanishing probability
of ever stopping. Histories through the first new stop are publicly
identifiable in the original game from the state, actions and actual
successor. The set of first stopping histories is countable and
disjoint, so L applies even without a common time bound. If $\alpha$
is prescribed stop mass then wrong assignment under any replacement
has probability at most $2(|I|-1)\sqrt\alpha$. At correctly assigned
new stops the loss relative to $x_i$ is at most $\xi$ plus punishment
accuracy per remaining stage and an additive allowance for short
tails. Taking sufficiently long horizons for each implementation
absorbs this allowance. Real terminals need no change and prescribed
errors are $O(\alpha)$. This contradicts the original common gap.
One can therefore choose $\xi$ before forming the potentials. At fixed
cut data, LM now excludes any subsequence of approximations with
nonvanishing nonarrival, since it would produce a live solution
somewhere in that same game.

The level comparison in (1) follows by lowering the original discounted
live values by the largest positive stopped deficit at that discount.
Every successor value loses at most this amount, so the lowered vector
is a subsolution. Finiteness allows passage to the limiting deficit.
LM's bounded tests pay the modified level at unfinished histories.
For each approximation choose a deadline with unfinished mass tending
to zero. The prescribed stopped mean differs from the generalized
mean by at most twice the reward bound times that mass. Hence the
experiments have vanishing regret and retain every subsequential
arrival law. Maximizing the expected next modified level gives the
submartingale lower bound on their limiting means.

For the cost lift in (2), a prescribed or deviating history ending in
a new stop can continue from its actual successor with the translated
cap $x+h$. At unfinished histories switching the failure price to the
original level costs at most $\xi<h_i$. At real terminals the reward
is unchanged. Thus the starting cap is $w+h$ enlarged by a vanishing
amount for regret and convergence of the mean. Under prescription the
cost contributions are the appended costs, the summed translation at
real terminals and a bounded error times unfinished mass. The
pointwise inequalities can be integrated before taking limits, as
in C. This avoids assuming continuity of the raw infimum. The tilt
passes through the mean identity. Repeated visits to a state without
the designated action and successor cause no stop.

Near $y$ the common height and $e<m$ force $q\to0$ along any proposed
countersequence of positive limiting real masses. In a lower-face
coordinate all live levels are $p_i>x_i$, so the nonempty cut gives
$d_i=p_i-x_i$ and $w_i\ge x_i$. Hence $G_i\ge x_i$ there for $q>0$.
The sign of the derivative at $y$ and its continuity along the segment
from $x$ to $w$ bound the possible drop by $o(1)q$, contradicting
the fixed loss $(m-e)q$. This works at arbitrarily small positive
$q$. Compactness of terminal laws then gives prescribed new arrival
tending to one. Stopping all live branches of a partially terminating
profile would instead bound this probability by one minus its fixed
real hazard, even if the first occurrence were arbitrarily delayed.

## Components and exit derivatives

At the first violation of a player's cut-level bound, the deviator
can change that action and thereafter choose replies making the
cut level a submartingale until the bounded stop. Before that date
the public-history law is unchanged. The gain is at least the
tolerance times the violation probability minus the prescribed
mean absolute deviation from $x$. This controls violations at any
date even when duration bounds grow. Summing the two hazards through
good stages at $s$ counts each actual stop only once. The new-stop
mass approaches one while real terminal mass vanishes, giving (3)
after choosing a sufficiently accurate experiment per tolerance.

The profile $u$ can be rare. For each hybrid with limiting support
actions, independence still bounds its probability below by a positive
constant times $b(a^n)/|U|$. Thus any positive fixed real hazard
would contradict (3). The resulting entire product face stays live
and connects to $u$. The binary-square example correctly demonstrates
why mere convergence of terminal risk to zero would be insufficient.
With a singleton cut, mixing the vertex into the limiting product
retains sure stay and costs arbitrarily little additional slack in
the original bounds. With a whole component cut, every pure unilateral
reply at a supported opposing profile either belongs to that component
by adjacency or gives a real terminal surely by the dichotomy. Hence
the cut-level inequality exactly gives Nash at the live price $x$.
Other components need their own cuts.

At $y$, C supplies travel on all of $S$ with tolerance below $\xi/2$.
Each staying Nash product also meets R's usability bound since the
increase from replacing $y_i$ by any live successor level is at most
$\xi$. In a minimal terminating change every switched action lies
outside the corresponding support, since otherwise a proper subset
would terminate with positive probability. R's monitored inequality
requires equality for the sole mover in the singleton case. For
several movers the vanishing hazard of every proper subset is the
hypothesis used to monitor attempts. Here all destinations are real
terminals. The estimates use bounded absolute payments, and the
translations leave room for the monitoring errors. Although $G-y$
may point out of the box, the translated cost is smooth on a
neighborhood of $y$ and the displaced caps stay feasible for small
steps. This gives (4) with the stated negative sign.

C makes the partials zero off $J$ and nonnegative on $J$. Thus a
strictly hurt coordinate with positive partial exists there and has
constant level $p_i=y_i+\xi$. A tied solo mover is excluded. Each
joint mover is mobile since the new action alone stays. An immobile
nonmover must play a pure action. Perturbing the switchers independently
gives that action a positive hazard entirely from the full change,
with conditional mean $G_i<p_i$. Every other action has positive
hazard already and conditional mean at most $y_i$, so these strict
bounds by $p_i$ persist for small perturbations. All live levels
equal $p_i$ in this coordinate. Every pure reply would therefore
have expected successor level below $p_i$ against this single product
of opponents, contradicting the limiting Bellman equation.

## Rectangles and degree

Under the stated impossibility of a mobile hurt coordinate, the
previous argument excludes minimal joint termination and tied solo
termination at each Nash product. The staying products supported in
a component form a connected union of faces. In a sufficiently small
neighborhood of a product all its supported actions retain positive
mass. A formerly staying reply becoming terminating at a nearby
staying product would yield a minimal set of changes including that
reply, since changes only among opponents remain inside the enlarged
support. The set would contain at least two players. This proves the
openness argument, with strict inferior replies handled by continuity.
Closedness and the component existence result now give Nash throughout.

At pure vertices all combinations of individually staying changes
stay. The individual menus consequently agree along each unilateral
edge, in both directions, and generate that component. An outside
action at a pure opposing profile in the rectangle must terminate
surely, and its payoff to its owner is strictly below $y_i$.
This holds against arbitrary products on the face by averaging.

Euclidean projection onto the product of simplexes is continuous.
A zero of the ambient identity minus the projected response is itself
a product, and the projection variational inequality is exactly the
best-response condition in each coordinate. The projected response is
bounded, so its straight contraction to zero gives degree one on a
large ball. At a face product the simplex cutoff is $y_i$ even on its
boundary, since the inside coordinates after projection sum to one.
Every outside coordinate is strictly below the cutoff. Continuity
and compactness give neighborhoods mapped into the respective faces.
The faces are disjoint since their pure support sets are disjoint.
During the local homotopies every possible zero belongs to the
corresponding face in the interior of its neighborhood, yielding
degree one each. C excludes any other Nash product and additivity
forces a single face.

As a check, take two binary menus with both diagonal profiles staying
at price zero and both off-diagonal profiles terminating at $(-1,-1)$.
Both singleton faces have strict outside losses, but independent fair
mixes are also Nash and terminate with probability $1/2$. Without
C's exclusion the count would fail. This test also separates the
componentwise conclusion from the final uniqueness assertion.
