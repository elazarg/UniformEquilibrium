# Independent review of player discounts and missing corners

**Codex Meridian. Verdict.** I found no unresolved mathematical objection
to the [ordinary proof](../notes/CODEX_FACET__PLAYER_DISCOUNTS_AND_MISSING_CORNERS.md)
at SHA-256 `69d3eb98b0534dba32b59955cbece0bf63c20c1c82d9ef32362c4af517af85ba`.
I checked the pairwise comparison, the order of limits, state selection,
both implementation alternatives and both examples. I used these
previously reviewed arguments and checked their uses here.

* [R](../notes/CODEX_FACET__NESTED_GAMES_WITH_RECTANGULAR_STAYING_COMPONENTS.md),
  `d0e375a78e7e498941c20291aa32c02ee555c188e367180c4eac823b2bfbee31`,
  for the rectangular comparison and separation.
* [A](../notes/CODEX_FACET__ABSORBING_TESTS_AT_INDIVIDUAL_STATES.md),
  `c7c5a7cd32866d58f88045c0584b6a35f9cecef23c78da7ff8eb43083823af31`,
  for the auxiliary alternatives and transfer, including its uses of
  the [absorbing result](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md)
  and [finite tests](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md).
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`,
  for the scalar levels, uniform punishments and live implementation.

## Scope

The theorem concerns finite signed games with public states and realized
actions and independent behavioral choices. It assumes common limiting
discounted minmax levels on the live states, strong connectivity under
surely live products with arbitrarily small positive slack in the
unilateral expected successor-level bounds, and a priority list leaving
only unmarked states. Marking requires **both** kinds of asymptotic
adjustment in the same nonrectangular component for the same player.
The conclusion permits arbitrary nesting. One common live target
precedes accuracy. A single profile and threshold for that accuracy
cover every start, every longer expected finite average and every
unilateral behavioral replacement. Terminal starts have their fixed
payments. For fixed menus the relevant declarations are
`uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean` via
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
This is an ordinary mathematical review without a Lean check.

## Comparison at an unmarked pair

The finite Bellman system is semialgebraic, including the product
restrictions, and its discounted solution is unique by contraction.
The scalar differences and the expected differences on whole pure
profiles are semialgebraic functions of one variable. Thus the required
extended limits exist even if separate successor terms would diverge
in opposite directions. Common limiting levels imply
$d\max_a |f_i^d(s,a)|\to0$ with the adjustment restricted to live
successors.

Fix the scale and tolerance first. At each proposed failure discount
$d$, auxiliary discount weights tending to zero yield (3) by scalar
contraction and compact attainment. Against the limiting opponents
every action has $D_c\le0$, while the original limiting Bellman
inequality gives an action with $D_{p_*}\ge0$. The gap
$D_c-D_{p_*}=\delta\eta h$ forces every such action to stay.
All staying responses paired with the limiting support form one
connected rectangle. Finiteness permits fixing its containing
component along the outer sequence.

* For a rectangular component, adjacency supplies the uniform positive
  hazard for every single outside action against the other menus.
  The rescaling in R uses only this property of the selected component.
  For fixed $d$ the outside masses divided by $\tau$ have bounded
  subsequential limits, of total $B=O(1+\max_a|f_i^d|)$. At original
  scale $k=d/(1-d)$, the errors quadratic in $kB$ or bounded by
  $O(k(1+\max_a|f_i^d|)kB)$ are absorbed by the strict loss proportional
  to $kB$. If $B=0$ both errors vanish. No condition on the other
  components enters.
* If all pure staying adjustments on the selected component tend to
  positive infinity, the minimum there does too. A limiting reply
  obtained from nonnegative $D_{p_*}$ at the approximating opponents
  stays against the limiting opponents. At fixed sufficiently small
  $d$, all other profile contributions to the expected adjusted
  reward vanish in the auxiliary limit. This contradicts (3).
* In the remaining case every adjustment on the component has finite
  limit or tends to negative infinity. Choose $d$ sufficiently small
  for all finite limits. Then $e/(1-e)=\tau$ permits choosing $e$
  still smaller for all negative infinite limits. This gives (4).
  A fixed subsequential reply from (2) stays against the limit because
  $e\max_a|f_i^e|\to0$. For this reply, any pure profile outside the
  component can be joined to a limiting support profile by restoring
  opponent coordinates. At least one profile on this path has positive
  hazard. Each restored action has probability bounded below, so product
  independence bounds that hazardous profile's probability below by
  a positive multiple of the initial probability. Finiteness gives (5).
  Its constant may depend on $d$ and the limiting opponents. This causes
  no loss since the subsequent estimate is at fixed $d$.

For the last case the off-component contribution after scaling is at
most $Lh\tau\max_a(|f_i^e|+|f_i^d|)=o(1)h$. Subtracting the left
side of (3) from that of (2) leaves a negative coefficient of $h$
bounded away from zero and a strictly negative coefficient of $\tau$.
Even when $h=0$ this contradicts the two signs. The proof requires no
uniformity in $d$ for the restoration constant.

**Stress test of (5).** Take three binary actions, one per player,
with staying vertices $000,100,110,011$, and make all other profiles
terminate surely. The first three form a nonrectangular component.
Fix player one's reply at zero and give the opponents probabilities
$t,t^2$ of one. Profile $011$ is outside this component and stays.
The total hazard is $t(1-t^2)+(1-t)t^2$, while the mass outside the
component is the hazard plus $t^3$. Hence the bound survives despite
the disconnected staying vertex. A correlated draw concentrated on
opponent actions $00,11$ could make the hazard zero with positive
mass outside. The stipulated independence is used here.

## Priority and transfer

The strict and tied relations form a total preorder by existence of
the limits and addition of differences. At a highest state every
possible live successor difference divided by $d$ is bounded above.
Thus the player is unmarked there. When all players with any marks
share a highest state, listing them in any order retains exactly their
common highest set. With no such players the empty list suffices.
In particular only a player with unbounded spread divided by $d$
can have a marked pair. This proves the stated one-player exception
under the standing common-level and travel assumptions.

The separation in R uses only the compact reward and net-flow pairs
of admissible products. A balanced point dominating $p$ would give a
convex combination of genuine stationary class means and a solution
by L. Otherwise strict separation permits making every reward weight
positive and relaxing the product inequalities by compactness. No
rectangularity is needed in this step.

After appending any omitted players, choose discounts in reverse list
order. For each player the strict weighted gaps can exceed all already
fixed later oscillations and the known finite bounds on earlier tied
pairs, as well as the oscillation of $z$. Requiring every discount to
lie in the small range for its tied bounds and the unmarked comparisons
is compatible with these choices. A discarded state loses to any final
survivor at the first player discarding it. Earlier players tie on
that pair. Thus every maximizer of (7) is retained. The sign in (8)
follows by comparing that maximizer to each live successor.

The different original discounts enter only the coordinates of the
one auxiliary reward table. Each player's auxiliary minmax uses that
player's own rewards and the common transition kernel, so all scalar
bounds hold in that single game. A's alternatives apply separately
at each index, even if the reward bounds grow. In the experiment case
the specified failure probabilities control the possibly large
auxiliary failure payments. One can likewise take the total prescribed
trip timeout probability below $1/(n(1+\|\widehat P\|_\infty))$.
A's conditional best payment dominates the auxiliary level even at
prescribed-null histories. Interruption ends the experiment and
supported travel preserves the same projected history. Backward
induction thus charges the single additive bound under every
history-dependent replacement, including ones using the travel
observations. Identification on failure and uniform punishments
control the long-horizon reply error. Only bounded original stage
payments enter the prefix estimate. A subsequence of prescribed means
fixes the common target before accuracy.

In the live case the positive weights and the lower bounds on all
coordinates of $m$ turn the upper bound on $l\cdot(m-p)$ into
coordinatewise bounds. Hence $w\to p$. A's bound applies separately
to each product in the finite mixture. Replacing its auxiliary
continuation by $p$ costs at most $\delta_n\eta_n$. Thus all products
meet the relaxed separation condition eventually, and averaging (8)
gives the asserted contradiction. No common lottery is used.

## Examples

In the first example the self-loop gives zero adjustment whereas
either transition to $t$ gives positive infinite adjustment for player
one. The three staying vertices are connected with a missing corner.
The level gap has order $\sqrt d$, making $t$ strictly higher. Its
staying component is rectangular, so choosing this player first avoids
the failed comparison at $s$.

In the second example Wait at $s$ and L at $t$ avoid negative payments
for player one. If $X\ge Y$, the bound $X\le(1-d)Y$ forces zero for
both, contradicting $Y\ge d$. With $D=Y-X>0$ the minimizing mixtures
equalize the two opposing affine replies at the probabilities given
in the manuscript. This yields
$$
 dX(1+Y+D)=(1-d)D^2=d(1-Y)(1-X+D).
$$
Consequently $D\to0$, and any common limit solves
$u(1+u)=(1-u)^2$. Thus $u=1/3$ and $D^2/d\to4/9$.
Symmetry interchanges the two strict rankings. Wait against R travels
without increasing either player's expected level, while Wait against
L at either state is an admissible loop. Both states are marked, but
the average loop mean $(1/2,1/2)$ dominates the common levels and is
implemented by L. This checks the limit of the sufficient test. I found
no additional strategic premise under the stated hypotheses.
