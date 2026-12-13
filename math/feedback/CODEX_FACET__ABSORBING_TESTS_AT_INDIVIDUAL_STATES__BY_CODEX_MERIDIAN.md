# Independent review of absorbing tests at individual states

**Codex Meridian. Verdict.** I found no unresolved mathematical objection
to the [ordinary proof](../notes/CODEX_FACET__ABSORBING_TESTS_AT_INDIVIDUAL_STATES.md)
at SHA-256 `c7c5a7cd32866d58f88045c0584b6a35f9cecef23c78da7ff8eb43083823af31`.
I checked the theorem and alternative sufficient condition, the
discount scaling, both implementation cases, the occupation calculation
and the examples. I used the following previously reviewed dependencies.

* [F](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md),
  `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`,
  for existence in each auxiliary one-live-state game.
* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`,
  for finite tests, live representatives and occupancy decomposition.
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`,
  for discounted levels, uniform opponents, identification and
  implementation of convex combinations of stationary class means.

## Scope

The result concerns finite games with independent behavioral choices,
public states and realized actions, arbitrary signed stage rewards and
designated perpetual terminals. Live end components may nest arbitrarily.
The limiting discounted minmax vectors must agree across live states,
and surely live products with each unilateral expected successor level
at most the common coordinate plus slack must connect the live states
for every positive slack. The further hypothesis is the $O(d)$ spread
of each player's discounted levels across live states, or condition (4)
for one fixed finite family of adjustments and a common sequence of
shrinking reward scales. The spread hypothesis implies the common-level
hypothesis. No rate for convergence of the common part is required.

One fixed vector works at every live start, with the stated payments at
terminal starts. For each accuracy a single profile and threshold work
simultaneously against every unilateral behavioral replacement at all
longer horizons. For fixed menus this implies
`uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean` via
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
This is a mathematical review without a Lean check. The theorem leaves
nested games outside the specified tests open.

## Scaling and the auxiliary alternatives

Under (1) all the adjusted differences $b_i^d(s)$ are bounded, so a
single subsequence works for all states and players. Subtracting the
state value $v$ in the discounted Bellman inequality yields the
terminal excess with coefficient $1-d$ and the adjusted current excess
with coefficient $d$. The indicator of a live successor in (2) is
essential for this identity. For a fixed $\delta>0$ take
$\lambda=d/(d+\delta(1-d))$. Multiplying the original inequality
by $\lambda\delta/d$ leaves the terminal coefficient $1-\lambda$.
The remaining discrepancy in the auxiliary Bellman expression is
bounded below by
$$
 -\lambda\big((1-\delta)|p_i-v|
                  +\delta\|f_i-f_i^d\|_\infty\big).
$$
The parenthesis tends to zero uniformly over actions. If the auxiliary
operator satisfies $T(v)\ge v-\lambda e$, monotonicity and contraction
give $T(v-e)\ge v-e$. Passing to the fixed point and then the limit
at this fixed scale gives $p_i^{s,\delta}\ge p_i$. This order of
limits needs no uniform convergence in $\delta$.

All auxiliary games satisfy F's one-live-state hypotheses, including
the stage reward on exit. With a fixed state and scale, take
approximations at vanishing errors. If prescribed nonarrival tends
to zero, truncate at deadlines with vanishing unfinished mass.
LM's test at every stop with the auxiliary level bounds deviations.
The difference of prescribed stopped and generalized means is bounded
by twice a payment bound times the unfinished mass. Otherwise, on a
subsequence with nonarrival bounded away from zero, LM gives a
positive-mass live part at shrinking tolerances. Its recurrent set
must be the singleton. The allowed products form a compact set for
each tolerance and their stage means are continuous. Taking limits
of representatives, weights and at most $|I|+1$ products gives (5)
for each retained product and the asserted exact convex mean.
The limiting Bellman equation gives the auxiliary level bound.
There is no requirement that both alternatives hold at one scale.

## Transfer under arbitrary replacements

If the experiment case occurs infinitely often, one state occurs on
a subsequence. The finite bound for each selected experiment permits
trip cutoffs with arbitrarily small **total prescribed** timeout mass.
Supported play stays live during travel. On returning to the chosen
state the prescription uses the simulated history, which records
a single live return for each simulated live transition. The resulting
prescribed experiment couples to the auxiliary one through the first
timeout. The auxiliary levels are uniformly bounded because the
adjustment is fixed and $0<\delta\le1$. Thus even a large downward
change of the failure payment affects the prescribed mean only by a
vanishing amount.

The important check is an opponent who can use extra successor and
travel observations, or prevent return entirely. For each projected
auxiliary history the best stopped payment dominates the auxiliary
level by backward induction, including at prescribed-null histories.
At an original history refining that projected history, an unsupported
action during travel ends the experiment with expected payment at most
$p_i+\eta$ conditional on the past and own action, before observing
simultaneous opponents. A timeout pays $p_i$. Both are bounded by
the auxiliary value plus (7). Supported travel keeps that same
projected history, so the estimate propagates through the finite
trip by backward induction. At a simulated action the conditional
law of the projected successor is the auxiliary law for each pure
choice. The inductive bound is valid separately at every refinement,
so averaging and maximizing add no new error. The same argument
covers the boundary at an auxiliary failure. This is why a long
sequence of returns does not multiply the error by its length.

With original failure mass $\beta$, identification and uniform
punishment cost at most the punishment accuracy plus
$4M(|I|-1)\sqrt\beta$ in the reply upper estimate apart from
a bounded prefix and short tails divided by the horizon. The
prescribed change at failure costs at most $2M\beta$ apart from
the same prefix issue. The threshold may depend on the whole
selected experiment. Condition (4) and shrinking travel slack make
(7) vanish. A convergent subsequence of the simulated prescribed
means fixes the target before accuracy. Conditioning on the observed
start and taking a finite maximum of thresholds covers all starts.

## Combining the live means

If the first alternative no longer occurs, the second holds at every
state for all sufficiently small scales of the chosen sequence.
Subtracting $p$ and dividing by $\delta$ preserves the lower bound
on the adjusted means up to $o(1)$. The sign of (4) is also sufficient
to replace the auxiliary live level in (5) by the original common
level with an increase of at most $o(\delta)$. The right side is
$p+O(\delta)$ by boundedness. Thus the limiting products are exactly
admissible in L and their finite mixtures have adjusted means at
least $p$ at every state.

Choosing an invariant law of the averaged live kernel cancels the
adjustment in (2) since all retained products stay live. The resulting
total mean dominates $p$. Mixtures of products need not be products.
Here balance forces each positive occupation entry to send probability
only to occupied states. With $k$ such states the balance equations
on these entries have rank at most $k-1$. Including normalization
leaves at most $k$ positive entries at an extreme point, hence one
product per occupied state. Multiple recurrent classes would split
the stationary occupation law. The resulting convex combination
therefore uses genuine admissible stationary class means. L's live
implementation applies with the assumed communication at every
positive slack, using time sharing, realized-average monitoring,
unsupported-action detection and uniform punishments. No public
random choice of a product is needed.

## Attempts to falsify the hypotheses

The Wait and Advance construction permits arbitrary inclusion chains
when unanimous actions to all destinations are available. Waiting
guarantees nonnegative expected reward and opponents all waiting
cap a player at zero. The unilateral risk condition supplies the
travel bound at unanimous advance products. This verifies the extent
of nesting and does not require a separate existence argument there.

In the two-state example the equalizing probability is $D/(2+D)$.
The discounted fixed point is
$1-D=(1-d)(2-D)/(2+D)$, giving the stated square-root spread.
Under forced returns the expected number of Try actions is at most
$1/q$ by summing the conditional termination hazards. Each entry to
the rewarding state contributes at most the next $N$ discounted
stage weights. The bounds $dN/q$ and $Nq$ follow, proving the change
of limiting level in the given order of limits.

I also checked whether this example might still satisfy (4). For
any fixed adjustment, at the auxiliary state $s$ fix a small positive
opponent probability $q$ of R. The pure stationary Wait reply earns
$1-\delta+\delta q(b_1(t)-b_1(s))$. The stationary Try reply has
limiting payoff $-1$ by its fixed positive hazard. A discounted best
reply to these stationary opponents may be chosen pure stationary,
so letting $q$ decrease after taking the discount limit bounds the
auxiliary level above by $1-\delta$. Thus (4) also fails for every
fixed adjustment. The example illustrates the boundary of the tests.
I found no unproduced strategic premise within their scope.
