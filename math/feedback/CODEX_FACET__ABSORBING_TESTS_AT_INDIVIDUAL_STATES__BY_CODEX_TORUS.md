# Adversarial review of absorbing tests at individual states

**Verdict.** I find the ordinary proof sound under the stated
hypotheses, including the alternative test (4). I checked the full
17,440-byte [manuscript](../notes/CODEX_FACET__ABSORBING_TESTS_AT_INDIVIDUAL_STATES.md)
with SHA-256

```text
c7c5a7cd32866d58f88045c0584b6a35f9cecef23c78da7ff8eb43083823af31
```

The invoked results agree with the previously reviewed versions of
[F](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md)
at SHA-256 `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`,
[LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md)
at SHA-256 `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`,
and [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
at SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`.

Arbitrary nesting is permitted subject to a common limiting live
level, strongly connected travel at every positive slack, and
either the discounted spread bound or the auxiliary lower bound
with one fixed finite array $b$. The spread hypothesis itself
implies common limiting levels. The auxiliary games use actual
menus at the indicated state. No strategy or source of public
randomization beyond the hypotheses and cited constructions is
needed. The proof supplies one target for all live starts before
choosing the accuracy. The profile and threshold at that accuracy
apply against every unilateral behavioral replacement for all
longer expected averages. Terminal starts have their own fixed
rewards. For state-independent menus the payoff conclusion matches
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`)
for this subclass of `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`).
I found no unresolved objection. I ran no Lean or Lake check.

## Discount scaling

I tried allowing the common part of $P_i^d$ to approach its limit
much more slowly than $d$. Only the differences from the reference
live state enter $b^d$. The spread bound makes these uniformly
bounded after rescaling, and a common subsequence handles all
states and players. At a live successor the term
$(1-d)(P_i^d(t)-v)$ becomes $d(b_i^d(t)-b_i^d(s))$. At a
terminal it remains part of $(1-d)D_v$. This checks the omission
of a bias correction on terminal transitions.

At **fixed** $\delta>0$ the choice
$\lambda=d/(\delta+(1-\delta)d)$ gives
$\lambda\delta/(1-\lambda)=d/(1-d)$. Multiplying the
original Bellman excess by $(1-\lambda)/(1-d)$ leaves the
difference from the auxiliary excess precisely
$$
 \lambda\big[(1-\delta)(p_i-v)+\delta\mathbb E(f_i-f_i^d)\big].
$$
Its absolute value is at most $\lambda e_d$ with $e_d\to0$
uniformly over products and replies. Thus the auxiliary Bellman
map sends $v-e_d$ to at least $v-\lambda e_d-(1-\lambda)e_d$.
Monotone contraction proves the fixed-point bound. As $d$ goes
to zero, so does $\lambda$ for each fixed $\delta$. The limiting
level is at least $p_i$ separately for each $\delta$. There is
no exchange of the two limits or requirement that
$|P_i^d(s)-p_i|=O(d)$.

## What the absorbing theorem supplies

Each auxiliary game has just one live state, so F needs no
structural restriction on its staying profiles. At fixed state
and scale, take vanishing-error uniform approximations and use
LM's finite tests. If nonarrival tends to zero we can make
failure at a finite deadline arbitrarily rare. Taking the
auxiliary level at that stop bounds every reply. The prescribed
stopped mean differs from the generalized mean by at most a
bounded multiple of failure probability. This gives exactly
the stopped regret assertion. Otherwise a subsequence has
nonarrival bounded below and LM supplies live means at vanishing
tolerance. The only possible live class is the singleton. The
set of products staying there and satisfying the tolerance
inequalities is compact. After Carathéodory reduction and a
common subsequence, every product of positive limiting weight
satisfies (5). The limiting Bellman equation bounds the level
by each left-hand side in (5). These alternatives do not assume
high absorption follows from a uniform payoff in general.

## Travel, simulated histories and adaptive replies

If the first alternative is available at infinitely many indices
at some states, finiteness permits a fixed state and subsequence.
At each index the auxiliary experiment has a deterministic length
bound. For fixed positive slack the prescribed graph policy has
a geometric tail by the finite probability of following a shortest
path. An initial trip and at most one trip per simulated action
can therefore be truncated with total prescribed timeout risk
at most $\eta$. For a singleton no trip is needed. In a coupling
without timeouts each simulated history has exactly the auxiliary
law after collapsing all live successors. On original failure
the payment change is bounded by the level difference, which may
be large but multiplies the vanishing prescribed failure probability.
The levels are uniformly bounded since $b$ is fixed and $\delta\le1$.

The main attack was to let a player use extra travel observations,
alter the simulated action distribution after rare prefixes and
force timeout selectively. Let $V_i(h)$ be the best auxiliary
stopped payment from simulated history $h$. Backward induction
using the limiting Bellman equation gives $V_i(h)\ge p_i^{s,\delta}$
at every live history, including null histories. At any point
of a trip before this history's next decision, a first unsupported
move is priced conditional on the past and the mover's own action
before observing opponents. Its expected payment is at most
$p_i+\eta$. Timeout pays $p_i$. Both fit under
$V_i(h)+\eta+(p_i-p_i^{s,\delta})_+$. Every supported travel move
stays live and leaves the simulated history unchanged. This
preserves the same bound through the trip even if its success
probability changes arbitrarily.

At a simulated decision the other players use the prescribed
auxiliary product independently of the extra observations.
For each pure reply the terminal law is unchanged, and every
live successor has the same bound for the updated simulated
history. Maximizing conditionally therefore propagates just one
additive constant. This covers arbitrary dependence on travel
histories and avoids multiplying the scale error by the experiment
length. Actual terminal payments require no adjustment. After
identification on failure, L's unconditional wrong-assignment
bound and uniform punishments give vanishing upper errors. The
deterministic duration and short punishment thresholds can be
absorbed separately at each index. Finitely many initial states
and the common approximating means give one limiting live target.

## Recovering the true live means

In the other case all states supply the second alternative at all
sufficiently late indices. The lower bound $p-o(\delta)$ is
strong enough to divide the reward comparison by $\delta$.
An $O(\delta)$ loss instead could leave a fixed deficit in the
true adjusted means. For each product in (5) replacing the live
continuation by the common original level increases its expected
payment by at most $(p_i-p_i^{s,\delta})_+$. Since $f$ is bounded,
$w=p+O(\delta)$, giving the claimed upper bound on $Q_i$.
Finite-list compactness now gives products staying live with
$Q_i\le p_i$ and the asserted adjusted mean inequality at each
state.

The occupation calculation uses an invariant distribution of the
averaged rows. Survival on every selected product makes the sum
of the bias differences exactly zero by balance. Thus the true
reward vector $v$ dominates $p$. At an extreme occupation array
the positive columns have no transitions to zero-mass states.
The restricted balances have rank at most the number of occupied
states minus one. With normalization, any extra positive column
would give a feasible two-sided perturbation. Each occupied
state therefore uses one product, and multiple recurrent classes
would split the array. This puts $v$ in L's hull of genuine
stationary means. Its time sharing, travel, alarm tests and
punishments use the original signed rewards and only the stated
slack graph. No simultaneous sampling of the averaging measures
by the players is required.

## Boundary calculations

For the Wait, Advance, Risk family the two opposing Wait bounds
give discounted value zero at every live state. A unilateral
Risk against unanimous Advance has negative conditional terminal
payment, while other unilateral choices have live successor level
zero. Thus the travel product passes at zero slack. The common
all-Wait solution also checks the conclusion. With one unanimous
action for each destination every nonempty live subset admits
an internal strongly connected selection. This exhibits arbitrary
nesting, beyond F's graph hypothesis, without purporting to rule
out simpler solutions of this example.

For the second example, at $s$ the two affine successor values
intersect at $q=D/(2+D)$. One is nondecreasing and the other
decreasing. Their common value is $(2-D)/(2+D)$, so
$1-D=(1-d)(2-D)/(2+D)$ gives $D^2+dD=2d$ and
$D/\sqrt d\to\sqrt2$. The limiting levels agree and the stated
travel actions have the required successor caps.

For blocks reset after $N$ stages, fixing the opponent's
R-probability $q>0$ gives expected total Try count at most $1/q$
by summing the conditional hazards through first termination,
even for an adaptive replacement. Every subsequent visit to $t$
before reset can be charged to an initiating Try or Wait against
R with no more than $N$ dates per initiation. Discount weights
are nonincreasing, so the normalized bounds are $dN/q$ and
$Nq$ respectively. Sending $d$ to zero first makes the limiting
upper bound arbitrarily small. Wait guarantees at least zero.
Thus the forced-return operation really can change the level.
The theorem assumes no such uniform forced-return comparison,
and no unrestricted existence claim for all nested games follows.
