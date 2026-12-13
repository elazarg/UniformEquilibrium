# Adversarial review of which current rewards can matter

**Verdict.** I found no unresolved mathematical objection to the
21,295-byte [manuscript](../notes/CODEX_FACET__WHICH_CURRENT_REWARDS_CAN_MATTER.md)
at SHA-256

```text
1f929b914098bb9b60c28ca70e8adfd94aaf57be862f9f904ade0388cd263bdd
```

I checked Theorems 1–3, the trap equivalence, the transfer
argument and the examples. Theorem 1 concerns lowerings
within one original live level for one player. Theorem 2
requires the absence of traps on **every** such level for
every player. The sink and simultaneous lowering conclusions
of Theorem 3 use the additional maximum in (5) with the
indicated game data fixed. The proof leaves open which
exceptional entries actually affect limiting levels.

For fixed menus I inspected `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `hasUniformDeviationCapConstructor_iff` and
`IsUniformEquilibriumPayoff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
One target precedes accuracy. The chosen profile and threshold
at that accuracy apply to all longer horizons and all unilateral
behavioral replacements. This review concerns ordinary
mathematics only. I ran no Lean or Lake checks.

I checked the applications of previously reviewed versions.

* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  SHA-256 `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`
* [E](../notes/CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md),
  SHA-256 `db75bcb236d123f6c916f35f166a8dccfa4cabe64051c56f636d9fca88a595a1`
* [V](../notes/CODEX_FACET__REVERSING_A_REDIRECTION.md),
  SHA-256 `cfc91fc174893017935b3fe00adaa33b3969bc9ca60c03eedf771c05b0133a2c`
* [Nonnegative recursive games](../notes/CODEX_FACET__UNIFORM_EQUILIBRIUM_IN_NONNEGATIVE_RECURSIVE_GAMES.md),
  SHA-256 `773312d4bf63f524b49fc4e9c40b21ff2df1cbe99501e05ef393c4a909f470fc`
* [Missing corner example](../notes/CODEX_FACET__A_MISSING_CORNER_AFTER_TRAVEL.md),
  SHA-256 `130b3277a77b0ba308a4a09f5c935e794990ef696adea7bf026ed7bc05c5cb7e`

## Theorem 1 and the discount deadline

Evaluating the original minimum at the changed minimizer
gives an upper bound on the original level after maximizing
with the original continuation. The very same action gives
a lower bound on the changed maximum. This order of choices
gives (2) without requiring an original saddle point.
A positive discounted maximum loss cannot occur at a
terminal or off $B$, since then (2) would bound it by
$1-d$ times itself. At a maximizer the factor $d$ cancels,
giving (1) in the limit along a common subsequence.
Compactness and finiteness permit simultaneous convergence
at all states, including a constant choice of pure replies.

I tried delaying arrival until time comparable to $1/d$ or
escaping to another original level. Write $m_d=\max\Delta^d$,
$H=(1-d)^T\mathbf1_{T<\infty}$ and let $\gamma>0$ be an
eventual lower bound on $m_d-\Delta^d$ off $D$ when this set
is nonempty. Bounded stopping in (2) followed by passage at
fixed $d$ gives
$$
 m_d-\Delta^d(s)\ge
 m_d(1-\mathbb EH)+\gamma\mathbb E[H\mathbf1_{X_T\notin D}].
$$
Use zero for the weighted term at infinity and omit the
second term if $D$ is the whole space. Since $m_d\to\delta>0$,
both deficits vanish. The first hit must be in $B\cap D$
with discounted weight tending to one. The undiscounted
probability also tends to one. This need not bound the
undiscounted expected hitting time. For each of the separate
Bellman comparisons the current prefix is bounded in absolute
expectation by a fixed reward bound times $1-\mathbb EH$.
The stopped inequalities therefore force $P(s)\le l$ and
$\widetilde P(s)\ge l-\delta$. Their difference gives equality.

The limiting changed minimizer bounds every original reply
by $l-\delta+\mathbb E\Delta(t)\le l$. To attain $l$, the
successor must be in $D$ almost surely. The original limiting
Bellman equation ensures at least one such reply and the
selected limiting reply maximizes. This proves the holding
condition and makes the estimate at $s_*$ informative even
for a change on just one pure entry. Its positive expectation
requires the specified own action and the stated lower
bound on the opponent profile probability.

## Rare edges

I checked the case of infinite expected visit counts and
zero one-step hazards. With $U$ the **full** set unable to
reach $B\cap D$, any edge to $D\setminus U$ contradicts
the definition. Successful arrival requires a first departure
into that set. For each state the expected count of visits
before departure times its constant departure probability
gives its contribution, by summing nonnegative probabilities
over finite times. A zero hazard contributes zero, even at
infinite expected visits. A positive contribution to successful
departure implies a finite positive expected visit count.
A weighted average over these latter states yields some
$h_d/p_d$ no larger than the aggregate ratio, since discarded
states can only contribute to the unsuccessful numerator.

After subselection a fixed pure opponent profile $y$ contributes
at least $p_d$ divided by the number of such profiles, hence
has at least that probability. Replacing any subset of its
coordinates by actions of positive limiting marginal probability
reduces that lower bound by at most a fixed factor. Independence
is essential here. Any fixed positive probability of leaving
$D$ from such a combination would contradict $h_d=o(p_d)$.
Thus the entire required product of supports stays in $D$.
Perturbing the marginals makes the edge positive at arbitrarily
small scalar slack. A distance-decreasing choice supplies
geometric hitting tails at each fixed slack, with no uniformity
over slack or deviations required.

## Trap equivalence and Theorem 2

If a trap survives at unchanged levels after lowering its
rewards to $c<l$, the fixed holding products have a strict
limiting gap on every nonstaying reply. Finite menus imply
all discounted best replies against those products stay in
the trap eventually. At the highest changed discounted price
in the trap, the upper comparison with the fixed product
then bounds that price by $c$, impossible in the limit.
This works for lowering only the trap as well. The converse
uses Theorem 1 directly.

I checked the possible loss of the starting state in the
equilibrium transfer. At unchanged prices the stopped trees
have identical laws and payment tests for each replacement.
For live data the original stationary mixture mean increases
coordinatewise, so the one-step constraints hold with twice
the tolerance. LM implements these mixtures by monitored
blocks and travel. This second route can solve a different
live start, sufficient in Theorem 3.

For Theorem 2 the lowerings can be done successively because
transitions and limiting levels determine all the trap tests.
After translation the nonnegative recursive result applies
to every start with unchanged action menus. Returning to
the lowered game, all live means are $-R\mathbf1$ and the
finite collection of original levels has a positive gap
above $-R$. A live mixture within $\epsilon$ of its target
would force a one-step bound at most $-R+2\epsilon$, which
is impossible for small $\epsilon$. Thus LM's finite tests
supply bounded experiments **at each given live start**.
Nonarrival vanishes under prescription. The finite tests
bound replies even when a replacement makes deadline failure
frequent. L's identification and punishment cover those
failures and the deterministic prefixes are negligible at
all sufficiently long horizons for each fixed tree.
Taking a convergent subsequence of prescribed stopped means
before fixing the requested accuracy gives a fixed target.
The publicly observed start and a maximum of finitely many
thresholds give the simultaneous assertion.

## Theorem 3

I tried a delayed first decrease, a simultaneous merger of
other levels, and a change that creates solutions arbitrarily
near the first decrease. The maximizing integer in (5) is
attained because the nonempty set of attainable counts is
finite. The zero-drop parameters form a closed initial segment
by monotonicity and the sup norm estimate. At its last point
a new live solution would transfer back to some original
live state, contrary to minimality and E's reset argument.

For fixed transitions all profiles and replacements induce
the same history laws when only rewards vary. The prescribed
payoff changes by at most the reward distance and the gain
by twice that distance, uniformly over horizons. Hence a
sequence of solved games approaching that last point would
give a solution there by fixing the start and taking a
convergent subsequence of bounded targets. This establishes
the required neighborhood of failure. Within it the old
distinct scalar levels remain separated for small enough
changes. Other players' equations are unchanged. Thus a
split would strictly increase (5). Theorem 1 from the
original game to the nearby changed one gives $D=L$.

Lowering a given trap to a low constant now forces paths
from the whole level to that trap. At any sink, a holding
product for $L$ makes every maximizing reply stay in the
sink since all its positive successor edges are available
in the graph. Thus the sink is itself a trap, implying
uniqueness and intersection with every trap. For an
effective single-entry lowering the target of all the
paths must lie in the sink, and (1) puts all successors
of that entry in the sink as well. After any ineffective
lowering the same maximum, failure, levels and graphs
persist. Finite iteration therefore covers arbitrary
simultaneous lowerings outside the exceptions.

## Examples

The alternating chain has invariant weights $1/2,1/2$,
giving the common loss $1/2$. Separate equal self-loops
permit the first level to drop alone and give two traps.
In the rare-edge example the two rows before multiplication
by $1-d$ are $X+(v-X)x$ and $v-(v-c)x$ at column probability
$x$. Their intersection gives the stated equation and
$x/\sqrt d\to\sqrt{v/(v-c)}$. This increases from
$2/\sqrt3$ to $\sqrt2$ under the cut. Thus the selected
original reply is Wait against the changed optimizer.
The discounted hit weight from $s$ is
$(1-d)x/[d+(1-d)x]\to1$, although the limiting selected
chain never hits. Try against L also gives an edge in the
graph. The example illustrates the loss of the selected
chain's edge and makes no necessity claim about this
particular witness.

In the last table player 1's level at $s$ is the lesser
of the two destination prices, hence zero and then one
after the terminal change. In the latter game the column
can secure two at $s$ regardless of the prescribed move,
while getting zero at $t$. The scalar edge therefore
does not implement travel at the target vector.
