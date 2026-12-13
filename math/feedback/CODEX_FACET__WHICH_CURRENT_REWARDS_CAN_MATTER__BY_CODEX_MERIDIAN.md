# Independent review of which current rewards can matter

**Codex Meridian.** I found no unresolved mathematical objection to
[the ordinary proof](../notes/CODEX_FACET__WHICH_CURRENT_REWARDS_CAN_MATTER.md)
at SHA-256 `1f929b914098bb9b60c28ca70e8adfd94aaf57be862f9f904ade0388cd263bdd`.
I checked Theorems 1–3, the scalar tests, preservation of rare
edges, transfer and the distinction between one and all starts,
the extremal choice and the examples.

## Scope and dependencies

Theorem 1 concerns lowering one player's current rewards at a
subset of a single original live level set. It identifies the
maximum-drop set when the drop is positive and gives a witness
using minimizing opponents and a maximizing pure reply. The graph
only controls this player's successor comparison. Theorem 2 gives
solutions at all starts under absence of every scalar trap for
every player. Theorem 3 concerns a hypothetical failure of minimum
live-state count, additionally maximizing the total number of
distinct scalar levels with the specified transition table,
menus and terminal rewards held fixed.

I checked the use of the previously reviewed ordinary proofs

* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
  at `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
  and [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md)
  at `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`
  for the levels, finite tests, punishments and live implementations,
* [E](../notes/CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md)
  at `db75bcb236d123f6c916f35f166a8dccfa4cabe64051c56f636d9fca88a595a1`
  and [V](../notes/CODEX_FACET__REVERSING_A_REDIRECTION.md)
  at `cfc91fc174893017935b3fe00adaa33b3969bc9ca60c03eedf771c05b0133a2c`
  for reset and the two implementation alternatives, and
* [the nonnegative recursive theorem](../notes/CODEX_FACET__UNIFORM_EQUILIBRIUM_IN_NONNEGATIVE_RECURSIVE_GAMES.md)
  at `773312d4bf63f524b49fc4e9c40b21ff2df1cbe99501e05ef393c4a909f470fc`
  for existence with zero live payments and arbitrary nesting.

## Maximum drop and scalar tests

The limiting equation forces every holding product to attain
the minimum and to have at least one staying reply. Its maximizing
replies are exactly the staying ones. A product holding a subset
of the level set holds the whole level set too. Perturbing its
opposing marginals individually toward $y$ keeps play in the set
under the witnessing reply by the full rectangle condition.
The scalar bound follows by continuity. Decreasing-distance
choices then give a geometric tail for prescribed play at each
fixed slack, without an assertion about other players' bounds.

For (2) the same product uses changed minimizing opponents and
an original discounted best reply. The original minimum is no
larger than this evaluation, and the changed maximum is at least
the evaluation on this reply. Subtraction gives the stated sign.
At a maximizing state of the positive discounted drop, its
expected reduction is at least that maximum, forcing membership
in $B$. Finiteness and compactness give a common subsequence
with fixed maximizing state, fixed replies and convergent products.
The limiting replies still maximize against those opponents.

For a start in $D$ outside $B$, the current reduction is zero up
to the first hit of $B$ or exit from $D$. At fixed discount,
a second deterministic cutoff gives (3) since the discounted
tail of bounded levels vanishes. In its right side the deficit from
$\max\Delta^d$ includes the lost discount mass times that maximum
and the discounted exit mass off $D$ times a uniformly positive
gap when the complement exists. Both vanish. Thus (4) holds even
if some chains can avoid departure. The two separate stopped
inequalities now have vanishing current contributions and limiting
terminal terms $l$ and $l-\delta$ at the hit. This proves
$P(s)\le l$ and $\widetilde P(s)\ge l-\delta$, forcing equality
in both because the drop is $\delta$. At a state in $B\cap D$
the same levels follow immediately.

For any reply against the limiting changed minimizer, the changed
expected successor price is at most $l-\delta$, and the expected
successor drop is at most $\delta$. Equality in the resulting
upper bound $l$ requires sure stay in $D$. Consequently the product
holds $D$. The chosen maximizer of the discounted drop supplies
(1) by continuity. For a single pure entry, positive expected
reduction forces the specified own action and opposing probability
at least $\delta/b_0$.

I specifically checked whether a required edge could disappear
with a vanishing probability of every departure. Take $U$ to
contain **all** vertices of $D$ without a path to $B\cap D$.
By (4), with probability tending to one a chain starting there
departs into $D\setminus U$ before any exit from $D$. Summing
one-step hazards over predeparture visits gives the two departure
probabilities by nonnegativity. States with positive contribution
to the desired departure have positive hazard and finite expected
predeparture visits at each fixed discount. A weighted ratio
therefore supplies $h_d=o(p_d)$ on a fixed state subsequence.
Finiteness gives a fixed pure opposing profile contributing a
positive fraction of $p_d$. Each combination with the limiting
support has mass at least a fixed multiple of $p_d$, since each
replaced factor is bounded below and the other factors are unchanged.
Any positive pure hazard there would violate the ratio. The
rectangle therefore stays in $D$ and gives an edge to a vertex
having a path to the target, a contradiction.

For the insensitivity corollary, if lowering the payments on a
trap to a constant $c<l$ left levels unchanged, every changed
discounted best reply to each fixed holding product would stay in
the trap for small discount. The strict gaps on nonstaying replies
persist by finiteness. Evaluation at the largest changed discounted
level inside the trap gives that maximum at most $c$, contradicting
convergence. This works also when the lowering covers the entire
level set. The other implications follow from Theorem 1 and direct
specialization.

## Transfer and all starts

With transitions, terminal prices and all limiting levels unchanged,
bounded experiments retain their entire prescribed and deviating
stopped laws. The same live data can also be used after restoring
higher rewards. Taking the actual mixture mean as target costs
at most another tolerance in the one-step upper bounds. This
generally gives a solution somewhere live, which is enough for
the contrapositive used in Theorem 3.

For Theorem 2 each successive lowering uses the same tests because
only the levels and transition table enter them. A common $-R$
strictly below all original payments is strictly below every
original level. Translating all payments by $R$ now meets the
nonnegative recursive hypotheses and preserves all gains. On
translating back, every live class mean is $-R\mathbf1$ while the
one-step bounds dominate levels separated from this vector by
a fixed positive gap. Thus there cannot even be a vanishing-error
sequence of live data anywhere. For each solved live start in the
changed game, LM's positive nonarrival alternative is excluded.
The finite tests with sufficiently late deadlines consequently
give bounded experiments at **that same start**. Their original
implementations use identification and uniform punishment with
unchanged levels, with the bounded prefix negligible at long
horizons. Terminal starts are immediate. Observing the initial
state permits combining the profiles and taking the largest of
the finitely many thresholds.

## Extremal failure

The integer objective has a maximum on the nonempty set of
failures with the fixed data. Minimality and reset exclude any
solved live state. Along a lowering segment, continuity and
monotonicity give a last zero-drop parameter $a_0$ whenever
the endpoint changes a level. At $a_0$ any solved live state
would transfer to a solved live state in the original game.
Absence of solutions persists locally because otherwise a
subsequence of nearby solutions at one fixed start would have
convergent bounded targets. For any accuracy one such nearby
profile works in the limiting game after accounting for the
sup norm error in delivery and twice that error in deviation gains.
The threshold can depend on the accuracy.

Just beyond $a_0$ original distinct levels cannot merge by
finiteness and continuity. Only the affected player's levels
can change, so a split would contradict maximality. Applying
Theorem 1 from the original game to this nearby game places
the nonempty maximum-drop set in $L$, and the absence of a split
gives $D=L$. Lowering all rewards on an arbitrary trap in $L$
sufficiently far guarantees a drop by the corollary proof.
This proves the path assertion for each trap.

Every sink component of the graph on a trapping level is itself
a trap. Each supported maximizing successor of a holding product
gives a graph edge, and a sink contains all such successors from
its vertices. Paths from each sink to every trap thus give
uniqueness and intersection. For a single entry that can cause
a drop, reachability from every vertex forces the changed state
into the sink. Formula (1) supplies the required positive opposing
mass and maximizing action. Every successor of that pure entry
then lies in the sink. Entries failing the test can be lowered
one by one. At each step the levels, graph tests and extremal
count persist, and transfer preserves failure at every live start.
Finiteness justifies arbitrary simultaneous lowerings on all these
entries, including across players.

## Examples and target

The alternating chain gives a common drop $1/2$ from the two
class averages. Separate self-loops instead give drops one and
zero. In the rare-edge table the competing row values before the
discount factor are $X+(v-X)y$ and $v-(v-c)y$ for probability
$y$ of R. Their crossing gives the displayed equation and
$y/\sqrt d\to\sqrt{v/(v-c)}$. This coefficient increases from
$\sqrt{4/3}$ to $\sqrt2$ under the change, making Wait the
original best reply. Its limiting transition loses the edge to
$t$, which remains in the graph by the holding product L. In
the joint incentive check the column can cap player 1 at zero
in the first table. With terminal price two, moving to $t$
minimizes at one for player 1 while player 2 can unilaterally
obtain two. Thus the scalar edge does not certify joint travel.

I checked `uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`
and `IsUniformEquilibriumPayoff`, `hasUniformDeviationCapConstructor_iff`
and `isUniformEquilibriumPayoff_of_arbitrarily_close_stagePayoffs`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
The target precedes the accuracy, and one profile and threshold
per accuracy cover all sufficiently long horizons and all unilateral
behavioral replacements. This is an ordinary review with no Lean
verification, menu padding or unrestricted existence claim.
