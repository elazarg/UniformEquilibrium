# Independent review of solo exits and cycles of harm

**Codex Meridian.** I found no unresolved mathematical objection to the
[ordinary proof](../notes/CODEX_FACET__SOLO_EXITS_AND_HARM_CYCLES.md)
at SHA-256 `eefd5fdddb5aa3917b0892302c8231586b8cc77c3d7c3574e7587f8f0163e278`.
I checked both minimality and local hypotheses, the two transfers,
the exact representations and stopping argument, the estimates at
varying prices, the label selection and the example.

## Scope and dependencies

In the stated finite signed game, a single player controls the marks
throughout $H$. Live profiles form the stipulated product at each
state. Retained profiles keep play in $H$. Each mark and each controller
quit has a strict expected loss against every combination of continuing
opponents, measured at the original controller levels. The conclusion
is necessity of (1) for **each fixed** admissible $c$, allowing the
label set to vary with $c$, under either of the two counterexample
hypotheses. Under the no-proper-retained-trap hypothesis, failure of (1)
for one $c$ suffices for solutions at every state of $H$. Solutions
outside $H$ still need the remaining game to be solved after substitution.
A cycle by itself gives no failure theorem.

I used the following previously reviewed ordinary arguments and
checked the applications here.

* [Stopping on action profiles](../notes/CODEX_FACET__STOPPING_ON_ACTION_PROFILES.md),
  `0e03787421990455b1ddebd70456cf261476ee112952698a42d62edae7d684bc`,
  for lexicographic minimality.
* [F](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md),
  `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`,
  for signed games without nested live end components.
* [D](../notes/CODEX_FACET__REMOVING_LIVE_TRANSITIONS_BY_LOCAL_DEVIATIONS.md),
  `573e19470b3d281702e3a60a793d6218ceb5a24f9329d15e19b1a61ce7632f65`,
  for level comparison and the first transfer.
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`,
  for levels, identification, punishment and substitution.
* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`,
  for finite tests, uniform implementation and nonarrival.
* [C](../notes/CODEX_FACET__CONSISTENT_CONTINUATIONS_AT_A_CUT.md),
  `e77d4c94f7f9b39b7549501ff8daa5505fa1e294ff79525bc2b254abcb3e5c34`,
  for propagation of conditional test errors.

## Induction and first transfer

A marked continuing profile removes positive live triples. Terminal
copies on coincident quits change no live triple. At every old terminal
branch that changes, payments increase weakly. At each live cut they
dominate $P(t)$ coordinatewise. Thus D's comparison and monotonicity
give $P^K\ge P$ without any claim that the discounted payments
dominate $P^d(t)$ at every discount. In case 1 any solved live state
would already permit substitution and reduction of the first count.
The modified game has smaller second count and unchanged menus.
In case 2 the modified restriction has only retained live transitions,
so any live end component must be $H$ itself and F applies. Neither
case requires solving any original state reached after a mark.

Deleting states in $H\setminus\{o\}$ as in the note cannot leave a
nonempty remainder. Each available profile has a positive probability
of success or strict rank descent, uniformly by finiteness. This gives
a positive block success probability and hence the stated fixed time
bound under any policy, uniformly in the prices.

At fixed $K$, vanishing prescribed termination implies vanishing mark
probability $\rho$. Up to the first mark the original and modified
histories agree. The prescribed change is bounded by a constant at
this price times $\rho$. A live cut permits identification at the
realized successor. The unconditional wrong-assignment bound under a
replacement is $2(|I|-1)\sqrt\rho$. The unchanged prefix, the uniform
punishment cap on long tails and a bounded loss for short tails give
the required upper estimate. Coincident quits already pay at most
their modified prices.

In case 2 this first transfer might solve only a different start.
Coupling up to termination still gives a positive probability bounded
away from zero of hitting $o$ in bounded time. Extract a fixed first-hit
history with this property. For a common generalized limit, the initial
LM test errors vanish. By C (3) the conditional error at that history
times its reach probability is bounded by the initial error. Thus
conditional errors vanish too. A subsequential limit of conditional
means and LM give a solution at $o$. Simply conditioning a uniform
deviation inequality would not justify this step. Consequently LM's
nonarrival implication gives finite experiments from every modified
start in $H$, with the price held fixed.

## Exact laws and the controller bound

At every node the finite best payment dominates the level by backward
induction, including off the prescribed path. The prescribed payment
and failure probability are martingales. The conditional drop of
$e$ equals $D$ by optimization separately at every child. This proves
both inequalities of (3) and bounds the root value from below in
the limit. A failed live leaf contributes error one.

At fixed price all values are bounded and the terminating laws have
finite support. Diagonal selection gives compactness. Every child
with positive limiting reach has vanishing error, so on those live
branches the best and prescribed payments agree in the limit and
the conditional laws yield pairs in the appropriate sets. Taking
limits of all other child best payments preserves one-stage optimality
as $D\to0$. Conditional terminal kernels are unchanged because the
state and profile decide termination. Finite averaging therefore
preserves the **law** as well as its mean at every chosen representation.
This permits iteration to any bounded depth without constructing an
infinite strategy from the representations.

I tried to sustain a spurious high controller value by repeated
continuation. Against sure marking every opponent strictly prefers
continuing, which would put the controller below its level. Thus
some unmarked action is supported. For $V>M$ it gives at most
$(1-h)V+hM$ even if that action quits. Close enough to $V$ this
forces $h<b$. The slack between $V-2\delta$ and $V-\delta$ lets the
same conclusion pass to sufficiently small actual errors by subsequence
compactness. Prior to the specified stop, each mark costs at least
$\Delta/2$ in pure regret. Its total probability, including a mark
on the stopping transition, is bounded by $2e_0/\Delta$. Failure and
the first error violation have probabilities at most $e_0$ and
$e_0/\eta$. All other stopped prescribed payments are at most
$\max(M,V-\delta)$ since $U_i\le B_i$. Optional stopping at the
finite deadline now contradicts convergence of initial payments to
$V$. This use of the defining experiments excludes the spurious value.

The deviation to a mark pays at least $hK-M$. Positive mark support
requires $h>b$, hence a supported opposing quit. Its owner could
continue for at least $mK-M$ and gets at most $M$ by quitting. These
prove (5). Controller quits retain a strict loss for large $K$ because
their payouts stay bounded and $h$ is small. At small actual errors
the relaxed bounds and regret lower bound follow at each fixed $K$.
Before the first violation, multiple opposing quits have probability
at most a constant times $h^2$, and coincident marks and opposing
quits have probability $mh$. The reach-weighted sums of $h$ and $m$
are at most one and the total mark probability respectively, since
both events terminate play. This gives (6) after first taking the
experiment limit at fixed price. The constants in (6) are uniform
even though the permissible error thresholds may shrink with $K$.

## Second transfer and limit of the prices

If $K\mu\to0$, case 1 permits a fixed unsolved start by extraction.
In case 2 iterate the exact law decomposition only to the fixed hit
bound, stopping first at $o$. Termination by then is $O(1/K)$ by
(5) and exclusion of controller quits. The positive total weight
of hits and nonnegativity of the mark mass give a conditional pair
at $o$ still having $K\mu\to0$.

Approximate each selected pair sufficiently well to have $e_0=o(1/K)$
and an $o(1/K)$ error in mark probability. At every stopped leaf the
original payment is weakly lower, including at the deadline by level
comparison. This controls every unilateral prefix, even one that
forces stopping. The prescribed change tends to zero because the
price times the sum of failure and mark probabilities tends to zero.
In the original experiment live stops are rare on prescription.
Identification and punishment there control replacements without
any rarity requirement under them. At each accuracy choose the
horizon threshold after fixing the finite deadline and punishment
thresholds. Taking a convergent subsequence of the bounded original
means first gives a single target independent of accuracy. This
contradiction proves the uniform positive lower bound (2).

For fixed large price, positive limiting mark mass cannot come from
nodes with $h\le b$ by (3), or from discarded histories of vanishing
probability. Extraction gives $h\ge b$ and a supported opponent quit.
For a specified solo label of positive probability, weighting its
pure regret by reach times choice probability gives total at most
$e_0$ with weight bounded below. Extraction thus gives a best reply
even if its limiting probability is zero. It is essential that the
new pair at $s_a$ can differ from the witnessing pair.

Any opponent quit keeps its bounded payment, and the probability
of facing a mark or another quit is $O(1/K)$. This proves (7) for
the selected best reply and all same-state alternatives. By (6)
its owner gets at least $K(1-3M/K)\mu-M$, yielding (8). Thus the
selected laws have mass tending to one on retained solo exits.
Finiteness gives a nonempty $A$. Defining $A$ over all starts and
sequences ensures it also contains every label of positive limiting
mass in the newly selected laws.

Coincident mark and quit probability is $O(1/K^2)$ under (8), so
even order-$K$ payments there disappear. Unopposed marks contribute
$\lambda_a c$, with zero controller contribution and $\lambda_a>0$
by (2). The remaining contribution is a convex combination of the
expected vectors in (1) by preservation of the successor kernels.
The stated inequalities follow from (7) and level comparison. Each
$G^a_{j_a}<d_a$ forces an internal outgoing arrow. This also treats
a singleton with heterogeneous solo payments. With no labels, the
required supported opponent quit already gives a contradiction.

## Example and strategic conclusion

Both solo thresholds equal one. The retained quit of player 2 pays
player 3 zero, while that of player 3 pays player 2 two. Hence only
the arrow from 3 to 2 occurs. Wait secures the stated limiting levels
for player 1, and the opposing policies in the note bound them above.
At $s$ the direct profile gives terminal vector $(3,0,0)$. Changing
the controller's action gives that player one, and either quitter
switching to Stay receives $-1$. At $t$ unilateral changes still
terminate at zero. The first-stage discrepancy vanishes in averages.

The conclusion covers all unilateral behavioral replacements over
all sufficiently long expected finite averages, with one profile
and threshold per accuracy. The observed initial state allows finite
combination when every state is solved. For fixed menus I inspected
`uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean` and
`IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
No menu padding or formal verification is claimed. I found no further
strategic input required within the stated scope.
