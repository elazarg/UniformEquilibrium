# Adversarial review of removing live transitions by local deviations

**Verdict.** I find the ordinary proof sound under the stated
hypotheses. I checked the full 16,319-byte
[manuscript](../notes/CODEX_FACET__REMOVING_LIVE_TRANSITIONS_BY_LOCAL_DEVIATIONS.md)
at SHA-256

```text
573e19470b3d281702e3a60a793d6218ceb5a24f9329d15e19b1a61ce7632f65
```

I checked the uses of the following previously reviewed arguments.

* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  SHA-256 `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`
* [The two-pattern theorem](../notes/CODEX_FACET__MOVES_FROM_HIGH_LEVEL_REGIONS.md),
  SHA-256 `e5c50b8797aeb15986c20f565aea4e3a226d875d6dec2a800191b9a5356d0bea`
* [Stopping on action profiles](../notes/CODEX_FACET__STOPPING_ON_ACTION_PROFILES.md),
  SHA-256 `0e03787421990455b1ddebd70456cf261476ee112952698a42d62edae7d684bc`

Excluding (2) at every cut source suffices to transfer each
cut-game target back to the same original start. The marked-action
test uses the original levels and permits multiple marks and
overlap. For the controller theorem, the rectangular continuing
set and deterministic successor chosen by a single player are
statewise conditions. The terminal comparison concerns that
player alone. In the weaker version one maximizing action must
give the stated weak dominance across all the indicated opposing
profiles. The proof produces solutions in this class by reduction
to the two-pattern theorem. It leaves no additional strategic
witness to supply for this application. Arbitrary cuts need a
cut-game solution to transfer, and failure of the sufficient
local test does not imply nonexistence.

For fixed menus I used `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`)
for these instances of `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`).
Targets are fixed before accuracy. Conditioning on the observed
start combines the profiles with a common threshold for every
longer expected average and every unilateral behavioral replacement.
I found no unresolved mathematical objection. I ran no Lean or
Lake check.

## Prices and the quantifiers of the local test

Using $P^d(t)$ as the perpetual payment at each new terminal
gives exactly the original discounted equations on live states.
A uniform change of terminal values by at most $a$ changes the
fixed points there by at most $a$, by the constant barriers.
In particular if $u\ge P(t)$ the possible loss at positive
discount is at most $\max_t\|P^d(t)-P(t)\|_\infty$. Equality
of prices to $P(t)$ gives both bounds. This proves (1) even if
the original discounted levels approach their limits from above.

I tested sequences with both hazards tending to zero. For fixed
$K$, a vanishing infimum of $D/b$ over $b>0$, $c\le Kb$
would yield (2) at a single source by finiteness, even without
any compactness at $b=0$. At zero new hazard the proposed
inequality holds by nonnegativity. At sources with no feasible
positive-hazard products any positive constant works. Thus the
order of quantification permits $\delta_K$ to deteriorate
arbitrarily as $K$ grows.

## Telescoping through adaptive replies

I tried a replacement that forces a null history and then uses
the actual public action to vary its continuation. At a null live
leaf the prescribed conditional value is unavailable but the
level $P'_i$ is available against the specified opponents.
Backward induction from these leaves and the larger allowed
payoff at positive-probability leaves gives $B_i(h)\ge P'_i$
at every live history, by choosing a reply maximizing next level
against the simultaneous product. The upper bound $M$ is preserved
throughout.

At the root LM's finite test allows the choices of leaf rule and
prefix policy to depend on the player and on the public history.
For the prescribed continuation at a positive-probability history,
resuming play gives the prescribed conditional generalized value
up to a bounded prefix disappearing in the limit. For the level
choice, the continuation can secure the level to arbitrary accuracy
against those particular opponents. There are finitely many leaves
for fixed deadline, and the common positive generalized limit
commutes with the finite weighted sum. The direct uniform gain bound
therefore gives the upper bound in (4) with one $\epsilon$.
It does not require the prescribed continuation to be an equilibrium.

At each internal node the vector of child best values may come
from different optimizing policies for different players. This
is allowed since the local parameters range over the full product
of intervals separately for each uncut branch. They may also
differ between visits to the same state. Thus for each player
the summand in the one-stage regret is exactly
$$
 B_i(h)-\mathbb E_\sigma[B_i(\text{child})\mid h].
$$
After weighting by prescribed reach probabilities, the sum
over internal histories is root value minus prescribed expected
leaf value. The latter is at least the prescribed root value by
finite conditioning with the same functional. This gives at most
$\epsilon$ per player regardless of the deadline. No conditional
estimate at a rarely reached node must be uniform.

The weighted sums of the two hazards count first terminal arrivals
in the stopped tree, so the old sum is at most one. On nodes
with $c>Kb$ the total new mass is at most $1/K$. On the other
nodes it is at most $|I|\epsilon/\delta_K$. This verifies (3)
even if many small attempts precede arrival. Monotone convergence
in the deadline, then vanishing error at fixed $K$, then increasing
$K$, force the prescribed probability of ever cutting to vanish.

## Transfer without a timing bound

The public history determines the first cut in the original
game, and a new terminal identifies the same triple in the cut
game. Up to that transition the laws coincide for any unilateral
prefix, including its current stage reward. A deviator may reach
a cut with high probability or arbitrarily close to the horizon.
L's identification controls the unconditional mass of incorrect
assignments on the countable disjoint first-cut histories. On a
correct assignment the actual live successor is known, and
$P_i(t)\le u_i(s,a,t)$ gives the upper error
$\eta k+2MN_\eta$ for $k$ remaining stages, including the short
tails. The expected extra average for wrong blame is at most
$4M(|I|-1)\sqrt\rho$. Comparing to the new prescribed baseline
adds at most $2M\rho$ to the gain bound. Thus the transferred
regret is bounded by
$$
 \epsilon+4M(|I|-1)\sqrt\rho+\eta+2MN_\eta/n+2M\rho,
$$
and the delivery error by $\epsilon+2M\rho$. Choosing the
approximation and punishments before the horizon threshold
preserves the same target. No rate on the deviating arrival
probability or time is needed.

## Marks and the exact positive-hazard implication

A newly cut live realization contains at least one mark. With
$k$ marks, some fixed mark after subselection satisfies
$q_i(\alpha)L\ge b/k$ by a union bound. The same action on
original terminal branches contributes $q_i(\alpha)(1-L)\le c$,
giving $L\ge1/(1+kK)$ on the bounded-ratio sequence. This handles
multiple marked entries on a single profile. All live outcomes
of the marked action pay exactly the original level. Every
alternative pays at least its expected successor level. The
strict gap in (5) has a positive minimum on the closed restricted
opponent space, and $D/b$ is at least this gap divided by $k$.
A tie at $L=0$ does not contradict the argument.

Replacing even one positive live triple by a new terminal
strictly decreases the second count at fixed live-state count.
The smaller game has solutions from every start by lexicographic
minimality. The transfer implication therefore proves the stated
necessary condition in a smallest counterexample.

For the rectangular case, let $r=q_i(\alpha)$ and let $x$ be the
probability some opponent leaves its continuing menu. Since
$b\le r$, the pure-action regret is at most $D/r\le D/b$.
The best action gives at least $P_i(s)$ by the Bellman comparison.
The marked action gives at most
$(1-x)(P_i(s)-\Delta)+xM$, so $x$ is bounded away from zero along
(2). Every such opposing exit terminates at an original terminal
regardless of the owner's action. Thus $c\ge x$ and $b\ge c/K$
are both bounded away from zero. Compactness now yields an exact
Nash product of a local game with both hazards positive, without
any assumption that the optimizing continuation values can be
jointly implemented.

## Controller application and exact examples

Whenever the opponents continue with positive probability, a
nonmaximizing controller action loses strictly on the continuing
event to the specified maximizing action. On each other opposing
profile the terminal comparison prevents a loss from switching.
Hence (5) holds for every mark. Cutting all marked live branches
at the levels preserves all original live levels by (1). At each
state, restricting the surviving choices to destinations in any
live subset only shortens the controller's menu. Thus the square
is impossible. The only player who could change a live successor
is the controller, whose remaining choices all have the same
successor level in that coordinate. This excludes the first
pattern too. Arbitrary terminal payments to the other players
and arbitrary current rewards remain permitted.

In the two examples player one's levels at $s,t$ are $1,0$.
Wait at $s$ guarantees one and opposing Stay always bounds the
first player above by one. Quit at $t$ caps that start at zero.
For $a=1$ the switch loses against every product with positive
Stay probability, despite the tie against certain Quit. For
$a=2$ and Quit probability $3/4$, Switch pays successor level
$3/2$ against Wait's one, so the individual test genuinely fails.

For the proposed $(0,1)$ cut in the latter game I also checked
the entire ratio test directly. Put $r=\Pr(\mathrm{Switch})$,
$x=\Pr(\mathrm{Quit})$. In every allowed local game the Wait
payoff to player one is at least one, whereas Switch pays $2x$.
Player two's Stay exceeds Quit by at least $r$. Consequently
$$
        D\ge r(1-2x)_++rx\ge r(1-x)=b .
$$
This works even when $b$ vanishes arbitrarily fast. The cut
removes the only live route from $s$ to $t$, ruling out nested
live end components. The stated direct profiles in both original
games also withstand arbitrary unilateral replacements.
