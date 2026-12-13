# Adversarial review of reaching a common maximizer from transition supports

**Verdict.** I found no unresolved mathematical objection in the
16,834-byte [manuscript](../notes/CODEX_FACET__REACHING_A_COMMON_MAXIMIZER_FROM_TRANSITION_SUPPORTS.md)
at SHA-256

```text
2ec2712e0886b9c87d535a3fd0a618ae14efba210601bcc05cfa325613ef0896
```

I checked the sufficient test using just supports, the exact
criterion for common maximization and travel with given kernel
and terminal rewards, the examples and the separate-region
extension. The support theorem gives a common live target
dominating $p$ for each game. The target, profile and estimates
may depend on the kernel and rewards. The separate-region
extension permits different targets in different regions.
The exactness claim concerns the specified route to existence.

For fixed menus I checked the target
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `hasUniformDeviationCapConstructor_iff` and
`IsUniformEquilibriumPayoff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The targets precede the tolerance and the resulting profile
and threshold must cover every longer horizon and all unilateral
behavioral replacements. This is an ordinary mathematics review.
I ran no Lean or Lake checks.

I checked the uses of the following previously reviewed versions.

* [R](../notes/CODEX_FACET__RETURNS_AT_THE_PROMISED_PAYOFF.md),
  SHA-256 `04239e59f5e0bf50f492a22969fce18c98b7d1506f99ac51facbe3dec96a9bd4`
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
* [M](../notes/CODEX_FACET__SIGNED_GAMES_WITHOUT_NESTED_END_COMPONENTS.md),
  SHA-256 `02002d659389f556336f5c1227eb1d58c9609502af9901266aebe02d2e646fbe`
* [The nonnested theorem](../notes/CODEX_FACET__ALL_ABSORBING_GAMES_AND_NONNESTED_REGIONS.md),
  SHA-256 `f409eddb02e56eca9cbc4cb6dba030d56658c55917746bd24b2f63ad3d30825a`

## Can the integer test miss product probabilities on unrelated scales?

The forward construction has a common normalizer over opposing
profiles. For each reply the leading coefficient on outside
live states is strictly positive and its exponent is smaller
than every exponent contributing to a terminal. The ratio
therefore vanishes, including the case with no terminal term.
A profile contributing to both cannot itself be a witness
with the required strict gap.

For the converse I tried making all the $L_\alpha$ vanish,
some much faster than others, with zero action probabilities
at each product. One may perturb separately at each product
since all denominators there are strictly positive and the
list of replies is finite. Write $N$ for the number of
opposing profiles and $\zeta$ for the smallest positive
pure terminal probability when one exists. Some outside
live witness has opposing mass at least $L_\alpha/N$.
Each terminal witness has mass at most $Z_\alpha/\zeta$.
Thus one sufficiently late full-support product separates
the two masses for every reply, however small the separate
denominators. The constant $\zeta$ need only work in this
one fixed game. A negative log of a profile mass is the sum
of the negative logs of its individual probabilities.
This supplies a single set of nonnegative label weights
for all replies. There are finitely many strict gaps, so
rescaling gives the unit gaps. The resulting weak system
has rational coefficients and admits rational weights,
hence integers after clearing denominators. If there are
no comparisons, zero weights suffice once the witnesses
exist. These arguments include a single player, when the
empty opposing product has mass one.

The candidate lists cannot make (3) vacuous since $S$ itself
has no outside live witness. If the true highest set for a
player were deleted, its complement would be nonempty and
have a strictly positive level gap $\gamma$. For large enough
index every pure reply would give expected level at most
$p_i-\gamma L_\alpha/2$, even with very large positive
terminal rewards, by (4) and the fixed finite terminal bound.
At that one product the maximum is strictly below $p_i$,
contradicting the limiting equation. A uniform positive gap
over the sequence is unnecessary. The independently chosen
true sets therefore admit the common state asserted by (3).

## Travel and the hypotheses of R

I tested a profile $c$ that exposes a high-paying unilateral
terminal deviation. At $a$ every pure deviation stays,
so $Q_i\le p_i$ for each player. The maximum over the finite
reply set is continuous. Mixing each marginal slightly toward
$c$ keeps these bounds within any fixed positive slack, and
the entire support stays by the combination condition. The
probability of the chosen edge can shrink with the slack.
Choosing one whole product per non-target state with an
edge of decreasing distance gives a path from each state,
even if its other successors increase distance. All successors
remain in the live set. There is no use of the product at $b$
itself for the trip to $b$.

At a common price the union of two route sets allows a path
from every state to the second target. Choosing a whole product
along a decreasing edge in that union proves transitivity.
Thus the proposed $T$ contains $b$, consists of common
maximizers, and its members can all reach each other. If a
common maximizer is mutually reachable with one member,
it is reachable from $b$ and hence already in $T$. This
checks the closure hypothesis of R, Theorem A, including
inaccessible maximizers outside $T$. Every live state can
reach every member of $T$, also at every price above $p$.
This covers all supported profiles and the additional
best-reply profiles of staying products in R. Every live
successor has level at most $p$ coordinatewise by definition.
R therefore applies to all live starts. Its punishment and
timeout estimates allow arbitrary replacements even when
a replacement can delay a hit indefinitely.

## Exact test for fixed kernel and terminal rewards

I tried using a nonunique solution $w$ of the limiting
Bellman equations that cannot be attained by any assignment
of current rewards. Setting every current payment at a live
state to $w(s)$ makes its discounted Bellman value at $w$
equal to $d w(s)+(1-d)w(s)$. By contraction $w$ is the
discounted fixed point for every weight. This realizes
all coordinates simultaneously and shows why quantifying
over all solutions of (5) is justified.

An edge of $\Gamma(w)$ may disappear at the witnessing
product. Mixing within the specified rectangle toward full
support restores it with arbitrarily small slack. Conversely,
choose a simple path along a travel rule for each decreasing
slack. Along a subsequence the path and the full support
rectangles are fixed. Each rectangle stays because its every
profile occurs with positive probability under that product.
It continues to contain a profile witnessing the edge, even
if its probability tends to zero. A further limit of the
products witnesses the weak inequality by continuity.
Allowing smaller support in the third condition is essential
to this argument. Finite lists of rectangles, simple paths,
and pure replies suffice. Product expectations are polynomial
and the two inequalities describing the minimum in (5)
have exactly the required quantifiers by compactness.

## Applications and region changes

For the threshold test every unilateral change from all Wait
stays since $k\ge1$. Combinations with the selected exact
threshold profile have at most $k$ switches. At an edge
leaving a set missing $b$, a Wait reply needs $k$ opposing
switches and a Switch reply needs $k-1$. Both are possible
even at $k=m-1$. Fewer switches stay at the source and
a terminal requires at least one more. This verifies all
witness inequalities, also with several labels of either
type. For three players at threshold two the ratios are
zero and $\theta/[2(1-\theta)]$. No fixed opposing pure
pair makes both replies reach $b$ safely. At threshold
one the two unilateral lotteries need only share the
specified positive outgoing edge and stay live.

In the two-state limitation, the controller can secure
the second state's limiting value from the first by
switching. For each other player the same immediate
switch provides an upper bound. The stated action-independent
rewards give highest sets at opposite states. Always staying
is optimal for the controller and the other player cannot
improve, verifying that the common-maximizer criterion
can fail in a solvable game.

For the regional extension, intersecting end components have
an end component as union since their staying profiles still
stay and paths concatenate through the intersection. Each
recurrent class under a pure stationary joint policy therefore
lies in one maximal live region or a terminal singleton.
The expected total switches for that policy are finite by
finite-chain transience outside recurrent classes. Discounting
the switch count without normalization and maximizing via a
joint controller gives an upper bound uniform over all policies
by the maximum over the finite stationary deterministic list.
Monotone convergence gives the same bound undiscounted.
This uses the regional reduction in M independently of its
additional assumptions for solving a region.

At a leftover singleton the finite list of exit probabilities
has positive minimum, so the transient stopping argument works
under arbitrary play. At a maximal component the exiting
successors can be assigned the downstream targets because
the support criterion permits arbitrary terminal rewards.
Components without proper nesting use the nonnested theorem.
At each return to a downstream subgame the remaining
replacement is still behavioral conditional on that history.
For $k$ stages left the total error is bounded by
$2\lambda k+2MN_0$, including short tails. For a fixed
switch bound the induction can choose the errors arbitrarily
small. The chance of reaching the truncation after $n$
switches is at most the uniform expected count divided by
$n$, including under a deviation. Finally the finite array
of bounded targets admits a convergent subsequence before
choosing the requested tolerance. This proves the asserted
scope without forcing a common target across regions.
