# Adversarial review of redirection and paths to terminals

**Verdict.** I found no unresolved mathematical objection to the
22,762-byte [manuscript](../notes/CODEX_FACET__REDIRECTION_AND_PATHS_TO_TERMINALS.md)
at SHA-256

```text
b1b3cfe1b71bc8c76c935d4f5b306231e5dbfeec07345ba0e6309732858c217d
```

I checked the three necessary properties of a game with the
fewest live states among failures, including the stronger
lexicographic path assertion for every Nash selection on
the specified discount scales. The paths after deletion
need only use positive graph edges and may fail to respect
the orders. The proof of each restriction needs to solve
only one live start, since the first-hit reset excludes
any solved live state in a smallest failure.

For fixed menus I checked the target
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `hasUniformDeviationCapConstructor_iff` and
`IsUniformEquilibriumPayoff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The target precedes accuracy, and the same threshold and
profile at a given accuracy cover all longer horizons and
all unilateral behavioral replacements. This review concerns
ordinary mathematics only. I ran no Lean or Lake checks.

I checked the uses of the following previously reviewed versions.

* [E](../notes/CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md),
  SHA-256 `db75bcb236d123f6c916f35f166a8dccfa4cabe64051c56f636d9fca88a595a1`
* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  SHA-256 `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
* [Player discounts](../notes/CODEX_FACET__PLAYER_DISCOUNTS_AND_MISSING_CORNERS.md),
  SHA-256 `69d3eb98b0534dba32b59955cbece0bf63c20c1c82d9ef32362c4af517af85ba`
* [The return test](../notes/CODEX_FACET__RETURNS_AT_THE_PROMISED_PAYOFF.md),
  SHA-256 `04239e59f5e0bf50f492a22969fce18c98b7d1506f99ac51facbe3dec96a9bd4`

The dichotomy has the right quantifiers for both reductions.
At a solved live start, if nonarrival has positive mass bounded
away from zero along a subsequence, LM supplies connected live
data and one may approximate the closed convex hull by finite
mixtures with slightly larger tolerance. Otherwise truncating
to rare failure gives bounded experiments by the finite tests.
Conversely, L's wrong-assignment bound on failure holds under
each replacement even when failure becomes frequent. The live
alternative allows alarms, time sharing and travel as in LM.
Either construction can move the solved start or change the
payoff in the lift.

## Lexicographic paths at the smallest discount scale

I tried varying the Nash products with the price index to
suppress different edges at successive indices. Failure of a
common positive $\kappa$ gives arbitrarily large indices for
each threshold factor $1/k$. Thus we can pass to increasing
indices with positive factors tending to zero, and fix the
starting state and threshold graph by finiteness. The product
rules converge on a further subsequence. No uniform continuity
of equilibrium selections in the discounts is needed.

In the retained graph every edge out of the nondecreasing
reachable set $D$ strictly loses in the **original** listed
order. Its target is therefore below a highest member of $D$
even if it wins in some later coordinates. The successive
maximizations through the original list remove every retained
outside target from $T_0$. The appended players then refine
the live set and ensure finite scaled differences on the
final set for everyone.

The scales can be chosen in reverse order, imposing the
weak ordering and decreasing the current weight as necessary
to make each ratio small relative to all later weights.
If a player's strict pairs are empty its layer is empty.
At $s\in T$, the probability beyond $T_0$ is at most
$(|S|+|Z|)\kappa_n d_1=o(d_j)$ for every $j$. For the next
layer, the previous error is still $o(d_j)$ since each
earlier $r_\ell(d_\ell)=o(d_j)$. A Nash product gives each
player at least the discounted level against the other
players' product. The resulting lower bound on the expected
successor difference is $-2Md_j/(1-d_j)$. Tied coordinates
contribute at most $O(d_j)$, while the current nonempty
discarded layer loses at least $d_j/r_j(d_j)$ per unit
mass. This proves (1), including when some $r_\ell$ vanish.

The limiting products stay in $T$ and are Nash for successor
levels by continuity. The scaled comparison may lose negative
terms from the current discarded layer, which only increases
its left side. Outside earlier layers the total scaled error
vanishes, and the bounded scaled terms on $T_j\setminus T$
vanish with their masses. On a closed irreducible class the
remaining biases cancel under the invariant law, giving a
mean at least $p$ with $Q=p$. This supplies the contradiction
for arbitrary selections on the fixed scales.

## Redirection with a strict coordinate

For a tie one can choose $c_i$ nonnegative and strictly greater
than the negative of the finite scaled limit. For a strictly
positive infinite limit any fixed finite correction works.
Thus for player $j$ one may set $c_j=-K$ after fixing $K$.
On each retained pure profile the change in its discounted
comparison at the restricted original values is exactly
$$
 \Pr(u\mid s,a)\,[d c_i+(1-d)(P_i^d(b)-P_i^d(u))].
$$
This is nonnegative for sufficiently small $d$ at each fixed
$K$. The independent-opponent operator preserves this inequality.
Monotone contraction and then the discount limit give (3).
The small-discount threshold need not be uniform in $K$.

I tried using the extra information about redirection, including
a player forcing a trip on a branch of zero prescribed probability.
In a fixed reduced tree, best remaining stopped payments dominate
the reduced levels even on such histories. This follows by backward
induction from the stop prices and the limiting Bellman inequality.
Condition on the retained history, realized profile and projected
endpoint $b$. The continuation prescription is independent of
the actual travel history. Its upper bound against **any** remaining
replacement is therefore the same reduced best value plus the
future error budget. A supported travel action stays in the
travel set, where non-target levels are at most $P(b)+\eta$.
For an unsupported action one must average over simultaneous
opponents and the successor before any further conditioning.
Its expected stop price then satisfies the same cap by $Q$.
Thus a timeout or unsupported action costs at most $\eta$
above the price at $b$, including when the deviator delays
arrival. Backward induction charges at most $N\eta$ for a tree
of depth $N$. At fixed $K$ one may choose $\eta$ with $N\eta$
vanishing, then deadlines with vanishing total prescribed
failure from travel. Repricing the reduced failures costs a
bounded amount times their prescribed probability at that
fixed $K$.

## Escaping the correction through rare trips

If bounded experiments are unavailable at every fixed $K$,
the smaller games supply live data by minimality and LM.
For the exceptional coordinate, $\bar g_j=g_j-K\Pr(u)$
and (3) give
$$
 K\alpha_K\le2M+2\epsilon_K .
$$
The target lower bounds are uniform via the reduced levels,
and all upper bounds are uniform because the other corrections
are fixed. The product-state occupation arrays can be compressed
by preserving the original reward vector, the arrival probability
at $u$, and the reduced balance vector. This also preserves
the corrected mean at each $K$. In a subsequential finite
limit, every atom of positive limiting weight has zero
arrival probability at $u$ by nonnegativity. On these atoms
reduced and original transitions agree, and the limiting
weights are balanced. The term $K\alpha_K$ might persist.
Its sign gives the inequality in (4) for $j$, while other
coordinates have equality.

On the surviving pairs, any extreme balanced probability
array with $k$ positive states has all positive pairs staying
within those states. The balance rank there is at most
$k-1$. With normalization, more than $k$ positive entries
would permit a two-sided perturbation. Exactly one product
per positive state remains, and splitting into recurrent
classes would contradict extremality. This gives stationary
class means without assuming that an average of product
distributions is a product.

I also tested loss of connectivity when essential edges
have vanishing probabilities. At each finite $K$ the
original $Q$ of every reduced allowed product is bounded
by its reduced counterpart, including after an unsupported
action, since $P(u)\le P(b)\le\bar P(b)$. This passes to
the limiting atoms using fixed original levels. Keep the
finite-$K$ products for travel. If one of them reaches $u$,
then $b\in C$ and $P(b)\le w^K+\epsilon_K\mathbf1$.
Every added reachable route state can return to $b$, and
including the route products even at states in $C$ lifts
the reduced paths. The resulting level slack relative to
$w'$ is at most
$\|w^K-w\|_\infty+\epsilon_K+1/K$.
If none reaches $u$, the old paths already work. LM only
needs connectivity and arbitrarily accurate data on these
finite sets, so no uniform hitting time as $K$ grows is
required.

## One outside successor and the graph conclusion

After deleting $b$, all successors of the states unable
to reach a terminal belong to that set $D$ or are $b$.
Using part 1 separately for each player forces $b$ to
be weakly above every state in $D$ for that player.
Hence every pure choice in $D$ respects $Q\le P(b)$.
Choosing one profile with a distance-decreasing edge at
each state yields travel, so part 2 forces ties.

The ties make every scaled difference in $D\cup\{b\}$
finite. Thus (5) follows by direct passage to a limiting
Nash product after division by $d$. Conversely at the
fixed limiting product the rescaled discounted drift has
that same nonnegative limit. This suffices for E's $o(d)$
deficit on the removed states. A closed class gives the
desired stationary bound by cancellation of the biases.
Otherwise there is a prescribed geometric tail. E's
telescoping and first-order expansion have uniform
second-moment bounds, so the resulting levels dominate
the original ones.

I tried making a supported replacement avoid $b$ forever.
For each preceding retained history and current joint
action there is only one possible exit, with its best
remaining reduced payment at least $p$. Assigning this
same price to every removed state makes every supported
move preserve its expectation. The original level at
a timeout or unsupported action is $p$, even if that
action reaches $b$. Thus the bounded tree argument works
without a tail estimate under replacements. In live data,
a positive trip through $D$ forces $b$ into the reduced
live set. All visited removed states satisfy $Q=p$.
The stationary lift uses prescribed visit counts and
weights each class by its original mixture coefficient
times its expected trip length. The conditional bound
on $C_*$ gives a nonnegative expected correction
coefficient given the start, profile and endpoint,
which is enough for E (7).

A region with no outside successor already contradicts
terminal reachability. A sole live outside successor is
precisely the obstruction obtained by deleting that
vertex. Merging all terminals therefore leaves no
single internal vertex separator from any start with
no direct terminal edge. Directed vertex Menger applies
to this nonadjacent pair and gives the stated two paths.

## Scale examples

In the first matrix the minimizing column mixture
equalizes the rows at $-y/(1+y)$. Substitution gives
$(1-d)w^2+2dw-d=0$ with nonnegative root
$\sqrt d/(1+\sqrt d)$. Thus $w/d$ diverges, and
$-dK+(1-d)w$ is eventually positive for each fixed $K$.
The upper-left profile travels at zero level and is
itself a solution with the prescribed zero continuation.
In the second example the zero vector solves the
discounted equations and the unique stage Nash product
is fair. It hits $b$ with probability $1/4$ per step.
Either player can prevent that hit by choosing the
second action within support. The constant stop price
still bounds such a replacement, while every negative
correction fails (2) on that tie.
