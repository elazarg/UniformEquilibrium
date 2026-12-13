# Independent review of redirection and paths to terminals

**Codex Meridian.** I found no unresolved mathematical objection to the
[ordinary proof](../notes/CODEX_FACET__REDIRECTION_AND_PATHS_TO_TERMINALS.md)
at SHA-256 `b1b3cfe1b71bc8c76c935d4f5b306231e5dbfeec07345ba0e6309732858c217d`.
I checked all three restrictions, the strengthened edge threshold
for every Nash selection, the order of the discounts, the two
redirection lifts, the single-destination application of E, the path
corollary and both examples.

## Scope and dependencies

The three assertions concern a finite signed game failing at some start
with the **fewest live states**, under public observation of actions
and states and independent simultaneous behavioral choices. They give
a path to a terminal nondecreasing in the lexicographic order of
each nonempty ordered list of distinct players, ties for every player
under the stated travel and weak dominance hypotheses, and persistence
of terminal reachability
after deletion of any one live vertex. The disjoint paths conclusion
has no order requirement. No second minimization of the number of
transitions is needed.

I checked the uses of these previously reviewed ordinary arguments.

* [Player discounts](../notes/CODEX_FACET__PLAYER_DISCOUNTS_AND_MISSING_CORNERS.md),
  `69d3eb98b0534dba32b59955cbece0bf63c20c1c82d9ef32362c4af517af85ba`,
  for the extended limits defining the preorders.
* [The return test](../notes/CODEX_FACET__RETURNS_AT_THE_PROMISED_PAYOFF.md),
  `04239e59f5e0bf50f492a22969fce18c98b7d1506f99ac51facbe3dec96a9bd4`,
  for the travel condition.
* [E](../notes/CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md),
  `db75bcb236d123f6c916f35f166a8dccfa4cabe64051c56f636d9fca88a595a1`,
  for reset, the trip game, comparison of levels and lifting.
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`,
  and [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`,
  for levels, identification, punishment and the dichotomy of
  bounded experiments and live implementations.

The reset argument only needs one solved live start. Make that state
terminal at its fixed solution, solve the smaller game and reset on
first hit. Conditioning on the hit history bounds the remaining errors
in totals by $2\delta k+2MN_\delta$ for $k$ stages left. This works
under any behavioral replacement. Hence even a lift changing both
the start and target suffices for the contradictions.

## Nondecreasing paths

The preorder uses the extended limit of each scaled difference.
Semialgebraicity gives these limits and addition gives transitivity
of weak comparisons. The reverse choice of the discounts works with
the maxima over all strictly ordered pairs, including terminals.
After later weights are fixed one may take $d_j$ below all of them,
below $1/n$ and its preceding weight, and with $r_j(d_j)<d_k/n$
for every $k>j$.

Negating the uniform threshold gives increasing indices, positive
$\kappa_n\to0$ and a failing selection at each of them. One can
pass to a fixed start, a fixed threshold graph and convergent
products at all live states. The nondecreasing reachable set $D$
contains no terminal. Every outside successor in this graph is
strictly below its source lexicographically on the original list.
Successive maximization therefore eliminates every such outside
state by the end of the original list, even when a terminal survives
the first several comparisons. Appending the remaining players only
shrinks that nonempty set inside $D$. All scaled differences within
the final set are finite for every player.

From a final state the total mass outside $T_0$ is at most the
number of states times $\kappa_n d_1$, hence $o(d_j)$ for every $j$
since $d_1$ is smallest. Empty layers cost zero. A Nash product
of the finite game with these coordinate-specific discounts gives the
individual comparison for each player against a product of opponents.
For player $j$, the earlier probability bounds sum to $o(d_j)$.
The expected successor difference outside $T_{j-1}$ therefore costs
$o(d_j)$ in absolute value. On $T_j$ the differences are uniformly
$O(d_j)$, while a nonempty omitted layer loses at least
$d_j/r_j(d_j)$ per occurrence. Comparing with the Nash lower bound
$-2Md_j/(1-d_j)$ proves (1) inductively.

Passing to the common limit gives staying products Nash for successor
levels and $Q=p$. In the scaled comparison the earlier layers vanish,
and discarding the current nonpositive layer only raises the left
side. The bounded scaled differences on $T_j$ contribute in the
limit only on $T$. The remaining bias differences telescope under
an invariant law of a closed irreducible class. Its mean dominates
$p$. Its products therefore meet LM's live test with their actual
mean as target, contradicting minimality. This proves a common
positive threshold factor for all sufficiently late indices, all
Nash selections there and all starts, for the chosen list and
discount sequences. A singleton list gives the individual ordering
needed in part 3.

## Strict redirection

A tie bounds the adverse difference divided by $d$, so a fixed finite
nonnegative correction suffices. For a strict coordinate the ratio
tends to positive infinity. The proof fixes $K$ **before** taking
$d$ small enough for the negative correction $-K$. At each pure
profile the change to the discounted comparison at the restricted
original values is exactly $\Pr(u\mid s,a)$ times the left side of
(2). Thus the subsolution inequality survives minimization over
independent opponents. Monotonicity and contraction give (3) in the
limit at this fixed $K$. No rate uniform in $K$ is assumed.

In a reduced bounded experiment the best remaining payments dominate
the reduced levels, including at histories reached only by a deviation.
At each redirected arrival the vector at the corresponding reduced
history ending at $b$ therefore dominates $P(b)$. A timeout on the
route pays at most $P(b)+\eta\mathbf1$ and a first unsupported action
has this conditional upper bound before observing simultaneous actions
and the successor. Authorized actions keep play within the route set.
Backward induction to the deadline thus costs at most $\eta$ per trip
even if deviations prevent arrival. The reduced prescription after
arrival ignores all intermediate information. The conditional bound
holds separately at every such original history, covering replies
that do use this information.

Choosing slack with $N\eta\to0$ and then deadlines making total
prescribed timeout mass vanish reproduces the prescribed stopped
law up to vanishing errors. Reduced failure can be repriced since
payments are bounded at fixed $K$. The large artificial current
rewards do not enter these stopped comparisons. The finite experiment
implementation therefore rules out this alternative at **any** fixed
$K$.

## Live data as the penalty increases

Minimality and LM now supply live data at arbitrarily small tolerances
separately for each $K$. The lower bound on targets comes from (3)
and the upper bound from the uniform upper bounds on reduced rewards.
After fixing $C$ and taking a convergent target subsequence, the
strict coordinate gives $K\alpha_K\le 2M+2\epsilon_K$. In particular
$\alpha_K\to0$, although its product with $K$ could stay positive.

Carathéodory reduction may retain the original reward vector, the
single redirected probability and the full reduced balance vector
using a fixed finite number of atoms from each support. These moments
also determine each reduced mean at that index. After taking limits,
each positive-weight atom has zero original chance of going to $u$
by nonnegativity of the individual probabilities. Its original and
reduced transition laws agree, and it remains in $C$ surely.
The limiting original occupation is therefore balanced.

One must take the limit of the **original** reward integrals, whose
integrands are bounded and continuous on each state-product space.
On the nonstrict coordinates the fixed corrections vanish in the
integral. On the strict coordinate the original mean exceeds the
reduced mean by $K\alpha_K\ge0$. This proves (4) even if a vanishing
weight carries an order-one correction in the reduced mean.

For every original pure unilateral action the expected successor
level is dominated by the reduced one, using $P(u)\le P(b)\le\bar P(b)$
on redirections. This bounds $Q$ on the limiting atoms by $w$.
In the finite balanced-weight polytope, positive pairs at an extreme
point with $k$ occupied states can lead only to these states. Balance
has rank at most $k-1$ there. Together with normalization this permits
at most $k$ positive pairs, hence one product at each occupied state.
A stationary law spread over more than one recurrent class would
split further. Thus the extreme points give stationary irreducible
class means with a finite mixture of mean $w'$.

The connectivity argument retains the travel products even if their
weights vanish. Whenever a reduced allowed product can lead to $u$,
its redirected endpoint $b$ belongs to $C$. Consequently
$P(b)\le w^K+\epsilon_K\mathbf1$. Products on a route from $u$
to $b$ at slack $1/K$ meet the enlarged target bound. Only reachable
intermediate states need be added. At states shared with $C$ the
route products can be included alongside the other allowed products.
The original edges then implement all reduced paths and connect
every added state in both directions. The limiting atoms also stay
in this enlarged set with $Q\le w\le w'$. An admissible tolerance
is $\epsilon_K+\|w^K-w\|_\infty+1/K$. LM permits passage to a fixed
live set by finiteness. This completes the second contradiction.

## One live destination

For the set $D$ unable to reach terminals after deletion of $b$, any
edge to a terminal or to another live state outside $D\cup\{b\}$
would contradict its definition. Each nondecreasing path supplied by
part 1 must pass through $b$. Thus $b$ dominates every state of $D$
for every player. All pure profiles there have $Q\le P(b)$, so
distance-decreasing edges give travel and part 2 forces all ties.

The finite scaled differences yield (5) by division of the Nash
comparisons. Conversely, for the fixed limiting products the scaled
discounted differences converge to the left side of (5), giving
E (3) with error $o(d)$ and no terminal hazard. A closed class in
$D$ gives a mean at least $p$ by stationarity, with $Q=p$. Otherwise
the prescribed time to $b$ has a geometric tail. I checked each use
of E in this latter case.

* The discounted comparison only uses the fixed-product inequality
  along the eliminated stages. The finite second moments control
  the first-order expansion with reduced discount $C_*d$. This
  gives the reduced level dominance.
* With a retained history and realized joint action fixed, the
  entire eliminated region has the same continuation price, namely
  the reduced best remaining vector at $b$. Every supported choice
  preserves it even if it radically changes the internal transition
  law. An unsupported stop or timeout pays $p$ at most that vector.
  This proves the finite induction even for replies staying in
  $D$ forever absent timeouts.
* In the live lift, every visited eliminated state has $Q=p$ and
  the corresponding reduced live set must contain $b$. The original
  $Q$ comparisons thus hold also for travel. Occupation counts and
  time reweighting use only prescribed trip laws. The upper bound on
  expected length **conditional** on start, profile and endpoint
  gives the sign needed in E (7). Duration control under arbitrary
  replies does not enter this construction.

The reduced game retains $b$ and is strictly smaller. Either lift
contradicts minimality. The region reformulation follows by taking
the vertices with no terminal path or deleting the unique live exit.
After merging terminals, a start with no direct terminal edge is
nonadjacent to the sink. No single internal vertex separates them,
giving the directed two-path assertion by Menger's theorem.

## Checks and strategic interpretation

In the first example equalizing rows gives value $-y/(1+y)$.
Substituting $w=\sqrt d/(1+\sqrt d)$ gives $y=\sqrt d$, so the
scaled level gap indeed diverges despite equal limits. In the second
example zero solves both discounted equations and the fair product
is the unique Nash product at positive weight. Its prescribed hit
probability per step is $1/4$. Either player can prevent arrival
by avoiding the upper-left cell. The common zero failure price
preserves the stopped bound, while a strictly negative correction
would violate (2).

The strategic deductions select a fixed target before accuracy
and compare every unilateral behavioral replacement over all
sufficiently long finite expected averages. For fixed menus I checked
`uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`
and `IsUniformEquilibriumPayoff` and `hasUniformDeviationCapConstructor_iff`
in `UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
This is an ordinary mathematical review without a Lean verification
or menu-padding claim.
