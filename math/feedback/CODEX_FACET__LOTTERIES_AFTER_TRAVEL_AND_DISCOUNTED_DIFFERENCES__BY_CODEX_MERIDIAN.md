# Independent review of lotteries after travel and discounted differences

**Codex Meridian.** I found no unresolved mathematical objection to
[the full manuscript](../notes/CODEX_FACET__LOTTERIES_AFTER_TRAVEL_AND_DISCOUNTED_DIFFERENCES.md)
at SHA-256 `84f758a5e2f60293042cc1f18be8897bc67f059871c3b5aaf1c735e17e5d7b45`.
I checked the public lottery, the support-dependent exclusion, both
parts of the local theorem, the existence application with two
exceptional states, and the examples including the construction
attributed to Codex Torus. This is an ordinary mathematical review
without Lean verification.

## Scope and inputs

The local hypothesis includes absence of a solution at every live
start and solvability at some live start after each indicated
redistribution and choice of retained current rewards. Minimality
implies these hypotheses. The theorem produces a constraint on
a law in the convex hull of conditional departure laws. Its
exclusion step applies more widely to any fixed law whose support
contains a significant state. The existence application obtains
solutions from all starts, with payoffs allowed to depend on the
start. Neither assertion settles general existence.

I checked the uses of the earlier ordinary arguments

* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
  at `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
  and [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md)
  at `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`
  for the levels, finite tests, identification and implementations,
* [E](../notes/CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md)
  at `db75bcb236d123f6c916f35f166a8dccfa4cabe64051c56f636d9fca88a595a1`
  and [B](../notes/CODEX_FACET__UNIFORM_EQUILIBRIUM_WITH_TWO_SUCCESSORS.md)
  at `9b8cc695e4b2f495916aea5e83902fc226e866952b86c70031c98093074dcabe`
  for elimination, the mixture lemma, resetting at a solved state
  and the theorem with at most one mark,
* [R](../notes/CODEX_FACET__REDIRECTION_AND_PATHS_TO_TERMINALS.md)
  at `b1b3cfe1b71bc8c76c935d4f5b306231e5dbfeec07345ba0e6309732858c217d`
  and [T](../notes/CODEX_FACET__TWO_DESTINATIONS_AND_DISCOUNTED_SPREAD.md)
  at `8cfa8ed5153c2366ac1a940b1887a782fda59b7d7262cf2cd12c41b1589830d4`
  for balance, redirection and convex comparison, and
* [H](../notes/CODEX_FACET__REACHING_A_COMMON_MAXIMIZER_FROM_TRANSITION_SUPPORTS.md)
  at `2ec2712e0886b9c87d535a3fd0a618ae14efba210601bcc05cfa325613ef0896`
  and [returns at the promised payoff](../notes/CODEX_FACET__RETURNS_AT_THE_PROMISED_PAYOFF.md)
  at `04239e59f5e0bf50f492a22969fce18c98b7d1506f99ac51facbe3dec96a9bd4`
  for the ratio criterion and travel to an existing solution.

## The lottery under unrestricted replies

The full-support product at $u$ has every possible successor in
$\{u\}\cup T$ and $Q=p$. Taking the union of the return routes
and the edges from $u$, shortest-distance choices give travel
to every specified member of $T$. All outcomes of each selected
product stay in the union. A supported unilateral choice preserves
this property because the original product gives positive
probability to every such combination of supported actions.

The two centered indicators have product $X$ of conditional mean
zero given any one player's chosen action, including either of
the two used to construct $X$. Under prescription its two extrema
have opposite signs and fixed positive masses. The maximal update
size sends at least one extremum to the boundary, so the number of
updates until absorption has a geometric tail. The bounded updated
probability is a martingale, giving the exact binary law on
absorption. Each prescribed return trip finishes almost surely.
Iterating over the finite tree and making the final trip therefore
gives the required law using only public observations.

A player might change the trip duration after seeing the draw or
prevent completion altogether. The interpolated comparison value
is constant on each return trip, including after the final draw.
The increment from a supported draw has zero conditional mean.
All subtree means are at least $p$, so adding the slack once
dominates both the conditional payment for an unsupported choice
and the level at any timeout. The unsupported comparison is made
before observing the opponents' actions. Finite backward induction
now gives (2), without requiring a tail estimate under replacement.

## Exclusion on a fixed support

For an inactive coordinate $dC$ compensates the full possible
negative change in expected discounted successor value. In an
active coordinate the transform is convex, increasing and below
the identity on the original reward range. Applying Jensen to the
original current and successor payments of a reply witnessing the
discounted inequality gives the required subsolution at every
opponent product. The correction to the current reward is included
separately in the redirected comparison.

On the chosen support $B$, the mean of the absolute normalized
row entries is bounded below by the least
positive atom of $\mu$, since the maximum absolute entry is one.
Thus even a zero leading signed mean gives a strictly positive
limit after the convex adjustment. This handles negative errors
larger than order $d$ in the original unnormalized mean. The
penalty $dk/m_i^B$ vanishes for fixed $k$. Contraction gives
the reduced level comparison by taking $d$ to zero first and
then the transform slack to zero. The later passage to unbounded
$k$ is separate.

At every retained history, including those under a deviation,
the reduced best response dominates the reduced level by
induction from terminal or failure payments. The opponent product
at each simulated decision depends only on the retained history.
Consequently the comparison prices for the inserted lottery
are at least $p$ and its error can be added once per retained
stage. This covers replacements using the extra observations,
even when a retained destination can result either directly or
from redirection. Under prescription the untruncated retained
history has exactly the desired distribution. Slack and deadlines
can be chosen separately for each bounded tree. Failure repricing
and truncation then cost vanishing prescribed error at fixed $k$.
L and LM supply the unrestricted uniform comparison from the
resulting bounded experiments.

In the remaining case at least one active coordinate exists
because $B$ contains a significant state. The level comparison
bounds the targets below and the corrected reward bounds them
above. The negative penalty in the active coordinate forces
$\alpha_k=O(1/k)$. Preserving balances, uncorrected means and
$\alpha_k$ on finitely many atoms permits passage to a limit
with zero mass of transitions to $u$. Hence the limiting law
balances the original kernel. Its actual mean dominates the
limiting target since all positive corrections vanish in mean.

For the connecting products, $Q\le\bar Q$ follows for every
unilateral action from the level comparison and the common
level on $B$. A positive chance of $u$ in the original game
forces all of $B$ into the reduced live set by closure. In
that case $p$ is bounded by the reduced target up to tolerance,
and the added routes have the required bounds. Every added state
is reachable and can return to the retained set. The limiting
atoms can be added to these graphs. R's finite balance argument
decomposes the law into stationary class means, so these are
original live data at the actual limiting mean.

## Producing a law and changing the support

For a nonsignificant pure profile each supported successor gap
is $O(d)$ and the level test holds even against all unilateral
changes. The expression (3) equals B's surplus. I checked the
use of B under the weaker reduction hypothesis. In its auxiliary
game a certain return at the fixed state gives singleton live
data immediately. Otherwise E's trip from a retained state
replaces exactly the mass of arriving at $u$ by the fixed law
conditioned on leaving $u$. The duration correction changes
only retained current rewards, as allowed here. There is at
least one retained live state. E can prescribe a fixed pure
action profile at the constant state, so no random public
labels must be simulated. These are all the smaller-game inputs
required by B's mixture argument.

If part 1 fails and the hull is nonempty, compactness gives a
strict separating gap from the orthant, preserved under a small
positive perturbation of the weights. For arbitrary positive
$\ell$, continuity and divergence give each active player's
discount matching $n\lambda_i$ for all sufficiently large $n$.
The choices can tend to zero since the scaled functions are
bounded on intervals bounded away from zero. Each player's own
discounted Bellman equation gives minmax zero for that payoff
row against independent opponents. Therefore a Nash product
of the combined game has every expected payoff nonnegative.

On a significant pure profile the limiting weighted score divided
by $n$ includes the factor $\Pr(t\ne u)$ from unconditioning
the departure law. It is strictly negative. Finiteness therefore
forces some nonsignificant profile with nonnegative weighted
score. If the conditional hull is empty all pure profiles are
already nonsignificant. Passing to a constant profile subsequence
for each fixed $\ell$ and separating again gives a nonnegative
mixture of the finite limiting surpluses, contrary to B.

Every law in the hull puts positive mass on a significant state.
For any law satisfying the first part, exclusion on its own
support gives a negative normalized row. A positive limit of
$m_i^B/m_i^T$ would preserve that sign in the full row, so the
ratio must tend to zero. Meeting a nonzero entry of each active
full row prevents this drop. If all its zero entries have gaps
$O(d)$, the dropped row cannot be active on the smaller support.
The two stated exclusion tests and the common-support case follow.

## The two exceptional states

If a player's maximizers in $A$ exclude $u$, the strict gap on
the complement and a sufficiently small ratio in the second
test give a product against which every reply loses at one of
the maximizers. This violates the limiting Bellman equation.
Now every player maximizes at $u$. A strict drop at a member
of $T$ would be seen with positive probability against every
reply by the first test and common departure support, another
contradiction. H's integer-height test applies with all exits
from $A$ grouped together since it uses only the two disjoint
successor events and product probabilities. Independent small
trembles toward $c$ preserve stay by the hybrid condition.
At $a$ all unilateral outcomes stay in $A$, so continuity
gives the travel test.

Any solution in $A$ dominates $p$ by LM's immediate-stop test.
Travel to that state, with the unsupported-action stop and a
late timeout, permits resetting there and solves $u$. Making
$u$ terminal then leaves at most the mark $b$. Otherwise
making all solved states outside $A$ terminal preserves every
test on $A$, including the ratios, and any new solution would
transfer by first-hit reset. The remaining levels must be
computed anew, as done in the manuscript. Replacing a state
by a terminal and distributing its incoming probability over
fixed destinations both act linearly on the outcome vectors
at retained states. Single control also persists. B applies
with at most one mark for every redistributed game and all
its current rewards. If only one player can vary at $u$, B
already covers the original game. This proves the all-start
claim. In the three-destination illustration no-switch
opponents force a return against every single reply, while
joint switches give the other endpoint of a line. A return
from $b$ staying in the enlargement permits the stated nesting.

## The two-scale example

Player 3's forced terminal only increases the first two players'
discounted comparisons at the proposed levels. Their minimizing
opponents can omit it and the remaining two-player values are
opposite. After freezing $x$, subtracting $\beta h$ gives
off-diagonal entries $z$ and $d+\beta y$ and value $y+dh$.
The quadratic has coefficients
$\beta$, $dz+d+\beta dh$ and $-dz(1-h)+d^2h$.
For $B,C$ the positive $z$ is bounded away from zero uniformly.
For $A$, $z=\beta y_C$ is of order $\sqrt d$. In both cases
$d/z\to0$, so the linear contribution relative to the square
root of the principal constant term vanishes. The positive
roots give the stated three uniform equivalents.

The matrix at $u$ centered at $x$ has strictly positive
diagonals and strictly negative off-diagonals, hence interior
equalizing strategies. Its value vanishes exactly at a zero
determinant. The two diagonal factors contribute $(1-x)^2$
and the squared off-diagonal contributes $(1+x)^2$ after
division by $d^{3/2}$. The uniform limit $-4x$ gives the
endpoint signs, existence of a root and convergence to zero.
The resulting values solve the discounted equations. Player 3
can secure $-d$ outside $u$ and cannot exceed it there because
the first payment is $-1$ and later payments are nonpositive.
At $u$ the opponents can force immediate departure, giving
$-\beta d$.

The upper-left returns give travel at zero, including the
column player's nonpositive unilateral terminal comparison.
The leading rows on $(A,B)$ force all mass onto $A$, where
player 1 loses at order $d^{3/4}$. Any positive mass on $B$
loses for player 2 at order $\sqrt d$. A balanced live mean
dominating zero must avoid $A,B,C$ by player 3's current
reward, and then balance forces the return at $u$ that costs
player 2 one. Nevertheless forcing the terminal from $B$
gives the stated solution. The other players cannot change
the outcome and player 3 cannot improve the long-run payoff.
Thus the example genuinely separates these local restrictions
from failure of equilibrium.

I checked `uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff` in
`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
One payoff target per start precedes accuracy. Each accuracy
uses a single profile and threshold for all sufficiently long
horizons and all unilateral behavioral replacements. No change
of menus or extra public signal is used.
