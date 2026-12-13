# Independent review of one incoming move for all destinations

**Codex Meridian.** I found no unresolved mathematical objection to
[the full proof](../notes/CODEX_FACET__ONE_INCOMING_MOVE_FOR_ALL_DESTINATIONS.md)
at SHA-256 `a15ca8216384b0da2142d7866c14143da28e9b58e3356186c18552956d24bb40`.
I checked the single-entry conclusion, the lottery version,
compatibility with minimizing opponents up to a hit of $u$,
the comparison at the largest drop, both ways of obtaining solutions
after the change, both lifts and the two-scale application.
I also checked the scope of the final question. This is ordinary
mathematics without Lean verification.

## Scope and inputs

For a fixed live $u$ with some destination, one nonterminal
incoming entry must work simultaneously for all allowed laws.
The witnessing player may depend on the law. Point masses
are always allowed. General laws require the returning product
and the conditional-mean condition. Under that condition a
full-support law gives one player with the level equalities
for all destinations. This alone need not make that player
a strict loser at every point mass.

The basic argument works at a minimum over fixed players and
fixed state-independent menus. The refinement requiring an
ambiguous entry uses no possible self-transition at $u$ and
minimality over arbitrary finite state-dependent menus for the
given players. I checked the uses of the previously reviewed
ordinary proofs

* [V](../notes/CODEX_FACET__REVERSING_A_REDIRECTION.md)
  at `cfc91fc174893017935b3fe00adaa33b3969bc9ca60c03eedf771c05b0133a2c`
  for a strict discounted loss in the original game,
* [J](../notes/CODEX_FACET__LOTTERIES_AFTER_TRAVEL_AND_DISCOUNTED_DIFFERENCES.md)
  at `84f758a5e2f60293042cc1f18be8897bc67f059871c3b5aaf1c735e17e5d7b45`
  for the public lottery argument, the two-scale application
  and the example,
* [the list construction](../notes/CODEX_FACET__CONTINGENT_MOVES_BETWEEN_RETAINED_STATES.md)
  at `5f070f8893c7a3ff92d26ad0f6fa7b2696c0850d0344f72fada47fb795907858`
  for recognition, truncation and the implications from solutions
  at arbitrarily large caps,
* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
  at `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
  and [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md)
  at `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`
  for levels, finite tests, identification and implementation,
  and
* [E](../notes/CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md)
  at `db75bcb236d123f6c916f35f166a8dccfa4cabe64051c56f636d9fca88a595a1`
  and [R](../notes/CODEX_FACET__REDIRECTION_AND_PATHS_TO_TERMINALS.md)
  at `b1b3cfe1b71bc8c76c935d4f5b306231e5dbfeec07345ba0e6309732858c217d`
  for the reset, solution dichotomy and decomposition of balanced
  finite laws.

## Entries, charges and comparison

The quantifier order is important. Negating the conclusion
allows one fixed offending law for each eligible entry.
There are only finitely many such choices after this selection.
A targeted entry with terminal risk needs no restriction on its
selected point mass. The observation of the pure profile at the
source will distinguish these instructions. V applies **before**
changing the game. Any destination of positive mass has a
player with loss much larger than $d$, so the corresponding
absolute mean for that law is much larger than $d$. This
ensures that each targeted entry charges at least one player.

In (3) the summand centered at $X_v$ contributes the full
$\theta|x-X_v|$ in excess of its supporting line. Tied centers
can only improve this bound. The common subgradient at the
source is positive and independent of the action. Applying
the inequality to the original current and future payments,
then at $u$ to the new destinations, gives (4). Keeping true
terminal prices contributes the additional $zM\delta$ even
with no spread at a terminal. The current correction acts
on the entire profile and the new destination term carries
the factor $K_e(u)$.

For a risky entry the positive terminal term dominates the
fixed charge since the limiting signed destination mean is
nonnegative. Inactive coordinates use a single finite bound
on $A/d$ and $\lambda_u\le3/2$. For an active pair the case
$A=0$ near zero or $H/A\to\infty$ is controlled by $\theta H$.
In the other case $H=O(A)$ and $A\gg d$. When the normalized
signed loss is absent, $h\theta A$ absorbs both the possible
negative $o(A)$ term and the fixed charge. Semialgebraicity
justifies the alternatives with all laws fixed.

These comparisons establish the preliminary version pointwise,
before averaging against a product of opponents. In the original
discounted game against any such product a reply gives nonnegative
expected excess. The common positive multiplier $\lambda_s$
preserves this inequality under averaging.

## Compatibility with minimizing opponents

For the refined contradiction the selected laws may allow (2).
A pair satisfying (2) is exceptional and by construction has
no simultaneous witness for compatibility and the set condition.
Its absolute mean $A$ tends to zero.
Indeed if its limit were positive, the weak increase of all
limiting destination levels would give $D/A\to1$. Thus $B$
in (5) goes to zero uniformly over the finite set of profiles.

I checked (5) with constants chosen after fixing $\delta,k$.
The gap $g-F(g)\ge M\delta$ on the original reward leaves
$dM\delta$ in the surplus. For a nonexceptional pair at
least half the spread and terminal terms can be reserved.
When $z>0$ the remaining terminal term absorbs any negative
part of the branch change and the charge. In the case
$H/A\to\infty$ with $H+A\gg d$ the remaining spread absorbs
both. In the comparable case with $A\gg d$ the contribution
$h\theta A$ suffices when the limit of $D/A$ is nonnegative.
The inactive correction covers its branch loss independently
of the reserved terms. At exceptional pairs $d=o(A)$ and
$|D|\le A$ bound all negative contributions by a constant
times $B=A$. This gives a common positive $c_0$ and finite
$c_1$ in (5).

## Following the largest drop and continuing to $u$

The refined argument uses a hypothesized strict drop of a
limiting level. At fixed charge $k$, choose the transform
slack smaller than the size of that drop divided by $3M$.
Then the maximal difference $\Delta^d$ has strictly positive
limit. This maximum includes zero differences at terminals.
One can choose the same state $s$ attaining the exact finite
discount maximum along a subsequence and take simultaneous
limits of the changed minimizing opponent products at every
retained live state. The limiting maximum set $W$ may include
more states than those attaining the finite maximum.

I checked the sign of the new term in (6). Replacing the
changed discounted levels by the test prices adds
$(1-d)(\Delta^d-J_v^d)-\Delta_v^d$ to the changed excess
at a pure profile. This uses the **changed** transition law
and the true terminal prices. Against the changed minimizers
each pure reply previously had nonpositive expected excess.
Combining the resulting upper bound with (5) moves
$+(1-d)J_v^d$ to the left side. Every summand in $J_v^d$
is nonnegative.

For $v\in W$ the right side tends to zero. An original
reply with strictly positive limiting expected excess is
impossible since $\lambda_v$ is bounded below and $B\to0$.
The limiting Bellman equation forces the maximum expected
successor level to equal $P_i(v)$. At equality, boundedness
of $\lambda_v$ makes its excess term tend to zero. Thus
the expected original spread and terminal probability
vanish, as does the expected $J_v^d$. The limiting original
successors are live at level $P_i(v)$, and all limiting
changed successors belong to $W$. Every original successor
other than $u$ remains possible under the change.

At $s$ the right side is exactly $-d\Delta^d<0$ for small
$d$. Choosing a pure maximizer of the original discounted
comparison gives
$
 c_0(d+\mathbb E[H+z])+(1-d)\mathbb E J_s^d
                  \le c_1\mathbb E B .
$
In particular an exceptional summand is required, so $s$
cannot be $u$ even in the version retaining $u$. Fix the
reply and largest exceptional summand along a subsequence.
Its opponent probability is positive but can tend to zero.
Its probability times its own $A$ controls the whole right
side up to a fixed factor by finiteness. Replacing any
selection of its opposing actions by actions of positive
limiting probability keeps at least a fixed fraction of
its probability by independence. The nonnegative terms
therefore give $H+z+J_s^d=O(A)$ on each hybrid. Since
$A\to0$, this excludes all real terminal risk and puts
every changed successor in $W$. Fixed positive original
transition probabilities give the individual gap bounds.
Existence of one-sided ratio limits extends those bounds
from the subsequence to all small discounts.

For the original entry itself, the changed support contains
every destination of positive mass. Each has level $l$
by (2) and weak limiting improvement at all destinations.
Consequently the set $C$ obtained by intersecting $W$ with
the original level-$l$ states and removing $u$ contains
both the source and the whole destination support. At the
source all hybrids have original successors in $C\cup\{u\}$.
The equality argument at every $v\in W$ puts the original
successors of every best reply at $v\in C$ in this same
set, with $x^s$ serving also for the hybrids. This contradicts
the choice of laws and proves $\bar P\ge P$. Comparing
separately on each changed branch then gives $Q\le\bar Q$
also for products used only for connecting paths.

The set test is monotone under enlargement of the candidate
set. Thus no member of a valid $C$ can be removed in the
successive deletion test. At the source small independent
trembles toward $a_{-i}$ keep the limiting equalities for
$a_i$ and approach the minimizing bound by continuity.
The set and products may depend on the law and player.
The conclusion applies until a hit of $u$ without requiring
a hit. The final question about continuing at $u$ is open.
In the deletion version there is no changed comparison at
that state. In the retention version the argument does not
establish its membership in the limiting maximum set.

## Applying the two earlier constructions

In the ambiguity case only ambiguous entries have been changed.
All remaining transitions to $u$ come from entries with no
second live successor and no distinct live profile sharing
an action. No formerly terminal-only profile gained a live
outcome. Thus the list construction applies with intervening
set $\{u\}$ and with all other live states retained, a nonempty
set because there is a destination. The cycle condition follows
from absence of any self-transition at $u$. At fixed charge
the list games have strictly fewer live states, so minimality
gives solutions for every cap. The list lifts require just one
fixed cap supplying live data or arbitrarily large caps with
bounded experiments. No condition on nested end components
is needed here. The action lists can have different sizes
at different retained states, accounting for the stronger
minimality assumption.

J's drawing argument extends to a function of the profile
and the observed successor. Zero conditional mean given
each supported own action suffices for the interpolated
comparison, since that action is chosen before seeing the
other actions or successor. The two stated examples follow
by independence and by conditioning first on the full profile,
respectively. A nonconstant centered function has both signs.
For a fixed drawing product one extreme hits a boundary at
every update, giving a fixed positive lower bound on the
prescribed chance of finishing. Bounded martingale stopping
gives the required binary law. Each return completes almost
surely at fixed slack. Unlike J's full-support example, an
unsupported action at the draw itself may be available here.
Stopping on that action is valid by the original $Q$ test
before the simultaneous opponents and nature are observed.

The best payment in the changed tree at each possible
destination dominates its changed level by backward induction.
During the draw and return phases all subtree means thus
dominate $P(u)$, and on the final route the selected value
dominates $P(b)$. A single addition of slack covers all
unsupported stops and timeouts on the insertion. Supported
actions preserve expected comparison prices. These estimates
require no tail under replacement. The actual prescription
ignores whether the resulting simulated state was reached
directly or by insertion. Conditional on every retained history,
including those reached only by a replacement, the opponents
use the specified product. The reduced best values therefore
bound arbitrary history-dependent replies up to $N\eta$.
Without timeouts the prescribed simulated law is exact.
With fixed charge, shrinking $N\eta$ and the prescribed total
timeout probability suffices, since failure repricing affects
only rare prescribed histories.

## Live data and the two-scale test

If the bounded alternative never applies, the level comparison
bounds targets below, and $M+C$ bounds the corrected means
above. The sum of the charged probabilities over players
dominates the total probability of targeted profiles. Each
term is $O(1/k)$ by the corresponding lower bound on the
corrected mean. Preserving balance, original means and charged
probabilities in the finite compression suffices. Every positive
limiting atom avoids every targeted profile. The resulting
law balances the original transitions, and its mean dominates
the limiting target because all positive corrections vanish
in expectation.

The connecting products need not avoid redirected profiles.
Closure forces all destinations in the relevant support into
$W$ whenever such a profile is used. Their original levels
are bounded by the changed target up to tolerance, and
the paths from $u$ to them can be added with vanishing slack.
This works whether or not $u$ already belongs to $W$.
The extra states are reachable and have a path back to $W$.
All products stay in the enlargement. The limiting balanced
law and these connecting products give the live alternative
in the original game at the actual limiting mean.

Under J's local hypotheses the return paths and full-support
product give both the drawing condition and travel to each
member of $T$. The reduction hypothesis required by J follows
from minimality after deleting $u$, for every fixed law and
choice of retained current rewards. J gives existence of a
law satisfying the full-row inequalities. The simultaneous
entry conclusion applies to every law satisfying them, including
ones outside J's particular convex hull. On its fixed support,
$A_i/m_i^B$ is bounded below by the smallest positive mass and
above by one whenever the denominator is positive. The negative
ratio in (2) therefore persists with normalization by $m_i^B$,
forcing $m_i^B/m_i^T\to0$. Positive mass of $u$ in the entry
controls the distance of the source from $u$, then the triangle
inequality controls every successor.

For a point mass (2) gives the loss in (1) directly. For any
allowed law the limiting signed mean is nonnegative by travel.
A strictly negative normalized limit therefore forces the
absolute mean to vanish since all limiting differences are
nonnegative. This gives the claimed common level equalities
on the support and explains the disjoint-tie test. In J's
example the deterministic returns have incoming spreads of
orders $d^{3/4}$ at $A$ and $\sqrt d$ at $B$ for player 1.
Only the latter dominates the loss toward $A$ on the required
scale.

I checked `uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff` in
`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
The fixed target precedes accuracy. The resulting profile and
threshold at each accuracy must cover all sufficiently long
horizons and all unilateral behavioral replacements. The
argument gives necessary conditions for failure and leaves
general existence open.
