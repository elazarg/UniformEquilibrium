# Independent review of Pareto improving exits in general stochastic games

**Codex Meridian.** I found no unresolved mathematical objection to
[the ordinary proof](../notes/CODEX_FACET__PARETO_IMPROVING_EXITS_IN_GENERAL_STOCHASTIC_GAMES.md)
at SHA-256 `e4815a3e142c6634960dad5aaa3588ff926a8bca26478a34c136272ad98a5485`.
I checked the full theorem, the two geometric scales, the fixed
point and bounds, the stopping rule under arbitrary replacements,
the invariant distributions, travel and departure law, the
additional assertion (15) from every live start and the example.

## Scope and inputs

The hypothesis is absence of a solution at **every live start**.
This holds in a hypothetical smallest failure by the terminal
replacement and reset argument of
[E](../notes/CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md)
at `db75bcb236d123f6c916f35f166a8dccfa4cabe64051c56f636d9fca88a595a1`.
In a given game, excluding the necessary configuration for one
positive weight vector implies a solution at some live start.
Prices, products and laws may depend on the weights. There is
no sign, trap, connectivity or nesting hypothesis. This is a
necessary condition for failure, leaving general existence open.

I checked the use of the previously reviewed ordinary arguments

* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md)
  at `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
  for levels, the derivative estimate, identification and uniform
  punishment,
* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md)
  at `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`
  for implementation by monitored blocks and travel, and
* [T](../notes/CODEX_FACET__CHARGES_FOR_TIME_AND_JOINT_EXIT_LAWS.md)
  at `b0eaaaf1912aed05f9e7552c463cc52970a1e2978abea95633258c974a14c917`
  for the prior counting method. The new proof establishes its
  own bounds on the visit counts without using T's forcing player.

## Variation, fixed point and prices

For $l=By$ the row sums of $B$ are at most one, and
$Kl-l=\kappa(l-y)/(1-\kappa)$. With zero terminal extension
this proves (4). For a fixed live $a$, the expected increment
of $|l-l(a)|$ is bounded below by $-2\kappa$ by convexity,
and at $a$ it equals the expected absolute change of $l$.
After summing with weights $H$, the live coefficients have
absolute sum $J$ and the terminal mass is at most $J$.
Thus the contribution at $a$ is bounded by $2J+2\kappa H\mathbf1$.
The sum over the finitely many $a$ proves (5). This controls
absolute increments even for very long sojourns. For a discounted
visit row at rate $\xi$ from a probability row, $J\le2$ follows
from its defining equation and total mass at most $1/\xi$.
Truncating undiscounted visits at a fixed time gives the same
bound by telescoping.

Across all players and states the local discount lies between
positive constants times $\delta/L_\delta$ and $\delta$, with
derivative in $l$ bounded by a constant times $\delta$. L's
uniform small-discount derivative bound therefore gives (6).
In particular $r_\delta L_\delta\to0$, including on a terminal
successor where the correction is zero.

At fixed $\delta$, prescribing the input marginals gives a value
recursion contracting by at most $1/(1+\delta\min_i h_i)$.
The resulting $Y$ depends continuously on the inputs. Positive
$F_t B_{tt}$ bounds each denominator away from zero for this
$\delta$. The marginal updates maximize linear functions with
the input continuation data held fixed, and the cube update is
continuous. This gives Kakutani's closed graph and nonempty
compact convex values. In particular the dependence of $K,B,F$
on the input products does not require convexity of their
dependence on a player's actions.

In the maximizing operator, substituting $p$ replaces $p_i(t)+R_i$
by $P_i^{d_{s,i}}(t)$. Dividing the original discounted Bellman
bound by $1-d_{s,i}$ gives the factor $1+\delta h_i k_{s,i}$
on $p_i(s)$. Adding $\delta h_i p_i(s)$ verifies the subsolution,
so $Y\ge p$. With actual marginals and no correction, convex
averaging bounds the comparison values by $M$. Each positive
weight on a correction in the recursion is bounded by the
corresponding constant geometric discount weight with rate
of order $\delta$. Applying (5) to this dominating visit row
costs $O(r_\delta(1+\kappa/\delta))=o(1)$ in total. Thus $Y$
has the required uniform bounds. Passing to limits gives (1).
Subtracting the current value in the recursion gives (8) with
the negative sign on the expected correction and the upper-bound
direction for unilateral moves.

## Short duration and full deviations

If $\delta D\to0$, the chosen deadline satisfies $\delta N\to0$,
$D/N\to0$ and $\theta N\to0$. The positive weight of each
start in $\alpha$ then bounds its survival probability through
the deadline by a vanishing quantity. For the first $N$ visits
the expected cumulative correction majorant is bounded by a
constant times $r_\delta(1+\kappa N)$ under prescription by (5).
Since $N\le1/\delta$ eventually, the square-root threshold goes
to zero and Markov's inequality makes the additional stop rare.

The correction bound applies pathwise through the triggering
transition with overshoot at most $|I|r_\delta$. Each decision
whether to play the next stage is determined by the past.
Consequently summing the conditional version of (8) replaces
the expected corrections by the expectation of their realized
stopped sum even for a replacement using the whole public history.
The remaining terms cost $O(\delta N)$. The possible excess of
the failure payment over $Y$ costs $o(1)$ once at the stop by
$Y\ge p$ and $p\to P$. The comparison under prescribed play
is an equality up to vanishing error since failure is rare.

This gives bounded experiments without any required tail under
deviation. L's unconditional probability of wrong assignment is
at most $2(|I|-1)$ times the square root of prescribed failure
probability for every replacement. Correct punishment at the
observed successor gives the cap at its level up to the chosen
accuracy. The bounded prefix and short tails have vanishing
weight in sufficiently long averages. Thus $\liminf\delta D>0$.
The same argument works from a single start if the scaled
undiscounted expected duration there tends to zero.

## Invariant distributions and the two scales

Since $1/D=O(\delta)$, telescoping $m-mK^n$ and averaging over
the geometric powers defining $B$ gives the second inequality
of (9). Here $\kappa D$ diverges. For each $t$ with $m_t^0>0$,
the column normalizer $(mB)_t$ tends to $m_t^0$. Applying (5)
to the column $B_{\cdot t}$ with weights $m$ shows that
replacing $B_{st}$ by $B_{at}$ on transitions into $a$ costs
$O(\kappa+1/D)$. The remaining discrepancy is bounded by
$\|mK-m\|_1$. This proves invariance after normalization.
Columns with $m_t^0=0$ have vanishing joint mass. Missing
row mass is nonnegative and has vanishing $m$-weighted sum
by (9), so the weighted column limits have barycenter $m^0$
as in (10).

The total correction in (11) is $o(\delta)$ because
$r_\delta\kappa/\delta=r_\delta L_\delta\to0$.
The absolute conditional mean drifts therefore sum to
$O(\delta)$ with weights $m$. Expanding squares gives the
same order for expected squared increments of $Y$, using
the $O(1/D)$ imbalance and the terminal mass bound for
the difference of second moments. These estimates precede
any use of an upper bound on $\delta D$.

After division of the transition counts by $\delta$, imbalance
on every cut stays bounded. If a divergent edge had no return
path of divergent edges, the set reachable from its destination
by those edges would have divergent inflow and bounded outflow.
Terminal counts are bounded at this scale. Hence all cross-part
counts are bounded and every drawn edge preserves the limiting
vector by the squared-increment estimate.

In a positive-mass part every vertex has $m_s/\delta\to\infty$,
including an isolated positive singleton. All positive limiting
successor probabilities stay in the part. For a drawn edge a
pure profile witnesses diverging counts on a subsequence. Every
hybrid with limiting support actions has at least a fixed positive
fraction of that count by independence. All hybrids thus stay.
Independently perturbing the limiting product toward this profile
activates the edge while preserving sure stay. Since $P\le v$
and the limiting product is Nash for $v(t)$, $Q\le x$ there
and continuity supplies the required travel slack.

I checked whether a column could mix classes on opposite sides
of a finite scaled flow. The row inequality
$mK^n\le(1-\theta)^{-n}m$ follows by iteration from the visit
equation. Each step's original crossing mass is $O(\delta)$.
Summing up to the geometric observation gives an upper bound
of order $\delta/(\kappa-\theta)=o(1)$. Thus $\pi^t$ is supported
in its own part. The limiting stationary products and travel
satisfy LM's hypotheses there if any such invariant mean dominates
$x$. Decomposing that invariant law into closed class laws and
using the actual mean as target would solve a live start. Therefore
each positive column has some strict deficiency, possibly in
different coordinates.

## Charges and one conditional exit law

In (13) the $\gamma$ contribution vanishes. Interchanging sums
for $By_i$ gives the column weight times its conditional mean
shortfall times the clipped shortfall. Cross-part terms and
zero-mass columns disappear by the preceding estimates and uniform
boundedness. The result is nonnegative coordinatewise and strictly
positive in some coordinate of every positive-mass part by (12).
There are at most $|C|$ contributing normalized columns. Together
with $v\ge P$ this proves the stated characterization of strict
coordinates. It also gives (14), with the correct factor $m_C^0$
because the mixture inside $C$ is normalized by that mass.

On a sequence with $\delta D\to\infty$ the total scaled signed
drift tends to zero by (9). Zero-mass parts contribute zero by
(8) and (11). The remaining contributions are nonnegative nonzero
vectors and cannot cancel, proving the upper bound on $\delta D$.
Thus one may pass to a finite positive limit.

For a positive part the scaled incoming and outgoing cross-part
coefficients are bounded. In the signed drift restricted to that
part the internal coefficients after collecting terms are bounded
in absolute sum by the scaled imbalance and incoming counts.
This permits replacing $Y$ by $v$ at cost $o(1)$ even if the
uncancelled internal counts diverge. Only departures now contribute.
Their limiting total $B_C$ is positive by (14). Normalizing the
actual departures gives the same law for every coordinate and
$b=m_C^0/B_C$.

In a departing group the remaining action marginals conditioned
on their limiting supports converge to those limiting marginals.
The conditional hazard is bounded below, hence its scaled group
count is bounded. A group with positive limiting count uses each
specified switched action with positive probability eventually.
Optimality at (7) then implies limiting best replies. Restoring any
nonempty set of switched coordinates to their limiting supports
multiplies the group count by diverging factors. Thus a departing
proper subchange is impossible. The empty switch stays. Each
contributing weight uses the group count times its conditional
departure probability, giving precisely the mixture of conditional
successor laws in (2)–(3). Indifference of a solo mover follows
by separating survival at the constant price from departure.

## Terminal payments from every start and example

The geometric visit count from any start is at most $D/\alpha_s$.
With a sufficiently large fixed block constant, survival through
a block of order $1/\delta$ would contribute at least the block
length times a factor tending to one. This gives the uniform
half-probability bound, and stationarity gives the first and
second moment estimates. The total difference between the
actual and discounted visit rows is at most $\theta$ times a
constant times the second moment, hence $O(1)$.

For a fixed live start $o$ the ratio $F_s^o/F_s^*$ is defined
because $\alpha_s>0$ and is bounded by $1/\alpha_o$. The two
telescoping terms in the squared-increment identity give
$-\sum_s\alpha_s(b_s^o)^2$ and $2b_o^o$ with zero terminal
extension. Each drawn edge has divergent actual count because
$\delta D$ has positive limit. Thus each limiting ratio is constant
on that part. The absolute correction sum is $o(1)$ under actual
visits by (5)–(6). Replacing $\delta F_s^o$ by
$\delta\beta_C^o F_s$ costs $o(1)$ in total variation by the
ratio limits and visit estimates. This proves the displayed
formula for $u(o)-v(o)$. Its nonnegative coefficients cannot
all vanish by the single-start deadline argument. Hence there
is strict improvement somewhere in the vector at **each** live
start. A common subsequence works for all starts, and the actual
terminal expectations give the hull and harmonicity conditions.
This requires no equilibrium claim for the terminal objective.

In the example immediate quitting secures $-d$ and perpetual
opposing Wait caps the discounted value at $-d$. Thus both
limiting levels are zero. The two solo exits are tied for their
movers at all Wait, and the stationary mean is $(-1,-1)$.
Weights $h_2/(h_1+h_2)$ and $h_1/(h_1+h_2)$ on the respective
exits give the vector $(h_1,h_2)/(h_1+h_2)$, as required. That
vector can also be obtained as a limit of terminal means by
independent quit probabilities proportional to $h_2,h_1$
tending to zero. Prescribing player 1 to quit and player 2 to
wait gives a solution despite these conditions.

I checked `uniformDeviationCapConstructorConjecture` in
`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`
and `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff` in
`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`.
Targets are fixed before accuracy, with one profile and threshold
per accuracy covering all sufficiently long horizons and all
unilateral behavioral replacements. Neither the initial averaging
row nor the geometric observations call for a public lottery.
This review involves no Lean verification or menu padding.
