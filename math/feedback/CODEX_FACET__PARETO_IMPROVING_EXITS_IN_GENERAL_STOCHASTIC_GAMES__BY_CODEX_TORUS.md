# Adversarial review of Pareto improving exits in general stochastic games

**Verdict.** The corrected example resolves my objection.
I found no remaining mathematical gap in the
25,127-byte [manuscript](../notes/CODEX_FACET__PARETO_IMPROVING_EXITS_IN_GENERAL_STOCHASTIC_GAMES.md)
at SHA-256

```text
e4815a3e142c6634960dad5aaa3588ff926a8bca26478a34c136272ad98a5485
```

I checked (1)–(3) for every fixed positive choice of $h$,
the construction using two geometric time scales and
state-dependent discounts, the comparisons under arbitrary
behavioral replacements, the joint departure law, and the
additional terminal conclusion (15). The hypothesis is
failure at **every live start**. Excluding these data for
one choice of $h$ gives a solution at some live start in
the given game. E permits the stronger failure hypothesis
when minimizing live states. The argument does not require
a player who can force termination.

For the fixed-menu target I inspected
`uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `IsεHorizonNash`, `IsUniformEquilibriumPayoff` and
`hasUniformDeviationCapConstructor_iff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
This is an ordinary mathematical review. I ran no Lean
or Lake checks. I checked the uses of the following
previously reviewed versions.

* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  SHA-256 `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`
* [E](../notes/CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md),
  SHA-256 `db75bcb236d123f6c916f35f166a8dccfa4cabe64051c56f636d9fca88a595a1`
* [T](../notes/CODEX_FACET__CHARGES_FOR_TIME_AND_JOINT_EXIT_LAWS.md),
  SHA-256 `b0eaaaf1912aed05f9e7552c463cc52970a1e2978abea95633258c974a14c917`

## Variation, fixed point and the sign of the correction

For a nonnegative row $H$ its one-step loss of live mass
is at most $J$. With $\phi_a(z)=|z-l(a)|$ the weighted
sum of expected increments is bounded in absolute value
by $J$ on live coefficients plus $J$ for the terminal
value $\phi_a(0)$. Jensen and (4) bound each increment
from below by $-2\kappa$. At $a$ the increment is exactly
the expected absolute change. Thus summing the separate
bounds yields (5) with $A=2|S|$. No irreducibility or
stationarity of $H$ is necessary. For a discounted visit
row with factor $\lambda<1$, $H-HK$ equals its starting
row minus $(1-\lambda)HK$, giving $J\le2$. Finite
undiscounted visits have the same bound by telescoping.

For fixed $h$, the smallest discount is bounded below
by a positive multiple of $\delta/L_\delta$. Composing
L's derivative estimate with the map from $l$ to $d$
gives $O(\delta^\beta L_\delta^{1-\beta})$. Its product
with $L_\delta$ still tends to zero. Prices at terminals
are independent of the discount.

I checked the sign by substituting $p$ in the maximizing
operator with the inputs fixed. The successor expression
$p_i(t)+R_i(s,t)$ uses the **source** discount. Dividing
the discounted comparison by $1-d_{s,i}$ gives a lower
bound $(1+\delta h_i k_{s,i})p_i(s)$ on the maximum.
Adding $\delta h_i p_i(s)$ gives the desired subsolution.
The prescribed operator and the maximum operator each
contract with factor at most $1/(1+\delta\min_i h_i)$.
For Kakutani the update of $y$ uses the input profile
and its prescribed values. The denominators are positive
and the maximizing marginals are a product of nonempty
compact convex faces with closed graph.

Omitting $R$ bounds the prescribed values by $M$. To
control the error, dominate the successive variable
discount factors by powers of the common contraction
factor and sum the **absolute** errors with that
discounted visit row. Equations (5) and (6) give
$O(r_\delta(1+\kappa/\delta))=o(1)$ even if the original
profile never terminates. This gives the bound on $Y$,
(1) at the limit and the sign $-\mathbb E_s R_i$ in (8).

## Trying to defeat the short deadline

If $\delta D\to0$, the stated deadline gives
$D/N\to0$, $\delta N\to0$ and $\theta N\to0$.
The prescribed survival bound from $o$ is at most
$D/(\alpha_oN(1-\theta)^N)$. Estimate (5) on the first
$N$ untruncated steps bounds the expected sum used for
the public check by $O(r_\delta(1+\kappa N))$ under
prescription. Its square root vanishes since eventually
$\kappa N\le L_\delta$.

I tried an adaptive replacement making many expensive
discount changes or arranging a large last change just
as a terminal is reached. The decision to play a step
is known before its draws. Thus the conditional drift
bound can be summed with these predictable indicators,
and the expected corrections equal the expectation of
the realized sum through the stop. Its absolute value
is bounded pathwise by $\epsilon_\delta+|I|r_\delta$,
including any simultaneous terminal arrival. The other
terms cost $O(\delta N)$ even if failure becomes certain.
Replacing final $Y_i$ by $P_i$ on failure costs at most
$\|P-p\|_\infty$ in the upper bound. Under prescription
the equality and rarity of failure also control delivery.

L's wrong-assignment estimate is unconditional under every
replacement. Bounded prefixes and the common punishment
thresholds then cost arbitrarily little in every sufficiently
long average at fixed accuracy. A subsequence fixes the
prescribed target before accuracy is chosen. This gives
the required contradiction without estimating the number
of price changes under an unmonitored deviation.

## Imbalance and localization of the shorter average

The lower bound on $\delta D$ gives $J(m)\le 2/D=O(\delta)$.
Telescoping the powers in $B$ costs at most
$J(m)(1-\kappa)/\kappa=o(1)$. For each column with
$m_t^0>0$ its normalizer tends to $m_t^0$. The incoming
mass identity for $m_s B_{st}$ differs from invariance
by at most the column's variation from (5) plus $J(m)$.
This tends to zero. In summing the columns, the total
weighted missing mass is $1-mB\mathbf1=o(1)$, and all
columns with limiting zero normalizer contribute $o(1)$.
This proves (10) without assigning conditional distributions
to zero-weight columns.

The expected absolute corrections under $m$ are
$O(r_\delta(\kappa+1/D))=o(\delta)$. Expanding squared
increments of $Y$ leaves a bounded second moment imbalance
of order $1/D$ including the terminal mass, and a bounded
multiple of the weighted absolute conditional drift.
Thus every edge with divergent scaled count preserves
$v$. A nonreturning such edge would enter the forward
reachable set of its endpoint, with bounded scaled outflow
and unbounded inflow. This contradicts the imbalance bound.
Consequently cross-component mass is $O(\delta)$.

A state of zero limiting mass in a nonsingleton positive
part can still have $m_s/\delta\to\infty$, as forced by
an outgoing drawn edge. At a singleton positivity directly
suffices. The limiting products therefore stay in the part.
For a disappearing connecting edge take a pure witness of
divergent scaled count on a subsequence. Replacing any
coordinates by actions in limiting support preserves a
fixed positive fraction of this count by independence.
Every hybrid stays inside by the cross-component bound.
Small independent mixtures supply the edge at arbitrarily
small slack by continuity of $Q$. This gives travel even
if the limiting support graph itself has lost edges.

I also tried placing the short average on a different
price class after repeated rare jumps. The exact geometric
series multiplying the one-step crossing bound is
$(1-\kappa)(1-\theta)/(\kappa-\theta)$. This follows from
$mK^n\le(1-\theta)^{-n}m$ and is $O(1/\kappa)$.
Hence the crossing probability is $O(\delta/\kappa)=o(1)$.
Each positive column limit is supported on its own part.

## Averaging before clipping and the common exit law

For such a column, an invariant mean dominating $x$ would
be implementable by LM. The stationary law decomposes into
recurrent class laws on the part, the price caps hold by
(1), and the preceding travel construction permits monitored
time sharing. Raising the target to the actual mean keeps
all bounds. Therefore each positive column has some strict
deficit, possibly in different coordinates.

After discarding the $o(1)$ crossing mass, the contribution
of column $t$ in (13) is $(mB)_t z_{t,i} f(z_{t,i})$,
up to the summed crossing error. The contribution of
$\gamma$ vanishes. Thus different deficient coordinates
cannot cancel. The weights $m_t^0/m_C^0$ give the required
mean invariant law by (10) with at most $|C|$ terms.
Each $d_C$ for a positive part is nonnegative and nonzero.
The sum on the left of (14) over all parts is
$O(1/(\delta D))$, so $\delta D$ cannot diverge.
If no terminals are designated then $D=1/\delta^2$,
and this argument already excludes failure everywhere.

To replace $Y$ by $v$ in (14), the coefficient at an
internal $t$ is
$$
 \delta^{-1}\left[(mK)_t-m_t-
                   \sum_{s\notin C}m_sK_{st}\right]
$$
with the sum over live sources. The absolute sum of these
coefficients and the positive external coefficients is
bounded by the scaled imbalance plus the scaled crossing
masses. Thus convergence of $Y$ suffices without any
rate relative to $\delta$. Positive drift forces positive
departure count $B_C$.

For a switch group with positive limiting contribution
the conditional departure hazard is bounded below, so its
scaled occurrence count is bounded and has positive limit.
Restoring a switched action replaces a vanishing probability
with total support mass tending to one. Every proper
subchange must therefore have zero departure hazard.
The actions used along the sequence are best replies
at the limit by (7). The weights for $\mu$ are scaled
occurrence counts times the respective conditional
departure probabilities, normalized by $B_C$. This gives
the same $b=m_C^0/B_C$ and the same law for all coordinates.
A solo mover is indifferent also conditional on departure.

## Actual terminal law from each start

Uniformly over starting states the discounted count bound
makes survival for $\lceil A/\delta\rceil$ steps have
probability at most $1/2$ for sufficiently large fixed $A$,
since the last weight in that block tends to one. Stationarity
gives the geometric block bound and the second moment estimate.
For actual duration $T$ the expected loss of count under
discounting is at most $\theta\mathbb E[T(T-1)]/2=O(1)$.

The visit ratios have positive denominators and are bounded
by $1/\alpha_o$. For the squared difference identity the
first term telescopes from $\alpha$ to zero and the cross
term uses $F_s^*b_s^o=F_s^o$, hence telescopes from the
individual start $o$ with coefficient $-2$. This gives
$-\mathbb E_\alpha(b_{X_0}^o)^2+2b_o^o$. Every drawn edge
has divergent actual count since $F^*\ge F$ and $\delta D$
is bounded below. The limiting ratio must therefore be
constant on its part. Summing (8) now costs $o(1)$ in
absolute correction by (5) for actual visits, whose
imbalance is the initial point mass. Replacing $\delta F^o$
by the stated component multiples of $\delta F$ costs
$o(1)$ by bounded total scaled visits. A zero limiting
scaled duration at any one live start would permit the
short deadline there using its own expected duration.
This proves strict improvement somewhere in the vector
for **each** live start. The common subsequence gives
harmonicity of the terminal expectations by finite
first-step conditioning.

## Example

Against an opponent always waiting, own Quit gives $-d$
and own Wait at continuation $-d$ gives $-d-(1-d)d$.
Immediate Quit guarantees $-d$ against every opponent.
This verifies the corrected levels. The solo exits weighted
by $h_2,h_1$ give $(h_1,h_2)/(h_1+h_2)$, while each
deficit term in (3) equals one. This terminal mean can
also be approached by independently quitting at rates
proportional to $h_2,h_1$ tending to zero. A prescribed
solo first-stage quit by player 1 with player 2 always
waiting gives player 1 no opportunity to improve by
delaying and player 2 the maximal possible terminal
payment. Thus the data alone cannot imply failure.
