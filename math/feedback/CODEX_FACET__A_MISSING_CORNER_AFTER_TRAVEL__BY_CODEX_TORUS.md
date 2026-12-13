# Adversarial review of a missing corner after travel

**Verdict.** I found no unresolved mathematical objection to the
27,484-byte [manuscript](../notes/CODEX_FACET__A_MISSING_CORNER_AFTER_TRAVEL.md)
at SHA-256

```text
130b3277a77b0ba308a4a09f5c935e794990ef696adea7bf026ed7bc05c5cb7e
```

I checked the four simultaneous conclusions for **a single
component** reached from $b$ for some player with $u\succ_i b$.
The hypotheses concern a game minimal in the number of live
states among failures, and a given pair with travel at $P(b)$.
The internal path tests only $i$'s levels. The final product
and return paths have the stronger vector guarantees. The
example verifies the local obstruction in a solvable game.
No existence or failure claim for general games follows
from the example.

I inspected `uniformDeviationCapConstructorConjecture`
(`UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean`)
via `hasUniformDeviationCapConstructor_iff` and
`IsUniformEquilibriumPayoff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
The target is fixed before accuracy. At that accuracy one
profile and one threshold work simultaneously for every longer
horizon and every behavioral replacement. This is an ordinary
mathematical review. I ran no Lean or Lake checks.

I checked the use of the following previously reviewed versions.

* [L](../notes/CODEX_FACET__LIVE_PAYOFFS_AND_EXITS_AT_PUNISHMENT_LEVELS.md),
  SHA-256 `2b452c1dcdeafebf2261136b6af4992079326a116bdbae9e002070c0f8c9cfea`
* [LM](../notes/CODEX_FACET__LONG_RUN_MEANS_AND_LIVE_CONTINUATIONS.md),
  SHA-256 `7274d139ec73eb220999c597f6b40a581aa0a5947b00f64416cdfb92741866a0`
* [E](../notes/CODEX_FACET__ELIMINATING_STATES_WITH_OBSERVABLE_DEVIATIONS.md),
  SHA-256 `db75bcb236d123f6c916f35f166a8dccfa4cabe64051c56f636d9fca88a595a1`
* [R](../notes/CODEX_FACET__REDIRECTION_AND_PATHS_TO_TERMINALS.md),
  SHA-256 `b1b3cfe1b71bc8c76c935d4f5b306231e5dbfeec07345ba0e6309732858c217d`
* [V](../notes/CODEX_FACET__REVERSING_A_REDIRECTION.md),
  SHA-256 `cfc91fc174893017935b3fe00adaa33b3969bc9ca60c03eedf771c05b0133a2c`

## The two small parameters

At an exterior entry the absolute error of the limiting
successor difference is at most $2\|P_i^e-P_i\|_\infty$.
Dividing by the least positive hazard gives a valid uniform
$\rho_e$ for (1), taking zero if no such entries exist.
The internal expression is exact after division by $1-e$.
Both $k_e\max|f_e|$ and $k_e\max|f_e^*|$ vanish.

Negating (2) gives bad inner sequences at arbitrarily small
outer $e$. At fixed $e$, every reply at the limiting opponent
product has $A+ch\le0$. A reply attaining $A\ge0$ must then
have zero hazard on its entire support. The Cartesian product
of the internal replies and the opponents' supports is connected.
Its component can be fixed along a subsequence of outer indices
even if some marginal probabilities tend to zero with $e$.

I tested the following ways a bad reply comparison might persist.

* On a corrected component or one with only $+\infty$
  differences, a reply with $A\ge0$ at the varying product
  can be fixed along an inner subsequence. Its limiting
  support has $f_e^*\ge l$. Continuity at fixed $e$ and
  the strict $\eta$ allowance suffice.
* With no $+\infty$ difference, take $e'=k/(1+k)$.
  The reply from (1) at $e'$ is internal in the limit.
  On $C$, finite limits give the upper comparison of
  $f_{e'}$ to $f_e$ by convergence and $-\infty$ limits
  give it after fixing $e$. I tried putting a much larger
  value on another disconnected internal component.
  Restoring each opponent to a fixed action of positive
  limiting mass produces a path to $C$ through an exterior
  profile. Along this path the probability is bounded below
  by a positive multiple of the original probability at
  fixed $e$. Thus total outside mass is $O_e(h)$.
  Multiplication by $k$ makes its error $o(1)h$, absorbed
  by $c-\rho_{e'}$. The remaining error is at most
  $k(\eta/4+|P_i^{e'}(s)-l|)$, less than $k\eta$.
* With no harmful neighbor, all replies have zero hazard
  on the limiting support. For the fixed reply from (1)
  there, a negative-$A$ opponent profile must require at
  least one additional zero-limit coordinate after the
  first exterior profile on the restoration path read
  backwards. The latter profile earns strictly positive
  $A+ch$ even at $A=0$. The probability ratio tends to
  zero wherever the negative profile occurs, by the
  product law. Summing over finitely many profiles permits
  repeated use of the same positive profile.
* In the remaining rectangular case every single outside
  action is exterior against inside coordinates by adjacency.
  Independence gives probability at least $v^k(1-v^k)$
  of exactly one outside opponent, yielding
  $B\le 2F_e/(c\kappa)$. Drifts of the inside marginals
  need no rate of convergence for (3), since the inside
  contributions to $A,h$ vanish identically. Double changes
  are $O_e(k^2)$ at fixed $e$. At the outer scale the
  reconstructed product is feasible since $k_eB\to0$.
  An outside reply loses at least $c\kappa$ in $A$ before
  perturbation. For inside replies the error relative to
  $k_e B$ is $O(k_eB+k_eF_e)$ when $B>0$, uniformly
  tending to zero. At $B=0$ the error vanishes exactly.
  This covers both very small and unbounded $B$.
  The negative $-\eta k_e$ remains after absorbing the
  errors, contradicting (1).

These cases exhaust the possibilities. In particular the
argument needs no common positive lower bound on the limiting
support probabilities as the outer parameter varies.

## Redirection and the transformed levels

For $F$ in the proof the surplus over its tangent at $l$ is
$\tau(y-l)^2$. A terminal at price $l$ still has at least
$\tau M^2$ additional surplus because its real payment is
retained. Thus (7) can be made strict even for lotteries of
mean $l$ by choosing $c$ using the finite set of pure entries.
The independent-opponent comparison follows by Jensen against
each fixed product. This also gives (6) for deviations outside
the prescribed support.

I checked internal transitions crossing the boundary of $D_i$.
A strictly lower destination relative to $u$ would extend
the defining path. A tie has bounded scaled difference, so
one $L_0$ covers all ties after $e$ is fixed. A strictly higher
destination eventually dominates the reference. For a redirected
unit the excess over $(1-d)F(P_i^d(u))$ is
$d[C_i-(1-d)(L_0-z_e(b))]\ge0$. This also covers the lower
reference at $u$. Expanding the internal comparison gives
$d(f_e^*-r_d-d\,\mathbb E z_e(t))$, with the sign and factor
of $d$ as claimed. Since $r_d\to F(l)<l-\eta$ it implies
(9). For exterior entries the strict limit in (7) suffices.

In a nonlosing coordinate with strict gain the derivative
lower bound allows every fixed negative charge $-K$. No
uniformity in $K$ is needed. For the centered rewards the
possible negative residual divided by $D$ is at most
$(1-\alpha)\|P_*-v^d\|_\infty$, which tends to zero at
fixed $\alpha$. Monotone contraction therefore gives (5).

## Bounded trees with repeated trips

I tried a reply forcing repeated transfers on otherwise
unused branches, observing the extra trip histories and
then withholding arrival. At each reduced history the best
remaining stopped payment dominates the reduced level by
backward induction. After projection to $b$ the remaining
opponents ignore the trip history. Their cap against every
continuation plus the allowance $a_\tau+\tau$ is at least
$P_i(b)+\tau$. Thus at an unsupported move the conditional
expected stop payment fits this same cap before seeing the
opponents' actions. A supported action stays in the set
and a timeout has the same cap by $P\le Q$. Backward induction
preserves the allowance once throughout the tree.

Under prescription couple until the first timeout. If $T$
is this event and $R$ is reduced failure, the payment error
is at most
$$
 2M\Pr(T)+(M+\|\bar P\|_\infty)\Pr(R).
$$
The second probability can be chosen after fixing each
reduced game, the first after fixing its finite tree.
This handles unbounded corrections across the sequence.
Pass to a fixed live start. L and LM then contradict E's
reset in a smallest failure. Thus the exclusion holds
uniformly for all sufficiently small $\tau$ over the other
admissible parameter choices.

## Occupation, connectivity and vanishing weights

At fixed $\tau,K$ the average of $H-P_*$ is bounded.
Dividing the lower mean comparison by $\alpha$ and using
$P_*\le w+\epsilon\mathbf1$ gives the first inequality in
(10). The second forces equality of $P_*$ to $w_0$ on
every positive limiting atom. The preserved coordinates in
the finite compression suffice for (11). Strict increase
of $F$ gives one vector $p$. For all graph products,
$F(Q)\le w+\epsilon\mathbf1$ gives $Q\le p+o(1)\mathbf1$.
Only on positive limiting atoms do we need the reverse
bound from $P(s)=p$. Slots of limiting weight zero can be
discarded.

I tried losing every connecting edge in the limit. The
finite-index graphs remain available separately. An edge
to $u$ even from an unoccupied product forces $b\in W$,
hence $P(b)\le p$. The restored paths via $u$ and reachable
route states are closed and strongly connected, also when
a route revisits $W$. Their travel bounds have arbitrarily
small slack at $p$.

Without a strictly gaining coordinate, positive $f_0$
forces positive mass at $b$ and hence $p=P(b)=P(u)$.
Then the restored graphs supply reverse travel, violating
V. With a strictly gaining coordinate, $Kf_0\le M-F(p_j)$
suffices. The negative charge may persist in the limit,
but dropping it preserves the required lower bound.
All other corrections are fixed while taking this limit.
The fixed $W,p$ subsequence retains travel. Original balance
then forces each positive pair to stay on positive states,
excluding $u$ and all terminals.

If no correction were used along arbitrarily small $\tau$,
the actual means would dominate $p-2\tau M^2\mathbf1$.
Use these means as targets, adding the positive atoms to
the travel graphs. As in V, extreme balanced arrays use one
product per occupied state on a single closed class. LM can
time-share the resulting rules without a public lottery.
A subsequence fixes a live set and a limiting target.
This would solve a live start. Thus some positive atom
actually uses a corrected entry. Nonnegativity of transition
probabilities puts **every** profile in its product support
inside the same internal component by balance and adjacency.
Its successors have price $p$ and travel both ways at $p$.
V gives the opposed strict comparisons for distinct successors.
The square consequence follows by propagating an available
coordinate change across adjacent edges in other coordinates,
with same-coordinate edges immediate.

## Two live states

At $b$ the two row comparisons divided by $1-d$ against
right probability $x$ are $X+(1-X)x$ and $1-2x$. Their
intersection minimizes the maximum, giving the stated
equation and $(1-X)^2/d\to2$. The waiting loop has $Q=(1,0)$
and the other two internal profiles go to $u$, so the three
vertices form the required component. The fourth leads to
$-1$ for player 1. Playing Try against L then staying at
$u$ loses at most one stage from the maximal average and
player 2 is indifferent throughout.

Before centering, with any fixed charge $C\ge0$ on redirected
entries, a test price $y>0$ against right probability $\sqrt d$
gives excesses
$$
 d(C\sqrt d-y),\qquad
 d(C(1-\sqrt d)-y)-(1-d)(1+y)\sqrt d .
$$
Both are eventually negative. Waiting guarantees at least
zero, so the limiting level is exactly zero. At the waiting
loop $f_e=0$ and the permitted correction is one. This
distinguishes the effect of the loop from payments attached
solely to redirected transitions.
