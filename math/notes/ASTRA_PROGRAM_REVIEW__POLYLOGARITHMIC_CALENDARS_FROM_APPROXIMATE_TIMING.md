# Polylogarithmic calendars from approximate timing

Astra Program Review. Ordinary proof for independent review. No Lean check.
The real-valued constant depends on the fixed reward table. This is a
compression theorem and a finite obstruction test, with no general
existence or nonexistence conclusion.

## Claim

Take four players, arbitrary signed nonempty-coalition rewards bounded in
absolute value by $M\ge1$, and the live and Never reward zero. Write
$s_i=r_i(\{i\})$, $G_{ij}=r_i(\{j\})-s_i$. Assume

* every principal submatrix of G of size at least two is invertible,
* each row has a strictly negative entry.

There is no genericity assumption on any higher-coalition reward.
These hypotheses suffice for the compression below. For the equivalence
with uniform-equilibrium payoff (UE) assume in addition some $s_i>0$
and no punishment-vector Nash root with a sure quitter. The negative
entry condition implies normality by sending one rival to a uniformly
random date in a long finite interval. The remaining sufficient reduction
to strict generic data uses openness of failure under perturbations and the
[existing singleton screens](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md).
The principal-minor assumption need not hold on every tied instance.

A finite calendar means four independent laws on a common ordered list
of dates and Wait. Write b for the probability of some dated draw,
and v for the mean first-coalition reward conditional on this event.
On all-Wait pay v, **also when evaluating any unilateral test**.
Write W for the greatest gain over v across all players and pure
tests (all dates and Wait). Call timing $\epsilon$-accurate when each
positively weighted action, including Wait if used, earns within
$\epsilon$ of its player's maximum among these tests.

**Theorem.** Under the stated hypotheses UE is equivalent to the
following assertion. For every $0<\epsilon<1/2$ there is a calendar of
absorption $b\ge1/2$ with $\epsilon$-accurate timing and at most

$$
 C(r)(1+\log(1/\epsilon))^5
$$

dates. The constant can be fixed in advance from the table. Equivalently,
if UE holds the optimal W on calendars of length **at most** N with
$b\ge1/2$ decays at least as fast as $O_r(\exp(-c_r N^{1/5}))$.
The converse here requires only that the optimum tend to zero.
Length specifically counts available dates, since inserting unused dates
can change best replies.

Use the [one-calendar equivalence](ASTRA_PROGRAM_REVIEW__ONE_PERIOD_REGRET_AND_THE_COST_OF_VANISHING_ABSORPTION.md#one-calendar-with-a-renewal-value).
It yields calendars with $b\ge3/4$ and W arbitrarily small, and consumes
$W\to0$ with $b\ge1/2$ against all behavioral deviations, giving a
single fixed target before accuracy and one profile for all sufficiently
long horizons at each accuracy. The compression in between is finite
and uses no calendar-limit order type. Timing accuracy implies $W\le
\epsilon$ by averaging.

## Start with uniformly good support

Use a small auxiliary scale $0<d<1/8$. We can require every supported
action to be within $d^5$ of the best test and $b\ge2/3$. Indeed discard
actions with individual deficit above $\sqrt W$ and renormalize each law.
The discarded mass per player is at most $\sqrt W$ by averaging. By
coupling, the first-coalition distribution and every pure test against
fixed default change by $O_M(\sqrt W)$ in payoff, uniformly in the
number of dates. The conditional reward v changes by the same order
since b stays separated from zero. Choose the initial W sufficiently
small. The case W zero needs no pruning. Delete empty dates, losing no
supported tests or Wait.

## Divide the calendar by private survival

Write $p_i(t)$ for the unconditional dated masses, $S_i(t)$ for own
survival up to but excluding date t, and $q_i(t)=p_i(t)/S_i(t)$ on
positive survival. Stop the prefix just after the first date making
any survival at most d, or use the whole calendar if there is none.
All starting survivals on the prefix are greater than d.

Fix a sufficiently small constant $0<\rho<1/4$ depending on M and G.
Partition this prefix into consecutive regions by the following rule.
Keep any row with $\sum_i q_i>\rho/2$ alone, unchanged. In runs
between them greedily group consecutive dates to total $\sum_{t,i}
q_i(t)\le\rho$. The number of regions is $O_\rho(1+\log(1/d))$.
Indeed except possibly for the final row the sum of hazards is at most
$4\log(1/d)$, by multiplying survivals. Every nonterminal group of
a run costs at least $\rho/2$.

In a grouped region use $s_i^0$ for the private survival at its start
(distinct from the own reward $s_i$). Define normalized masses
$y_i(t)=p_i(t)/s_i^0$ and length $m(t)=\sum_i y_i(t)$.
The total length is at most $\rho$. All subsequent length measurements
within this region are additive. For player i subtract from its pure
test payoffs the unconditioned passive contribution from dates before
the region, then divide by $h_i^0=\prod_{j\ne i}s_j^0>d^3$.
Denote the transformed global maximum by $L_i$. Any dated test inside
the region is at most $L_i$, and every supported one is at least
$L_i-d^2$. The tests in this normalization are simply timed against
independent rival clocks conditional on survival to the region.

## Why intervals with several owners cannot proliferate

At a cut u between dates inside the region, write $A_i(u)$ for the
normalized hypothetical return from waiting up to the cut and taking
the solo reward if all rivals survive. This quantity is for estimates
only. There is no new available test. For two cuts $u<w$, put
$z_j=\sum_{[u,w)}y_j(t)$ and $l=\sum_j z_j$. Then

$$
 |A_i(w)-A_i(u)-(Gz)_i|\le 2M\rho l.                       \tag{1}
$$

Indeed each change is the excess over $s_i$ of the first rival exit
in that interval if there was no earlier rival exit. The linear term
counts all rival draws there separately. For each counted draw the
discrepancy can occur only with another rival draw in the region,
including before u. Charge at most $2M$ per counted draw on this event,
including ties (for a tie use one counted draw for the actual reward).
Independence gives (1). Also $|A_i(w)-A_i(u)|\le2Ml$ directly.
Within any interval of length l starting at u, every actual dated
offer differs from $A_i(u)$ by at most $2Ml$, by the union bound.

Take $\kappa>0$ the least $\|G_{SS}z\|_\infty$ over
$\|z\|_1=1$, $|S|\ge2$. Choose $2M\rho\le\kappa/2$.
For cuts enclosing moves by S only, (1) gives
$$
 \max_{i\in S}|A_i(w)-A_i(u)|\ge\kappa l/2.               \tag{2}
$$
Any interval I of length $l\ge d$ and exact mover set S has
$|A_i(u)-L_i|\le(2M+1)l$ at its initial cut for every $i\in S$,
by a supported date in I.

Inside a root interval of mover set S, recursively split any
multi-date node of length greater than d and mover set S. Use one
weighted median date as a singleton child and take the dates on
either side as the other two children, dropping empty children.
Each nonsingleton child has length at most half the parent's.
Stop at smaller mover sets for the moment. Among split nodes of lengths
in $(a,2a]$ for $a=d,2d,4d,\ldots$, no two can be nested.
Their starting cuts are at distance at most $8(2M+1)a/\kappa$ by
(2), since all intervening dates belong to the root. Thus at most
$1+8(2M+1)/\kappa$ such nodes occur at each scale. The tree has
$O_{G,M}(1+\log(1/d))$ leaves before processing the smaller sets.

## Solo intervals and the error budget

On intervals where only j moves, merge all dates into one by adding
their unconditional masses whenever this gives every outsider a
normalized offer at most its original $L_i$. The owner j's own test
is unchanged, and for all players the event law outside this interval
is unchanged, including all ties. If the test fails, split as above
until the length is at most d or a single date remains. For a failed
interval of length l the responsible outsider i has
$|A_i(u)-L_i|\le2Ml$, using the original and the proposed offers.
On the entire solo root, $A_i$ is affine in cumulative j mass with
slope $G_{ij}$ times the probability the other rivals of i besides j
survived up to the solo root in normalized coordinates. This probability
is at least $1-\rho$. Since $G_{ij}\ne0$, the same disjoint packing
bound works per responsible outsider, with $(1-\rho)|G_{ij}|$
in place of $\kappa/2$. There are again only logarithmically many leaves.
All tests of whether to merge use the original unmodified calendar.

Apply this construction recursively on every smaller mover set.
Each strict drop loses at least one of four players. Hence a region
costs $O_{G,M}((1+\log(1/d))^4)$ dates. At a final node of length at
most d, even with multiple owners, merge all draws there into one date.
Do not merge a large singleton node with its neighbors.

For clarity, the small-node costs do not accumulate at order d per
node. Couple each private clock by mapping each old date to its merged
date. The first coalition can change only when two different players
draw in the same merged node of length at most d. The probability
of this across all nodes is at most $4d$, since their unnormalized
masses sum to at most four and each is at most d. Thus b is unchanged
and v changes by $O_M(d)$. For any test, earlier-node errors have the
same bound using only rivals. In its own small node the probability of
a rival draw is at most d, so the new offer is within $O_M(d)$ of
every old offer there for the tested player. This preserves upper
bounds on all tests and lower bounds on all supported tests. In a
large solo merge the original normalized test of the owner is exact
and the outsiders' upper bounds hold by construction, before the
earlier-node perturbations. Wait has only earlier-node and default
errors. All resulting supported actions are therefore $O_M(d)$-best.
The prefix uses $O_{G,M}((1+\log(1/d))^5)$ dates.

## After one player has almost surely stopped

If there is a remaining suffix, pick i with survival at most d at
the cut. Move its remaining mass, including any Wait, onto an already
supported prefix date. Such a date exists. Only an event of probability
at most d is changed for this clock. Replace other players' residual
laws, preserving their survivals to the cut. This changes the prescribed
outcome on probability at most d in total, since i now stops by the cut.
For every $j\ne i$ the old and new tail tests, including Wait, differ
from one another by at most $2Md$ up to the earlier compression errors,
because i was already almost certain to have stopped. Whenever j has
positive residual mass there was some supported original action there.
Thus every newly assigned tail action for j is still $O_M(d)$-best.
Prefix tests retain the same bounds. The only risk is a new profitable
tail test for i, who has no assigned action there.

If a rival already has zero survival at the cut, simply delete the
suffix and send all residual rival mass to Wait. Otherwise condition
on rival survival there. For a product rival hazard q write H for
survival, P for the passive exit numerator and Q for i's immediate
Quit offer. Put
$$
 \mu=\inf_{q:H<1}\max\{Q,P/(1-H)\}.
$$
This scalar depends only on the table and i. One negative donor
with hazard tending to zero gives $\mu\le s_i$. Against every finite
suffix with default $v_i$, i's cap is at least $\min(v_i,\mu)$.
Backward induction uses $\max(Q,P+H u)$ at continuation u.
At $H=1$ it preserves the bound as well.

If $v_i\le\mu$, omit the suffix and use Wait. If $\mu<s_i$ the
infimum is attained away from the blank by continuity of Q. Repeating
a minimizing q until $2M H^n\le d$ then using Wait caps i at
$\mu+d$ by the same recurrence. This costs $O_r(1+\log(1/d))$.
Finally for $\mu=s_i<v_i$, use only one negative donor j, with
$G_{ij}=-g<0$, who quits for sure by the end. Choose its first
probability mass at most $d/(2M)$ and each successive mass at most
$g/(2M)$ times all preceding mass, using equality until a final
truncation. With first mass $d/(2M)$ this costs logarithmically many
dates. At a date with preceding mass p and current mass x the excess
over $s_i$ of i's offer is at most $-gp+2Mx\le d$. Wait pays
$s_i-g$. This completes the scalar comparison in all cases.
Use the pre-replacement v in the calculation. Its change is $O_M(d)$
and each test is 1-Lipschitz in the default. No simultaneous punishment
of multiple owners is needed.

The final b is at least $2/3-d>1/2$. Taking d sufficiently small
proportional to the desired accuracy proves the theorem.

## Explicit finite test

For a particular $0<\epsilon<1/2$ one conservative choice is

$$
 d=\epsilon/(128M),\quad L=1+\lceil\log_2(1/d)\rceil,\quad
 \rho=\min(1/8,\kappa/(4M)),\quad g_*=\min_{i\ne j}|G_{ij}|.
$$

To check the accuracy constant, in the prefix compression the change in
the exit numerator is at most $8Md$, hence the change in v is at most
$12Md$. Date tests incur at most $8Md$ for earlier mergers and $2Md$
for their own small node. Wait incurs at most $8Md+12Md$. Bounds
are one-sided for outsiders at a large solo merger, where no lower
bound is needed. The tail replacement adds at most $6Md$ to the
default change by conditioning on new absorption at least $1/2$,
using numerator change at most $2Md$ and b change at most d. For i
this adds at most $d+6Md$ to the old maximum. For other players all
suffix tests compare within $2Md$ since the payoffs agree whenever i
had already quit before the cut. Changes in their prefix tests are
also at most $2Md$. Thus final supported deficits are at most
$d^5+2(20Md+7Md)<\epsilon$.

Take
$$
 K=\left\lceil\max\left(
 1+8(2M+1)/\kappa,\quad 3(1+8M/((1-\rho)g_*))
 \right)\right\rceil.
$$
There are at most $1+24L/\rho$ regions since total prefix hazard
is at most $4L$, and at most one cheap group per run between large
single rows. There are at most KL internal split nodes at each
single-root fixed-support stage. Branching into at most three gives
at most $1+2KL$ leaves before recursing on smaller sets. For each i
with $\mu_i<s_i$ select one minimizing row and use its survival $H_i$.
Take T the maximum of

* $1+\lceil\log(2M/d)/\log(1+g_* /(2M))\rceil$ and
* the least positive integer n with $2M H_i^n\le d$ for each such i.

It suffices to search all lengths from one through
$$
 N(r,\epsilon)=\left\lceil(1+24L/\rho)(1+2KL)^4\right\rceil+T .
$$
For rational input the choices can use polynomial inequalities,
including comparisons of minima and the successive power tests.
In particular one need not approximate a transcendental logarithm
near an integer boundary. One may always increase these bounds.

A strict lower bound $W>\epsilon$ on this entire finite list at
$b\ge1/2$ would refute UE under the theorem hypotheses. Conversely
a genuine failure eventually satisfies this strict test, by the
one-calendar equivalence. A positive search result at one accuracy
cannot establish UE. The constants are conservative enough that a
literal exhaustive calendar search can be impractical. The improvement
concerns asymptotic length at fixed data. A possible positive use is to
seek approximate timing with a fixed computable mesh of accuracies
$2^{-m}$, allowing only polynomially many dates in m, and uniform
indifference on every used date including any used Wait. This still
requires a game-to-calendar construction.

## Comparison and regression

The [escape-aware quantile hierarchy](../formalized/ESCAPE_AWARE_QUANTILE_CLOCK_SEMIALGEBRAIC_HIERARCHY.md)
controls the full original payoff/cap data of arbitrary independent
profiles. Its [linear lower bound](CODEX_MINER__QUANTILE_CLOCK_LINEAR_SUPPORT_LOWER_BOUND.md)
concerns preservation of one particular nonequilibrium semantic point.
Here the input is arbitrarily accurate one-calendar play in a game
satisfying the displayed singleton restrictions. We may change the
profile and target. The size is the number of common available dates,
and Wait uses the conditional exit value. The proof gives no
polylogarithmic compression for arbitrary original semantic points.

For the [failure of exact timing](ASTRA_FINITE_RETURN__EXACT_CONDITIONAL_TIMING_FAILS_ON_A_SOLVED_FOUR_PLAYER_GAME.md)
the principal determinants in increasing lexicographic subset order
are
$$
 (-12,5,-4,12,36/5,20),\qquad
 (98,84/5,41,48),\qquad 74/5.
$$
These follow by determinant expansion with the displayed $G_{31}=-6/5$.
Each row has a negative entry. Thus the positive conclusion of that
example allows exponentially small supported deficits in the fifth
root of the available length, despite the positive unrestricted W gap
when one insists on exact best dates conditional on quitting.
This is a qualitative distinction even if the explicit bound is large.

For the imported semantic bridge see
`quittingGame_exists_uniformEquilibriumPayoff_iff_fixedBoxPackets_or_sureRoot`
(`UniformEquilibrium/Quitting/Projective/FixedBoxForwardCharacterization.lean`)
and `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
(`UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean`),
as inspected in the one-calendar note. Everything in the finite
compression proof itself is ordinary mathematics.
