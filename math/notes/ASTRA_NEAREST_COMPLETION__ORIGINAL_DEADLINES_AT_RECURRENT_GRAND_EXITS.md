# Original deadlines at a nearest grand-payoff completion

Suppose an original four-player table fails. Keeping all 56 nongrand entries
fixed, choose the nearest vector of upward grand-payoff changes that gives
vanishing four-finite regret. Every changed coordinate is indispensable on
**every** equilibrium calendar at this same completion. If the completion has
no feasible sure opening, the calendars prescribe recurrent grand exits. On
the original game all four literal Never offers then attain their caps, and
the entire debt vector is the prescribed grand probability times the vector
of changes. Each marked date gives simultaneous strict original Quit losses
for all changed recipients. The argument gives a power bound comparing any
two players' private survivals. This is ordinary mathematics. Existence at
the original table remains open.

## Selecting the completion and the scheduled coalition

Write $I=\{0,1,2,3\}$. On the four-individually-finite carrier even a
unilateral Never faces finite rivals, so the original signed singleton
levels may be retained throughout. Independent clocks are supported on
positive integer dates. For price vector $x\ge0$, add $x_i$ to recipient
$i$'s original award on $I$ alone. Let $g(x)$ be the infimum of the largest
full terminal regret over these finite-almost-sure calendars. Only the
prescribed clocks are restricted; the response menu includes all pure
deadlines and Never. The semantic endpoints inspected were
`sSup_range_quittingTerminalPayoff_update_eq_pureTime` in
[BehaviorPureTimeExtremality.lean](../../UniformEquilibrium/Quitting/Cycles/BehaviorPureTimeExtremality.lean)
and `not_exists_uniformEquilibriumPayoff_iff_exists_terminalExploitabilityGap`
in [ExploitabilityGap.lean](../../UniformEquilibrium/Quitting/Terminal/ExploitabilityGap.lean).
No Lean check was run.

Under failure $g(0)>0$. Every individual regret changes by at most
$\|x-y\|_\infty$, since the difference of two grand probabilities lies in
$[-1,1]$. The zero set is closed and nonempty: sufficiently high prices let
all four quit at date one, each receiving at least its payoff for declining
against its three sure rivals. Choose any zero $a$ minimizing $\|a\|_2$ in
the nonnegative orthant. For every $i$ with $a_i>0$ and $0<s\le a_i$,

$$g(a-s e_i)>0.$$

Indeed the candidate price has strictly smaller norm. This holds for every
point of the coordinate box below $a$ except $a$ itself. No uniqueness of
the nearest point or differentiability of the gap is needed.

Fix **any** sequence with regret tending to zero at $a$. Let $p$ denote its
prescribed grand probability (sequence indices are suppressed). Lowering
only recipient $i$'s price by $s$ decreases its prescribed amount by $sp$
and can only lower its best offer. No rival's debt changes. Consequently

$$\liminf p\ \ge\ \delta:=\max_{i:a_i>0}\frac{g(a-a_i e_i)}{a_i}>0.$$

The same bound holds conditionally after every sequence of cuts with joint
reach bounded below: a conditional replacement can be made following the
prescription up to the cut, giving its conditional gain times joint reach.
At any such cut let $p_d=\prod_i\Pr(T_i=d)$ for the four fresh conditional
clocks. Hölder gives $\sum_d p_d^{1/4}\le1$, so a date has conditional
grand first-exit mass at least $(\delta-o(1))^{4/3}$. All four players
reach that date materially. Each of the four hazards there is bounded below
by the same bound, since the grand mass is bounded by every single hazard.

## Proper dates, survival comparison and original debts

An attainable sure opening means a date-one product with a sure actor in
the limit of vanishing-regret four-finite calendars at the chosen $a$.
This allows the refusing actor its actual off-path response. Suppose there
is no such opening. Compactness of the first product gives a uniform
$\sigma>0$ such that, on all sufficiently accurate calendars, each
date-one survival is at least $\sigma$. The same estimate applies in liminf
after any materially reached cut. Thus any fixed number of the grand dates
above can be selected in strictly increasing order by restarting after the
previous one. All ranks are materially reached for each fixed rank. Every
owner's rivals' survival after rank $k$ is bounded above by $(1-b)^k+o(1)$
for any $0<b<\delta^{4/3}$. The constant concerns the conditional hazards
at those dates, independently of how many other dates intervene.

There are $C,\beta>0$ depending on $a$ and the original table such that
every vanishing-regret sequence at $a$ satisfies, uniformly in dates $d$
and owners $j,k$,

$$\Pr(T_k>d)\ \ge C\Pr(T_j>d)^\beta-o(1).$$

For the proof fix a sequence of dates with $\Pr(T_j>d)\to h>0$. Split
the dates through $d$ by the logarithmic hazard of $j$. Isolate singleton
dates with increment greater than $e$, for a fixed $0<e<\delta/4$. Group
the others greedily into maximal consecutive blocks of sum at most $e$.
There are at most $3+5\log(2/h)/e$ blocks for all large indices. Indeed
there are at most $\log(2/h)/e$ large dates; within each run, successive
light blocks grouped in pairs spend more than $e$ per pair. Pass to fixed
block types and counts. At a materially reached block entrance, the
conditional grand probability is at least $\delta-o(1)$. During a light
block it is at most $1-e^{-e}\le e$, because $j$ must participate. Any
later grand requires $k$ to survive the whole block. Thus every owner's
conditional block survival has liminf at least $\delta-e$. Each isolated
date instead gives the first-date bound. Induction leaves material joint
reach at every subsequent entrance. With $u=\min(\delta/2,\sigma/2,1/2)$
the final survival has liminf at least $u^{3+5\log(2/h)/e}$. This is
$Ch^\beta$ with constants independent of $h$. Extraction of a violating
sequence proves the uniform additive-error statement, since the target
lower bound tends to zero when $h\to0$.

At $a$ the full cap and the payoff of literal Never differ by $o(1)$ for
each owner. At fixed rank $k$ its prescribed private clock has a materially
positive probability of waiting through the selected date. The mean deficit
of these later deadlines below its full cap is $o(1)$ conditionally on such
private waiting, by vanishing prescribed regret. Any such deadline differs
from Never by at most twice the reward bound times rival survival past the
date. First take a limsup with fixed $k$, then let $k$ grow. This argument
also works from each materially reached cut.

For any fixed vector $0\le v\le a$, restore the grand awards by subtracting
$v_i$ in row $i$. All four Never offers stay identical, since an owner
choosing Never cannot receive a grand payoff. Every deviating offer can
only decrease. Hence the full caps on this **same** calendar change by
$o(1)$, and the complete vector of regrets becomes $p v+o(1)$. This also
holds from every materially reached cut with its own conditional $p$. In
particular this is an identity for $v=a$ on the original rewards, with
zero entries permitted in any subset of rows.

At each selected grand date use the immediately conditional hazards $q_j$.
At $a$ each player's immediate Quit and its literal Never both attain the
full conditional cap up to $o(1)$: the former follows from a prescribed own
hazard bounded below and vanishing conditional debt. The exact price change
of this immediate offer is $-v_i\prod_{j\ne i}q_j$. Thus its original
deficit below the **true** cap at $v=a$ is

$$a_i\prod_{j\ne i}q_j+o(1).$$

All changed owners have a strict margin at one and the same scheduled date
and at every fixed subsequent rank. A unilateral move to Never is evaluated
against the three original rivals. Jointly deleting clocks changes those
rivals and their continuation payoffs.

## What happens at a sure opening

If the nearest completion has an attainable sure opening, the grand floor
forces all four hazards there to be positive in the limit. In fact the
conditional limiting grand mass is just their product, since a sure actor
makes later prescription unreachable. Every changed recipient that is sure
must be indifferent to waiting optimally at this opening. Otherwise there
is a strict margin between its immediate Quit payoff and its full best Wait
offer on a subsequence. Lower just its grand price by a sufficiently small
fixed $s>0$. Its immediate offer falls by at most $s$, and its best Wait
offer can only decrease. Quitting at the original date therefore still
maximizes its full return. Since its prescribed hazard tends to one, its
debt still tends to zero. All other recipients' payoffs are unchanged,
contrary to $g(a-se_i)>0$. For proper hazards the corresponding indifference
already follows by equilibrium at the opening. If at least two owners are
sure, all these indifferences reduce to static comparisons on that original
row. With a unique sure actor its full refusal offer can depend on the
off-path continuation.

## A common normal for fully mixed stationary rows

There is a further test on the nearest completion if it has a fully mixed
stationary equilibrium. For $q\in(0,1)^4$, let $H_i$ be rival blank
probability, $P_i$ the original unconditional passive receipt, $Q_i$ the
original immediate Quit offer, and $h_i=\prod_{j\ne i}q_j$. The vector of
grand increments making this particular constant row Nash is uniquely

$$\Phi_i(q)=\big(P_i/(1-H_i)-Q_i\big)/h_i.$$

The Wait-forever receipt is $P_i/(1-H_i)$, unchanged by any grand award.
Setting it equal to the forced Quit offer verifies every deadline because
the rival survival is geometric. Consequently **every** fully mixed
stationary solution $q$ at the nearest completion has singular $D\Phi(q)$:
an invertible derivative would realize nearby smaller nonnegative price
vectors by the inverse function theorem. If all four $a_i$ are positive,
there is a stronger simultaneous condition at every such $q$,

$$D\Phi(q)^\top a=0,\qquad
 D\Phi(q)^\top D\Phi(q)+\sum_i a_iD^2\Phi_i(q)\succeq0.$$

Indeed $\|\Phi(\cdot)\|_2^2/2$ has a local minimum wherever
$\Phi(q)=a$, since all neighboring price vectors are still positive. Thus
the same specified normal $a$ works at all those stationary rows, regardless
of which row a perturbation might otherwise select. If some $a_i=0$, the
same first and second variations can be tested along curves satisfying all
four nonnegativity constraints. The singularity assertion still applies.
These necessary tests do not guarantee a stationary source at the selected
completion.

The [grand-price identification](ASTRA_FOUR_ACTIVE_CHOICE__GRAND_REWARDS_AT_A_RECIPROCAL_PAIR.md)
uses variation of a selected clock's deadline returns. The construction above
instead chooses one completion and restores the original grand prices for
all its sources simultaneously. The [matched grand-price boundary](ASTRA_GRAND_BOUNDARY__ALL_FOUR_PRIVATE_SURVIVALS_AND_A_PRESCRIBED_TRIPLE.md)
changes one recipient's passive triple and participating grand together.
That separate construction forces a missed rival triple. Here the required
event is the prescribed four-player exit itself. The remaining question is
whether the strict original deadline losses at every proper mark can be
removed while retaining the other owners' original continuation comparisons.
