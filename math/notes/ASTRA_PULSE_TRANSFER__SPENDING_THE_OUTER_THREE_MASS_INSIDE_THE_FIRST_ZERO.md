# Replacing the outer player-3 mass by zero-cap triangle pulses

At the accessible zero cut of the [rebalanced-prefix theorem](ASTRA_ZERO_CAP__A_REBALANCED_PHYSICAL_PULSE_INSIDE_THE_SOLO_PREFIX.md), even a large one-pulse cost $cG_{3i}>B_3$ need not prevent descent. Measure pulse masses relative to the cut continuation of mass one. The outer player-3 prefix has relative mass $z=c/(1-c)>0$. Remove it entirely. Instead prepend triangle pulses of total relative mass $z$ to the same cut continuation. A finite or limiting sequence of zero-cap moves keeps all three triangle debts at their **original root** value $m$; a strict inequality on the fourth player's cumulative receipts then contradicts global minimality.

Use the canonical magnitudes
$$
 G=\begin{pmatrix}0&A&-a&-g\\-b&0&B&H\\C&-h&0&D\\-e&F&K&0\end{pmatrix}.
$$
Write $B_j^r$ for the full caps of the original minimizing root and $V=B_3^r$. The cut caps are $v_j=(B_j^r-cG_{j3})/(1-c)$ for $j\ne3$, $v_3=V$. They are nonnegative; $v_0>0$ and at least one of $v_1,v_2$ is zero. The cut debts are $d_j^*=m/(1-c)$ for $j\ne3$ and $d_3^*=(m-cV)/(1-c)$. These identities are for the actual cut, with a vacant date ensuring a zero test; the following pulses replace the outer mass without changing the underlying remainder, including its off-path clocks.

## Physical accounting and the fourth player's budget

Build pulses backwards, adjoining them in front of the preceding word. When the current total relative mass is $T$, a pulse of mass $x$ by $j$ has conditional hazard of ever stopping within its block $x/(T+x)$. Split this mass uniformly over a long consecutive block. In units of total mass, an opponent's cap $Q_l$ changes to $\max(0,Q_l+xG_{lj})$: intermediate offers are bounded by the two endpoint choices up to the vanishing per-date tie error, and nonnegative tail cap ensures that waiting through is at least as good as stopping at the far end. Its assigned payoff in the same units increases by $xG_{lj}$. A mover's cap changes from $Q_j$ to $(1+x/T)Q_j$, since it can skip its own whole pulse, and its assigned payoff in these units is unchanged. In particular if it moves at $Q_j=0$, its cap and debt stay unchanged in mass units. These are the [diffuse-pulse formulas](CODEX_CLASS_COMPACT__FIVE_SINGLETON_PULSES_TO_THE_NEGATIVE_PAIR.md). Finite pulse words are realized by independent clocks on the original tail with errors tending uniformly to zero for the full caps, by choosing each block sufficiently diffuse and taking a diagonal sequence of tail approximants.

Keep each triangle cap nonnegative before clipping, with the moving triangle owner at zero. Then its three unnormalized debts remain $d_j^*$ at every step. For player 3 allow clipping. If $X_j(s)$ is the amount of the mass budget spent on owner $j$ by elapsed relative mass $s$ in construction order, write
$$
 W(s)=-e X_0(s)+F X_1(s)+K X_2(s).
$$
Player 3's cap in mass units is $V+W(s)+R(s)$ with
$$
 R(s)=\max\{0,-V-\min_{0\le r\le s}W(r)\}.
$$
Indeed every pulse adds precisely its signed singleton receipt and clips the cap to zero. Induction gives the running-minimum formula; extrema within a pulse occur at its endpoints. The assigned payoff has no clipping and hence the unnormalized debt equals $d_3^*+R(s)$.

If the procedure spends $z$ and $\min_{0\le s\le z} W(s)>-V/(1-c)$, then $R(z)<zV$. Dividing by $1+z$ restores the original root mass. The three triangle debts are exactly $m$ and the fourth is strictly less than $m$. This is impossible: a point of maximum debt $m$ in the compact four-finite carrier is globally minimizing and every such point has all four debts $m$. Equivalently the [one-head repair](ASTRA_SUPPORT_REVIEW__ONE_HEAD_REPAIR_AND_THE_PHYSICAL_PARETO_BOUNDARY.md) supplies an actual strict reduction of the largest debt. Infinite words of bounded total relative mass are used only in closure, by truncating to finite words; all the scalar formulas converge. If equality holds in the running-minimum test, this particular strict comparison need not follow.

## A sign gate independent of the large positive premiums

First spend on 1 only if $v_1=0$ and $v_2>0$, until either the budget is exhausted or 2 hits zero. Otherwise start with 2 at zero. Put
$$
 x_1=\begin{cases}\min(z,v_2/h),&v_1=0,\\ 0,&v_1>0,\end{cases}
 \qquad x_2=z-x_1.
$$
The first pulse raises cap 0 by $A x_1$. If $x_2>0$, then 2 is zero at the switch; the second pulse raises cap 1. The only possible triangle obstruction is therefore
$$
 v_0+A x_1-a x_2<0 .
$$
If this fails, the two pulses spend the whole budget and $W$ is nonnegative throughout, giving the strict comparison above. Thus at the hypothetical global minimum
$$
                  B_0^r+(1-c)(A+a)x_1<c(a-g).
$$
In particular $a>g$ and $B_0^r<c(a-g)$ are necessary, irrespective of $F$ and $K$. Even equality of the two-pulse endpoint cap to zero is admissible and contradicts global balance. There is no requirement to keep nonnegative the caps of intermediate profiles obtained by prematurely restoring the removed 3 prefix.

## Continuing past a zero of player 0

If budget remains after the two-pulse gate fails, continue 2 only until 0 hits zero. Now 0 and 2 are zero and 1 is positive. Move 0, raising 2 and lowering 1, until 1 hits zero. Continue with 1 then 2 then 0, stopping as soon as the budget is spent. Each active donor has zero cap, harms exactly its next donor and helps the remaining triangle player. The only possible limit of infinitely many switches in finite mass is simultaneous vanishing of the three triangle caps: after the first corner, if a complete 0 pulse has length $x$, the following complete 1,2,0 lengths are respectively $Cx/h$, $ACx/(ah)$, $ABCx/(abh)$. Thus complete-turn lengths scale by $ABC/(abh)$. If this factor is at least one the available mass is unbounded. If it is below one the missing endpoint budget, if any, can be tested by summing a geometric series. The test for $W$ up to the requested budget uses only the segment endpoints, including their limit. On any finite or summable path the fourth player's negative running minimum is bounded below by $-ez$. Thus whenever the triangle path can spend $z$ and $ec<V$, strict descent follows without evaluating a particular $F$ or $K$. At $ec=V$ the same conclusion holds if any positive-length 1 or 2 pulse precedes or replaces some of the extremal all-0 expenditure, as it does in this construction with $v_0>0$: $W(s)>-ez$ throughout the compact budget interval. When the complete-turn factor is at least one, a global minimum on this branch consequently requires $ec>V$.

The construction gives additional necessary inequalities and an explicit budget test on the accessible branch. A high loss at player 3 or exhaustion of the triangle's available mass may still intervene. The inaccessible-cut alternative and the existence of a minimizing law of the specified prefix form for arbitrary higher rewards remain separate issues.
