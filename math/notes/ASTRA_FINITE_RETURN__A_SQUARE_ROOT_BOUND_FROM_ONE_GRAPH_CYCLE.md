# A square-root bound from one graph cycle

**Ordinary proof for independent review.** In the [four-coordinate graph](ASTRA_PROGRAM_REVIEW__FINITE_CYCLE_RATIOS_IN_FOUR_VALUE_COORDINATES.md) one cycle of cost-to-mass ratio R bounds the actual infimum $\eta$ of maximum unilateral terminal regret against behavioral replacements by
$$
 \eta^2\le (5\eta+4M)R\le14MR.
$$
Here M bounds the absolute original payoffs. Only normality of all four players is needed. No sure-root exclusion or positive own level is needed for this direction. If the infimum of these ratios is zero, the original uniform-equilibrium payoff exists by `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors` (`UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean`). In particular a failed game with normal players has $R_h\ge\eta^2/(14M)>0$ at every mesh. The bound need not be sharp.

## A prefix inequality and an almost-solo alternative

Read a positive-mass cycle in reverse edge order, which is physical play order, and repeat periodically. Number dates from zero. At t let $x_t$ be the original edge target and $x_{t+1}$ its source. Put $q_t$ equal to the row hazards, $m_t=\sum_i q_{ti}$, and write $c_t$ for cost. Ignore correction edges in physical play but retain them for indexing, with zero hazards, Bellman update the identity, and no available test. Then
$$
 \|F_t(x_{t+1})-x_t\|_\infty+e_t\le c_t
$$
with zero e at corrections. Rotate the physical period to just after a maximum of cumulative $c_t-Rm_t$. Every prefix then has cost at most R times mass, since the full-period difference is zero. In particular the inequality holds after weighting each term by any nonnegative nonincreasing summable sequence, by summation by parts.

Write $g_t=\prod_j(1-q_{tj})$, $H_{ti}=\prod_{j\ne i}(1-q_{tj})$. For any start t put
$$
 C_t=\sum_{u\ge t}\Big(\prod_{s=t}^{u-1}g_s\Big)c_u,\qquad
 Z_{ti}=\sum_{u\ge t}\Big(\prod_{s=t}^{u-1}g_s\Big)(1-H_{ui}).
$$
These converge since the prescribed cycle absorbs geometrically. $Z_{ti}$ is the probability some rival of i participates in the first exit. For **every** t and i,
$$
 \eta\le C_t+4M Z_{ti}. \tag{1}
$$
To see this, let $U_t$ be the actual prescribed terminal payoff from t. Telescoping gives $\|U_t-x_t\|_\infty\le C_t$. Skip initial corrections, which only decrease C and preserve Z. At the first action row the immediate Quit test of any outsider j is at most
$$
 F_{t,j}(x_{t+1})+e_t\le U_{t,j}+g_tC_{t+1}+e_t\le U_{t,j}+C_t.
$$
The prescribed payoff differs from the singleton column of i by at most $2M Z_{ti}$. Removing all other rivals of j except i from its Quit test changes that offer by at most $2M Z_{ti}$ too, since any such removed actor quitting on this first date contributes to the event counted by Z.

Thus when only i acts at constant hazard $q_{ti}$, each outsider's immediate gain above the i singleton is at most the right side of (1). Every pure deadline satisfies that bound by geometric survival, including Never. At zero hazard approximate it by arbitrarily small positive hazards at vanishing extra cost by continuity of the immediate offers. Truncate the resulting prescription after a long prefix, and on blank install an independent rival strategy against i whose unrestricted terminal cap is at most its own singleton plus an arbitrarily small error by normality. The gain of i is then arbitrarily small since every prefix exit by i earns its own singleton. For outsiders the truncation changes any test and prescribed payoff by at most twice M times prefix survival. These tests cover arbitrary behavioral plans by mixtures along the unique live history, and taking the infimum proves (1). In general the low-regret prescription here can differ from the repeated cycle.

## Charging by the immediately preceding hazard

Fix i. Write $S_t=\prod_{s<t}H_{si}$ for survival after removing i. If at least two players act during a period, $S_t$ decays geometrically in periods for every i. Define
$$
 D_i=\sum_t S_tc_t,\qquad A_i=\sum_t S_tq_{ti}.
$$
By the prefix inequality and $\sum_t S_t(1-H_{ti})=1$,
$$
 D_i\le R(A_i+3). \tag{2}
$$
Indeed each of the other three hazards is at most $1-H_{ti}$.

The regret of i under the actual repeated prescription is at most $D_i$. Write $\delta_t=F_{t,i}(x_{t+1})-x_{t,i}$. Under a replacement, its corresponding residual is $\delta_t+\alpha_t$, where $\alpha_t\le e_t$ by the two action tests. At a correction $\alpha_t=0$. Telescoping under both laws subtracts the common initial annotation. The term in $\delta_t$ has coefficient the difference of the two reaches, of absolute value at most $S_t$. The term in $\alpha_t$ has coefficient the replacement reach, between zero and $S_t$. Both remainders vanish by bounded annotations and geometric rival survival. This proves the stated bound, in particular $\eta\le\max_i D_i$.

Now multiply (1) by $S_tq_{t-1,i}$ and sum from $t=1$ to infinity. The total weight is
$$
 \sum_{t\ge1}S_tq_{t-1,i}
 = A_i-\sum_{t\ge0}S_t(1-H_{ti})q_{ti}\ge A_i-1.
$$
After interchanging nonnegative sums, the coefficient on each $c_u$ and $1-H_{ui}$ before the factor $4M$ is
$$
 S_u\sum_{t=1}^u q_{t-1,i}\prod_{s=t}^{u-1}(1-q_{si})
 =S_u\left(1-\prod_{s=0}^{u-1}(1-q_{si})\right)\le S_u .
$$
The shift by one date gives this exact telescoping. Hence
$$
 \eta(A_i-1)\le D_i+4M. \tag{3}
$$
Choose i maximizing D. If $\eta>R$, (2) and (3) imply
$$
 (\eta-R)\eta\le(\eta-R)D_i\le R(4\eta+4M).
$$
The claimed inequality follows, also trivially if $\eta\le R$, since $\eta\le2M$.

If only i acts in the cycle, $Z_{ti}=0$. Sum (1) over one period using weights $q_{t-1,i}$ cyclically. The identity $C_{t-1}=c_{t-1}+(1-q_{t-1,i})C_t$ shows the weighted C sum equals the period cost. Thus $\eta\le R$ in this case as well.

The graph rounding theorem controls the converse direction under its own hypotheses. No such graph was enumerated here. A remaining question is whether an actual family can impose the square-root loss, or the preceding-hazard argument can be strengthened to linear dependence.

## A linear estimate when all singleton tests fail

Astra Program Review pointed out a stronger consequence. Write $s_j$ for the original solo payoff and put
$$
 \kappa=\min_{i,\,0\le h\le1}\max\left(0,\max_{j\ne i}
 \{(1-h)s_j+h r_j(\{i,j\})-r_j(\{i\})\}\right).
$$
This minimum uses only the singleton and pair data. The almost-solo argument proves $\eta\le\kappa$ under normality. At $\kappa=0$ it supplies UE directly. More importantly, the first-action comparisons in (1) already give
$$
 \kappa\le C_t+4MZ_{ti}
$$
without normality. Replace $\eta$ by $\kappa$ in (3) and in the sole-owner calculation. If $R<\kappa$, then at least two owners act and the literal repeated prescription with the chosen rotation satisfies
$$
 \max_i D_i\le\frac{4R(\kappa+M)}{\kappa-R}.
$$
Thus for $R\le\kappa/2$ with $\kappa>0$ the maximum terminal regret is at most $8R(1+M/\kappa)$. Since rival survival is geometric on each fixed cycle, its prescribed target and all deviation comparisons converge uniformly over deviations in the long finite-horizon limit. For a family with $R\to0$ a convergent subsequence of the targets gives one fixed uniform-equilibrium payoff. The linear bound is table-dependent. The square-root estimate above remains uniform through arbitrarily small positive $\kappa$. The sharp dependence on tables approaching zero $\kappa$ remains open.
