# Retiming player 0 behind a reached W19 core opening

Use the [sure-price comparison](ASTRA_SURE_PRICE__EXACT_W19_CORE_INTERVAL_WITH_A_FREE_PUNISHMENT_TAIL.md). At a minimizing sole-0 source let only 0 and 2 participate in the marked opening, with hazards $0<x,y<1$. Write $B=J_0-G_{02}>0$ and $D=G_{20}-J_2>0$. Denote the reached suffix assigned payoffs and full caps by $v_i,c_i$, respectively. Positive reach transmits exact obedience to 1,2,3, so $c_i=v_i$ for them. Since 2 mixes, $v_2=-xD/(1-x)<0$. Assume $v_0>-B$. Failure of the sure-price numerical test gives the stronger $v_0>0$ by the assigned root payoff identity. The following calculation uses the same physical suffix for all offers.

**Root entry or indifference.** Either a waiting observer 1 or 3 is indifferent to joining at the open, or
$$
 y=\frac{c_0}{B+c_0},\qquad
 m_0=(1-x)(1-y)(c_0-v_0).
$$
Indeed, vary $y$ alone. Both choices of 2 are optimal and its conditional play is obedient, so it stays obedient throughout. The observers' two entry guards depend affinely on $y$. Under strict guards small changes in either direction preserve obedience. The two branches in debtor 0's full debt, obtained by subtracting its assigned payoff from its immediate Quit and Wait-through offers, have derivatives $(1-x)(B+v_0)>0$ and $-x(B+v_0)-(c_0-v_0)<0$. A local minimum of their maximum in the interior forces their equality. Equating $yJ_0=yG_{02}+(1-y)c_0$ yields the first formula. The head has no current loss and the second formula follows. In particular the conditional debt $d=c_0-v_0$ is positive under class failure.

**Physical comparison.** Suppose the two observer guards are strict. Change only the suffix private clock of player 0, keeping all three rival clocks. Use the changed clock with probability $t$ and the old one otherwise, using private randomization conditional on that player having continued through the opening. Let $w_i$ be the assigned suffix payoffs at the changed endpoint and $v_i(t)=(1-t)v_i+t w_i$. This also permits a change of its next-date hazard alone with the rest of its suffix clock kept conditional on Wait. The full suffix cap of 0 stays $c_0$. The alternatives for the other three players are all evaluated against the altered clock.

For $t$ small one has $v_2(t)<0$. At every $t$ where 1,2,3 still obey in the changed suffix, physically replace the initial hazard of 0 by
$$
 x(t)=\frac{-v_2(t)}{D-v_2(t)}
$$
and retain $y$. Then 2 still mixes optimally and the two head offers of 0 still agree. With singleton native Quit payoff zero the observer guard for $k=1,3$, after multiplying by the positive denominator $D-v_2(t)$, becomes
$$
 D[(1-y)v_k(t)+y(G_{k2}-Z_k(k2))]
 -v_2(t)[(1-y)(G_{k0}-Z_k(k0))+y(Z_k(02)-Z_k(02k))]\ge0 .
$$
Here concatenations denote sets. The left side is affine and strictly positive near zero. Hence the modified root is again on the sole-0 face. Its full debt is exactly
$$
 (1-y)D\,\frac{c_0-v_0(t)}{D-v_2(t)}.
$$
Global minimality yields a linear inequality on every replacement for which the three suffix obedience conditions hold along arbitrarily small positive $t$:
$$
 w_0-v_0\ \le\ \frac{d}{D-v_2}(w_2-v_2).
$$
Because each incumbent rival's gain from any fixed test is affine in $t$, the common obedience set on the segment is a closed interval containing zero. If the price inequality fails, one of the three rivals consequently has positive full debt at every sufficiently small $t>0$: each individual zero-debt set is itself such an interval, so one must be the singleton $\{0\}$. The rival can test at different deadlines for different $t$.

For a full best response by 0, $w_0=c_0$, the necessary inequality reduces to $w_2\ge D>0$. The original reached payoff was $v_2<0$. Thus in the strict-head-guard case **every** such replacement either gives player 2 this positive assigned payoff on the endpoint calendar or immediately creates a persistent suffix obedience failure of a specific other player. An exact violation of the price inequality with any feasible nonzero interval gives a strict global descent for small $t$. The criterion tests whole clocks and also applies to partial next-date repairs with $w_0<c_0$.

For a compact-limit source use common finite approximants to its suffix and perform the chosen one-coordinate replacement on each of them. Extract the original and endpoint assigned vectors and, for each rival, the compact set of pairs of monetary test payoffs at the two endpoints (closure over all pure deadlines on that same finite approximant). A common Hausdorff-convergent subsequence exists inside the bounded payoff square. At each $t$ the limiting full cap is the maximum of the affine interpolants over that rival's limiting set, by private independence and uniform continuity. This gives the same interval and head calculations and actual implementing approximants for every fixed $t$. A maximizing replacement of 0 can be selected on each approximant. Endpoint assigned payoffs in the result always refer to these common-clock comparisons. They cannot be recovered by combining unrelated minimizing profiles.

The forced next 1-or-3 hazard from the price-end result lives in this reached suffix. Its identity alone does not imply the three obedience constraints persist after the clock change. The two remaining obstructions are the root entry tie and, under strict guards, the positive endpoint payment or the identified rival's suffix debt.

## Removing the lower bound on the suffix payoff

If $v_0<-B$ and both root observer guards are strict, increasing $y$ slightly is a strict descent. The Quit branch has negative slope. When $c_0\ge-B$ the Wait-branch slope can be written $-x(B+c_0)-(1-x)(c_0-v_0)<0$. When $c_0<-B$, the Quit offer exceeds Wait throughout the unit interval: their difference is affine in $y$, with endpoints $-c_0>0$ and $B>0$. Thus this case contradicts minimality.

If $v_0=-B$, the Quit branch is constant and the Wait branch has slope $-(c_0-v_0)\le0$. Increase $y$ to the right endpoint of its closed feasible interval with $x$ and the whole suffix fixed. The affine root observer guards define this interval, 2 is still obedient by its original full-cap indifference, and the three conditional obediences hold on the common suffix. The global minimum forces unchanged debt throughout. If the interval ends before 1, some observer has a binding entry guard there. If it ends at 1 the actual minimizing law has a sure-2 opening as in the sure-price comparison. These alternatives apply also in the limiting carrier by prefixing the fixed limiting suffix pair through its common approximants. Thus every proper core-only minimum in the stated subthreshold pair regime either has an observer tie, admits the priced retiming test above, or can be physically moved to a minimizing entry tie or sure-2 endpoint.
