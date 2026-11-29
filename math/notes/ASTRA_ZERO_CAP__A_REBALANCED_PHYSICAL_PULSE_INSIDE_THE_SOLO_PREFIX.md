# A strict global comparison at the first exposed zero cap

Use the positive globally minimizing four-finite source and the notation of the [solo-prefix compression](ASTRA_SOLO_PREFIX__COMMON_LAST_DEADLINE_AT_A_MINIMIZING_ATOM.md): its original prefix is used only by 3, of total mass $a=1-p$, including unconditional mass $y$ on its last date. Call the positive full **root** caps $B_j$ and the original suffix pair $(u,b)$. All root debts equal $m>0$. Write $g_j=G_{j3}$ and $J_j=Z_j(\{j,3\})$ for $j=0,1,2$. In W19, $g_0<0<g_1,g_2$. Suppose $0<y<a<1$. Put
$$
 c=\min(B_1/g_1,B_2/g_2).
$$
If $c\le a-y$, there is a physical conditional state with nonnegative full caps and a zero at one of the minimizing indices. Choose that index $i$, choosing $i=2$ if both hit. Then a true global minimum requires the **strict** inequality
$$
                       cG_{3i}>B_3 .                              \tag{1}
$$
Equality also gives strict descent. No Nash row or arbitrary joint-stage selection is assumed at the original negative suffix.

## Exposing the zero on the same suffix

One may peel a diffuse solo-3 block of any absolute mass $x\le\min(c,a-y)$ before the original last atom, retaining the same assigned payoffs and all root caps in the physical closure. After that block insert a vacant cut date and realize the remaining solo prefix on consecutive dates by the backward geometric construction, using residual mass $a-x$ and final mass $y$ in original unconditional units. Its early root offers interpolate between $xg_j$ and the original last offer $(a-y)g_j+yJ_j$. The original suffix offers are unchanged. Inside the diffuse block, every offer is bounded by $\max(0,xg_j)+o(1)$ uniformly over deadlines. Both endpoints of the interpolation are at most $B_j$; the original caps strictly exceed zero. For 3, skipping every solo date preserves the suffix cap, and the zero solo option was already available. The compressed complete profile is therefore a minimizer with the same assigned payoff vector, and four-way balance restores all the original caps. This applies at $x=a-y$: the residual prefix is one atom plus the vacant cut date. All statements on the closure follow by finite ladders and uniform diffuse approximations on compatible suffix approximants.

Take $x=c$. Write $C_j,d_j^*$ for the conditional caps and debts at the vacant cut. The vacancy guarantees $C_j\ge0$ even when the following atom or tail itself has negative caps. For $j\ne3$ the rebuilt root cap is $\max(0,cg_j,cg_j+(1-c)C_j)$; since it is positive, it equals its last argument. Similarly $C_3=B_3>0$. Thus
$$
 C_j=(B_j-cg_j)/(1-c)\quad(j\ne3),\qquad
 d_j^*=m/(1-c)\quad(j\ne3),\qquad
 d_3^*=(m-cB_3)/(1-c).
$$
In particular $C_0>0$, the zeros are exactly the minimizing indices $1,2$, and every other cap is positive. These identities use the actual full caps, including all earlier prefix deadlines.

## An inserted pulse and a change in early mass

Prepend to this conditional state a diffuse solo-$i$ pulse of mass $t>0$. Its entire tentative block can be implemented on fresh consecutive dates ahead of the vacant cut. For a nonmover $j$ the limiting full cap is $\max(0,(1-t)C_j+tG_{ji})$: wait to the end or preempt, with interior diffuse offers no greater than the larger endpoint. This formula uses $C_j\ge0$. All positive $C_j$ remain positive for small $t$; if both hit zero, the chosen mover is 2 and $G_{12}>0$ protects 1. Mover $i$ retains cap zero. Therefore every conditional debt is exactly $(1-t)d_j^*$ in the limit; nonmovers' cap and assigned payoff receive the same singleton receipt, and mover $i$'s own singleton is zero. The cap of 3 becomes $B_t=(1-t)B_3+tG_{3i}>0$.

Restore a diffuse outer 3 pulse, now with mass
$$
 s=\frac{(1-t)cB_3}{(1-t)B_3+(1-c)tG_{3i}} .
$$
As $t\downarrow0$, $s\to c$. The outer caps at receivers $j\ne3$ equal $s g_j+(1-s)C_j^{\rm new}$ for small $t$: the new cut caps are nonnegative, those full expressions were strictly positive at $t=0$, and no earlier deadline beats their maximum with zero and $s g_j$. The outer 3 cap equals $B_t$. Thus the three outsider debts are $(1-s)(1-t)m/(1-c)$ and 3's debt is $(1-s)(1-t)d_3^*+sB_t$. The displayed choice makes all four equal to
$$
 m\frac{(1-t)B_t}{(1-t)B_3+(1-c)tG_{3i}} .
$$
This is strictly less than $m$ exactly when $(1-t)B_3+(t-c)G_{3i}>0$. If $B_3>cG_{3i}$ this holds at all sufficiently small positive $t$. If $B_3=cG_{3i}$ it equals $t(1-c)G_{3i}>0$. The strict improvement in the closed carrier is approximated by actual finite physical pulses with the same strict gap. This proves (1). It costs no new sure prefix row; the choice of the cut and the two pulse sizes matters.

## When the negative cap lies beyond the last gap

Suppose the earlier sign-conflict branch occurs: $p d_0<m$ for the original suffix debts, $0<y<a$, and a last-date binder $k\in\{1,2\}$ has $J_k-g_k<0$. It satisfies $B_k=(a-y)g_k+yJ_k$ and $p b_k\le y(J_k-g_k)<0$. If $J_k\le0$ the cut just constructed is accessible because $c\le B_k/g_k\le a-y$, with equality allowed. Conversely if the cut is inaccessible, every such binder has $0<J_k<g_k$. Its negative full suffix cap forces another triangle player to quit with substantial probability on the first suffix date: the immediate forced Quit offer of $k$ is nonnegative when only 3 or nobody joins it, and is at least $-M$ otherwise for reward bound $M$. As this offer is at most $b_k$, the probability that a rival from $\{0,1,2\}\setminus\{k\}$ quits is at least $-b_k/M$ in the limit. This is a constraint on the supplied suffix calendar, not a new obligation on a reselected Nash equilibrium.

The global comparison is specific to an accessible cut in this one-owner prefix. The [negative-cap nonattainment theorem](CODEX_NEGATIVE_CAPS__EXACT_NASH_NONATTAINMENT.md) and [nonnegative-region invariance theorem](CODEX_UNEQUAL_GLOBAL__NONNEGATIVE_CAP_ROOT_ACTIVITY.md) analyze specified additive tables. No sign for an arbitrary joint reward was imported from either. A sufficiently large positive $G_{3i}$ can satisfy (1), and the inaccessible-cut alternative also remains. Neither the general global minimum nor the W19 class is excluded.
