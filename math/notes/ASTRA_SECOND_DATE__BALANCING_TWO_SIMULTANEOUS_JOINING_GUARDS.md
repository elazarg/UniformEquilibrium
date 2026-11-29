# Balancing two simultaneous joining guards on the W19 second date

Consider the [proper solitary-observer opening](ASTRA_SECOND_DATE__A_JOINING_OFFER_AT_EACH_PROPER_SOLITARY_OBSERVER.md) in its priced branch. Only $k\in\{1,3\}$ acts on the reached second date, with hazard $q\in(0,1)$. Player 0 strictly prefers Wait there, and the opening observer guards are strict. Suppose both 2 and the other observer $l$ have binding joining guards on the second date. Write $b_i,u_i$ for the deep cap and payoff, $B,D,C,V$ for the prices of the [one-admission calculation](ASTRA_SECOND_DATE__A_THREE_PLAYER_RETURN_THROUGH_THE_NEGATIVE_JOIN.md), so $C>0>V$, and $b_k=u_k=0$. Keep the entire deep continuation fixed.

For $i=2,l$ let $F_i$ be its second-date Quit-minus-Wait advantage calculated with its true deep cap. Write $m_i=\partial_q F_i=\Delta_i(k)+b_i$ at the source, with $\Delta_i(T)=Z_i(T+i)-Z_i(T)$ for $T\ne\varnothing$. Assume $m_2,m_l$ have the same nonzero sign $\sigma$. Also assume $a=\Delta_k(0)$ has the opposite strict sign from both $e_2=\Delta_k(2)$ and $e_l=\Delta_k(l)$. The resulting conclusion is a physical comparison on this chamber of signs.

**Admission.** Add any sufficiently small debtor-0 hazard $h>0$. For $t\in[0,1]$ set the hazards of $2,l$ to $z=t s$ and $w=(1-t)s$. The advantage of $k$ is independent of its own hazard, equals $h a$ at $s=0$, and at $h=s=0$ has $s$-derivative $t e_2+(1-t)e_l$. This is bounded away from zero uniformly in $t$. The implicit function theorem (or monotonicity on a uniform neighborhood) supplies one positive continuous $s(h,t)=O(h)$ making $k$ indifferent, uniformly in $t$. Its first-order coefficient is $-a/[t e_2+(1-t)e_l]$.

With these new hazards, each $F_i$ is affine in the hazard of $k$, and its slope retains the sign $\sigma$. Let $q_i(h,t)$ be its unique zero near $q$. If $\sigma(q_l(h,0)-q_2(h,0))\le0$, use $t=0,q'=q_l(h,0)$: only $l$ is admitted and 2 still obeys. If $\sigma(q_2(h,1)-q_l(h,1))\le0$, one may use $t=1,q'=q_2(h,1)$ and admit 2 alone. If both endpoint tests fail, the continuous difference $q_2-q_l$ changes sign and a common zero gives $0<t<1$. All four hazards are then positive with $k,2,l$ exactly indifferent. Whenever 2 is admitted it actually earns the negative $Z_2(2k)=V/q$ on the exact coalition $2k$ with positive probability. All comparisons are made on one reached date. The three first-date nondebtor obediences are preserved by resetting its core hazards to $-V'/(D-V')$ and $C'/(B+C')$, where $V'$ and $C'$ are the true second-date Wait offers for 2 and 0. Both signs and the opening entry slacks persist for small $h$.

**A finite first-order exclusion.** Let $P$ be the following positive rational expression in independent variables $(h,z,w,q')$ near $(0,0,0,q)$:
$$
 P=\frac{BD}{(B+C')(D-V')}
 [h(C'-Q')+(1-h)(1-z)(1-w)(1-q')(b_0-u_0)] ,
$$
where $Q'$ is the actual Quit offer for 0. Here the Wait offers $C',V'$ are evaluated by the full Bellman formula using the fixed deep caps, even off the constrained set. Along every branch selected above $P$ equals the full root debt. In particular the bracket is the cost of debtor 0's immediate suboptimal action plus its surviving inherited loss. Write $K_h,K_z,K_w,K_q$ for the partial derivatives of $\log P$ at the original row. Write $f_{iv}$ for $\partial_v F_i$ there, with $f_{2z}=f_{lw}=0$ by independence. These numbers use only the specified continuation and finitely many coalition payoffs.

For nonnegative $(Z,W)$ on the line segment $a+e_2Z+e_lW=0$, define
$$
 T_i(Z,W)=K_h+K_z Z+K_w W-K_q(f_{ih}+f_{iz}Z+f_{iw}W)/m_i .
$$
Denote the two segment endpoints by $A=(-a/e_2,0)$ and $E=(0,-a/e_l)$. At a positive global minimum one necessarily has
$$
 \max\{T_2(A),T_2(E),T_l(A),T_l(E)\}\ge0 .
$$
Indeed the physical admissions exist for every small $h$. Along a subsequence as $h\downarrow0$, their scaled hazards $(z/h,w/h)$ converge to a point $(Z,W)$ on that segment. At least one admitted player $i$ has $F_i=0$ on a further subsequence, so $(q'-q)/h\to-(f_{ih}+f_{iz}Z+f_{iw}W)/m_i$ by the nonzero slope. Therefore the limiting difference quotient of log debt is $T_i(Z,W)$. The latter is affine on the segment and bounded above by the displayed maximum. If all four corner values are negative, the changed physical heads strictly lower global debt for small $h$, irrespective of which of the two entrants is selected. At a strict endpoint guard comparison only that endpoint's own active gradient is needed to test that branch. Approximation for a limiting source uses the same deep finite calendars in every offer, after choosing each fixed pair of heads.

The test can be sharpened by retaining the limiting signs of both guard inequalities: writing $L_i=-(f_{ih}+f_{iz}Z+f_{iw}W)/m_i$, a selected limiting hazard derivative equals $L_i$ and obeys $\sigma(L_i-L_j)\le0$ for the other owner $j$. If $Z,W>0$ the two derivatives coincide. Thus only endpoints consistent with these inequalities or points with $L_2=L_l$ are needed in the upper bound; in the identical-affine case the endpoint maximum still suffices. This refinement follows even when first-order ties are resolved only at higher order.

The multiple-binding source and the two sign assumptions are explicit. Opposite guard slopes need not give the endpoint sign change. When the four-corner price test permits the minimum, admitting a player gives no automatic decrease. A single admitted $l$ also does not give a prescribed negative $2k$ payment. No assertion of whole-class closure follows from the admission alone.
