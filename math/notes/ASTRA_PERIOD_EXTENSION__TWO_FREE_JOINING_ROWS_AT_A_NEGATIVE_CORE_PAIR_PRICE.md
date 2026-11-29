# Two free joining rows at a negative core-pair price

On the hard W14 singleton branch, both leaves can decide whether to join the core pair and how to distribute the rest of their clocks over a finite period. Under six core comparisons, a sufficiently negative passive award to one leaf for seeing the core pair gives an exact equilibrium for **all fourteen leaf participating rewards** at once. The other leaf's entire row of higher rewards is free. The period may depend on the priced leaf's reward for joining its sister. This is ordinary mathematics awaiting independent review. W14 with arbitrary higher rewards remains open.

## Rewards

Let $C=\{a,b\}$ be the core pair 23, $L=\{i,k\}$ the leaves 01, and $m$ the core mate involution. Center every nonempty reward by its recipient's own singleton, writing $Z_h(T)$ and $G_{hd}=Z_h(d)$. Each core owner receives strictly negative payoff at its mate and strictly positive payoffs at both leaves. On the hard branch the matrix
$$
 B=-G_{CC}^{-1}G_{CL}
$$
is entrywise positive, and $M=G_{LL}+G_{LC}B$ has negative diagonals, positive off-diagonals and negative determinant. These are the matrix properties used below. [Reciprocal-core proof](../revisit/TWO_FREE_ROWS_FROM_A_RECIPROCAL_PAIR.md#an-exterior-theorem-with-an-arbitrary-second-leaf)

Fix both core higher rows. For each $h\in C$ suppose $J_h=Z_h(ab)>0$, and for both $l\in L$ require
$$
       -J_h B_{m(h),l}<Z_h(hl)<G_{hl}+J_h B_{m(h),l}.                    \tag{1}
$$
This includes a neighborhood of zero for the four crossed joining rewards at every positive choice of the two core participating rewards. Every other core reward is arbitrary and fixed before choosing the threshold.

Designate either leaf as $i$. Give its three passive higher rewards other than $Z_i(ab)$ any fixed finite upper bounds. There exists $K_0>0$, depending only on the matrix, core rows and these upper bounds, with the following property. For every $K\ge K_0$ set $Z_i(ab)=-K$. The three remaining passive rewards of $i$ may take **any** values below their bounds. All seven participating higher rewards of $i$, and all eleven higher rewards of $k$, may take arbitrary finite real values independently at this fixed $K$. At any signed own singleton levels the original game admits an exact periodic terminal Nash equilibrium with proper hazards, at least three owners active over the period and one fixed uniform-equilibrium payoff.

## An available deadline when both clocks move

Use $N$ free dates followed by a last date $A$ on each tour. The core owners attend only $A$. Both leaves may attend **every** date, including $A$. A player draws independently afresh on each tour. Write $x_h/K$ for the probability core $h$ chooses $A$, $y_l/K$ for the probability leaf $l$ chooses some date, and $t_l\in\Delta_{N+1}$ for its conditional distribution over those dates. The remaining probability skips the tour. The conditional hazards realize these independent deadline laws on the public live history.

For owner $h$, let $P_h,H_h$ be the tour's expected passive receipt on a rival exit and its blank probability when the owner waits. A blank contributes zero to $P_h$. Write $D_h(d)$ for the payoff of deadline $d$ in this first tour, including the passive payoff from any earlier rival exit. Set $U_h=D_h(A)$ for the core and $U_l=\max_dD_l(d)$ for each leaf. Put $F_h=P_h-(1-H_h)U_h$. An active leaf needs $F_l=0$ and a distribution supported on maximizing dates. A leaf with $y_l=0$ needs only $F_l\ge0$. The core needs $F_h=0$ and $D_h(A)\ge D_h(d)$ for each earlier $d$.

Choose any integer $N\ge\max(1,-Z_i(ik))$. One free date $d$ has $t_k(d)\le1/N$. Its forced offer to $i$ is exactly
$$
 D_i(d)=G_{ik}(y_k/K)\sum_{e<d}t_k(e)+Z_i(ik)(y_k/K)t_k(d).
$$
The core cannot precede or meet this deadline. Hence $U_i\ge-(1+|G_{ik}|)y_k/K$ independently of every leaf participating price. The two leaves need not agree which dates to use. Both can value joining their mate arbitrarily negatively. Beginning the tour immediately after the core date keeps the marked passive loss out of the bound.

## Pricing the core

For any fixed outer radius $R$, uniformly over $N,t$ and nonnegative $\|y\|_1\le R$, the two core equations $KF_C=0$ have a continuous choice $x=c(y,t)$ with
$$
 c(0,t)=0,\qquad c(y,t)=By+O_R(\|y\|_1^2/K).
$$
Indeed on bounded signed mass sets the scaled core equations have linear part $G_{CC}x+G_{CL}y$ and an error $O((\|x\|+\|y\|)^2/K)$ with first derivative $O((\|x\|+\|y\|)/K)$. The constants are independent of the number of dates. Condition on which of the three rivals has a finite draw in the tour. Each conditional payoff is a convex combination of fixed core rewards, a singleton rival contributes its singleton reward to $P_h$, and $D_h(A)$ has zero constant term. These are polynomials of bounded degree in the scalar attempt probabilities with bounded coefficients independently of the timing distributions. The contraction $x\mapsto x-G_{CC}^{-1}KF_C$ on a fixed-width tube about $By$ gives the selection. Its Lipschitz bound and $c(0,t)=0$ give a linear bound on $\|c\|$. Substitution into the equation gives the quadratic estimate. For $y\ne0$ both core masses are bounded above and below by positive fixed multiples of $\|y\|_1$.

For every free date $d$, the core's deadline difference satisfies
$$
 K[D_h(A)-D_h(d)]= J_h (By)_{m(h)}
 +\sum_{l\in L} y_l\left[
 Z_h(hl)t_l(A)+G_{hl}\sum_{d\le e<A}t_l(e)-Z_h(hl)t_l(d)
 \right]+O_R(\|y\|_1^2/K).
$$
The linear term considers exactly one finite rival draw. For each $l$ the bracket is bounded below by $\min(0,Z_h(hl),G_{hl}-Z_h(hl))$, since the other possible coefficient is $G_{hl}>0$. Condition (1) makes the difference strictly positive for $y\ne0$ at sufficiently large $K$, uniformly in the free date and both timing distributions.

## Degree on attempt masses and deadline distributions

Put $f_l=KF_l(c(y,t),y,t)$. On $\|y\|_1=R$ in the positive quadrant the controlling field $f_i$ is strictly negative for a sufficiently large fixed $R$ and then all large $K$, uniformly in the unspecified rewards and $N$. Indeed the marked event for the passive tour is exactly that both core players attend $A$ and $k$ skips the tour. Its probability is $c_a c_b(1-y_k/K)/K^2$. An earlier exit by $k$ would instead pay its singleton. All other passive higher awards have fixed upper bounds. Comparing the singleton receipts to their linear terms costs at most a constant times the probability of two finite rival draws. Thus
$$
 KP_i\ \le\ G_{iC}c+G_{iL}y-c_ac_b(1-y_k/K)+O_R(\|y\|_1^2/K).
$$
Since $1-H_i=O(\|y\|_1/K)$, the available deadline gives $-K(1-H_i)U_i\le O_R(\|y\|_1^2/K)$. As $B>0$, $c_ac_b$ is bounded below by a fixed positive multiple of $R^2$ once $K$ is large at this fixed radius. The linear term is at most a fixed multiple of $R$. This proves the negative sign.

Near zero at each **fixed** full table and selected finite period, $f=My+O(\|y\|_1^2)$ uniformly on the two simplices. Every deadline has zero constant term, including those of the other leaf whose entire higher row has no uniform bound. The reduced residual $\min(y,My)$ has its only zero at the origin by the nonzero diagonal entries and determinant. Its local degree is $-1$. Translating the field $My$ by $-\epsilon{\bf1}$ gives no axis root and the single interior root $M^{-1}\epsilon{\bf1}>0$ with negative determinant.

On the product of an ambient mass diamond and two timing simplex neighborhoods take the residual
$$
 \left(\min(y,f),\
    \left(t_l-\operatorname{proj}_{\Delta}\big(t_l+(D_l(d))_d\big)\right)_{l=i,k}\right).
$$
In evaluating the fields first project the input shares to the simplices. Every zero has $y\ge0$ and $t_l\in\Delta$. A timing zero is precisely support on maximizing deadlines. Use $\|y\|_1<R$ and bounded open simplex neighborhoods containing the closed simplices. Outside the positive quadrant the fields can be evaluated at $y^+$, since the first residual still forces $y\ge0$ at a zero. The outer degree is zero. Homotope $f_i$ to $-1$. The uniform negative sign on the quadrant boundary arc precludes boundary zeros and the endpoint has no zero. On a sufficiently small diamond the homogeneous bound for the minimum residual allows $f$ to be homotoped to $My$ without boundary zeros. Simultaneously homotope each projected timing update by convex combination to a fixed interior share. The endpoint contributes the identity degree in the share coordinates. Thus the local product degree is $-1$. Excision gives a nonzero mass root in the larger diamond. These arguments require no regularity of the equilibrium correspondence.

At this root at least one leaf has positive mass and both core owners have positive proper attempts. Each owner therefore faces positive rival absorption per tour. Waiting forever yields $W_h=P_h/(1-H_h)$. A first deadline $d$ after $n$ skipped tours gives $W_h+H_h^n(D_h(d)-W_h)$. An active player's used deadlines all equal $W_h$, and all deadlines of an inactive leaf are worth at most $W_l$. Every alternative stopping law is a mixture of such deadlines and Never, giving exact terminal Nash. Rival absorption pays the row translation under every replacement and has uniformly bounded expected time for each fixed table. Horizon averages therefore give the same fixed target against unrestricted behavioral replacements. The relevant semantic declarations are sSup_range_quittingTerminalPayoff_update_eq_pureTime in [BehaviorPureTimeExtremality.lean](../../UniformEquilibrium/Quitting/Cycles/BehaviorPureTimeExtremality.lean) and isUniformEquilibriumPayoff_quittingCyclicTerminalValue_of_certificate in [PeriodicCompiler.lean](../../UniformEquilibrium/Quitting/Cycles/PeriodicCompiler.lean). No Lean build was run.

On W14 the leaf $k$ is always active in this construction. If $y_k=0<y_i$, the first free deadline of $i$ pays zero, the core pair is its only possible higher passive receipt, and the singleton term in its scaled residual is $M_{ii}y_i+O_R(y_i^2/K)$. The marked pair subtracts $c_ac_b$ and the deadline correction is nonpositive, contradicting equality. Moreover, to require all four owners active, it suffices to bound just $Z_k(ab)$ from above before selecting $K_0$. Indeed if $y_i=0<y_k$ the first free deadline pays $k$ zero, its only higher passive receipt is $Z_k(ab)$, and therefore its scaled field is at most $M_{kk}y_k+O_R(y_k^2/K)<0$. All other ten higher entries of this leaf stay unrestricted, including all seven participating prices. The two price rays below, which keep $k$ fixed, have all four owners active.

## Period two or three on the nonpositive mate-price region

If $Z_i(ik)\ge G_{ik}$ one free date suffices whatever all the other leaf entries. The offer on that first date is at least $\min(0,G_{ik})y_k/K$, so the entire proof works with period two. If $Z_i(ik)<G_{ik}$ and $Z_k(ik)\le0$, three dates suffice no matter how negative the two prices become. Use first a free date available to $k$, second a free date available to $i$, and last the common date $A$ available to all four. Both leaves choose how to split between their own free date and $A$. The controlling leaf's second-date offer is $G_{ik}$ times the probability that $k$ uses the first date, giving the same uniform lower bound.

At these distributions the two omitted actions are obedient on the actual table. The second deadline's advantage over the first for $i$ is exactly $(G_{ik}-Z_i(ik))$ times the probability that $k$ uses the first date. The first deadline's advantage over the second for $k$ is $-Z_k(ik)$ times the probability that $i$ uses the second date. The reduced-degree proof on the two allowed timing intervals therefore checks all deadlines. In particular when both leaf mate-joining rewards are nonpositive the period is at most three even though all their other participating entries are unrestricted. Only the case $Z_i(ik)<G_{ik}<0<Z_k(ik)$ requires the price-dependent number of dates in this proof.

## Other singleton classes

The same pricing argument works whenever $B>0$ and $M$ is $R_0$ with nonzero minimum-map degree. Here $R_0$ means that the homogeneous complementarity problem has just its zero solution. For general singleton comparisons replace (1) by
$$
 J_h B_{m(h),l}+
    \min\big(0,Z_h(hl),G_{hl},G_{hl}-Z_h(hl)\big)>0
                     \quad (h\in C,\ l\in L).
$$
This is exactly the four possible coefficients in the deadline calculation. The inequalities have nonempty interior: fix the four crossed awards to zero and take the two same-core awards sufficiently positive. Neither the least-used-date argument nor the outer negative sign uses the signs of the leaf-to-leaf singleton comparisons. In the local product computation simply use the actual nonzero degree of $M$ instead of $-1$. The original fixed target and all eighteen independently unrestricted entries follow as before. These matrix hypotheses hold on the hard branches of the seven [same-sign reciprocal chambers](../revisit/TWO_FREE_ROWS_FROM_A_RECIPROCAL_PAIR.md#seven-strict-singleton-chambers-for-the-exterior) and eight [mixed reciprocal chambers](../revisit/TWO_FREE_ROWS_FROM_A_RECIPROCAL_PAIR.md#opposite-signs-at-the-two-core-entries). In the latter chambers the local degree is $+1$. This extends the free participating rows to fifteen singleton chambers under the displayed core comparisons and the passive price condition.

The [stationary exterior](../revisit/TWO_FREE_ROWS_FROM_A_RECIPROCAL_PAIR.md#an-exterior-theorem-with-an-arbitrary-second-leaf) allows arbitrary fixed core rows and an arbitrary second leaf, while bounding the remaining entries of the priced leaf as a function of its negative core-pair award. Deadline choice permits every participating entry of that same priced leaf to vary freely at fixed price under the displayed core guards. Whether both core owners can also move between dates while retaining enough core overlap at arbitrary rewards remains open.

## W14 tables with no proper stationary solution at any hazard scale

On **each** hard W14 matrix there are fixed core rows and a ray of leaf rewards on which the period-two producer applies for all large parameters, while **every nonblank stationary equilibrium has a sure owner**. This excludes proper stationary equilibria even at hazards far from the two-date construction. The pure pair of both leaves is also an equilibrium: each leaf receives zero instead of its negative payoff from the other leaf alone, and each core outsider receives the positive sum of the two leaf singleton payoffs instead of zero for joining. Thus the separation concerns proper play.

Start with passive rewards additive in the rival singleton receipts in each row, and with participating rewards zero. In the two core rows pay a small $\epsilon>0$ for joining any coalition containing the mate. The stationary native Wait residual of core $h$ is exactly
$$
 F_h=(Gq)_h-\epsilon(1-H_h)q_{m(h)}
$$
where $H_h$ is its rival survival. The core inequalities (1) are strict. Leave the row of $k$ unchanged, with $F_k=(Gq)_k$. We modify the passive and participating rewards of $i$ next. Write $y=(q_i,q_k)$ and $c=(q_a,q_b)$. At a complementary row with both cores active and satisfying equality, $c=By+O(\epsilon\|y\|^2)$ throughout the unit cube. Indeed
$$
 q_{m(h)}=\frac{(By)_{m(h)}}{1+\epsilon(1-H_h)/(-G_{h,m(h)})},
$$
so $c\le By$, $1-H_h\le C\|y\|$ and both core coordinates are comparable to $\|y\|$ at nonzero $y$, uniformly for small $\epsilon$.

Write $u=B_{ai},v=B_{bi},u'=B_{ak},v'=B_{bk}$. Exchange $a,b$ if necessary to obtain
$$
 \alpha=v/(u+v),\qquad d=(vu'-uv'+v)/(u+v)\ge0 .
$$
Such a choice exists since the two possible values of $d$ sum to one. On $c=By$ one has $\alpha(q_a+q_b+q_k)=q_b+dq_k$. Given positive constants $V,W$ and $T\ge0$, change the passive and forced-Quit offers of $i$ by $T$ times the following two polynomials:
$$
 \delta P=-q_aq_b-dq_aq_k,\qquad
 \delta Q=-\alpha q_a+Vq_aq_b-Wq_aq_k .
$$
These are implemented by ordinary fixed coalition rewards: each monomial pays its coefficient exactly when its listed rivals are present, independently of the other rival. The passive core-pair reward is its fixed additive value minus $T$; all other changes to higher passive rewards are nonpositive. The price for joining only $k$ stays zero. Thus the period-two result applies for large $T$, with all attempt probabilities $O(1/T)$.

To verify the exclusion, even allow a hazard one if its activity still satisfies equality. If $y=0$, the negative core mate entries preclude every nonzero $c$ by feasibility of both core rows. If $y\ne0$ and only one core is active, its linear receipt from the leaves is strictly positive and its mate hazard zero, contradicting equality. If neither core is active all marked products in the stationary residual vanish and the mutually negative leaf singleton comparisons preclude a nonzero complementary pair. Suppose then both cores are active. The unchanged $k$ field is $(My)_k+O(\epsilon\|y\|^2)$. Its negative diagonal excludes $q_i=0<q_k$ at small fixed $\epsilon$. With $q_i>0$ and $q_k=0$, the base $i$ field $(Gq)_i=M_{ii}q_i+O(\epsilon q_i^2)$ is strictly negative. With both leaves active, the equality of the $k$ row requires $q_k=\rho q_i+O(\epsilon\|y\|^2)$ where $\rho=-M_{ki}/M_{kk}>0$. This makes $q_k$ comparable to $\|y\|$, and the base $i$ field is strictly positive, with leading term $(\det M/M_{kk})q_i>0$.

The stationary change in this last field, divided by $T$ when $T>0$, is exactly
$$
 q_a\big[\alpha(1-H_i)-q_b-dq_k+(1-H_i)(-Vq_b+Wq_k)\big].
$$
The first three terms in the bracket have absolute sum after cancellation bounded by $C\|y\|^2$, since $1-H_i=q_a+q_b+q_k+O(\|y\|^2)$ and $c=By+O(\epsilon\|y\|^2)$. Also $1-H_i\ge q_a$ and $q_a,q_b$ are bounded below by a fixed positive multiple of $\|y\|$. First choose $V$ sufficiently large to make the bracket negative throughout $q_k=0$. In the both-active case $q_k$ has a positive lower bound times $\|y\|$, so a sufficiently large $W$ makes the bracket positive throughout that case, including the $V$ term. Neither choice depends on $T$. Thus the full $i$ residual is strictly negative on the required one-leaf support and strictly positive on the required two-leaf support. It cannot vanish. Since every nonblank stationary equilibrium without a sure hazard satisfies the complementary equalities and quiet inequalities, this proves the exclusion. No nonstationarity requirement against sure or approximately stationary profiles is asserted.

## A price ray excluding all sure heads and stationary hazards on the produced scale

A different choice of the higher rewards excludes every sure opening at any continuation. It still excludes, for each fixed $R>0$ and all sufficiently large $T$, nonblank exact stationary profiles of maximum hazard at most $R/T$. The actual period-two equilibrium has hazards $O(1/T)$ on the same tables. This leaves proper stationary equilibria at larger scales undecided.

Use the same $a,b,i,k,\alpha,d$ as in the preceding construction and the directed cycle
$$
                         i\to a\to k\to b\to i .
$$
The two core owners negate their predecessor. Let $i$ copy its predecessor $b$ and $k$ negate its predecessor $a$. At every nonempty set of rivals, prescribe the sign of the gain from joining according to this cycle: a copier wants to match its predecessor's action, and a negator wants the opposite action. These are strict inequalities. The sign with the donor $a$ alone in row $i$ is fixed by the diverging price and is negative as required since $b$ is absent.

For each core owner $h$ choose $J_h>0$. At the singleton mate the required joining sign is positive since the predecessor is absent. At a singleton leaf $l$, both signs are available inside (1): zero pays less than $G_{hl}>0$, and $G_{hl}+J_hB_{m(h),l}/2$ pays more. All other core comparisons can be imposed by choosing the participating reward against each higher rival set one unit above or below its passive reward. The row of $k$ is fixed the same way. For $i$ choose fixed passive reference rewards, then add $T\delta P=-T(q_aq_b+dq_aq_k)$ as before. The participating award for joining $a$ alone has leading term $-\alpha T$. For other singleton rivals take finite participating awards realizing the required signs. Against each rival set of size at least two take the actual participating reward exactly one unit above or below the corresponding actual passive reward as specified. The resulting forced-Quit polynomial has linear price term $-\alpha Tq_a$ and all its other price-dependent terms have at least two rival factors. The passive bounds and the negative price condition still apply. In particular $Z_i(ik)$ is a fixed finite number. One free date suffices on this ray since it gives $U_i\ge-\lvert Z_i(ik)\rvert y_k/K$ with this fixed constant at every $T$.

If one player quits surely at a head, trace the other players around the cycle. Each faces a sure rival, and once its predecessor's action is pure its strictly preferred action is independent of the remaining mixtures. Among those three transitions at least two are negations, which force a second sure player along the chain. Then the original sure player must obey its own prescribed sign too, contradicting an odd number of negations around the cycle. This excludes sure openings even with a tail chosen to punish a refusal.

Suppose nonblank stationary solutions at scale at most $R/T$ exist along $T\to\infty$. Rescale hazards by $T$, calling the core coordinates $x_a,x_b$ and leaf coordinates $y_i,y_k$. On bounded rescaled sets the fields multiplied by $T$ converge to $(G(x,y))_h$ outside row $i$, and in row $i$ to
$$
 (G(x,y))_i+x_a\big[\alpha(x_a+x_b+y_k)-x_b-dy_k\big].
$$
The price-dependent terms in the forced-Quit polynomial with two or more rival factors contribute only $O_R(1/T)$ because the stationary residual also multiplies them by rival absorption. At a nonzero limiting solution, $y=0$ is excluded by the two negative core comparisons. At $y\ne0$ exactly one active core is impossible since its linear receipt from the leaves is positive. With neither core active the mutually negative leaf block excludes nonzero complementarity. With both active, $x=By$, annihilating the bracket and leaving the homogeneous problem for $M$, which is $R_0$. Finally if the rescaled hazards tend to zero, the higher terms of the scaled fields are uniformly $O(\|(x,y)\|^2)$ since all price coefficients divided by $T$ are bounded. Dividing by the norm supplies a nonzero homogeneous solution for $G$, contrary to $R_0$. These two limits complete the exclusion.

## One free joining row on every hard singleton matrix

Let $i$ be any owner with $v=G^{-1}e_i>0$. Such a choice exists on every hard strict singleton class. Let $C$ be its three rivals and $b_h=v_h/v_i$ for $h\in C$. The core principal submatrix is invertible since its determinant is $v_i\det G$, and $G_{CC}b=-G_{Ci}$. Fix the three core rows. For each $h\in C$ assume
$$
 \sum_{j\in C\setminus\{h\}} b_j Z_h(hj)
       +\min\big(Z_h(hi),\,G_{hi}-Z_h(hi)\big)>0.                    \tag{2}
$$
These three strict comparisons permit arbitrary crossed awards $Z_h(hi)$ if the two same-core joining awards for each $h$ are then chosen sufficiently positive. Fix reference upper bounds $U_T$ on the four higher passive rewards of $i$, indexed by $T\subseteq C$ of size two or three. Put $Z_i(T)=U_T-L_T$ with $L_T\ge0$. Once $\max_T L_T^{1/(|T|-1)}$ is sufficiently large, there is an **exact period-two equilibrium** for arbitrary values of all seven participating rewards of $i$, independently at these same passive prices. All four players use positive hazards somewhere in the tour. This includes each of the four individual passive prices and permits all four losses to grow together at unrelated rates. [Positive column on every hard branch](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md#degree-at-a-positive-inverse-column)

Use one free date for $i$ alone followed by $A$ for all four. Scale the attempt probabilities by $K=\max L_T^{1/(|T|-1)}$, and let $t$ be $i$'s share on $A$. For total scaled mass $y$ of $i$, the same uniform implicit calculation for the three fixed rows gives $c_h(y,t)=b_hy+O_R(y^2/K)$ as their scaled masses at $A$. The active deadline minus the free one for core $h$ is, after multiplication by $K$,
$$
 y\left[\sum_{j\in C\setminus\{h\}} b_jZ_h(hj)
    +tZ_h(hi)+(1-t)(G_{hi}-Z_h(hi))\right]+O_R(y^2/K).
$$
Thus (2) settles all three comparisons. For $i$ the free deadline pays zero exactly, so its best deadline $U_i^*$ is always nonnegative regardless of the seven participating prices. Its passive tour receipt $P_i$ is precisely the one-date passive receipt against the three core attempts. At $y=R$ the linear part of $KP_i$ is at most a constant times $R$. The loss at any maximizing $T$ subtracts exactly
$$
  \left(\prod_{j\in T}c_j\right)
    \prod_{j\in C\setminus T}(1-c_j/K),
$$
because $L_T=K^{|T|-1}$. All other marked losses have the same sign, and the fixed reference rewards contribute errors $O_R(R^2/K)$ beyond their singleton terms. The displayed product is bounded below by a positive constant times $R^{|T|}$. First choose $R$ large and then $K$ large. This gives $f=K[P_i-(1-H_i)U_i^*]<0$ at the outer end, uniformly in $t$ and in the participating row. Near zero at each fixed table, $f=(G_{iC}b)y+O(y^2)=y/v_i+O(y^2)>0$, uniformly over $t$. The radial update $y\mapsto\operatorname{clip}_{[r,R]}(y+f)$ and the timing update $t\mapsto\operatorname{clip}_{[0,1]}(t+D_i(A)-D_i(\mathrm{free}))$ have a joint fixed point on the rectangle for any sufficiently small $r>0$. The signs force $f=0$ in its interior, and the share is supported on maximizing dates. The geometric deadline verification above proves the original claim.
