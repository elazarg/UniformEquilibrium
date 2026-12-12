# A sharp test for subdividing the four forward solo phases on W1

**W1 with unrestricted higher receipts remains open.** On the printed W1 matrix with additive passive receipts and all other participant receipts at a common sufficiently small positive premium, one threshold gives UE for **every real** reward to player 3 on the exact pair 03. The [entire price-line proof](#one-small-premium-threshold-for-every-real-price-on-the-printed-line) combines several finite approximating calendars. [Independent review](../feedback/CODEX_CADENCE__SHARP_FORWARD_SOLO_TEST_ON_WITNESS_ONE__BY_CODEX_EXHAUSTION.md)

At every hard W1 magnitude a separate [ten-entry construction](#the-increasing-pair-return-at-every-hard-w1-magnitude) allows 34 higher receipts independently arbitrary. The results below are ordinary mathematics, not Lean declarations. The earlier sections develop a sharp test for a fixed forward order and two alternative finite supports. Use the printed labels and singleton notation of [the four-solo construction](ASTRA_COALITION_MASS__NEGATIVE_PAIR_RECEIPTS_ON_WITNESS_ONE.md#below-a-hostile-singleton-separate-the-two-physical-quit-dates). The class reduction is `finFourUniformPayoff_iff_strictClasses` (Research/Quitting/FinFourCompleteSingletonReduction.lean). The fixed-phase argument below extends the [cyclic triple subdivision test](../revisit/CYCLIC_TRIPLE_PHASE_SUBDIVISION_UNIFORM_EQUILIBRIUM.md) to the forward W1 four-owner return. No Lean check or independent review is claimed here.

At any hard W1 singleton magnitude, take any of the forward roots supplied by the cited proof. The order is 0,1,2,3, the masses in tour zero are proportional to $(M_0,M_1,r,1)>0$ and each later tour is a factor $0<\rho<1$ smaller than the previous one. Write $G_{10}=-d,G_{03}=c,G_{13}=f,G_{23}=-i$ with positive letters. Let $J_{ij}$ denote the native award to $i$ on the pair $ij$. Define
$$
 A=i/(\rho M_0),\qquad D=\rho dM_0,\qquad B=f-D.
$$
Here $B>0$ since the row-1 indifference at solo 1 gives $f-D=-G_{12}r>0$.

For these masses, arbitrary finite subdivisions within the four phases of each tour can yield vanishing unilateral regret **if and only if**
$$
 J_{10}\le-d,\qquad J_{30}\le0,\qquad dJ_{20}\le -J_{10} A,
 \qquad J_{03}\le c,\qquad J_{13}\le B-D\max(J_{23},0)/i .
$$
Consequently these conditions give an original uniform-equilibrium payoff for every signed vector of own singleton rewards and independently arbitrary values of the other 38 higher rewards. Among the five nonpositive prices in the earlier six-inequality theorem, four can now be strictly positive at once: choose $J_{20},J_{03},J_{13},J_{23}$ sufficiently small and positive. Any remaining hard W1 table failing this test would require a different choice of masses or a different calendar if this order were the proposed solution.

## Proof

Use within-phase progress $t\in[0,1]$ in exit mass and step $h>0$ with $t+h\le1$. Divide the unnormalized sum of remaining payoffs by the phase mass. An observer's Wait receipt $W(t)$ in these units is affine with slope minus the singleton receipt; its immediate Quit offer is $hJ_{ij}$ in the same units. The mover is indifferent, since its own singleton and its following phase value vanish. Geometric rival survival over each tour holds after deleting any one owner, uniformly in the subdivisions. This follows because any other owner's entire phase has an unchanged aggregate hazard bounded strictly away from zero. Phase mass divided by initial date reach is bounded above and below by positive constants depending only on the four fixed masses and tour ratio. Thus cap violations $O(\epsilon)$ in these units give full terminal unilateral regret $O(\epsilon)$: a unilateral calendar is a mixture of deadlines, and each deadline gains at most that error conditional on reaching its stopping date. Honest participation at a mover's dates is an exact tie, so prescribed quitting versus continuing earlier makes no difference to this comparison. The honest first-exit law and its target are invariant under subdivision. For each chosen finite subdivision with a fixed repeated tour, geometric rival absorption converts the terminal estimate to the signed finite-horizon uniform estimate, with the horizon threshold allowed to depend on the subdivision.

At solo 0 the observers' normalized residuals in rows 1,2,3 are
$$
 -d(1-t),\quad A-G_{20}t,\quad -G_{30}t .
$$
The middle initial value follows because row 2 has zero residual at solo 3 just before the next tour and receives $-i$ there. Both $G_{20},G_{30}$ are negative. At the first step, a cap error tending to zero forces along a subsequence a limiting step $h\in(0,1]$ with $J_{10}h\le-d$, $J_{20}h\le A$, $J_{30}h\le0$. These are equivalent to the first three displayed conditions. Conversely use $h=\alpha(1-t)$ with $\alpha=d/(-J_{10})$. All three guards follow from their first-step versions and monotonicity of the nonnegative residuals. When $\alpha=1$ this is one physical date. Otherwise truncate after finitely many steps, taking all of the remaining mass as the last step, at error proportional to that remaining mass.

At solo 3 the three normalized residuals in order 0,1,2 are
$$
 c(1-t),\quad f(1-t)-D,\quad it .
$$
The final-step fraction $l$ in an accurate sequence has $l$ bounded away from zero, because its row-1 cap is $D\le (f-J_{13})l+o(1)$. Extract a limit. Necessarily $J_{03}\le c$ and $J_{23}l\le i(1-l)$, so $l\le 1/(1+\max(J_{23},0)/i)$. The row-1 cap gives precisely the last displayed condition. For necessity the first and last steps in these arguments may be taken from the first tour alone, since all date reaches there have a uniform positive lower bound. A unilateral change conditional on surviving a given date realizes any positive cap violation at that date by following the honest calendar up to it.

For sufficiency use the maximal allowed last fraction $l$. If $J_{23}\le0$ this gives a single date. Otherwise put $t_*=1-l$, $k=i/J_{23}$. Before the final date use starts $t_* (1+k)^{-m}$, $m=1,2,\ldots$, with step $h=kt$ to the next start. On $[0,t_*]$, all three inequalities $J_{i3}kt\le W_i(t)$ hold by affinity: at zero they follow from $c,B>0$ and the zero row-2 residual, and at $t_*$ they are exactly the final guards since $kt_*=l$. Truncate the grid toward zero and add a first step of the omitted mass, giving a cap error tending to zero. Use equal fine subdivisions for phases 1 and 2; their observers' residuals at both endpoints are nonnegative by the signs and the four-solo indifferences in the cited construction. This proves sufficiency even at equality in every guard.

The theorem decides subdivision only for the specified four mass totals and order. For example, $J_{30}>0$ defeats its first material date regardless of how the other 43 higher prices are chosen. Whether a joint 03 pulse or another order handles that entire residual remains open.

## A joint 13 opening when the forward order fails

This section changes which owners mix together. It gives full-dimensional families at **every** hard W1 magnitude on which $J_{10},J_{20},J_{30}$ are all independently arbitrary. In particular the obstruction $J_{30}>0$ can have any size. The first section alone has received [independent review](../feedback/CODEX_CADENCE__SHARP_FORWARD_SOLO_TEST_ON_WITNESS_ONE__BY_CODEX_CLASS_BRIDGE.md).

Write $G_{01}=-a,G_{02}=-b,G_{03}=c,G_{10}=-d,G_{12}=-k,G_{13}=f,G_{20}=-p,G_{21}=g,G_{23}=-i,G_{30}=-d_0,G_{31}=-d_1,G_{32}=l$, all letters positive. Let $P_j=Z_j(13)$ for the two passive owners $j=0,2$. At $A$ owners 1 and 3 have odds $x,z>0$. Next at $B$ owner 2 has hazard $h\in(0,1)$, then at $C$ owner 0 has hazard $q\in(0,1)$. Write $U=(1-h)(1-q)$, $E=(1+x)(1+z)$, $K=kh+d(1-h)q$, $H=lh-d_0(1-h)q$. Given the four 13-coalition receipts on the original table, solve
$$
 J_{13}=\frac{f-K/z}{1-U/(1+z)},\qquad
 J_{31}=\frac{H/x-d_1}{1-U/(1+x)},\qquad
 P_0=\frac{bh+ax-cz}{xz},\qquad
 P_2=\frac{Epq/(1-q)-gx+iz}{xz}.                              \tag{1}
$$
This is a finite explicit test: one may substitute $h=(-ax+cz+P_0xz)/b$ and $q=N/(pE+N)$ with $N=gx-iz+P_2xz$, leaving two rational equations in the positive odds, with $0<h,q<1$. Define $v_1=J_{13}z/(1+z)$ and $v_3=J_{31}x/(1+x)$. Accept a solution if
$$
 v_1,v_3,\ (1-q)v_1-dq,\ (1-q)v_3-d_0q\ \ge0,                \tag{2}
$$
$$
 xJ_{01}+zJ_{03}+xzZ_0(013)\le0,\qquad
 xJ_{21}+zJ_{23}+xzZ_2(123)\le Epq/(1-q),                       \tag{3}
$$
$$
 J_{02}\le-b,\qquad hJ_{12}\le(J_{13}-f)z,\qquad
 hJ_{32}\le(J_{31}+d_1)x.                                        \tag{4}
$$
Here $J_{21}$ denotes row 2 at coalition 12, while $J_{12}$ denotes row 1 there. The only higher receipts tested are four at coalition 13, six in (3), and three in (4). The other **31** are arbitrary, including all three receipts for joining 0. Equations (1) and conditions (2)–(4) produce ordinary UE at all signed own levels.

Indeed row 0 mixes at $C$ with $V_0(C)=V_0(A)=0$, giving $V_0(B)=-bh$. Row 2 mixes at $B$ with $V_2(B)=V_2(C)=0$, giving $V_2(A)=pq/(1-q)$. Their $A$ recursions give the passive prices in (1). Rows 1 and 3 have Quit offers $v_1,v_3$ at $A$. Their Wait equalities give $V_1(B)=(J_{13}-f)z$ and $V_3(B)=(J_{31}+d_1)x$. Substituting the two following solo recursions yields the first two prices in (1). At $A,B$ every remaining quiet comparison is exactly (3) or (4). At $C$ the quiet owners have nonnegative values at both endpoints by (2) and the row-2 formulas. Spread its hazard over increasingly fine subdivisions while preserving total solo-0 mass. The same deadline and geometric absorption proof as above applies.

For every W1 magnitude this produces an open set of original reward tables. To see feasibility fix $0<\kappa<l/d_0$, $Y>(k+d\kappa)/f$, $0<X<(l-d_0\kappa)/d_1$. Take $h$ small and positive, $q=\kappa h$, $z=Yh$, $x=Xh$. The first two prices in (1) are positive of order $1/h$ with strictly positive leading coefficients. Therefore $v_1,v_3$ have strictly positive limits. All inequalities in (2) are strict, and one can choose the nine quiet receipts in (3),(4) strictly below their bounds.

Here is the rank check turning the four supplied prices into an open set of independent inputs. The Jacobian determinant of (1) is rational, and is not identically zero for any W1 matrix. Use $x=sX,z=sZ$ for constant $s>0$, viewing $X,Z,h,q$ as the four variables. Transform the four outputs into
$$
 sJ_{13},\quad sJ_{31},\quad J_{13}J_{31}/P_0,\quad P_2/P_0 .
$$
The transformed functions extend rationally at $s=0$ near $X=Z=1$, $0<h<1$, $q=0$, where $P_0$ before rescaling has leading coefficient $bh/(XZ)>0$. At $s=0$ the functions are
$$
 -K/(ZL),\quad H/(XL),\quad -KH/(bhL^2),\quad pq/[bh(1-q)],\qquad L=1-U .
$$
The last two are independent of $X,Z$. At $q=0$ the third is $-kl/(bh)$ with nonzero $h$ derivative, while the fourth vanishes identically there and has positive $q$ derivative. The first two have nonsingular $(X,Z)$ Jacobian there. Thus at small positive $s,q$ the original map has full rank by the chain rule. The zero locus of its nonzero rational Jacobian has empty interior, so the strictly feasible hazard set just constructed contains a full-rank point. Local inversion preserves strict inequalities and gives the desired open family. The three receipts for joining 0 can vary without any finite bound on the very same family. This construction uses only the W1 signs; the hard inverse-column hypotheses are unnecessary for this branch.

For example at printed W1 take $(x,z,h,q)=(1/10,1/10,1/10,1/20)$. Equation (1) gives $J_{13}=J_{31}=121/49$, $P_0=-10$, $P_2=-69/19$. Set $J_{01}=J_{03}=J_{21}=J_{23}=-1$, $Z_0(013)=Z_2(123)=1$, $J_{02}=-2$ and $J_{12}=J_{32}=0$. Conditions (2)–(4) hold strictly. Both outsiders prefer entering a *sure* 13 coalition, since its passive receipts are negative and their triple joining receipts are positive. The proper joint date has a strictly negative entry offer in both rows.

There is no implication from failure of the forward-order test to success of this switch. At every hard magnitude take $J_{30}>0$ and all of $J_{01},J_{03},Z_0(013)>0$. Then the first forward phase fails for every forward mass root. At every proper 13 opening the silent row 0 gets a strictly positive Quit offer, whereas indifference at the preceding solo-0 date requires its value to be zero. This excludes the indicated exact proper calendar at all four hazards; it leaves other calendars and degenerating alternatives open.

## A joint 03 opening across every positive four-price obstruction

This complementary construction permits **every** preassigned positive value of the four entries $J_{30},J_{01},J_{03},Z_0(013)$ obstructing the two preceding mechanisms. It uses new constraints on the other entries. At each hard W1 magnitude put $X_0=l/d_0$ and $Y_0=b/c$. Take $J_{03},J_{30}>0$ and suppose the other pair participant prices satisfy
$$
 J_{10}X_0+J_{13}Y_0<0,\qquad J_{20}X_0+J_{23}Y_0<0,
$$
$$
 J_{02}<(J_{03}-c)Y_0,\quad J_{32}<(J_{30}+d_0)X_0,\quad
 J_{12}<-k,\quad J_{21}<0 .                                      \tag{5}
$$
In particular $J_{01},J_{31}$ may be any finite real values. Preassign every higher receipt except $T_1=Z_1(03)$ and $T_2=Z_2(03)$, including all triple and grand receipts. There is a bounded nonempty open interval $I$ and a finite $m>0$ such that **every** $T_2>m$, $T_1/T_2\in I$ admits a proper three-date equilibrium at the original rewards. Thus even when the other two supports are obstructed by four independently positive prices, the remaining rewards have an open set of solutions on every such four-price fiber. No assertion covers all of that fiber.

Use joint $03$ (odds $x,z$ respectively), then solo 2 with hazard $t$, then solo 1 with hazard $q=rt/(1-t)$. Let $U=1-(1+r)t$, $E=(1+x)(1+z)$, and take $r>0$ small. The first-date mixing payoffs to 0 and 3 are $v_0=J_{03}z/(1+z)$ and $v_3=J_{30}x/(1+x)$. Indifference at that date gives their respective values $(J_{03}-c)z,(J_{30}+d_0)x$ at solo 2. Using the following solo recursions gives
$$
 z[c-J_{03}(1-U/(1+z))]=t(b+ar),\qquad
 x[d_0+J_{30}(1-U/(1+x))]=t(l-d_1r).
$$
On substituting $(x,z)=t(X_t,Y_t)$ and dividing by $t$, the implicit-function theorem gives analytic solutions at small $t$ with
$$
 X=X_{t=0}=(l-d_1r)/d_0,\qquad Y=Y_{t=0}=(b+ar)/c .
$$
The determining Jacobian is diagonal with positive entries $c,d_0$ in the matching variable order. Both odds are positive at small $r,t>0$.

The solo movers require $V_1(A)=0$, $V_1(B)=-kt$, $V_2(B)=V_2(C)=0$ and $V_2(A)=-gq/(1-q)$, with phases $A,B,C$ as listed. The remaining recursions set
$$
 T_1=(dx-fz+kt)/(xz),\qquad T_2=(px+iz-Egq/(1-q))/(xz).          \tag{6}
$$
At $A$ the quiet Quit offers, multiplied by $E$, are $xJ_{10}+zJ_{13}+xzZ_1(013)$ and $xJ_{20}+zJ_{23}+xzZ_2(023)$. After division by $t$ their comparisons against $0$ and $-Egq/[(1-q)t]$ hold strictly by (5) and continuity first in $r$ at zero, then in $t$ at zero. The three quiet comparisons at $B$ are $tJ_{02}<(J_{03}-c)z$, $tJ_{32}<(J_{30}+d_0)x$, and $J_{12}<-k$. At $C$ owner 2 receives zero and faces $qJ_{21}<0$. The other two Wait-minus-Quit gaps, divided by $t$, have limits $J_{03}Y-(a+J_{01})r$ and $J_{30}X-(d_1+J_{31})r$. Both are positive for every sufficiently small $r$ because $J_{03},J_{30}>0$. All phases remain physical. Each unilateral replacement faces geometric rival absorption, so these exact Bellman comparisons suffice at all signed own levels.

To see that (6) covers an unbounded sector, put
$$
 L_1=dX-fY+k,\qquad L_2=pX+iY-gr .
$$
Near $r=0$ we have $L_2>0$. Both $1/T_2$ and $T_1/T_2$ extend analytically through $t=0$ and equal $tXY/L_2+O(t^2)$ and $L_1/L_2+O(t)$ respectively. The affine functions $L_1,L_2$ are linearly independent. Indeed at the hard W1 negative inverse column $u=-G^{-1}e_1>0$, use $r=u_1/u_2$; rows 3 and 0 give $X=u_0/u_2$, $Y=u_3/u_2$. Rows 2 and 1 then give $L_2=0$, $L_1=1/u_2>0$. Since $L_2(0)>0$, the ratio derivative is nonzero everywhere near zero. Thus the Jacobian of $(1/T_2,T_1/T_2)$ with respect to $(t,r)$ is nonsingular at $(0,r_*)$ for any sufficiently small $r_*>0$. Local inversion on a rectangle around $(0,L_1(r_*)/L_2(r_*))$, taking its positive first coordinate, yields all the claimed prices with $t>0$. Reduce the rectangle as needed to preserve the strict quiet guards. This proof uses the [hard W1 inverse column](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md#negative-inverse-columns-and-reference-rewards-of-both-signs).

## A common benchmark excluding one joint date per period even in the limit

At printed W1 set all four original own singleton levels to one. Set each passive native receipt on a nonempty rival coalition $T$ to $\sum_{j\in T}G_{ij}$. Make **every** participating native nonsingleton receipt equal to the same $\tau>0$. For all sufficiently small fixed $\tau$, the infimum of full terminal regret is positive over **all periodic calendars with at most one date per period allowing two or more distinct players to quit**. The period, its initial phase, the number of subdivisions and every hazard can vary along an approximating sequence. Moreover, any exact equilibrium, periodic or otherwise, uses no solitary nonblank date. These are exclusions at a fixed reward table; they give no conclusion on arbitrary calendars' regret infimum. Uniform-payoff existence at this positive $\tau$ is not established here.

At $\tau=0$ the printed W1 table is exactly the box with capacities $(1,1,1,1)$ in the [rational passive certificates](../experiments/FINITE_FOUR_PLAYER_BEHAVIORAL_SHARPNESS.py). At zero premium its UE follows from supportwise lowness. It has a positive stationary regret gap; every sufficiently accurate profile has a date with unconditional simultaneous first-exit probability at least a constant $c>0$. Both gaps persist at small fixed positive $\tau$ by the regret Lipschitz bound. The [physical refusal argument](ASTRA_ARM_SEAM__A_POSITIVE_PHYSICAL_PRICE_WITHOUT_ANY_STATIONARY_RETURN.md#the-physical-refusal-guard-and-recurrent-proper-joint-dates) supplies also a uniform $\gamma>0$ such that each initial hazard of every sufficiently accurate tail is at most $1-\gamma$. These three bounds concern all behavioral replacements and hold also in a neighborhood of any sufficiently small fixed positive $\tau$. More generally the argument below works with any strictly positive lower bound on all participating nonsingleton native rewards, supplied all three gaps hold. The [fixed-magnitude zero-participation source](../revisit/WHEN_SINGLETON_PAYOFFS_CAN_REQUIRE_NONSTATIONARITY_AND_COLLISIONS.md) provides suitable passive completions after a small positive perturbation at every hard W1 magnitude with some positive original own level. The lowness proof for zero and negative participant rewards does not transfer existence to the positive perturbation.

Suppose a sequence of the restricted periodic calendars had regret tending to zero. The collision bound ensures a joint row at unconditional reach at least $c$, with conditional collision probability at least $c$. Restart there; full tail regret is bounded by original regret divided by reach. Its hazard vector $v$ has at least two entries at least $c/6$ by the union bound over pairs, and each entry is at most $1-\gamma$. The survival through that first joint row is at least $\gamma^4$. From the restart immediately after that row, another material collision is compulsory at unconditional tail reach at least $c$. Because there are only solitary and blank dates until the repeated joint row, the survival $s$ of this entire intervening block is at least $c$. These are uniform bounds over the varying periods and also apply if the original profile begins strictly inside its solo block. Every player's instantaneous native Quit offer at any copy of $v$ is at least $a=\tau c/6$, since it has a rival with hazard at least $c/6$.

To see $s\to1$, fix a bound $M$ on absolute native finite rewards and choose $0<\eta<1$ such that $(1-\eta)a-\eta M>a/2$. Within the solo block take the suffix comprising all rows from which survival over the rows *strictly after that row* through the block is at least $1-\eta$. This includes the crossing row if there is one. For each player simulate its prescribed independent private calendar. If its first prescribed quit would be on one of its solitary rows in this suffix and the game is still live, replace that quit by waiting to the next copy of $v$ and quitting there. Otherwise follow the original strategy. On the event of the change its assigned native receipt was zero. Subsequent rival draws are independent of earlier survival. Deleting its own later chances of quitting can only increase survival to the joint date, so its replacement earns at least $(1-\eta)a-\eta M>a/2$. This argument conditions on the player's own random quitting decision, implementable by a private draw, and never requires observing rivals' future draws. Sum over the four unilateral gains. Thus the total prescribed probability of a first exit in the chosen suffix, measured from the post-joint restart, tends to zero.

The reach of the suffix start is at least $s\ge c$. If block mass $1-s$ is at least $\eta$, the suffix includes a row crossing this level or the full block at equality; hence its conditional first-exit mass is at least $\eta$. This is impossible. Once $1-s<\eta$, the whole block is the suffix. It follows that $1-s\to0$. The argument does not need any predetermined upper bound on the number or size of the solo dates.

Starting at $v$, compare the actual play to the stationary repeated row $v$ with the entire block excised. In a single block the chance of any solo exit is $1-s=o(1)$; under deletion of any one player it is at most that amount. At each copy of $v$ every unilateral deletion retains an absorbing rival with hazard at least $c/6$. A geometric sum therefore bounds the probability that coupling the two plays at their joint dates ever fails by $6(1-s)/c$, both under prescribed play and for a player waiting forever. Immediate Quit at that first joint has exactly the same payoff with or without excision. Consequently the stationary profile $v$ has the same assigned, immediate and Never payoffs up to $o(1)$ as the low-regret joint-date restart. Every stationary-rival deadline lies between its immediate and Never payoffs, so the stationary regret tends to zero, violating the fixed-table stationary gap.

For the separate exact claim, every reached tail of an exact equilibrium contains a joint date by the compulsory collision property, and all dates are reached by the sure exclusion. If a solitary nonblank date occurred, take the last such date before the next joint, ignoring blank dates. Its mixer has a positive probability of receiving its own native zero there, and can substitute waiting to the joint and quitting. There is no intervening risk, and the immediate Quit offer at the joint is strictly positive for every player. This excludes any such solitary date without assuming periodicity. A general vanishing-regret sequence can instead vary the joint rows themselves; the positive gap proved above imposes no positive lower bound for that broader class.

## No exact terminal equilibrium on the positive printed benchmark

For all sufficiently small fixed $\tau>0$, the additive passive printed W1 table in the preceding section has **no exact original terminal Nash profile**, and every fixed upper bound on periodic length leaves a positive regret floor. No conclusion follows for uniform equilibria obtained with diverging calendar lengths. A [different signed matrix and completion](../exports/NONMATCHING_PAIR_LIMIT_RETURN_UNIFORM_EQUILIBRIUM.md) already has UE despite both exclusions.

Let $q^n$ be the live hazards at date $n$ of a hypothetical exact Nash profile and $\lambda_n$ its initial reach. At any reached date the conditional profile again has zero regret. The preceding uniform sure exclusion gives $q_i^n\le1-\gamma$ with the same $\gamma>0$ throughout a small neighborhood of the zero benchmark. Thus every finite date has positive reach. From every date onward there is a later date with conditional simultaneous first exit at least $c$, so $\lambda_n\to0$ by iteration. Moreover each such date has two hazards at least $c/6$; under deletion of any one owner there are infinitely many dates with remaining absorption probability at least $c/6$. Thus play absorbs even against every unilateral replacement, and the centered continuation values $V_i(n)$ pay the exact signed translation of the original game. Literal Never is included. Each $V_i(n)$ is nonnegative by the native immediate-Quit offer, and bounded by a fixed $M$.

Write $T_n=\sum_iq_i^n$, $N=\sum_n\lambda_n T_n$, $E_i=\sum_{n:q_i^n=0}\lambda_nT_n$. Joint absorption and the inequalities $T_n/4\le1-\prod_i(1-q_i^n)\le T_n$ give $1\le N\le4$. We first show $E_0=0$. Blank rows have zero mass and the previous section excludes solitary dates in any exact equilibrium. On a date with precisely two participants from $123$, one of them likes the other's singleton. Its Wait value is at least its positive singleton coefficient times the rival hazard; its Quit value is exactly $\tau$ times that hazard. This precludes mixing at small $\tau$. If all of $123$ are active without 0, each actual passive offer must be at most its Quit value, since the continuation is nonnegative. The additive formulas and union bound give
$$
 (f-\tau)q_3\le(k+\tau)q_2,\qquad
 (g-\tau)q_1\le(i+\tau)q_3,\qquad
 (l-\tau)q_2\le(d_1+\tau)q_1 .
$$
Multiplication contradicts $fgl>kid_1$ for all sufficiently small positive $\tau$. Hence every nonblank date contains 0.

At any date, proper hazards and exact obedience permit Wait, so for $P_i(n)=(Gq^n)_i$ and $H_i(n)=\prod_{j\ne i}(1-q_j^n)$,
$$
 V_i(n)=P_i(n)+H_i(n)V_i(n+1).
$$
When $i$ is active this value is also $\tau(1-H_i(n))\le\tau T_n$. We claim the uniform estimate
$$
 \sum_n\lambda_n|P_i(n)|\le C(\tau N+E_i)                       \tag{7}
$$
with a constant depending only on $G,\gamma$. For the inactive dates use $|P_i(n)|\le\|G\|_{\max}T_n$. For active dates sum the displayed recursion in absolute value, bounding $V_i(n)$ by $\tau T_n$ and $\lambda_n H_i(n)$ by $\lambda_{n+1}/\gamma$. Starting just after each active date, telescope along the inactive interval until the next active date. Within the interval $\lambda_nH_i(n)=\lambda_{n+1}$. Its initial reach-weighted value is bounded above by the sum of absolute passive offers in that interval and $\lambda_m\tau T_m$ at its active endpoint $m$. The intervals are disjoint and the endpoints distinct; consecutive active dates give empty intervals. If the last interval is infinite, boundedness of values and $\lambda_n\to0$ remove its terminal term. Thus the sum of successor reach-weighted values over all active dates is at most $\|G\|_{\max}E_i+\tau N$. This proves (7).

We bootstrap (7) in the order $0,3,2,1$. All constants in the following $O(\tau N)$ estimates depend only on the fixed matrix and $\gamma$, not on the table parameter $\tau$ or the calendar.

* Since $E_0=0$, the total reach-weighted absolute row-0 residual is $O(\tau N)$. On dates with $q_3=0$ it equals $a q_1+b q_2$. To control $q_0$ there, telescope row 3 over every maximal interval with $q_3=0$. The sum of its reach-weighted passive offers on all such dates is **at least** $-\tau N$, since each interval starts with nonnegative value and ends at a distinct active-3 date with value at most $\tau T_m$ (or ends at vanishing reach). Its passive offer is $-d_0 q_0-d_1q_1+lq_2$. Thus the reach-weighted total of $q_0$ on those dates is $O(\tau N)$ as well, proving $E_3=O(\tau N)$.
* By (7) row 3 now has total absolute residual $O(\tau N)$. On dates with $q_2=0$, the row-3 absolute residual is $d_0q_0+d_1q_1$, and $c q_3=P_0+a q_1$. Thus $E_2=O(\tau N)$.
* By (7) row 2 has total absolute residual $O(\tau N)$. On dates with $q_1=0$, its absolute residual is $p q_0+i q_3$, and $b q_2=c q_3-P_0$. This gives $E_1=O(\tau N)$ and (7) finally bounds row 1 as well.

Therefore $\sum_n\lambda_n\|Gq^n\|_1=O(\tau N)$. Invertibility of $G$ gives $N\le\|G^{-1}\|_1\sum_n\lambda_n\|Gq^n\|_1$, an impossibility at sufficiently small $\tau$ because $N>0$.

For the bounded-period conclusion suppose a vanishing-regret sequence had periodic lengths bounded by some integer. Pass to a fixed period and extract joint-date hazards componentwise at each of its finitely many phases. The compulsory collision bound gives one phase with two hazards at least $c/6$ along a subsequence. Survival against any deletion therefore decays geometrically in the number of periods, uniformly before and after passage to the limit. Finite-time payoffs are continuous, including after any fixed deterministic-deadline replacement. Prescribed and Never payoffs converge by the uniform tail bound. The limiting profile has no profitable deterministic deadline or Never, and thus is exactly Nash by the private deadline representation. This contradicts the exclusion just proved.

## Uniform equilibrium on the same positive printed benchmark

For every sufficiently small fixed $\tau>0$ the positive printed W1 benchmark **does have an original uniform-equilibrium payoff**. This answers the open existence question left by the preceding exclusion arguments for this particular family. Its infinitely many increasing physical pair pulses have no first pulse in the limiting description. Only finite truncations are prescribed as actual strategies. The construction uses an increasing number of distinct joint rows per period. The higher rewards in this section are the printed additive passive awards and the common positive premium, not arbitrary completions.

The printed matrix has rows $(0,-1,-1,3)$, $(-1,0,-1,2)$, $(-1,2,0,-1)$, $(-1,-1,2,0)$. Start each period with solo 2 of aggregate hazard $s$, then solo 3 of aggregate hazard $t$, then a sequence of joint 01 dates. End the period before the next solo 2. Subdivide the two solos increasingly finely. At the limiting entrance to the sequence of joint dates seek native values $(0,0,t/(1-t),0)$. Solo 3 then starts with values $(3t,2t,0,0)$; solo 2 starts with
$$
       b=(y,x,0,2s),\qquad x=-s+2(1-s)t,\qquad y=-s+3(1-s)t .        \tag{8}
$$
We work on $1/4\le s\le3/10$, $27/100\le t\le7/25$, so both $x,y$ are positive.

Number the joint stages **backwards** from the next solo 2, starting at stage 0, the last physical pulse. Write $P_n,Q_n$ for quitting probabilities of 0 and 1 and $H_n=(1-P_n)(1-Q_n)$. At stage 0 set the odds to $x/(1+\tau),y/(1+\tau)$ respectively. At each preceding stage $n\ge1$ set
$$
 P_n/(1-P_n)=rP_{n-1},\qquad Q_n/(1-Q_n)=rQ_{n-1},\qquad
 r=\tau/(1+\tau).
$$
This is the exact two-player indifference recursion: against hazard $Q$, row 0's Quit value is $\tau Q$, while its Wait value is $-Q+(1-Q)V_0(\mathrm{next})$; the same formula with $P$ holds for row 1. Thus their successively computed values are $\tau Q_n,\tau P_n$, tending to zero. For observers 2 and 3 compute their Wait values backwards by
$$
 u_n=-P_n+2Q_n+H_n u_{n-1},\qquad w_n=-P_n-Q_n+H_n w_{n-1},
 \qquad (u_{-1},w_{-1})=(0,2s).
$$
The sums of hazards after stage 0 in this backwards order are $O(\tau)$ uniformly in the rectangle. All values are bounded, the two recursions converge uniformly to continuous limits $u_\infty,w_\infty$, and these also extend continuously to $\tau=0$ by setting every stage $n\ge1$ blank there. The desired two equations are
$$
                         w_\infty=0,\qquad u_\infty=t/(1-t).          \tag{9}
$$

Here is a rational boundary certificate for a solution. At $\tau=0$, multiply the first field in (9) by $-D$ and the second difference by $(1-t)D$, where $D=(1+x)(1+y)$. The resulting fields are
$$
 F=x+y+2xy-2s,\qquad B=(-x+2y+xy)(1-t)-Dt .
$$
Throughout the rectangle $F$ is strictly decreasing in $s$ and increasing in $t$. Its values at $(1/4,27/100)$ and $(3/10,7/25)$ are respectively $4933/40000$ and $-5219/31250$, so its unique root is a continuous graph $s_0(t)$ strictly inside. At $t=27/100$ the root lies between $267/1000$ and $268/1000$; the respective $F$ values are $14321793/2500000000$ and $-170057/156250000$. On that bracket $6441/50000\ge x\ge1591/12500$ and $32673/100000\ge y\ge8123/25000$. Substitution of the appropriate lower and upper endpoints in $B$ gives $B\ge3085860013/500000000000>0$. At $t=7/25$ the root is $s=19/69$, with $(x,y)=(3/23,1/3)$ and $B=-8/1725<0$.

Take a closed thin tube $|s-s_0(t)|\le\delta$ inside the rectangle. Its two sides have opposite strict $F$ signs, and by taking $\delta>0$ small the bottom and top have opposite strict $B$ signs. Uniform continuity preserves these four bounds for the corresponding two fields from (9) when $\tau>0$ is sufficiently small. The rectangle intermediate-value theorem in coordinates $(s-s_0(t),t)$ gives an original root for each such $\tau$.

At that root, quiet 2 has assigned value at least $t/(1-t)-O(\tau)>\tau$ on **every** joint date, since $|u_n-u_\infty|\le C\sum_{j>n}(P_j+Q_j)=O(\tau)$ uniformly. Its immediate Quit offer is at most $\tau$. Quiet 3 has no uniform positive margin toward the infinitely small end. Its exact comparison there is as follows. Put $e_n=w_n-\tau(1-H_n)$, $U_n=P_n/(1-P_n)$, $V_n=Q_n/(1-Q_n)$. For $n\ge1$ direct substitution gives
$$
 e_n=H_ne_{n-1}-H_n(2+\tau+\tau/r^2)U_nV_n .
$$
Indeed after dividing by $H_n$ the single-odds coefficient in the error is $-1-\tau+\tau/r=0$. The limit of $e_n$ is zero by (9), and $\prod_{j>n}H_j>0$ by summability. Iterating the last equality backwards from the limit gives $e_n\ge0$ at every finite stage, including stage 0. This checks the actual positive joining price even on arbitrarily small pulses. The simultaneous receipt faced by 3 upon joining a joint 01 exit is also exactly $\tau$.

To implement the law, fix this $\tau$ and this one root before choosing the accuracy. In each period subdivide each of the two solos into $m$ equal conditional hazards having its prescribed aggregate, then use the chronological joint sequence $N,N-1,\dots,0$. At the seam just before stage $N$ the difference between the actual annotated head $(\tau Q_N,\tau P_N,u_N,w_N)$ and the desired entrance $(0,0,t/(1-t),0)$ tends to zero as $N\to\infty$. Subdividing each solo with the desired end annotation leaves all full-phase Wait values unchanged. Each quiet owner's intermediate value interpolates its two nonnegative endpoint values, and its immediate Quit offer is at most $\tau$ times the individual subhazard. Each solo mover is exactly indifferent with that annotation. At each joint date all comparisons have just been checked. Native payoffs and caps at period start therefore differ from $b$ by $o(1)$ as $m,N\to\infty$: for a deterministic deviation deadline, telescope the Wait comparisons until the deadline (or forever), accruing only the seam error once per surviving period and at most one $O(1/m)$ immediate-offer error. The same seam estimate applies to prescribed payoffs by conditioning on the first exit. In the seam sum even a unilateral deletion retains either the whole solo-2 hazard or the whole solo-3 hazard, so the ratio of successive period survival is at most $1-\min(s,t)<1$ uniformly in $m,N$. Mixtures of deadlines obey the same estimates. In each chosen finite calendar the geometric absorption bound also makes the finite average-payoff approximation uniform over every unilateral replacement at all sufficiently long horizons. The fixed original target is the vector of own singleton levels plus $b$ in (8). Thus this is an existence theorem for the same small positive $\tau$ family that lacks exact terminal Nash. Its conclusion is unchanged for arbitrary signed own levels, because the constructed laws absorb after each unilateral deletion.

## The increasing pair return at every hard W1 magnitude

Fix any hard W1 singleton matrix in the printed labels and any signed own levels. Only ten of the 44 centered higher entries enter the following test. Choose the two **arbitrary positive** active receipts $\alpha=J_{10},\beta=J_{01}$ at coalition 01 and the two **arbitrary real** passive receipts $P_2=Z_2(01),P_3=Z_3(01)$. Put $r_0=\alpha/(d+\alpha)$ and $r_1=\beta/(a+\beta)$. For the three quiet-3 offers $A=J_{30},B=J_{31},E=Z_3(013)$ require
$$
 dA/\alpha\le d_0,\qquad aB/\beta\le d_1,\qquad
 P_3-E+(E-A-B)/(r_0r_1)\le0 .                                      \tag{10}
$$
For example the first two allow positive $A,B$, and the third is a finite upper bound on $E$ at every already chosen $P_3,A,B$. Put $K=2\max(0,g,P_2)\exp(\alpha/d+\beta/a)\max(\alpha/d,\beta/a)$. It suffices that $J_{20},J_{21},Z_2(012)\le-K$. The other **34 higher entries range independently over all real values**, including every receipt for joining the solo-2 and solo-3 phases. At sufficiently small positive $\alpha,\beta$ and fixed passive prices, one can instead require the three quiet-2 prices to be at most a strictly positive constant depending only on the singleton and the two passive prices. All these original tables have UE.

Use $0\le z\le R=\min(c/b,f/k)$, $0<t<1$, $s=zt/(1+zt)$. Solo 2 has aggregate hazard $s$ and solo 3 hazard $t$. Seek the pair-block entrance $(0,0,it/(1-t),0)$. The native vector at solo 2 is now $(T_0,T_1,0,ls)$ where
$$
 T_0=t(c-bz)/(1+zt),\qquad T_1=t(f-kz)/(1+zt).
$$
Set the final pair odds $U_0=T_1/(d+\alpha),V_0=T_0/(a+\beta)$. If $p_n,q_n$ are the corresponding probabilities, the earlier odds obey $U_{n+1}=r_0p_n$, $V_{n+1}=r_1q_n$. This is exactly the two owners' Wait indifference with own stage values $\beta q_n,\alpha p_n$. Write $H_n=(1-p_n)(1-q_n)$. For $j=2,3$ form the continuing values
$$
 w_{j,n}=H_n\{w_{j,n-1}+G_{j0}U_n+G_{j1}V_n+P_j U_nV_n\},
 \qquad (w_{2,-1},w_{3,-1})=(0,ls).
$$
Uniform geometric convergence on the closed $(z,t)$ rectangle gives continuous limits $w_{j,\infty}$. Define $F_3=-w_{3,\infty}$ and $F_2=it/(1-t)-w_{2,\infty}$.

At the bottom as $t\downarrow0$, the total first-exit contributions to first order are $tX,tY$ from the two respective core owners, where $X=(f-kz)/d$, $Y=(c-bz)/a$. Indeed $U_0/t\to(f-kz)/(d+\alpha)$ and $U_n/t\to r_0^n(f-kz)/(d+\alpha)$ uniformly in $z$ for fixed $n$; the geometric bound sums the limits, and the same holds for $V_n$. Total pair collisions and products of first-order exposures are $O(t^2)$. Therefore
$$
 F_3/t\longrightarrow d_0X+d_1Y-lz,\qquad
 F_2/t\longrightarrow i+pX-gY .
$$
The first affine function is positive at zero and vanishes at the unique interior $z_*=u_2/u_3$ supplied by $u=G^{-1}e_2>0$. Indeed the first two rows give $X=u_0/u_3$, $Y=u_1/u_3$ there; the fourth gives the claimed zero. The second bottom field there is $-1/u_3<0$. The first function is strictly negative at $R$.

At $z=R$ at most one core owner has positive hazards. If it is 1, the total odds of its exit anywhere in the block equal $T_0/a$ exactly: even the silent 0's Wait recursions still hold, its limiting entrance value is zero, and its only possible other receipt is $-a$ upon a solo-1 exit. Similarly the total odds equal $T_1/d$ if only 0 moves. Both statements include the zero-total case. Consequently $F_3$ on this side has the strict sign of $t(d_0X+d_1Y-lR)/(1+Rt)$, after multiplying by the positive block survival as appropriate. The upper $F_2$ is uniformly positive for $t$ close to one by boundedness of $w_{2,\infty}$.

Choose a low positive bottom cut on which all zeros of $F_3$ have $F_2<0$, with opposite strict $F_3$ endpoint signs; choose a high top cut as above. If the left side has a point with $F_3=0,F_2\le0$, take that point and omit solo 2. Otherwise the other three sides avoid the closed downward ray. On the bottom the net crossing of that ray is one: replace $F_2$ there by a negative constant through a nonvanishing straight homotopy at the first-coordinate zeros, so the sign change from positive to negative in $F_3$ gives one net crossing regardless of oscillations. Equivalently the complementary slit plane admits a continuous argument along the other three sides. This is the [same winding test](CODEX_PRICE_SIMPLEX__A_THREE_DATE_RETURN_ACROSS_FOURTEEN_SINGLETON_CLASSES.md) as for a single pair opening. Thus a simultaneous interior root exists unless the left alternative has already supplied a return.

For that left alternative let $H=\prod_{n\ge0}H_n>0$. The actual value of the quiet 2 at solo 3 (and at the location of the omitted solo 2) is
$$
       L=((1-t)w_{2,\infty}-it)/(1-(1-t)H)\ge0 .
$$
Indeed changing the end annotation of the pair block from zero to $L$ adds $HL$ to its entrance, and waiting at solo 3 gives $-it+(1-t)(w_{2,\infty}+HL)=L$. All row-2 phase values only increase; its entrance in either branch is at least $it/(1-t)>0$. The other three recursions are unchanged.

For quiet 3 let $Q_n=H_n(AU_n+BV_n+E U_nV_n)$ be its physical Quit offer at the pair stage. At each $n\ge1$ its actual $w_{3,n}-Q_n$ equals $H_n(w_{3,n-1}-Q_{n-1})$ plus $H_n$ times
$$
 (dA/\alpha-d_0)U_n+(aB/\beta-d_1)V_n+
 [P_3-E+(E-A-B)/(r_0r_1)]U_nV_n .
$$
This follows by writing $Q_{n-1}=A p_{n-1}+B q_{n-1}+(E-A-B)p_{n-1}q_{n-1}$. Under (10) the defect is nonpositive. Its limiting slack at the entrance is zero by construction, and summability gives a positive product of all remaining $H_n$. Hence its actual slack is nonnegative on every finite stage.

For quiet 2 consider the portion from the entrance up to but excluding stage $n$, with survival $h$. Its exit probability is at most $(\alpha/d)p_n+(\beta/a)q_n$ by summing the geometric odds. Also $h\ge\exp(-\alpha/d-\beta/a)$ by the same sum and $\log(1+u)\le u$. The actual entrance is positive, and the passive award on any preceding exit is at most $\max(0,g,P_2)$. Thus its value at stage $n$ is at least $-\max(0,g,P_2)(1-h)/h\ge-K(1-H_n)$. The three assumed raw bounds put the actual Quit offer below this amount. For the small-active corollary choose the two cuts at $\alpha=\beta=0$ first. The strictly signed right edge and bottom/top tests persist by uniform convergence as the two prices decrease independently to zero (at the left one always allows the stated fallback). Hence the produced entrance is bounded below by $it_{\rm low}/(1-t_{\rm low})>0$, independent of the two small positive prices. Since $1-h=O(\alpha+\beta)$ and all values stay uniformly bounded, every actual row-2 pair-stage value is bounded below by half this positive constant when $\alpha,\beta$ are sufficiently small. All three entering prices below that half-constant suffice.

Every quiet owner has nonnegative values at both ends of the two solo phases: at solo 2 the core values are $T_0,T_1\ge0$, at solo 3 they are $ct,ft$, and at pair entrance they vanish. Row 3 has values $ls,0,0$ there; row 2's three values in either branch were verified above. Subdivide the solos, truncate the pair entrance, and use exactly the seam estimate of the printed benchmark. In the left alternative a deleted 3 still faces at least one fixed positive core pulse (both $T_j>0$ there); a deleted core still faces solo 3. In every interior return each deletion retains at least one fixed solo hazard. All finite annotations and bounds concern the original table.

The earlier finite joint-01 sufficient conditions require a nonpositive quiet-3 offer for joining 0. This increasing-pair construction allows $J_{30}>0$ and unrestricted joining prices at both solo phases; it can cover $J_{21}>0$ in the small-active case. Conversely neither the failure of the old guards nor the four positive prices blocking the first two mechanisms force (10). For instance preassign $J_{10},J_{01},J_{30},J_{03},Z_0(013),J_{21}>0$ with $J_{30}>d_0J_{10}/d$: the first two exact templates already fail, the exact $03,2,1$ schedule fails because row 2 must receive zero at solo 1, and (10) fails its first inequality. These tests exclude the supplied proofs or calendars at their respective scopes, leaving the original table's UE open.

## Triple entry when the quiet-3 offer outruns the increasing pair

At the printed singleton matrix retain additive passive receipts, choose any **fixed** $\delta>0$, and put all nonsingleton participating receipts equal to $\tau$ except $J_{30}=(1+\delta)\tau$. For every sufficiently small $\tau>0$ this original game has UE, at all signed own levels. The upper bound on $\tau$ may depend on $\delta$. This handles every fixed relative increase of the entry price on a family where the forward solo order, the proper $13,2,0$ and $03,2,1$ calendars above, and the earlier pair-only increasing entrance all fail. For the last claim the two pair-only hazards decay at the identical ratio $r=\tau/(1+\tau)$ at small odds. On any strictly interior printed return with both last pair probabilities positive, their ratio tends to a finite positive number toward the entrance (iterate $u\mapsto ru/(1+u)$ explicitly). In the quiet-3 defect from (10) the linear coefficient on $U_n$ is $\delta>0$, the linear coefficient on $V_n$ is zero and the cross term is $O(U_nV_n)$. Thus the defect is strictly positive at all sufficiently early pulses. Since limiting slack is zero and limiting product survival positive, summing the recurrence makes the true quiet-3 slack strictly **negative** there. The following producer changes the active set at those pulses.

Use the same $(s,t)$ rectangle, quantities $(x,y)$ and vector $b$ in (8). Retain one last physical 01 pulse just before solo 2 with hazards $P,Q$ of respective odds $x/(1+\tau),y/(1+\tau)$. Its core values are $\tau Q,\tau P$. Seek a row-3 value there
$$
                     L=\tau[(1+\delta)P+Q].
$$
Its actual Wait value is $-P-Q+(1-P)(1-Q)2s$. Equating this to $L$ will be the first macro equation. Its actual Quit offer is $L-\tau(1+\delta)PQ$, so its inequality is strict. For the construction of the preceding triple stages, use $(\tau Q,\tau P,L)$ as the continuation for rows $0,1,3$, even off this first macro equation.

For a triple hazard vector $z=(z_0,z_1,z_3)$ denote each true forced-Quit offer by $Q_i(z)$, rival blank by $H_i(z)$, and passive offer by $(G_{013}z)_i$. The exact inverse indifference input is $I_{\tau,i}(z)=[Q_i(z)-(G_{013}z)_i]/H_i(z)$. All quantities are analytic near zero with $D I_0(0)=-G_{013}$ invertible. The inverse is analytic uniformly locally for small fixed $\tau$. After a triple row $z$ has been produced, its earlier row is the solution $z'=I_\tau^{-1}(Q(z))$. For the printed matrix define
$$
 (B_\delta z)_0=(1+2\delta/5)z_0+z_3/5,\quad
 (B_\delta z)_1=z_1+3\delta z_0/5-z_3/5,\quad
 (B_\delta z)_3=(\delta z_0-2z_3)/5 .
$$
This is $(-G_{013})^{-1}D(Q/\tau)(0)$, where row 3 of the second factor is $(1+\delta,1,0)$. Taylor expansion of the analytic local inverse gives $z'=\tau B_\delta z+O(\tau\|z\|(\tau+\|z\|))$: its argument $Q(z)$ vanishes at $z=0$ and equals $\tau[D(Q/\tau)(0)z+O(\|z\|^2)]$.

The following cone check was independently derived with CODEX_EXHAUSTION. Choose $M\ge3$ uniformly larger than $Q/P$ on the compact macro rectangle at all small $\tau$; there $P$ has a uniform positive lower bound. On
$$
 z_0>0,\qquad 0\le z_3\le\delta z_0/3,\qquad 0\le z_1\le Mz_0
$$
the nonzero linear image lies strictly inside all these bounds. Indeed the third-to-first ratio is at most $\delta/(5+2\delta)<\delta/3$ and at least $\delta/[15(1+7\delta/15)]>0$. Its row-1 coordinate is at least $8\delta z_0/15$, and $M(B_\delta z)_0-(B_\delta z)_1\ge(2M-3)\delta z_0/5$. Normalize to $z_0=1$ to obtain uniform angular margins. Thus sufficiently small positive triple rows in this cone have true predecessors lying strictly inside it and contracting in norm by a factor at most $C_{\delta,M}\tau<1/2$. The first triple preceding the last pair is $I_\tau^{-1}(\tau Q,\tau P,L)=\tau B_\delta(P,Q,0)+O(\tau^2)$ uniformly in the macro rectangle. The first-step vector therefore already lies strictly inside the same cone with all three hazards proper. The positive triple predecessors continue indefinitely, with uniformly summable total hazards $O(\tau)$. Their three active values shrink to zero at the limiting entrance.

Only 2 is quiet on the triple pulses. Start its Wait calculation at the last pair (end annotation zero at solo 2), then propagate all its passive values backwards with the exact passive expectation and rival blank for each triple stage. Denote its entrance limit by $U$. The second macro equation is $U=t/(1-t)$. The limit is continuous on the rectangle by uniform convergence. At $\tau=0$ the first macro residual multiplied by $-D$, and the second difference multiplied by $(1-t)D$, are exactly the fields $F,B$ in the earlier rational certificate. Since $L=O(\tau)$ and the entire triple exposure is $O(\tau)$ uniformly, the same thin tube yields an actual root at all sufficiently small $\tau>0$. On this root every value of quiet 2, including at the last pair, is at least $U-O(\tau)>\tau$. All its instantaneous offers are bounded by $\tau$. The last pair is honest for rows 0,1 by its original choice and for 3 by the strict guard computed above. Both solos still have the same nonnegative endpoint values.

Truncate at any sufficiently early triple, diffuse the two solos, and start at solo 2 as before. The seam error is the distance from the triple's three active offers and actual quiet-2 value to $(0,0,t/(1-t),0)$ in player order. This tends to zero for this fixed $\tau,\delta$ and selected root. Geometric absorption after deletion of any player and the single-deadline argument give the actual uniform target $\ell+b$ with $b$ from (8). Neither the hazard contraction nor the threshold in $\tau$ is uniform as $\delta$ diverges. An arbitrary completion with these six positive entries still lies outside the scope of this result.

## No stationary exterior on the remaining positive price ray

Fix the printed additive passive table, original singleton levels one and all participant awards $\tau>0$ except $D=J_{30}$. For every sufficiently small **fixed** $\tau$ and every finite $D\ge0$, the full stationary regret infimum is strictly positive. Yet as $D\to+\infty$ this infimum tends to zero. This separates fixed-table equilibrium from small regret across unbounded prices; it excludes promoting the [large-price stationary criterion](CODEX_EXHAUSTION__COUPLED_ENTRY_PRICES_ON_WITNESS_ONE.md) to a stationary exterior in $D$ alone even on the printed W1 benchmark. It does not assert a positive unrestricted regret floor.

For $D\le\tau$ all higher participating receipts stay within $\tau$ of the certified zero-premium table, so its stationary regret floor persists. Assume $D>\tau$ and suppose a stationary original equilibrium exists. If $q_0=0$, or $q_1=1$ or $q_2=1$, the price $D$ is invisible to every comparison: it only occurs in row 3 when 0 is its sole rival to quit. If $q_3=0$, lowering $D$ to $\tau$ leaves its assigned payoff unchanged and only lowers its deviation offers. In all these cases a stationary equilibrium would also work at the excluded baseline $D=\tau$. Thus $q_0,q_3>0$, $q_1,q_2<1$, and every rival deletion absorbs. Nor can $q_3=1$, since then row 0 would receive $3-q_1-q_2\ge1$ by Wait and only $\tau<1$ by Quit. In particular 3 mixes properly.

Write $H_i=\prod_{j\ne i}(1-q_j)$, $P_i=(Gq)_i$ and $T=\sum_i q_i$. Every forced-Quit offer is nonnegative. Because 3 mixes, $P_3=-q_0-q_1+2q_2\ge0$, forcing $q_2>0$. Proper mixing of 2 then gives $P_2=-q_0+2q_1-q_3\ge0$, forcing $q_1>0$. The two proper stationary equations now give $P_j=\tau(1-H_j)^2\in[0,\tau T]$ for $j=1,2$. Since 0 is active, its assigned Quit offer is at least its passive-forever offer, giving $P_0\le\tau T$ even if 0 is sure. But the printed linear rows satisfy
$$
 P_0=(q_0+q_3)/2+P_1-P_2/2,\quad
 q_2=2q_3-q_0-P_1,\quad
 q_1=(q_0+q_3+P_2)/2 .
$$
Consequently $q_0+q_3\le3\tau T$ and $T\le7(q_0+q_3)$ when $\tau\le1$. These contradict $\tau<1/21$.

For completeness, a vanishing-regret stationary sequence at any *fixed* finite $D$ with two positive limiting hazards would yield an exact stationary equilibrium, by continuity and geometric rival absorption. A sole positive limiting hazard gives a hostile spectator its strictly negative passive singleton limit while immediate Quit has nonnegative native value. If all hazards tend to zero through nonblank vectors, take $q/T\to u$ along a subsequence. Prescribed native payoff tends to $(Gu)_i$ and its immediate Quit offer to zero, by boundedness on the fixed table. This gives $Gu\ge0$. For $u_i<1$ the passive Never limit is $(Gu)_i/(1-u_i)$, forcing $u_i(Gu)_i=0$; at $u_i=1$ hollowness gives the same equality. These conditions violate the printed homogeneous complementarity test. A blank profile has a profitable immediate solitary exit since own levels equal one. These arguments also cover sequences with just one positive hazard at a time, for which a fixed hostile observer strictly gains. Thus the fixed-table infimum is positive.

In contrast let $D\to\infty$ at this fixed $\tau$, put $t=D^{-1/2}$, and set
$$
 (q_0,q_1,q_2,q_3)=(7t^2/5,t,4t,2t).
$$
Then $P_1,P_2=O(t^2)$ while the corresponding forced offers are $O(t)$. For row 3 one has $P_3=7t+O(t^2)$, $1-H_3=5t+O(t^2)$, and the forced offer is $Dq_0(1-q_1)(1-q_2)+O(t)=7/5+O(t)$. Thus each of rows 1–3 has immediate-versus-passive discrepancy $O(t)$ in terminal units. Row 0 has $P_0=t$, immediate offer $O(t)$ and positive passive-forever value tending to $1/7$. Its assigned payoff takes the immediate value with weight $q_0/[1-(1-q_0)H_0]=O(t)$ and the passive value otherwise. Its full regret is also $O(t)$. For stationary rivals each deadline interpolates between those two endpoints. Hence stationary regret tends to zero across these prices despite being bounded away from zero separately on every fixed table.

## A single premium threshold on the whole unbounded price ray

With CODEX_EXHAUSTION, using the [single final pulse and triple entrance](CODEX_EXHAUSTION__COUPLED_ENTRY_PRICES_ON_WITNESS_ONE.md#an-arbitrary-absolute-premium-for-joining-0-on-the-printed-matrix), we obtain the following joint quantifiers on the printed additive benchmark:
$$
       0<\tau\le10^{-6},\qquad D=J_{30}\ge20\tau
       \quad\Longrightarrow\quad\text{an original uniform-equilibrium payoff.}
$$
All other participant awards equal $\tau$ and own singleton levels can be any signed numbers. In particular the smallness bound is independent of arbitrarily large $D$ on one fixed positive-$\tau$ table family. The earlier relative-premium argument for $1<D/\tau<20$ has a threshold depending on the ratio, so this result alone does not provide the same uniformity there.

Use solo 2 of total hazard $s=2t/(1+2t)$, solo 3 of total hazard $t$, the increasing sequence of proper $013$ triples, and one final solo-1 hazard $h=t/[1+3t+\tau(1+2t)]$, with $1/100\le t\le4/5$. The target at solo 2 is $b=(y,0,0,2s)$ where $y=t/(1+2t)$. At the final solo 1 the honest values in player order are $(\tau h,0,2h,B_*)$, where
$$
 B_*=2s(1-h)-h=(3+4\tau)h<3/4 .
$$
The last inequality follows from monotonicity of $h$ in $t$ and the upper bound $t=4/5$. Row 0 is indifferent by the odds $h/(1-h)=y/(1+\tau)$, row 1 is indifferent with value zero, row 2 strictly prefers Wait, and row 3 prefers Wait to its offer $\tau h$. The variable price $D$ does not enter this date.

For a nonnegative triple continuation $(b_0,b_1,b_3)$ set $p,q,v$ to the prospective hazards of 0,1,3. Inverting the three actual Wait indifferences amounts to
$$
 p(v)=\frac{b_1+(2-\tau-b_1)v}{1+(b_1+\tau)(1-v)},\qquad
 q(v)=\frac{b_0+(3-\tau-b_0)v}{1+(b_0+\tau)(1-v)},
$$
$$
 b_3=\frac{Dp}{1-p}+\frac{p+(1+\tau)q}{(1-p)(1-q)}.                \tag{11}
$$
The new actual values of the three active players are
$$
 b'_0=\tau(q+v-qv),\qquad b'_1=\tau(p+v-pv),\qquad
 b'_3=Dp(1-q)+\tau q .
$$
Start from $(b_0,b_1,b_3)=(\tau h,0,B_*)$. We prove that (11) can be inverted positively at every step, uniformly in the indicated parameter range.

Whenever $0\le b_1\le b_0\le\tau$, the first two fractions are increasing in $v$ on $[0,(1+\tau)/3)$. There $p\le q<1$: for the formula with coefficient 3 the derivative with respect to its input is proportional to $(1-v)(1+\tau-3v)>0$, while swapping coefficient 3 for 2 reduces the numerator. Also $v\le p$, since the numerator for $p-v$ is $b_1(1-v)^2+v(1-2\tau+\tau v)$. As $v\uparrow(1+\tau)/3$, $q\to1$, so the right side of (11) increases from its value at zero to infinity. At zero its value is exactly
$$
 m(b_0,b_1)=b_0+(D+1)b_1/(1+\tau)+(2+\tau)b_0b_1/(1+\tau)^2 .
$$
At the first input this is $\tau h<B_*$. At any successful inversion, (11) gives
$$
 b_3-b'_3=p+q+[1-(1-p)(1-q)]b_3\ \ge p+q .
$$
Thus $p+q\le b_3\le B_*<3/4$ and $0\le b'_1\le b'_0\le\tau$. For its new input $b'_3-b'_0=Dp(1-q)-\tau v(1-q)$. Since $q<3/4$, $v\le p$, and $b'_1\le2\tau p$, we obtain
$$
 b'_3-m(b'_0,b'_1)\ge p[D(1/4-2\tau)-3\tau-4\tau^2]>0 .
$$
Here the cross deduction is at most $4\tau^2p$ because $(2+\tau)/(1+\tau)^2\le2$. This proves the induction with a unique positive, proper inverse at every step. In particular $p,q,v>0$ on every produced triple.

Summing the decrement gives $\sum(p+q+v)\le2B_*$. At fixed $D,\tau$ the convergence is uniform in $t$: $b'_3\le\max(D,\tau)(p+q)$ implies geometric decrease of $b_3$ with ratio at most $\max(D,\tau)/(1+\max(D,\tau))<1$. We do not require a common decay rate in $D$. The three active entrance values tend to zero. At every triple the quiet-2 passive contribution $-p+2q-v$ is nonnegative by $v\le p\le q$. All honest quiet-2 values are therefore at least $2h$ times survival to the final solo-1 row. Since every hazard is below $3/4$, that survival is at least $\exp[-4\sum(p+q+v)]\ge\exp(-8B_*)>\exp(-6)$. On the whole $t$ interval $h>0.009$, so the lower bound exceeds the offer $\tau\le10^{-6}$. Let $U(t)$ be the limiting entrance value for 2. Finite recursions are continuous and the uniform tail estimate gives continuity at each fixed $D,\tau$.

At $t=1/100$ use the sharper survival bound $1-2B_*$, valid by the union bound. There $h>0.009$, $B_*<0.031$, hence $U(t)\ge2h(1-2B_*)>1/99$. At $t=4/5$, $U(t)\le2<4$, since all possible passive row-2 rewards on these phases are at most two. Therefore an interior root satisfies $U(t)=t/(1-t)$. At this root the resulting entrance vector $(0,0,t/(1-t),0)$ and the subsequent solo-3 and solo-2 values close exactly as in the earlier benchmark. Subdivide the two solos and truncate the backward triple accumulation. A single deletion preserves at least one of those two positive solo hazards per tour, all quiet values at the solo endpoints are nonnegative, and the sole seam tends to zero. The same finite-deadline calculation gives the fixed target $\ell+b$ for that table before accuracy is chosen. The source produces an equilibrium even as $D$ ranges far beyond what the pure stationary comparisons can realize.

## One small premium threshold for every real price on the printed line

On the same printed additive family there exists $\tau_0>0$ such that **for every** $0<\tau<\tau_0$ and **every real** $D=J_{30}$ the original game has a uniform-equilibrium payoff at every vector of signed own singleton levels. This is an entire unbounded one-coordinate fiber at fixed other rewards. In fact 21 more higher receipts are independently arbitrary: in each of rows 0,1,3, all seven nonsingleton awards on coalitions containing 2 may be preassigned freely. They enter no 01 or 013 block comparison; their only possible effect on those recipients' deviations is on a solo-2 substep, whose hazard can be made arbitrarily small at the fixed table. The remaining 22 higher receipts are as specified by the benchmark. The stationary exclusion above concerns the original additive benchmark, with own levels one. This section treats the missing uniformity when $D/\tau$ approaches one from above.

For every real $D\le\tau$, including arbitrarily negative prices, use the original pair-only entrance at $D=\tau$ without changing the prescription. Coalition 03 never occurs on prescribed play, and decreasing its row-3 award only lowers player 3's payoff under any unilateral replacement. Other players' gains do not involve row 3's reward. Thus the complete target and all uniform estimates for that prescription carry over. This monotonicity argument, pointed out by CODEX_EXHAUSTION, also avoids any restriction on the mixed coefficient in (10) at very negative $D$. For $D\ge20\tau$ use the preceding theorem. It remains to treat $D=(1+\delta)\tau$, $0<\delta\le19$, at a threshold independent of $\delta$.

Retain the printed $(s,t)$ tube, the same two solo phases and the final part of the 01 chain, stages $m,m-1,\ldots,0$ in chronological order. The pair hazards and odds remain $p_n,q_n$ and $U_n,V_n$, with $r=\tau/(1+\tau)$. There exist absolute $0<c<C<\infty$ with $c r^n\le U_n,V_n\le Cr^n$ on the full macro rectangle, uniformly for small $\tau$ and all $n$. Indeed either odds $u_n$ equals $r^nu_0/[1+u_0(1-r^n)/(1-r)]$ and the two initial odds are bounded away from zero and infinity. Also $1\le q_n/p_n\le M_0$ for a fixed $M_0$, by the odds bounds and the increasing odds recursion. Define $K=2+\tau+(1+\delta)\tau/r^2$ and take the **largest** $m\ge0$ such that $\min_{s,t}V_m\ge\delta/K$. It exists for all small $\tau$ since $\delta/K\le19\tau$, and tends to a finite index for each fixed $\tau,\delta>0$. This integer is chosen over the full rectangle before finding a macro root. At all retained indices $n\ge1$ the quiet-3 pair slack defect divided by $H_n$ is $U_n(\delta-KV_n)\le0$. Maximality gives $c r^{m+1}<\delta/K\le\delta\tau$, hence $p_m,q_m\le C'\delta$ uniformly.

At the stage-$m$ switch prescribe the row-3 continuation for the next earlier triple to be
$$
 L_m=m_0(\tau q_m,\tau p_m)+\tau\delta p_m,\qquad
 m_0(a,b)=a+(D+1)b/(1+\tau)+(2+\tau)ab/(1+\tau)^2 .
$$
This is the minimum third input in (11) at a zero hazard of 3, plus a positive steering term. It exceeds the actual stage-$m$ joining offer $\tau[(1+\delta)p_m(1-q_m)+q_m]$, since $(D+1)/(1+\tau)=1+\delta r$. Impose the macro equation $w_{3,m}=L_m$ with $w_{3,m}$ computed by actual pair Wait recursions from the final solo-2 annotation. At equality the positive slack propagates chronologically over the remaining pair stages, since each of their backward defects is nonpositive.

We prove existence of the infinite earlier 013 chain uniformly, including as $\delta\downarrow0$. The three inputs at the first triple inversion are $(\tau q_m,\tau p_m,L_m)$. The right side of (11), with the first two hazards eliminated, has derivative $5+O(\tau)$ in its third-hazard parameter near zero on a fixed $O(\tau)$ neighborhood, uniformly since $D\le20\tau$. Thus this inversion has
$$
 v'=\tau\delta p_m(1/5+O(\tau)),\quad
 p'=\tau p_m[1/(1+\tau)+O(\tau)+\delta(2/5+O(\tau))],\quad
 q'=\tau p_m[(q_m/p_m)/(1+\tau)+O(\tau)+\delta(3/5+O(\tau))].
$$
Here the expression for $v'$ follows from the mean value theorem applied to the excess over the exact minimum $m_0$, so its error remains proportional to $\delta$ at arbitrarily small $\delta$. The first two formulas of (11) give the other two estimates. They put the new triple in the cone $1/2\le q'/p'\le M$, $0<v'/(\delta p')<1/3$ for a fixed $M>M_0+3$. Moreover $p'/\delta\le C''\tau$ by the choice of $m$.

For completeness the following uniform scaled inverse calculation proves that the cone is invariant at all subsequent stages. Write a current triple as
$$
 p=\delta h,\qquad q=\delta hY,\qquad v=\delta^2hZ,\qquad
 1/2\le Y\le M,\quad 0\le Z\le1/3 .
$$
In (11) use the true input $b_0=\tau(q+v-qv), b_1=\tau(p+v-pv), b_3=Dp(1-q)+\tau q$. Write the earlier hazards $p'=\tau\delta hP$, $q'=\tau\delta hQ$, $v'=\tau\delta^2hW$. The first two fractions give $P,Q$ as analytic functions of $\tau,\delta,h,Y,Z,W$ near the compact set $\tau=h=0$, also at $\delta=0$. At $\delta=0$ their values are $P=1/(1+\tau),Q=Y/(1+\tau)$. To check the remaining scaling explicitly, divide the third equation by $\tau\delta h$ and put its left side minus right side equal to
$$
 1+\delta+Y-\delta hY(1+\delta)
 -\frac{D P}{1-\tau\delta hP}
 -\frac{P+(1+\tau)Q}{(1-\tau\delta hP)(1-\tau\delta hQ)} .
$$
This analytic function vanishes identically at $\delta=0$ for every admissible $\tau,h,Y,Z,W$, since $D=\tau$ there. Divide once more by $\delta$ by analytic extension. At $\tau=h=0$ the first two equations read $P=1+\delta(Z+2W)$ and $Q=Y+\delta(Z+3W)$. Thus the extended final equation is $1-2Z-5W=0$, for every $0\le\delta\le19$. Its derivative $-5$ gives a common analytic implicit branch on a neighborhood of the compact angular and $\delta$ range. By the same analytic divisibility the functions
$$
 A=(P-1/(1+\tau))/\delta,\qquad B=(Q-Y/(1+\tau))/\delta
$$
are regular at $\delta=0$. At $\tau=h=0$ their values are $(2+Z)/5,(3-Z)/5$. Consequently at all sufficiently small $\tau,h$ uniformly there are bounds $0.35<A<0.50$, $0.50<B<0.65$, and $0.04<W<0.22$. The new ratio $Q/P$ lies between $Y$ and $B/A$ as a convex combination, so remains in $[1/2,M]$. The new third ratio $v'/(\delta p')=W/P$ lies in $(0,1/3)$ as $P\ge1/(1+\tau)$. The new $p'/\delta=\tau hP\le(1+19/2)\tau h$ contracts by at least a factor two after decreasing the common $\tau$ threshold. This proves proper, positive solvability of the infinitely many triple stages, with aggregate hazard $O(\tau)$ uniformly in $m$ and $\delta$.

For each fixed pair $(\delta,\tau)$ the switching index is constant throughout the macro rectangle, so all fields are continuous in $(s,t)$. For the actual second macro equation propagate row 2 through every retained pair and then through all the earlier triples to the entrance, requiring $w_{2,\infty}=t/(1-t)$. The aggregate mass of every pair except stage 0 is $O(\tau)$ and that of all triples is $O(\tau)$ uniformly; also $L_m=O(\tau)$. Therefore the two macro fields converge uniformly to the rational tube fields used for the common-premium benchmark, independently of the varying $m,\delta$. The two strict boundary tests persist at a single $\tau_0>0$, and an actual root exists. At every pair and triple the real quiet-2 value is within $O(\tau)$ of its uniformly positive entrance. The actual offers of all three active owners at the truncated entrance tend to zero, since for this fixed game all their receipts are finite. Diffuse both solo phases and truncate the triples as above; the only seam discrepancy vanishes and uniform absorption over unilateral deletions gives the fixed target $\ell+b$ at the selected root. Together with the two outer ranges this covers the whole real $D$ line simultaneously.

## Every hard magnitude on the large-price and small-premium quadrant

Fix the original signed singleton levels and **any hard W1 magnitude** with $R=f/k<c/b$. Fix arbitrarily all eleven nonsingleton receipts of player 2 and all seven nonsingleton receipts on coalitions containing 2 in each of the other three rows. These **32 independent real parameters** are chosen before the thresholds. Within the remaining coalition $013$ subgame make the three passive pair rewards additive, put the eight nonsingleton participant receipts other than $J_{30}$ equal to $\tau$, and put $J_{30}=D$. There exist finite $D_0$ and $\tau_0>0$ such that **all** $D>D_0$, $0<\tau<\tau_0$ admit original UE. Thresholds may depend on every fixed entry. The independent [stationary exterior](CODEX_EXHAUSTION__COUPLED_ENTRY_PRICES_ON_WITNESS_ONE.md) applies on all complementary hard magnitudes $R\ge c/b$, since then $S=c-bR-ai/g<0$. Its strict boundary tests at the zero-premium base persist uniformly as the eight remaining premiums tend to zero. Thus the same quadrant conclusion holds at every hard W1 magnitude. Here we prove the physical return in the first sector, including $S\ge0$.

Use the preceding three-solo construction, now in the printed general-magnitude notation. Let $s=Rt/(1+Rt)$, $y=t(c-bR)/(1+Rt)$, and take the final solo-1 hazard $h$ of odds $y/(a+\tau)$. Its following solo-2 start has values $(y,0,0,ls)$, while the values just before solo 1 are $(\tau h,0,gh,B_*)$ with
$$
       B_*=ls(1-h)-d_1h=\big[lR(a+\tau)/(c-bR)-d_1\big]h.
$$
The bracket is bounded above and uniformly bounded away from zero: at the hard bottom right side $d_1(c-bR)/a-lR<0$ from the positive inverse column. The final solo 1 will also be subdivided. Every endpoint listed above is nonnegative, so no restriction on $J_{21}$ or any other reward for entering that solo is needed. In particular the large $D$ will only matter at the prescribed 013 triples.

Write their hazards as $(u,v,w)$ for owners 0,1,3. From a nonnegative input $(b_0,b_1,b_3)$ the indifference inverse is
$$
 u=\frac{b_1+(f-\tau-b_1)w}{d+(b_1+\tau)(1-w)},\qquad
 v=\frac{b_0+(c-\tau-b_0)w}{a+(b_0+\tau)(1-w)},\qquad
 b_3=\frac{Du}{1-u}+\frac{d_0u+(d_1+\tau)v}{(1-u)(1-v)}.          \tag{12}
$$
The output is $b'_0=\tau(v+w-vw)$, $b'_1=\tau(u+w-uw)$, $b'_3=Du(1-v)+\tau v$. The first input is $(\tau h,0,B_*)$. All constants below depend on the fixed data only and may increase between inequalities. Choose $D$ sufficiently large and then a common small upper bound on $\tau$ independent of $D$ above that cutoff.

For $0\le b_i\le\tau$ in the first two coordinates there is a fixed interval $0\le w\le\eta$ on which both fractions in (12) increase with derivatives bounded above and away from zero, and both are below $1/2$. This follows from the explicit fractions, whose derivatives at $\tau=b_0=b_1=0$ are $f/d,c/a$. At its far end $u\ge c_0\eta>0$, so the last right side of (12) exceeds a fixed upper bound on $B_*$ when $D$ is large. At zero its value is at most $C[(D+1)b_1+b_0]$, by expanding in the odds $b_1/(d+\tau),b_0/(a+\tau)$ (their product has bounded coefficient). Thus the first positive proper inversion exists since $B_*\ge c_1 h$ and its minimum is $O(\tau h)$. Each successful inversion has
$$
 w\le Cu,\quad v\le C(b_0+u),\quad u\le b_3/D,\quad
 b_3-b'_3=d_0u+d_1v+[1-(1-u)(1-v)]b_3\ge c_2(u+v).
$$
All subsequent inputs therefore satisfy $b_3\le B_*$. On this interval (12) also gives $b_3\le C(Du+b_0)$. At the first inversion this implies $u\ge c_3h/D$ and hence $v\le Du$, after increasing $D_0$ and decreasing $\tau_0$.

Suppose $v\le Du$ holds at a produced triple. At the next input the minimum at $w'=0$ is at most $C[(D+1)\tau(u+w)+\tau(v+w)]\le C'\tau Du$, whereas $b'_3\ge Du/2$. This gives a proper next inversion. Moreover $Du/2\le b'_3\le C(Du'+b'_0)\le C Du'+C'\tau Du$, forcing $u'\ge c_4u$. Then $v'\le C(b'_0+u')\le C'\tau Du+Cu'\le Du'$ for common large $D$ and small $\tau$. This closes the induction. Throughout the stream
$$
 \max(u,v,w)\le C(\tau+1/D),\qquad \sum(u+v+w)\le C B_* .
$$
For each fixed finite $D,\tau$ the positive decrement and $b'_3\le (D+\tau)(u+v)$ bound its decay ratio strictly below one, uniformly in $t$; hence total-hazard tails shrink uniformly. The three active entrance values vanish. The stream is continuous in $t$ on every compact positive $t$ interval.

Let $U(t)$ be the observer-2 entrance obtained by propagating the true passive receipts back from $gh$. Write $L=-p f/d+g c/a-i$, $K=d_0 f/d+d_1 c/a>0$. The singleton part of its passive numerator at a triple is $-p u+g v-iw$. Any difference between its actual passive expectation and that additive expression is bounded by $C_2 (u+v+w)^2$, even for arbitrary fixed passive higher receipts, by the union bound on two rival draws. The first two equations in (12) give
$$
 \sum|u-(f/d)w|+\sum|v-(c/a)w|\le C\tau h .
$$
Indeed each first-coordinate error is at most $C(b_1+\tau w)$, similarly the second uses $b_0$. Except at the initial input these costs are at most $C\tau$ times the preceding triple's total hazards. At the initial input only $\tau h$ is added, and $B_*\le Ch$. Consequently the total absolute error of the passive expectations from $L w$ is bounded by $C[\tau+\max(u+v+w)]h$. This bound holds on every subinterval of the stream as well.

The following small-$t$ test supplies the macro crossing without a sign assumption on $L$. Uniformly in large $D$ and small $\tau$, every triple's size is $O(t)$ since $h=O(t)$ and the sum is $O(h)$. Summing the row-3 decrement gives $K\sum w=B_*+O(\tau t+t^2)$: the accumulated additional term involving $b_3$ is $O(B_*^2)$, and the two singleton-ratio errors have just been bounded. Triple survival products are $1-O(t)$ on each subinterval. Thus
$$
 U(t)=gh+L B_*/K+O(\tau t+t^2).
$$
Put $H=(c-bR)/a>0$, $J=(lR-d_1H)/K>0$. At small $t$, $h=Ht+O(\tau t+t^2)$ and $B_*/K=Jt+O(\tau t+t^2)$. The vector
$$
 m=((f/d)J,\ H+(c/a)J,\ R,\ 1+J)
$$
is strictly positive and gives $(Gm)_0=(Gm)_1=(Gm)_3=0$ by the definitions of $H,R,J$. As $G^{-1}e_2>0$, $(Gm)_2=gH+LJ-i$ must be strictly positive. This proves at some fixed sufficiently small $t_{\rm low}>0$ that $U(t)>it/(1-t)$ uniformly for sufficiently small $\tau$. At a fixed $t_{\rm high}<1$ near one the reverse inequality holds by bounded passive endpoint and outcome values. A continuous interior root follows for each $D,\tau$.

At the root every quiet-2 comparison must hold individually. If $L\ge0$, on every suffix the sum of negative passive contributions is $O((\tau+1/D)h)$, and the actual value is at least $gh$ times the aggregate triple survival minus that error. Aggregate survival is uniformly positive because the hazards are individually below $1/2$ and have bounded sum. Also $h$ has a positive lower bound on the chosen macro interval. If $L<0$, on every prefix the sum of positive passive contributions is $O((\tau+1/D)h)$. The positive entrance $it/(1-t)$ is therefore at most that error plus the reach-weighted value at any selected triple. In either case all actual Wait values are uniformly bounded below by a fixed positive number for large $D$ and small $\tau$. Every instantaneous Quit offer of 2 is bounded above by $M_2(u+v+w)=O(\tau+1/D)$ for a finite bound $M_2$ on its preassigned participating receipts. This proves all quiet guards on the original eleven-coordinate row.

Subdividing the three solos preserves their Wait recursions and lets every quiet player interpolate between nonnegative endpoints. Its single immediate-offer error is at most the maximum absolute entering award times the subhazard, including at solo 1 with unrestricted $J_{21}$. Those prices may affect the subdivision length chosen for an accuracy, since the table and $D$ have already been fixed. The three active rows never encounter any of their seven further awards in or against a prescribed 013 pulse. Truncation and geometric survival after any deletion again give the fixed target $\ell+(y,0,0,ls)$ in the physical-return sector. The stationary sector has its own stationary target.

## Two negative core receipts impose an additional condition on a triple entrance

For a different actual W1 residual, take the printed additive table and own levels one. Set $J_{01}=J_{10}=-\tau$ and give all other nonsingleton participants $+\tau$, for small $\tau>0$. This perturbation still has the stationary, compulsory-collision and near-sure gaps inherited from the zero table. Both pair-only core predecessor odds would be negative after a proper joint 01 pulse. The [seven-coalition single-recipient test](../revisit/ONE_JOINING_PAYOFF_ON_EVERY_FOUR_PLAYER_SINGLETON_MATRIX.md#one-positive-joining-entry-and-three-unrestricted-recipient-rows) fails for every choice of recipient: its singleton inequality at that recipient's positive donor requires a joining award at least the positive singleton for every multiplier $c\ge1$, whereas on this table the award is $+\tau<1$. Neither condition singles out a relabelling that supplies UE. This discussion leaves unrestricted existence on this signed-core example open.

For an all-active 013 pulse write $z=(p,q,v)$ for its hazards. Its three actual Quit offers divided by $\tau$ are
$$
 m(z)=(-q+v+qv,\ -p+v+pv,\ p+q-pq).
$$
With passive singleton submatrix $G_c=G_{013}$ and diagonal rival blank matrix $H$, the true input is $I_\tau(z)=H(z)^{-1}(\tau m(z)-G_cz)$. For small vectors the unique nearby predecessor is $F_\tau(z)=I_\tau^{-1}(\tau m(z))$, by invertibility of $G_c$. There is a necessary scalar condition for positive infinite small predecessors. Write $s=p+q$, $b=v-2s/7$, $e=2p-q-v$. The matrix $B=(-G_c)^{-1}Dm(0)$ maps these coordinates to $(s,-2b/5,-e)$. Indeed in hazards its rows are $(-1,4,1)/5,(6,1,-1)/5,(2,2,-2)/5$. In particular the true derivative $(1+\tau B)^{-1}\tau B$ has multipliers
$$
 \lambda=\tau/(1+\tau),\qquad \mu=(-2\tau/5)/(1-2\tau/5),
 \qquad \nu=-\tau/(1-\tau).
$$
In these linear coordinates $F_\tau$ is its derivative plus a remainder bounded by $C\tau\|z\|^2$ with derivative bounded by $C\tau\|z\|$ on a uniform small ball, by analyticity and the factor $\tau$ in its argument.

In particular, **any infinite chain of positive predecessors staying in the local ball satisfies $|e|\le C s^2$ at each stage**, with absolute constants for small $\tau$. Here and below an infinite local entrance means actual positive hazards solving those exact recursions; the local criterion does not exclude finite chains that switch support. To see the bound, positivity of the next third hazard gives $v\le C_1s$. Otherwise the linear third component is strictly negative of order $\tau v$, uniformly for small $\tau$, since the third row of $B$ is $(2,2,-2)/5$; the nonlinear remainder on a small ball cannot cover it. Consequently $s_{n+1}=\lambda s_n[1+O(s_n)]$ at every predecessor. The hazards shrink geometrically, and summing $s_j$ and multiplying the factors $1+O(s_j)$ gives $s_n\le C_2\lambda^n s_0$. Now $e_{n+1}=\nu e_n+O(\tau s_n^2)$ and $|e_n|\le C_3s_n$. For each fixed $\tau>0$, $\lambda<|\nu|$, so $e_n/\nu^n\to0$. Summing the errors backwards gives $|e_0|\le C_4(\tau/|\nu|)s_0^2/(1-\lambda^2/|\nu|)$ as claimed. The estimate remains uniform as $\tau\downarrow0$, even though $\lambda/|\nu|\uparrow1$.

This condition precludes directly transplanting the previous $R=2$ final-solo-1 construction with a proper triple as its last material row and only smaller 013 predecessors. More precisely, there is no sequence $\tau\downarrow0$ of such exact-return data with $t$ in a fixed compact subinterval of $(0,1)$, all the earlier triples generated on the local inverse branch, and all final-solo guards satisfied. The short proof reveals the sign obstruction. At zero premium take a subsequential limit of the last triple and final solo-1 hazard $h$. The final solo-2 value is $(y,0,0,2s)$ with $s=2t/(1+2t),\ y=t/(1+2t)$. At the final solo 1, row 0 must have $b_0=(1-h)y-h\ge0$ in the limit. Row 1 has zero continuation there and row 3 has $b_3=2s(1-h)-h$. Thus $b_3-b_0=(2s-y)(1-h)>0$, uniformly: the row-0 guard bounds $h$ away from one. The polynomial last-triple indifferences pass to the limit even at an initially unidentified boundary point.

Last-triple indifference gives $p=2v$, $q-3v=b_0(1-q)(1-v)\ge0$, and $p+q=b_3(1-p)(1-q)$. They already imply $q<1$, since $q=1$ contradicts the third equality. They imply $v>0$, for $v=0$ would give $p=0$ and $b_0=b_3=q/(1-q)$. At its next earlier triple $z'$, local inversion gives $z'=\tau(-G_c)^{-1}m(z)+O(\tau^2)$, uniformly for bounded last hazards. Applying the small-predecessor bound to $z'$ and dividing by $\tau$ forces $2m_1(z)-m_0(z)=0$, since $e((-G_c)^{-1}w)=2w_1-w_0$. Instead,
$$
 2m_1(z)-m_0(z)=q-2p+v+(2p-q)v=(q-3v)(1-v)+v^2>0 .
$$
This is a strict failure of the named return and is not a lower bound on arbitrary strategy regret. An entrance that switches support within the growing sequence could avoid the local recurrence, and another final continuation could change this scalar comparison.

## The large hostile price with 38 arbitrary transverse entries

In the quadrant theorem above, preassign **all 38** entries other than the six ordered pair joining rewards within 013. Write the five prices other than $D=J_{30}$ as $j_{01},j_{03},j_{10},j_{13},j_{31}$. The same conclusion holds simultaneously for all five prices in $[0,\tau_0]$ and all $D>D_0$. Thresholds may depend on the 38 entries. For $S<0$ use the stationary exterior with the five bounded parameters on a compact box: its zero limiting face depends only on singleton magnitudes, and the strict boundary estimates are uniform over bounded transverse coordinates. We give the physical proof for $f/k<c/b$.

Write $T_i=Z_i(013)$ and $R_i$ for the passive receipt on the other two core players minus the sum of the two corresponding singleton receipts. All six numbers are arbitrary fixed reals. Set $\epsilon=\max j_{ik}$ over the five bounded prices and $E=\epsilon+1/D$. The final solo uses $j_{01}$ in place of $\tau$ for the odds and the input $(j_{01}h,0,B_*)$. Constants below are uniform over this box. For signed continuation inputs the inverse for $v$ now reads
$$
 v=\frac{b_0(1-w)+(c-j_{03})w}
 {a+j_{01}+b_0(1-w)+(T_0-j_{01}-j_{03}-R_0)w}.
$$
For $u$ replace $(0,1,a,c)$ by $(1,0,d,f)$ in the corresponding data. The third inverse equation is
$$
 b_3=Du/(1-u)+[d_0u+(d_1+j_{31})v+(T_3-j_{31}-R_3)uv]/[(1-u)(1-v)].
$$
On a sufficiently small fixed box in $w,|b_0|,|b_1|,\epsilon$, both fractions increase with slopes bounded above and away from zero. On its physical part the bracket is positive for $u+v>0$ and dominates a fixed positive multiple of $u+v$. The full third right side increases strictly, since the derivative of its bounded second term is bounded and the first derivative is at least a positive constant times $D$. At the fixed upper endpoint it exceeds $B_*$ uniformly for large $D$ and sufficiently small inputs.

At its lower physical endpoint $w_{\min}$, where $w,u,v$ first become jointly nonnegative, monotonicity gives $w_{\min}\le C[(b_0)_-+(b_1)_-]$, $u_{\min}\le C(|b_1|+w_{\min})$, $v_{\min}\le C(|b_0|+w_{\min})$. The initial third minimum is $O(\epsilon h)$, so there is a strictly proper first inverse. It has $u\ge c_*h/D$, $w\le Cu$, $v\le Du$, and $\max(u,v,w)\le C E$, by the same endpoint bounds as (12). Here and below a strict interior root has positive $w,u,v$ even when a bounded price is zero.

For clarity the following induction keeps constants independent of the pulse index. Choose $K$ large and fixed so that $w\le Ku$ initially and $K$ exceeds twice the upper bound for the reciprocal slope of $u(w)$ times its bounded numerator normalization (equivalently use $w\le C(u+|b_1|)$). Suppose $w\le Ku$, $v\le Du$, and $u,v,w$ lie in the fixed small box. By positivity of the bracket $u\le B_*/D$. The output is $b'_0=j_{01}v(1-w)+j_{03}w(1-v)+T_0vw$, with a matching formula for $b'_1$. Thus
$$
 |b'_1|\le C_K E u,\quad |b'_0|\le C_K E(v+u),\quad
 (b'_0)_-+(b'_1)_-\le C_K(v+u)u.
$$
The third output $Du(1-v)+j_{31}v(1-u)+T_3uv$ is at least $Du/2$. The decrement $b_3-b'_3=d_0u+d_1v-R_3uv+[1-(1-u)(1-v)]b_3$ dominates $c_*(u+v)$, keeping $b'_3\le B_*$. At the lower physical endpoint of the next inversion the third minimum is bounded by $C_K D(E+v+u)u$. Choose the working upper bound on $v$ sufficiently small after $K$ is fixed. The minimum is strictly below $Du/2$. The upper test persists, since both signed inputs are small. At the proper inverse, $v'\le C(|b'_0|+|b'_1|+u')$, so $Du/2\le C Du'+C_K E Du$, yielding $u'\ge c_* u$ with $c_*$ independent of $K$ once $E$ is sufficiently small. This gives $w'\le C(u'+C_K E u)\le Ku'$ and $v'\le C u'+C_K E Du\le Du'$. Finally $u'\le B_*/D$ and $v'\le C/D+C_K E(v+u)$ preserve any sufficiently small fixed upper bound on $v$ and give $v'=O(E)$ (also true initially). This closes the induction, including the signed input issue.

The total size, geometric tails for fixed parameters, and continuity follow from the same decrement as before, using $b'_3\le C(D+1)(u+v)$. In the two first inverse equations the deviations $|u-fw/d|,|v-cw/a|$ are bounded in sum by $C[|b_0|+|b_1|+\epsilon w+(u+v+w)^2]$. The sum over the stream is $O(Eh)$, and at small $t$ it is $O(\epsilon t+t^2)$ by using total size $O(t)$ to bound each quadratic term. The macro crossing, positive row-2 margin, diffuse solo rows, and truncation therefore apply verbatim. Although the core entrance values on a few individual mixing rows can be negative, the two original actions there are exactly indifferent; the tail values at the entrance still vanish. No uniformity over the 38 preassigned reals is needed.

The fifth bounded price $j_{31}$ can in fact be preassigned as an **arbitrary real**, raising the independent transverse count to **39**. In the physical proof choose a fixed $0<\kappa<1/(8+8|j_{31}|)$ and strengthen $v\le Du$ to $v\le\kappa Du$. The initial bound $v\le C(\epsilon h+u)$ with $u\ge c_*h/D$ gives the strengthened inequality. To see the initial lower bound even when the third bracket is signed, use $B_*\le C Du+C\epsilon h$ at the root. At all physical roots $u\le (B_*+C)/D$ since the signed second fraction stays bounded on the fixed small box. The third output still exceeds $Du/2$ for small hazards, by the strengthened bound and $|T_3|uv=o(Du)$. Both derivative and endpoint tests continue to hold using absolute upper estimates on the signed second term. The decrement involves $R_3$ alone and stays positive. For the new root the existing inequality $v'\le C u'+C_K E Du$ yields $v'\le\kappa Du'$ after shrinking $E$ and increasing $D_0$ as a function of $\kappa$. All other estimates survive with constants allowed to depend on $j_{31}$. The stationary exterior on the complementary sector already permits this fixed transverse receipt.

In fact the four small prices may vary **on both sides of zero**. Use final solo-1 total odds $y/a$, making its initial continuation exactly zero in row 0. Its other endpoint is $y>0$, and the entire solo phase is subdivided. Its native joining fee of either sign only contributes an error bounded by $|j_{01}|$ times a subhazard. The positive $B_*/h$ is now exactly its preceding zero-premium limit. The first inverse starts with $b_0=b_1=0$ and hence both $w$ and $v$ are bounded by $C u$ independently of all four small fees. Use a *fixed* $K$ and preserve $w,v\le K u$. Write $e=\max |j|+1/D$ over the four fees. Both next signed inputs are now bounded in absolute value by $C_K e u$ since all three preceding hazards are at most $K u$ and $u\le C/D$. Consequently $w_{\min},u_{\min},v_{\min}\le C_K e u$ at the next inverse and its minimum is bounded by $C_K e Du$. For fixed $j_{31}$ the third output exceeds $Du/2$ when $D$ is sufficiently large relative to $K$. At the new root $w',v'\le C (u'+C_K e u)$, giving $Du/2\le C Du'+C_K e u$ and $u'\ge c_*u$. The leading constant $C$ and the lower bound $c_*$ can be fixed independently of $K$. Hence both new hazard ratios are bounded by $K$ if $K$ was initially chosen greater than twice the leading constant $C$ and $e$ is then small. This supplies the entire signed box for the same 39 free parameters. It also sharpens the maximum triple size to $O(1/D)$ irrespective of the four small prices.
