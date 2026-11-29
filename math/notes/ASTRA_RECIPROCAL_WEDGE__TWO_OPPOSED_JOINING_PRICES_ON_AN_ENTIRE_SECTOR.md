# A whole two-price sector of W2 renewals

For every fixed strict W2 singleton matrix there is a choice of higher
rewards, and an open interval of slopes containing $1/2$, with the following
property. For **every** $K\ge0$ and every slope $\rho$ in the interval,
decrease $Z_0(01)$ by $\rho K$ and increase $Z_0(013)$ by $K$. The
resulting game has an exact two-date equilibrium with proper core hazards
on both dates, leaf 0 proper on A only, and leaf 2 quiet. At every $K>0$
the stationary core pair fails. At the base price it ties 0 with the
strictly unfavorable small-entry slope. The sector extends from the base
point to infinity with a single angular interval. Other entries are fixed
after the construction; this is a sufficient family on every singleton
fiber, not a classification of the full W2 fiber.

Use the [two-date core calibration](ASTRA_RECIPROCAL_RENEWAL__A_TWO_DATE_ESCAPE_AT_UNFAVORABLE_RARE_ENTRY.md).
Write $g_i=G_{ij}>0$ for each core and its mate, choose $J_i=2g_i$, and
write $p=(1/2,1/2)$ for the stationary core pair. In physical core order
$(1,3)$ use
$$
 a=(1/4,1/3),\qquad b=(3/4,1/6),\qquad s_0=1/2,
$$
where $a,b$ denote A and B hazards and $s_0$ is 0's A hazard.
In particular $b_3<a_3<p_3$ holds independently of singleton magnitudes.
Calibrate both core equations as in the linked proof with free entries
$X_i=Z_i(0i)$ compensated by $Z_i(013)$. For sufficiently large
$|X_i|$ these equations solve for $a(s),b(s)$ near $s_0$.
For clarity set $L_i(b)=g_i b/(1-b)$ and write the equations for opposing
core coordinates $a_j,b_j$ as
$$
 Q_i^A=L_i(b_j),\qquad
 A_i^A=L_i(b_j)-(1-s)(1-a_j)2g_i b_j.
$$
The second equation has positive derivative on the right in $b_j$ and is
independent of $X_i$. At fixed $a_j$ its implicit $b_j$ derivative in $s$
is given at the chosen point by
$$
 B_j'=\frac{2[b_j/(1-b_j)-a_j-2(1-a_j)b_j]}
 {(1-b_j)^{-2}-(1-a_j)} .
$$
Thus $(B'_1,B'_3)=(13/61,-80/87)$. In the first equation the derivative
of $Q_i^A-L_i(b_j(s,a_j))$ in $a_j$ is $-s_0 X_i/a_j+O(1)$. Its
$s$ derivative at fixed $a_j$ is
$2[L_i(b_j)-2g_i a_j]-L'_i(b_j) B'_j$. For $j=3$ this is
$34g_1/87>0$. Consequently $a_3'(s_0)>0$ for sufficiently large positive
$X_1$. As both $|X_i|$ diverge, $a'\to0$ and $b'\to B'$.

**Independent choice of the unpriced comparisons.** Fix the passive
$U=Z_0(13)$. Use the three free leaf-0 participating values to set its
immediate offers at $p,a,b$ to their respective Never values at the
stationary pair, phase A, and phase B minus a strict margin $d>0$,
respectively. Evaluation of bilinear polynomials with zero constant term
at these three points is invertible (the rows in the basis $q_1,q_3,q_1q_3$
are $(1/2,1/2,1/4),(1/4,1/3,1/12),(3/4,1/6,1/8)$).
Let $E(s)=Q_0^A-W_A$ be the resulting unpriced A advantage on the core
response branch; $E(s_0)=0$. The coefficient of $U$ in $W_A$ is
$f=(a_1a_3+H_A b_1b_3)/(1-H_A H_B)$, with core rival survival $H_A,H_B$
on the two respective phases. It equals $7/43$ at the given point.
In the limit of large compensation the $U$ coefficient in $W_A'$ is
$H_A/(1-H_AH_B)$ times
$$
 b_3 B'_1+b_1B'_3-(7/43)[(1-b_3)B'_1+(1-b_1)B'_3]
 =-147332/228201 .
$$
At fixed $U,d$ the calibrated $Q_0^A$ has derivative tending to zero
since $a'\to0$. Choose $U$ sufficiently positive to make the limiting
$E'(s_0)>0$.

The original stationary rare-entry slope can simultaneously be made
positive. The change of the unpriced immediate-offer polynomial per unit
of $d$ is $(-24q_1+12q_3+24q_1q_3)/13$, preserving the evaluations at
$p,a$ and changing that at $b$ by $-1$. Its $q_1$ derivative at $p$
is $-12/13$. Choose a positive $d$ making the stationary advantage's
$q_1$ derivative nonzero. As in the linked calibration, the coefficient
of $X_3$ in the stationary leaf-hazard derivative of core 3's residual
is $p_1(1-p_1/a_1)\ne0$, and the analogous coefficient for the other core
is nonzero. Take $X_1$ large positive and $X_3$ growing faster in absolute
value with its sign chosen to make the combined stationary entry slope
positive. The previously obtained strict $E'(s_0)>0$ and $a_3'(s_0)>0$
hold at sufficiently large finite choices. Give leaf 2 strict Wait
slack at all three configurations by lowering its free participating
rewards. No test changes a fixed singleton.

**Uniform sector.** At core hazards $q=(q_1,q_3)$ the proposed price change
adds exactly $K C(q,\rho)$ to the immediate offer of 0, where
$$
 C(q,\rho)=q_1[(1+\rho)q_3-\rho].
$$
Never values do not change at fixed core hazards. At $\rho_*=1/2$ the
three signs at $a,b,p$ are zero, strictly negative, strictly positive.
Furthermore $\partial_s C(a(s),\rho_*)|_{s_0}
=a_1(1+\rho_*)a_3'(s_0)>0$. Use $\lambda=K/(1+K)\in[0,1]$,
including the limiting direction. The normalized A advantage is
$(1-\lambda)E(s)+\lambda C(a(s),\rho)$. At $(s_0,\rho_*)$ it vanishes
for every $\lambda$, and all its $s$ derivatives are bounded below by
the smaller of two strictly positive numbers. Choose a small closed
$s$ interval about $s_0$ with opposite strict endpoint signs uniformly
in $\lambda$. Compactness preserves them on a common open interval of
$\rho$. The normalized B advantage stays strictly negative throughout:
at the center its two extremal values are $-d$ and $C(b,\rho_*)<0$.
Shrink the intervals as needed to keep both B slack and the two observer-2
slacks strict. For each $\rho,K$ the intermediate value theorem now yields
a proper common $s$ giving A indifference. The two-date core equations and
all quiet guards apply to these actual hazards. Geometric rival absorption
gives the original signed uniform equilibrium. At the stationary pair
$C(p,\rho)>0$ on the same interval, so its previously tied leaf strictly
prefers to join for every $K>0$.

The angular interval and compact normalized sign margins can be chosen a
little smaller and persist under small changes of the base higher rewards,
using the nonsingular core response equations on the short $s$ interval.
The pair-violation claim for every $K>0$ uses the stated base tie; if the
base has strict Wait slack it only follows after the pair price crosses
that slack.
