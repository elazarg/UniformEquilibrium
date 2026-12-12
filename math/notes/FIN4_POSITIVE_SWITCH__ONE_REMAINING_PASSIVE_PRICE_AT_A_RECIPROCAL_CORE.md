# One remaining passive price at a reciprocal core

Use the positive reciprocal singleton core $C=(1,2)$ and leaf pair $(0,3)$ of the [compact core surface](FIN4_POSITIVE_SWITCH__TWO_FREE_ROWS_FROM_A_COMPACT_CORE_SURFACE.md#six-ordinal-joining-comparisons-all-hard-w9-magnitudes-and-one-large-core-row). Thus each core singleton row is positive against its mate and negative against either leaf. The two-by-two leaf Schur matrix has negative diagonal, positive off-diagonal and negative determinant. Take a hard singleton matrix in any of the six indicated columns. Call a leaf with $G_{32}<0$ player 3. This can always be done since column 2 has a positive core entry and a hard singleton matrix has no nonnegative column. Interchanging the leaves preserves the Schur signs.

Assume the following strict joining comparisons. Core 2 refuses every nonempty rival coalition. Core 1 wants to join when core 2 is present, and wants to join each leaf alone. Its remaining increment $d_1(03)$ can be any real number, including an arbitrarily negative one. The two leaves' increments are arbitrary. All magnitudes are unrestricted at every hard singleton matrix. **Fifteen of the sixteen centered higher passive receipts can be chosen arbitrarily.** For every such game there is a sufficient upper bound on the remaining price $P=Z_1(03)$, depending only on the singleton matrix, the increment $d_1(03)$ and the original row of player 2. Every $P$ on the resulting lower half-line gives an original signed uniform-equilibrium payoff. The remaining higher receipts of row 1 and the entire higher rows 0 and 3 can even be chosen after that bound. All signed own singleton levels are allowed. This ordinary mathematical result has no scale parameter.

Here $d_i(T)=r_i(T+i)-r_i(T)$, $G_{ij}=r_i(j)-r_i(i)$ and $Z_i(T)=r_i(T)-r_i(i)$ on rival coalitions. The strict negative-leaf-pair patterns intersect 2,048 residual complete joining words for each ordered core, including W9 word 100797065. Interchanging the two eligible cores and their orders gives 8,192 in W9 and 4,096 per other eligible singleton column. The [word checker](../experiments/FIN4_TWO_FREE_CORE_SURFACE_WORDS.py) counts intersections with these partial payoff subfamilies. Uniform coverage of the rest of the price line across the 15 other passive receipts remains open. W9 and one orientation of W4 also have positive exteriors on each fixed slice.

## A finite bound from the second core row

For physical odds $x$ let $F_i$ be the odds wait-minus-quit residual
$$
 F_i=\sum_{\varnothing\ne T\subseteq-i}Z_i(T)x_T-
       \left(\sum_{\varnothing\ne T\subseteq-i}x_T\right)
       \left(\sum_{\varnothing\ne T\subseteq-i}d_i(T)x_T\right).
$$
It includes $Z_i(j)=G_{ij}$. In physical probability coordinates multiply by the square of the rival-blank probability to get the continuous physical comparison. On a rival-sure face the physical comparison equals the negative expected joining increment. In particular the physical comparison for player 2 is uniformly strictly positive on the union of all rival-sure faces, by its seven negative increments. The compact zero set of this comparison in its rivals' probability cube stays a positive distance from those faces. Thus at every finite odds zero of $F_2$, all three rival odds are bounded by a number depending only on row 2.

For $0\le\theta\le1$ write
$$
 k_0=\theta/(-G_{10}),\qquad k_3=(1-\theta)/(-G_{13}),\qquad T=k_0+k_3 .
$$
Set $x_0=k_0a$, $x_3=k_3a$, $x_1=y$ and $x_2=w$, all nonnegative. Choose $A$ bounding $a=(-G_{10})x_0+(-G_{13})x_3$ over the above compact row-2 zero set. We may take any larger bound too. Set $T_{\max}=\max_\theta T$, $U_{\max}=\max_\theta k_0k_3$. For example it suffices that
$$
 P\le -A(T_{\max}+A U_{\max})\max(0,-d_1(03)).
$$
Indeed at $w=0$, writing $U=k_0k_3$ and $R=k_0d_1(0)+k_3d_1(3)>0$, one has
$$
 F_1/a=-1+aUP-a(T+aU)[R+aU d_1(03)].
$$
The bound gives $F_1<0$ throughout $0<a\le A$. More generally the proof needs only this strict leaf-only comparison at points of the actual row-2 zero set with $a>0$, so any larger price satisfying that test is allowed.

At the other end, as $w\to\infty$, owner 2 becomes sure. The four positive increments of owner 1 when 2 is present give a uniformly negative physical row-1 comparison on the whole sure-2 face. By compactness there is a finite $W>0$ such that $F_1<0$ for all finite $w\ge W$ and all rival odds, with the bound on $W$ permitted to depend on the whole row of player 1. Thus no solution prescribing owner 1 either proper or quiet can reach this end.

## Material zeros and the two origin tangents

Take $w$ as the homotopy parameter, $0\le w\le W$. On its material part use the coordinates $e=a/w$, $t=y/w$ and $\theta$, and set $J_i=F_i/w$ with the polynomial extension at $w=0$. Consider roots of the three-variable field
$$
 (J_2,\ \min(t,J_1),\ \theta-\min(1,\theta+J_3))
$$
in $e,t\ge0$ and $0\le\theta\le1$. At a material root, child 2 is proper and indifferent subject to the special case in which it has no acting rival at all. Child 1 is proper and indifferent or quiet and waiting optimally. Child 3 is proper if $e>0$ and $\theta<1$, in which case its residual is exactly zero. On $\theta=1$ it is quiet with nonnegative residual. On the boundary $e=0$, the row-2 equation gives $y[G_{21}-yd_2(1)]=0$, hence $y=0$. Then every rival of 2 is quiet, and the third comparison still gives $J_3\ge0$ at every root. This is a physical solo-2 boundary with all child comparisons valid.

All material roots stay in a common finite $(e,t)$ box for this individual game. Away from $w=0$ this follows from the row-2 compact bound. If $w_n\downarrow0$, pass to a convergent subsequence of the bounded $a,y,\theta$. The inequality $F_1\ge0$ excludes any limiting $a>0$ by the leaf-only guard. At $a=0$, the previous row-2 equation forces $y=0$. Near the origin the inequalities give, uniformly in $\theta$,
$$
 0\le G_{12}w-a+O((w+a)^2),\qquad
 0=G_{21}y-C(\theta)a+O((a+y)^2),
 \quad C(\theta)=-G_{20}k_0-G_{23}k_3>0 .
$$
The constants may depend on the actual core tables. Absorbing the quadratic errors gives $a=O(w)$ and $y=O(a)$. Choosing a box with strict room thus encloses all material and limiting roots.

At $w=0$ the first two equations become
$$
 G_{21}t-C(\theta)e=0,\qquad \min(t,G_{12}-e)=0.
$$
Either $e=t=0$ or $e=G_{12}$ with $t=C(\theta)G_{12}/G_{21}>0$. In the first case $J_3=G_{32}<0$, and the final equation has no root anywhere in $0\le\theta\le1$. In the second case the positive core tangent solves both singleton equations. For $v_L=e(k_0,k_3)$ and $B=-G_{CC}^{-1}G_{CL}$ it has $v_C=Bv_L$. Hence $J_3=(Mv_L)_3$ goes affinely from a negative to a positive value as $\theta$ increases. There is precisely one interior root $A_*$ and one upper clipped root $B_*$ at $\theta=1$. The observer residual $J_0$ is positive at $A_*$ by $\det M/M_{33}>0$, and negative at $B_*$ by $M_{00}<0$.

## The component alternative and the signed payoff

The component of $A_*$ must reach $B_*$, $e=0$, or $\theta=0$. If it did not, isolate it from other components in a bounded open neighborhood of the $(e,t,\theta)$ variables varying with $w$. This is possible since the compact root set is semialgebraic and has finitely many compact path-connected components. No artificial clipping is imposed at $\theta=0$. Extend variables slightly past $\theta=1$ and $t=0$ as needed: the defining equations have no roots with $\theta>1$ or $t<0$. The component in question avoids $e=0,\theta=0$, so no extension across these faces can affect it.

On the initial slice the local degree at $A_*$ is $-1$: the first two rows reduce to $(G_{21}t-Ce,G_{12}-e)$ with positive determinant $G_{21}$ in variables $(e,t)$, and the remaining reduced row is $-J_3$ with strictly negative derivative. At $w=W$ there are no roots because $J_1<0$. Degree on the slices of the isolating neighborhood is constant by excision and ordinary homotopy invariance. Locally in $w$ one can take an interior neighborhood of the compact slice zeros with zero-free boundary, and use compactness to discard the rest of the slice for all nearby $w$. This contradicts the zero final degree. No regularity of the material zero set is assumed.

Along a path to $B_*$ the continuous observer residual $J_0$ has a material zero between the opposite signs of the two empty-edge tangents. If the component instead reaches $e=0$ or $\theta=0$, stop there when $J_0\ge0$, since observer 0 actually waits there. A negative value gives an intervening material zero by continuity. At $e>0$, in addition to 2 at least one of the two leaves acts, including if child 1 is quiet. Every replacement therefore leaves a rival with fixed positive hazard. The stationary payoff is uniform at signed levels by geometric absorption. At $e=0$, 2 alone has finite positive odds $w$ and all its rivals' quiet comparisons hold. The [signed finite solo completion](FIN4_POSITIVE_SWITCH__THREE_RATIOS_AT_A_SINGLE_ADVERSE_CORNER.md) with a hostile deadline and a final sure stop by player 2 gives the fixed singleton-2 payoff. None of these conclusions requires a payoff or a stationary profile at the empty edge itself.

## The opposite exterior in W9

In W9 both native positive pairs are eligible cores. For each of the 8,192 residual words choose a witnessing orientation of the low-price result. In its labeling, now regard 03 as the reciprocal core and 1 as a designated leaf. Hold fixed the other independent higher coordinates, including $d_1(03)$. As the passive price $P=Z_1(03)$ varies, the corresponding participant reward moves with it, $Z_1(013)=P+d_1(03)$. These are not two independently fixed native entries along this path. For all sufficiently large $|P|$ the [reciprocal-pair exterior](../revisit/TWO_FREE_ROWS_FROM_A_RECIPROCAL_PAIR.md#an-exterior-theorem-with-an-arbitrary-second-leaf) applies with this designated passive core pair and participant triple. The exterior scale $\max(|P|,\sqrt{|P+d_1(03)|})$ tends to infinity and every prescribed higher entry of 0, 3 and the remainder of row 1 is bounded. The whole row of the other leaf 2 is unrestricted in that exterior. Consequently each such one-dimensional slice leaves at most a bounded interval of this one passive coordinate unresolved. The new lower half-line above has a threshold uniform over the whole of rows 0 and 3. The old exterior threshold instead can depend on those rows, and is independent of row 2. The witnessing pair and hence the last passive coordinate can differ from word to word.

## Eight three-player patterns in the residual words

In fixed labels, the six reduced leaf bits are $d_0(1),d_0(3),d_0(13)$ and $d_3(0),d_3(1),d_3(01)$, with 1 denoting a positive increment. Exactly the following eight pairs survive the full baseline: $(001,010)$, $(001,011)$, $(011,010)$, $(011,011)$, $(100,001)$, $(100,101)$, $(101,001)$, $(101,101)$. Each allows all 256 assignments of the remaining eight leaf signs involving owner 2. The [subcube checker](../experiments/FIN4_TWO_FREE_CORE_SURFACE_WORDS.py) verifies the exact count for every one of the 64 reduced patterns, without assuming independence from those remaining signs. These counts concern joining signs, not the stationarity of the game after deleting player 2. A quiet lift would also have to satisfy its [product opening test](../revisit/WITHDRAWAL_AND_PRODUCT_OPENINGS_FOR_A_QUIET_PLAYER.md). Replacing only the omitted clock need not repair a failing child. [Quantitative limitation of one-clock repair](ASTRA_KERNEL_CLASS__WHEN_AN_INVADING_CLOCK_CAN_REPAIR_A_THREE_PLAYER_CHILD.md) · [Independent signed and component audit](../feedback/FIN4_POSITIVE_SWITCH__ONE_REMAINING_PASSIVE_PRICE_AT_A_RECIPROCAL_CORE__BY_FIN4_ORIGINAL_SOURCE.md)

## A positive tail from a fully proper three-player child

Relabel the volunteer core as $A$, the entirely negative core as $D$, and the leaves as $B,C$. Suppose each leaf sees the other leaf and $D$ with opposite singleton signs. Put $\sigma_B=\operatorname{sgn}G_{BC}=-\operatorname{sgn}G_{BD}$ and $\sigma_C=\operatorname{sgn}G_{CB}=-\operatorname{sgn}G_{CD}$. Require
$$
 \operatorname{sgn}d_B(C)=-\sigma_B,\quad \operatorname{sgn}d_B(D)=\sigma_B,\qquad
 \operatorname{sgn}d_C(B)=-\sigma_C,\quad \operatorname{sgn}d_C(D)=\sigma_C.
$$
Finally assume $d_B(CD)$ has sign $\sigma_B$ or $d_C(BD)$ has sign $\sigma_C$. Swap $B,C$ if necessary so the former holds. The following stationary three-player construction uses no magnitude or passive bounds. At the resulting child profile each of $B,C,D$ is strictly proper. For every choice of the remaining higher coordinates of $A$, every sufficiently large $P=Z_A(BC)$ then yields a signed stationary equilibrium with $A$ quiet. The same child profile works throughout this upper half-line.

With $A$ quiet, take leaf odds $x_B=ta$, $x_C=(1-t)a$ for $0\le t\le1$. The row-$D$ equation divided by $a$ is
$$
 -C_0+a\,t(1-t)Z_D(BC)
 +a[1+t(1-t)a][R+t(1-t)a|d_D(BC)|]=0,
$$
where $C_0=-tG_{DB}-(1-t)G_{DC}>0$ and $R=t|d_D(B)|+(1-t)|d_D(C)|>0$. For $0<t<1$ this polynomial in $a$ has a negative constant and strictly positive quadratic and cubic coefficients. Its linear coefficient is arbitrary. It has a unique positive simple root: if the linear coefficient is negative the derivative increases strictly to a positive value before the polynomial reaches zero. At $t=0,1$ the equation is linear with positive slope. The selected $a(t)>0$ is continuous on the whole closed interval by the implicit function theorem.

Fix $t<1$ and write $y=x_D$. At $y=0$ the actual row-$B$ residual has the sign of $G_{BC}-d_B(C)x_C$, namely $\sigma_B$. Its exact odds residual is a quadratic in $y$ whose leading coefficient is $-(1+x_C)[d_B(D)+x_Cd_B(CD)]$, of the opposite sign. Its constant term is nonzero, so the quadratic has exactly one positive simple root, continuous in $t$. At $t=1$ the equation becomes $y[G_{BD}-d_B(D)y]=0$. The two coefficients have the same sign as written inside the bracket, and its only nonnegative root is $y=0$. The quadratic coefficients are bounded and its leading magnitude stays bounded below, so $y(t)\to0$ as $t\uparrow1$. At $t=0$ the previous strict signs give $y(0)>0$.

On this curve the row-$C$ residual at $t=0$ has sign $\operatorname{sgn}[G_{CD}-d_C(D)y(0)]=-\sigma_C$ since $B$ is absent. At $t=1$ it has sign $\operatorname{sgn}[G_{CB}-d_C(B)a(1)]=\sigma_C$ since $D$ is absent. Its actual polynomial is continuous, including all arbitrary centered higher passive receipts. An interior zero supplies the promised three proper owners. In the full game the remaining wait comparison at this fixed profile is
$$
 P\ge -\frac{F_A\vert_{P=0}}{x_Bx_C},
$$
holding the joining increment $d_A(BC)$ fixed as the participant receipt varies with $P$. All single deletions face a proper rival, so the signed uniform payoff follows. The positive threshold need not have any fixed ordering relative to the earlier negative-price threshold.

The sign prerequisites hold on hard W4 with $(A,D)=(0,3)$, W7 with $(1,3)$, W10 with $(2,1)$, and W9 with either ordering of either eligible core. Among the negative-leaf-pair words the new positive-tail test covers 96 residual words in each of W4 and W7, 192 in W10, and 192 per ordered core in W9. In W7 and W10 these give bounded remaining price intervals at every hard singleton magnitude in those words. In W9 the preceding reciprocal-pair exterior has the same bounded-interval conclusion for the broader set of 8,192 words. In W4 the positive inverse-column exterior in the volunteer-0 orientation already applies to all 2,048 words at its hard magnitudes. The child result additionally supplies a single explicit proper child profile retained at every higher price.

At a fixed proper child profile, let $L$ be the sufficient low-price bound from row 2. The lower and upper producers overlap, hence cover every real $P$, whenever
$$
 x_Bx_D Z_A(BD)+x_Cx_D Z_A(CD)+x_Bx_Cx_D Z_A(BCD)
 + b+x_Bx_C L\ \ge\ 0 ,
$$
where $b$ is the remaining value of $F_A$ with all four higher passive prices set to zero and the seven joining increments fixed. All three displayed weights are strictly positive. In particular any one of the other three passive prices can be taken sufficiently high after the two remaining ones to free $P$ over its entire line. Without this halfspace assumption a [W7 interior price](FIN4_POSITIVE_SWITCH__A_STATIONARY_GAP_INSIDE_THE_W7_PASSIVE_SLICE.md) has a positive stationary-regret gap and a nonstationary sure equilibrium.
