# The opposite core-price cone at every hard W1 and W15 matrix

Let the three core actors have the W1 favorable cycle. Row $i$ receives $f_i>0$ from its favorable rival $F(i)$, $-k_i<0$ from its adverse rival $A(i)$, and $-g_i<0$ from the observer. All receipts are centered at the recipient's own singleton. Write $C$ for the core singleton block and $p$ for the observer's singleton row on the core. Assume $\prod f_i>\prod k_i$, $h=C^{-1}g\gg0$ and $ph>0$. These hold in the stated roles at every potentially failing W1 or W15 singleton matrix. Indeed a failed table has a strictly positive inverse column $z$ with $Gz=e_j$. Since $z_o>0$ and $g_i>0$, each core equation gives $f_i z_{F(i)}>k_i z_{A(i)}$. Multiplying proves strict product dominance. It gives $h>0$ by the positive cyclic linear recursion. The positive determinant needed for failure gives $ph>0$ by the Schur identity. The observer can also have ties under these same numerical tests. For strict mixed observer signs these role placements have canonical positive row masks $(2,4,1,1)$ and $(2,4,1,3)$, namely W1 (one favorable core donor for the observer) and W15 (two). If $ph\le0$, the original table already has a uniform-equilibrium payoff by the determinant theorem. [W1 singleton inequalities](GLOBAL_CASE_SPLIT__UNIFORM_ISOLATION_ON_THE_W1_DEBT_RATIO_FACE.md) · [Signed simplex and determinant condition](UNRESTRICTED_ENDGAME__THE_ENTIRE_SIGNED_CORE_PRICE_SIMPLEX_WITH_A_FREE_OBSERVER_ROW.md)

For the three **positive** marked passive prices $P_i(C_{\rm actors}\setminus\{i\})=Ms_i$, the following test uses only the supplied singleton matrix and direction $s\gg0$. In particular every direction satisfying
$$
                   \sum_i p_i s_i/g_i<0
$$
passes. This is a nonempty open halfspace inside the positive cone since the observer has a hostile singleton in both chambers. It is opposite to the previously established negative simplex. Fix arbitrary finite values of the 28 joining increments, the other thirteen higher passive receipts, and the own levels. For every sufficiently large finite $M$ the original table has a four-proper stationary uniform-equilibrium payoff. The cutoff works uniformly on compact subsets of the passing directions. The observer row is fixed before this cutoff; the negative-simplex theorem has the stronger late-observer quantifier on its own simplex. [Previous negative simplex](UNRESTRICTED_ENDGAME__THE_ENTIRE_SIGNED_CORE_PRICE_SIMPLEX_WITH_A_FREE_OBSERVER_ROW.md)

## A one-variable test on the actual matrix

At each $t>0$, take the unique positive cyclic solution
$$
 x_{F(i)}=\frac{g_it+k_i x_{A(i)}}{f_i+s_i x_{A(i)}}.
$$
The pass condition is $p x(t)<0$ at **some finite** $t$. Each fractional-linear map has a matrix with four strictly positive entries. The fixed-point equation for their composition is $c x^2+(d-a)x-b=0$, with $b,c>0$. Its unique positive root is simple, even if the determinant of one factor vanishes. Recover the other two coordinates by evaluating the respective maps. This gives a smooth positive solution in $t,s$; the three simultaneous equations have invertible $x$-Jacobian because elimination along two of the three explicit responses leaves the simple scalar fixed point.

As $t\downarrow0$, the substitution $x=t v$ gives the nonsingular linear core equation $Cv=g$ at zero, so $x/t\to h$. As $t\uparrow\infty$ put $x=\sqrt t\,v$. The limit system is $s_i v_{F(i)}v_{A(i)}=g_i$. Its unique positive solution has $v_i=(s_i/g_i)\prod v$ and its Jacobian in log variables is nonsingular (the off-diagonal ones matrix has eigenvalues $2,-1,-1$). Both implicit solutions belong to the unique positive branch just established. These endpoints give the asserted halfspace and strict positivity at a sufficiently small positive starting $t$.

Use actual odds $(t,x)/M$. For each row the stationary wait-minus-quit numerator in odds is $N_i-J_iW_i$, with $N_i$ the passive numerator, $J_i$ the joining-increment numerator and $W_i$ the nonempty rival odds sum. After multiplication by $M$, the three core equations tend in $C^1$ on compact boxes to
$$
 (Cx)_i-g_it+s_i x_{A(i)}x_{F(i)}=0.
$$
The marked passive and its participating counterpart move together, keeping the join fixed. On a compact $t$ interval from positive to negative observer sign, the invertible core Jacobians give a uniform implicit continuation to the finite actual equations. The solutions stay positive; overlapping local graphs agree by local uniqueness in a uniform tube around the compact graph. The scaled observer residual tends uniformly there to $px(t)$. Its two strict endpoint signs give an exact zero on the **same** physical graph. Every unilateral deletion leaves three proper rival hazards. The geometric absorption comparison against Quit and Never gives the original signed uniform payoff for each finite table. Compactness in $s$ gives a common cutoff by finite subcover, also when different directions use different endpoint intervals.

## Exact opposite-side threshold at the printed W1 matrix

Use the printed core $123$ with observer $0$: $f_i=2$, $k_i=g_i=1$ for all three, favorable donors $3,1,2$ in row order, and $p=(-1,-1,3)$. Define
$$
 U=\frac{3s_1}{s_1+s_2},\qquad
 Q(u)=s_1\frac{5u-7}{u^2}+s_2\frac{7-4u}{u(3-u)},\qquad
 S(s_1,s_2)=\sup_{0<u<U} Q(u).
$$
For $s_3<S$ every sufficiently large $M$ gives a four-proper physical payoff as above. For $s_3>S$, all nonzero exact stationary equilibria, if any, have a hazard bounded strictly away from zero, uniformly over **every** $M\ge0$. The exclusion and positive conclusions are each uniform on compact subsets of their respective strict parameter regions, at fixed unmarked inputs. No conclusion at equality is needed here.

For existence, normalize the stationary odds to $(T,u,w,1)\lambda/M$. The limiting observer equation is $w=3-u$; equality of core rows 1 and 2 gives
$$
 \lambda=\frac{u}{(3-u)s_1-u s_2},\qquad T=2u-1+\lambda s_2u.
$$
Core 2 minus core 3 has sign $Q(u)-s_3$, by substitution and multiplication by positive factors. The function $Q$ tends to $-\infty$ at zero. If $s_3<S$, choose two interior parameters with strict opposite signs. On their compact interval $w,\lambda$ stay positive. The observer row, core 1 minus core 2, and core 2 equations have an invertible Jacobian in $(w,\lambda,T)$, by successive substitution with nonzero coefficients $-1,(3-u)s_1-us_2,-1$. Thus the sign change persists at finite $M$ even at a multiple odd crossing. The auxiliary $T$ may be provisionally signed during continuation. At every limiting zero of all rows one has $3T=u+w+1+\lambda(s_1w+s_2u+s_3uw)>0$ by summing the core rows. Compactness ensures actual zeros have $T>0$ for all sufficiently large $M$. These give the physical equilibrium. The endpoint value $Q(U)=(s_1+s_2)/3$ recovers the simpler halfspace.

For the exclusion, suppose exact nonzero stationary equilibria have all odds tending to zero. A single acting donor is excluded by a hostile quiet row: against that singleton its passive mean is strictly negative while quitting immediately earns a centered payoff tending to zero. With observer alone active, every child is hostile. A profile with one or two proper children and possibly the observer has a proper child who faces only adverse singleton donors if two children act, and faces only the hostile observer if it is the unique child with an active rival. Its marked pair monomial vanishes exactly. Its stationary contact is strictly negative for small nonzero total rival odds by its strictly negative linear part. Thus all three children must act. A quiet observer is impossible: summing the three core contacts gives the strictly positive sum of core odds, plus nonnegative marked contributions and an error quadratic in the core odds independent of $M$.

For a proper observer write $t$ for its odds and $z_i$ for core odds, $m=\max_i z_i$. Observer contact yields $p z=O(m^2)$. The core equations are
$$
 0=(Cz)_i-t+M s_i z_{A(i)}z_{F(i)}+O((t+m)^2),
$$
where the bounds use only fixed unmarked data. If $t/m\to\infty$ along a subsequence, all three marked products divided by $t$ tend to one, so $z_i/z_j\to s_i/s_j$. This forces $3s_3=s_1+s_2$, impossible since $S\ge Q(U)$. If $t/m$ is bounded and $Mm\to\infty$, at most one normalized coordinate $z_i/m$ survives, contrary to $p z=O(m^2)$ with all $p_i\ne0$. Otherwise take limits with $t/m$ and $Mm$ bounded. The observer implies $z_3/m$ has a positive limit and the normalized ratios satisfy $w=3-u$ with $0\le u\le3$. At $u=0$ the second row requires $T=-1$; at $w=0$ the third requires $T=-3$. Neither is physical. In the interior equality of rows 1 and 2 forces $\lambda>0$, $u<U$, and the remaining core equality forces $Q(u)=s_3$, a contradiction. This subsequence argument also proves the compact uniformity claimed above.

For example, at $s_1=s_2=1$ one has $S=2/3$. Indeed $3u^2(3-u)[Q(u)-2/3]=(2u-3)(u^2-15u+21)$, and the quadratic stays positive on $0<u\le3/2$. Thus every compact sector with $s_1=s_2$ and $0<s_3/s_1<2/3$ is paid by the high-price physical graph. An open cone around the equal positive direction has the stated obstruction (the supremum is continuous locally by truncating a uniform neighborhood of $u=0$). Macroscopic stationary calendars and nonstationary calendars remain possible there.
