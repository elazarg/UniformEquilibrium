# Two fully mixed dates for opposite passive prices on W14

**Ordinary-mathematical result.** At every hard W14 singleton matrix, two passive rewards of one leaf on two different coalitions can grow with opposite signs on an open interval of ratios. On one end of each such price line there is a fully mixed exact period-two original equilibrium, with hazards of order the reciprocal price, although no nonblank stationary equilibria can have hazards tending to zero. On the opposite end there is a fully mixed stationary equilibrium. The sufficient test below uses the twelve participant pair entries, in an open set that can be arbitrarily close to zero, and allows all thirty remaining higher entries to be arbitrary fixed real numbers. Original own levels can have any signs. This excludes those unbounded price regions and leaves the finite interior and general completions open.

## Singleton data and the raw test

Write $G_{kj}$ for the finite singleton reward to $k$ at $j$ minus the own singleton level of $k$, with zero diagonal. Center every finite exit the same way and denote the resulting table by $Z$. On the W14 hard branch write $P=\{i,h\}$ for the two leaves, $O=\{a,b\}$ for the two observers, and select either leaf $i$. Both observers value both leaves positively. Both pairs have negative within-pair singleton comparisons. The singleton matrix is $R_0$, its inverse column $v=G^{-1}e_i$ is strictly positive, and the principal triple $G_{\{h,a,b\},\{h,a,b\}}$ is nonsingular. For the last fact its determinant is $\det G_{OO}$ times the strictly negative diagonal at $h$ of the leaf Schur complement. These data hold at every hard magnitude. [Schur and inverse-column calculation](../revisit/TWO_FREE_ROWS_FROM_A_RECIPROCAL_PAIR.md#seven-strict-singleton-chambers-for-the-exterior)

Write $J_{kj}=Z_k(kj)$, with zero diagonal. Require $G-2J$ invertible and put $d=(G-2J)^{-1}e_i$. For a positive price ratio $\rho$ put

$$
 A=v_h(v_a-\rho v_b),\quad B=d_h(d_a-\rho d_b),\quad
 C=d_h(v_a-\rho v_b)+v_h(d_a-\rho d_b).
$$

Require $A>0$, $B<0$, $C<0$ and

$$
 v_j>|d_j|\sqrt{(C-A)/B}\qquad(j=i,h,a,b).
$$

Add $K$ to $Z_i(ha)$ and subtract $\rho K$ from $Z_i(hb)$, keeping all other entries and both finite base levels arbitrary and fixed subject to the displayed test. At every sufficiently large $K>0$ a proper period of two distinct fully mixed rows exists. At every sufficiently negative $K$ a proper fully mixed stationary equilibrium exists. Both conclusions persist under perturbing the fixed data and the ratio within the strict comparisons. For $K\to+\infty$ there is no sequence of nonblank stationary equilibria whose maximum hazard tends to zero.

These strict conditions can be met at each such $G$. Take $0<\eta<1/3$ small, set $d_j=(1-\eta)v_j$ except $d_a=(1-2\eta)v_a$, and solve the four independent row equations $Jd=(Gd-e_i)/2$. One off-diagonal entry in each row suffices, since $d\gg0$. This gives $J=O(\eta)$ and $G-2J$ is invertible for small $\eta$. At $\rho_0=v_a/v_b$, $A=0$, $C=v_h(d_a-\rho_0d_b)<0$ and $B=(1-\eta)C$. Thus the largest ratio $|d_j|\sqrt{(C-A)/B}/v_j$ is $\sqrt{1-\eta}<1$. Decreasing $\rho$ slightly preserves these strict inequalities and makes $A>0$. Continuity gives an open set in all twelve pair entries and in the price ratio. The two observed coalitions both include the other leaf. The [two-free-row exterior](../revisit/TWO_FREE_ROWS_FROM_A_RECIPROCAL_PAIR.md#an-exterior-theorem-with-an-arbitrary-second-leaf) uses different designated coalitions. A [split pair of passive prices on W2](ASTRA_RECIPROCAL_SPLIT__TWO_PASSIVE_PRICES_SEPARATE_THE_SMALL_HAZARD_BRANCHES.md) produces a different, growing-period construction.

## The exact two-date equilibrium

At a vector of independent hazards $q$, let $P(q)$ be the unconditional vector of rewards from waiting and seeing a nonempty rival coalition, $H_j(q)$ the probability that all rivals of $j$ wait, and $Q(q)$ the vector of forced Quit offers. The quiet live outcome has no current payment. With both dates fully mixed, the two phase prices must equal the corresponding $Q$ vectors. Thus the eight actual indifference equations at hazards $q_+,q_-$ are

$$P(q_\pm)+H(q_\pm)Q(q_\mp)-Q(q_\pm)=0,$$

where the product is taken coordinatewise. Set $t=1/K$ and $q_\pm=t z_\pm$. Divide these equations by $t$. At $t=0$ they extend smoothly, with limiting fields

$$Gz_\pm+J(z_\mp-z_\pm)+(z_\pm)_h((z_\pm)_a-\rho(z_\pm)_b)e_i.$$

Indeed each selected passive event requires two independent rival quits, whereas the forced offers on the two phases have respective first terms $tJz_\pm$. The remaining finitely many terms after substitution are polynomials in the two hazard vectors and $t$, with no pole after division. The resulting smooth extension also controls the first derivatives.

Write $z_\pm=u\pm w$. Taking the arithmetic mean and the half-difference of the linear terms gives $Gu$ and $(G-2J)w$. At the six rows excluding recipient $i$, the limiting equations therefore give $u=Xv$, $w=Yd$. Their transverse linear equations have rank six because both matrices are invertible. At recipient $i$ the two remaining scalar equations are

$$X+AX^2+BY^2=0,\qquad Y(1+CX)=0.$$

Take $X=-1/C$ and $Y=X\sqrt{(C-A)/B}>0$. All eight coordinates $Xv\pm Yd$ are strictly positive. The two scalar derivatives have determinant $-2BCY^2\ne0$. More explicitly, in coordinates $Gu$ and $(G-2J)w$ the six other output rows are identically six coordinate projections at $t=0$, so this scalar determinant certifies invertibility of the full derivative. The implicit function theorem gives exact positive eight-coordinate roots for all sufficiently small $t>0$. Each phase probability is strictly below one and each is bounded above and below by positive multiples of $1/K$. The phases are distinct since $d\ne0$ and $Y>0$.

Every opponent-deleted calendar absorbs geometrically on each fixed original table. Iterating the two exact equations therefore verifies the phase prices against all finite deadlines and Never, hence against randomized unilateral strategies as well. The same geometric bound controls the uniform finite-horizon tail for every replacement. Centering each owner's own level on finite exits is valid because all these prescriptions and deviations absorb almost surely. Either fixed initial phase gives one original uniform-equilibrium target. The corresponding terminal selection interface is `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors` in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean).

On the $K\to-\infty$ end set $t=1/|K|$ and use the same equation with $z_+=z_-=z$. The limiting field becomes $Gz-z_h(z_a-\rho z_b)e_i$, whose zero is $z=v/A$. The transverse rows are again coordinate projections in $Gz$, and the derivative of the remaining radial equation $X-AX^2=0$ there is $-1$. Its lift gives the stated stationary profile, with the same verification of original deviations.

## Exclusion of every shrinking stationary profile on the positive end

At a stationary row the residual $F=P-(1-H)Q$ is zero for positive proper hazards and nonnegative for quiet owners. Suppose nonblank stationary equilibria have maximum hazard $s\to0$ as $K\to+\infty$. Extract constant exact support, divide all hazards by $s$ and let the resulting vectors converge to $z\ge0$ of maximum coordinate one. For unpriced rows $F_j/s=(Gq/s)_j+O(s)$ uniformly, since all their higher rewards are fixed. If $h$ is absent, or if both observers are absent, the two price additions vanish everywhere and homogeneous complementarity contradicts $R_0$.

If exactly one observer $o$ is present with $h$ present, the observer's equality gives $G_{oi}z_i+G_{oh}z_h=0$. Both coefficients are positive, so $z_i=z_h=0$. Then $z_o=1$ and the equality in the unpriced active row $h$ gives $G_{ho}=0$, contrary to its strict singleton sign. If both observers and $h$ are present but $i$ is absent, the three unpriced active rows give $G_{\{h,a,b\},\{h,a,b\}}z_{\{h,a,b\}}=0$, again impossible. This treats exact supports even if some of their normalized hazards tend to zero.

On full support the three unpriced equations force $z=Xv$ with $X>0$. The bounded part of $F_i/s$ consequently tends to $X>0$. Its remaining term has the sign of

$$q_a(1-q_b)-\rho q_b(1-q_a),$$

since its other factors are $Kq_h/s>0$. Dividing the displayed difference by $s$ gives limit $X(v_a-\rho v_b)>0$. Thus the active residual is strictly positive, a contradiction. Macroscopic stationary equilibria on these price lines remain possible. No Lean commands were run.

## Alternating the leaves, with both observers present on every date

On a further open set of the same two-price rays the equilibrium can keep each leaf quiet on one of its two dates. This includes arbitrarily small joining prices throughout an open interval of fixed price ratios. All thirty unmentioned higher entries and the two finite price offsets remain arbitrary and fixed.

Set $H=-G_{OO}^{-1}G_{OP}$ and $D=G_{PP}+G_{PO}H$. The hard W14 Schur signs give $D_{ii},D_{hh}<0<D_{ih},D_{hi}$. Alternate leaf $i$ on phase $I$ and leaf $h$ on phase $E$, with both observers active on both. If $G_{OO}-2J_{OO}$ is nonsingular, set
$$
 T=-(G_{OO}-2J_{OO})^{-1}(G_{OP}-2J_{OP})(v_i,-v_h)^{\mathsf T}.
$$
Define the four-vectors $l,n$ by $l_P=(v_i,0)$, $n_P=(0,v_h)$, $l_O=(v_O+T)/2$, $n_O=(v_O-T)/2$. For either sign $\sigma\in\{-1,1\}$, the following strict raw tests suffice for a genuine equilibrium with this support at every sufficiently large $\sigma K>0$:
$$
 l_O,n_O\gg0,\qquad \sigma(n_a-\rho n_b)<0,\qquad
 (Gl+J(n-l))_h>0,\qquad -(Gl+J(n-l))_i>0.                 \tag{1}
$$

Indeed put $t=1/|K|$. For the observers, the four exact phase equations are the earlier ones, since both observers actively mix on both dates. Each leaf's participating-date equality instead uses its quiet-date assigned value $P_q+H_q Q_e$, where $e$ denotes its participating phase and $q$ its other phase. Its exact active equation is
$$P_e+H_eP_q-(1-H_eH_q)Q_e=0.$$
The passive collision pole appears only for recipient $i$ in phase $E$. Write the six positive hazards as $t$ times six unknowns, including leaf rates $x$ at $I$ and $z$ at $E$. After division by $t$, these six residuals again extend smoothly to zero. Summing and subtracting the observer equations gives their linear rate sums $H(x,z)^{\mathsf T}$ and rate differences
$-(G_{OO}-2J_{OO})^{-1}(G_{OP}-2J_{OP})(x,-z)^{\mathsf T}$. Thus the four observer equations are transverse. The unpriced leaf $h$ requires $D_{hi}x+D_{hh}z=0$, so write $(x,z)=X(v_i,v_h)$. The two trial rate vectors are now $Xl,Xn$. The remaining $i$ row is
$$X+\sigma X^2 v_h(n_a-\rho n_b)=0.$$
Its positive root is simple, with derivative $-1$. The three successive eliminations give a nonsingular full derivative; the implicit function theorem yields exact positive hazards on the six scheduled positions and zero on the other two.

At the $h$-quiet phase the genuine Wait-minus-Quit value divided by $t$ tends to $X(Gl+J(n-l))_h$. At the $i$-quiet phase it tends to its own passive drift including the pole, plus $X(J(l-n))_i$. The two leaf-phase drifts sum to zero by the $i$ equation, hence this is $-X(Gl+J(n-l))_i$. The last two tests in (1) verify the physical guards. All clocks remaining after any one deletion absorb geometrically, yielding the same original-game conclusion.

At $J=0$, $n_O=H_{\cdot h}v_h$, $l_O=H_{\cdot i}v_i$, and the guard margins divided by $X$ are $D_{hi}v_i$ and $-D_{ii}v_i$. Thus for every $\rho>0$ satisfying $\sigma(H_{ah}-\rho H_{bh})<0$ this result holds on a neighborhood of the zero matrix of joining prices. Whenever the two ratios $H_{ah}/H_{bh}$ and $v_a/v_b$ differ, choose $\rho$ strictly between them. One end of the price line is covered by (1); its opposite end has the full stationary construction, whose only sign requirement there is $\sigma(v_a-\rho v_b)<0$. The ratios differ at every hard W14 magnitude. Indeed $v_O=H_{\cdot i}v_i+H_{\cdot h}v_h$ with both coefficients positive. If the two positive columns of $H$ were proportional, say $H_{\cdot h}=cH_{\cdot i}$, then $D_{ih}=G_{ih}+cD_{ii}<0$, contradicting its strict positive Schur sign. This argument for independence was supplied in the independent review. On the alternating-leaf end the normalized-support argument above again excludes every shrinking nonblank stationary profile, since the signed difference now satisfies $\sigma(v_a-\rho v_b)>0$.

## Every all-mixing small period can fail on the same tables

Fix a strict ratio on that alternating-leaf end, and restrict the twelve pair entries $J$ to a sufficiently small neighborhood of zero depending on $G$ and this ratio. For each fixed set of the other bounded entries, there exists $s_0>0$ such that no finite period of any length with every hazard in $(0,s_0)$ is an exact equilibrium at any price of the indicated sign. The bound on the physical hazards is independent of both period and price magnitude. In particular, throughout this nonempty open set the two quiet dates in the preceding construction cannot both be replaced by positive hazards using more phases at the same shrinking scale.

To prove this, let $q_t$ be the rates in any proposed fully mixed period, with time indices modulo the length, $b_t=\|q_t\|_\infty$, and $s=\max b_t$. At each date full mixing sets every assigned value equal to the true immediate offer. For the three unpriced rows $r\ne i$ the resulting exact recursion gives
$$
 |(Gq_t)_r|\le C(\|J\|+C_Zs)(b_t+b_{t+1}).
$$
Here $C$ depends only on the fixed matrix and the choice of norm, and $C_Z$ may depend on all unmarked prices. This uses $P_r=G_{r,\cdot}q_t+O(C_Zsb_t)$ and $Q_r=(Jq_t)_r+O(C_Zsb_t)$. The three rows of $G$ off $i$ have nullspace spanned by $v$ and their restriction to the other three input coordinates is nonsingular since $(G^{-1})_{ii}=v_i>0$. Define $u_t=q_{i,t}/v_i\ge0$ and $e_t=q_t-u_tv$. The same estimates give
$$
 \|e_t\|_\infty\le C'(\|J\|+C_Zs)(b_t+b_{t+1}).
$$
For the sum norm and the square-sum norm over the whole cyclic calendar, the right side has norm at most $2C'(\|J\|+C_Zs)\|b\|$. In either norm $\|u\|$ is bounded above and below by positive multiples of $\|b\|$ once $\|J\|+C_Zs$ is sufficiently small. As $Gv=e_i$, it follows that $\sum_t(Gq_t)_i\ge c\sum_tb_t$. Expanding the quadratic products and applying Cauchy–Schwarz gives likewise
$$
 \sigma\sum_t q_{h,t}(q_{a,t}-\rho q_{b,t})\ge c'\sum_t b_t^2 .
$$
The leading term is $\sigma v_h(v_a-\rho v_b)\sum u_t^2$ with a strictly positive coefficient. Both constants can be chosen independent of the number of dates.

Finally sum the exact $i$-row equations around the period. The difference of successor and present forced offers telescopes. The remaining factors $-(1-H_{i,t})Q_i(q_{t+1})$ have total absolute value bounded by $C_Zs\sum b_t$, since no marked price occurs in a forced offer. The unmarked passive remainder has the same bound. The two marked events have pair factors $q_h q_a(1-q_b)$ and $q_h q_b(1-q_a)$, so the error from the extra wait factors is at most $|K|(1+\rho)s\sum b_t^2$. Both strict lower bounds above therefore survive for small $s$, contradicting the vanishing sum. The two quiet dates of (1) allow their positive Wait margins to enter the physical recursions. This impossibility statement concerns exact fully mixed periodic calendars at small hazards; macroscopic stationarity and other patterns of quiet dates remain possible.
