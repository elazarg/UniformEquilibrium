# Splitting core exposure separates a growing-period W2 branch from every small stationary root

Fix a hard W2 singleton matrix in the labels of the [reciprocal Schur computation](ASTRA_RECIPROCAL_SCHUR__DEGREE_FOR_A_DECAYING_CORE_RACE.md). The leaves are $0,2$ and the cores are $1,3$. Use the Schur matrix $M=G_{LL}-G_{LK}G_{KK}^{-1}G_{KL}$ and its positive inverse. Put $w=M^{-1}e_0>0$ and $v=-G_{KK}^{-1}G_{KL}w>0$. Thus $(w,v)$ in leaf/core block order is $G^{-1}e_0$. Fix $J_i=Z_i(13)>g_i=G_{ij}>0$ for each core $i$ with mate $j$. For leaf vectors $y$ define linear forms
$$
 V_j(y)=-\sum_{\ell=0,2}G_{i\ell}y_\ell/g_i,\qquad
 A_j(y)=-\sum_{\ell=0,2}Z_i(i\ell)y_\ell/J_i,\qquad R_j(y)=V_j(y)-A_j(y).
$$
Here $V(w)=v$. Assume $A_j(w),R_j(w)>0$. Hold all entries fixed except for the following price change in the **passive** row of 0: subtract $K$ at exact coalition 12 and add $\rho K$ at exact coalition 23. Require
$$
 v_1/v_3<\rho<A_1(w)/A_3(w).
$$
For $h=0,2$ let $k$ be the other leaf, $p_j=g_i/J_i$, and require the four strict corner tests
$$
 Z_h(hk)w_k+\sum_{j=1,3}Z_h(hj)A_j(w)
 +\sum_{j=1,3}\big(G_{hj}-p_j Z_h(hj)\big)\zeta_j>0,\qquad
 \zeta_j\in\{0,R_j(w)\}.
$$
Only singleton and participating pair entries occur in these tests. In particular **all triples and the grand coalition are unrestricted**, as are the finite base levels of the two changed passive entries. For all sufficiently large $K$ the changed original table has a uniform-equilibrium payoff given by a four-player date followed by a decaying geometric core race. Every hazard and each core's total arm-attempt probability is $O(1/K)$; all four hazards on the four-player date are bounded below by a positive multiple of $1/K$. In contrast, **no sequence of nonblank stationary equilibria at these prices can converge to blank**, even with a different support or scaling.

**The renewal.** Set $\epsilon=1/K$ and burst leaf hazards $x=\epsilon y$ near the ray through $w$. Use the exact local core formulas of the Schur proof, without its global proportionality hypothesis. Namely solve $Q_i=0$ for the opposing burst hazard $q_j=-Q_i^-/(Q_i^+-Q_i^-)$, and set $t_j=-P_i/(H_i g_i)$ for the arm attempts. At $\epsilon=0$ the denominators are $J_i$ and $g_i$, respectively. Uniformly on bounded $y$,
$$
 q_j=\epsilon A_j(y)+O(\epsilon^2),\qquad
 t_j=\epsilon R_j(y)+O(\epsilon^2).
$$
Define the leaf residual $F_h=P_h+H_h A_h^{\rm arm}(t)-(1-H_h S(t))Q_h$ as in the Schur proof. With all base entries fixed its linear part is $Mx$. Both new prices are invisible on the arm, since there leaf 2 never quits, and neither price touches a 0 Quit offer. The additional passive burst receipt to 0 is **exactly**
$$
 K x_2[\rho q_3(1-q_1)-q_1(1-q_3)] .
$$
Hence the two scaled residuals $F(\epsilon y)/\epsilon$ extend analytically to zero with limiting field
$$
 My-e_0 H(y),\qquad H(y)=y_2[A_1(y)-\rho A_3(y)].
$$
Here $H(w)>0$ and the nonblank zero is $y_*=w/H(w)$. Its determinant is $-\det M$: the rank-one determinant formula gives $\det M[1-DH(y_*)w]$, and homogeneity gives $DH(y_*)w=2$. The implicit function theorem supplies actual positive proper hazards for every sufficiently small $\epsilon>0$, and $0<t_j<1$ because $R_j(w)>0$.

At the four-player date both core values equal zero and each leaf's value is its immediate $Q_h$. At the arm's four corners the difference of passive-through and forced Quit, divided by $\epsilon$, tends to the displayed strict corner expression multiplied by $1/H(w)$. This follows by expanding the bilinear arm formula and using $t_j/\epsilon\to R_j(w)/H(w)$. Thus the genuine arm guards hold by bilinearity. Truncation and renewal now give the fixed original uniform-equilibrium target at **each fixed price**, by the [physical arm proof](ASTRA_RECIPROCAL_ARM__A_DECAYING_CORE_RACE_AFTER_A_FOUR_PLAYER_DATE.md). No uniform tail bound across different price tables is required.

**The stationary comparison.** Suppose along $K\to\infty$ there were nonblank stationary solutions tending to zero. Normalize their hazards by the largest coordinate and extract a limit $u\ge0$ of sup norm one with constant active support along a subsequence. Use passive-minus-Quit stationary residuals $P_i-(1-H_i)Q_i$. If $q_2=0$ along the subsequence all price terms disappear, and the limiting full homogeneous complementarity conditions contradict the hard $R_0$ property. Otherwise the unpriced row of active 2 gives $(Gu)_2=0$. If 1 were quiet on the whole subsequence, $G_{20},G_{23}<0$ force $u_0=u_3=0$ and $u_2=1$ violates row 1's quiet inequality. Thus 1 is active and $(Gu)_1=0$. If 3 were quiet, the negative entries $G_{10},G_{12}$ then force $u_0=u_2=0$ and row 2 forces $u_1=0$. So 3 too is active. The three zero equations imply $u$ is a positive multiple of $G^{-1}e_0$, in particular $u_0>0$ and $(Gu)_0>0$. The unpriced part of row 0's residual is then strictly positive for small enough hazards. Its price contribution is also strictly positive, since $\rho u_3-u_1>0$ and $q_2>0$. This contradicts indifference of 0. A macroscopic stationary solution on the same table has not been excluded.

**Nonempty price and reward regions.** At any hard W2 singleton matrix take
$Z_i(i\ell)=(1-\eta_j)(J_i/g_i)G_{i\ell}$ for $\ell=0,2$, with
$0<\eta_1<\eta_3$ both small. Then $A_j=(1-\eta_j)V_j$, $R_j=\eta_j V_j$, so the indicated interval for $\rho$ is nonempty. Give each leaf strictly positive participating pair entries against every rival. When the two $\eta_j$ are small the corner tests are strict because the potentially negative arm corrections tend to zero whereas the burst offer stays positive. All conditions stated as strict inequalities persist on open sets, without keeping these example proportionalities. The same conclusions hold uniformly on any closed subinterval strictly inside the slope interval by the uniform root and guard margins. The two price coefficients need not be small; the hypotheses do not decide the intervening original tables outside this sector.

**The opposite exterior on this same line.** For $K\to-\infty$, write
$L=|K|$ and set all four stationary hazards to $z/L$. The four stationary
residuals multiplied by $L$ extend to the limiting field
$$
 Gz-e_0 H_-(z),\qquad H_-(z)=z_2(\rho z_3-z_1).
$$
The same interval for $\rho$ makes $H_-(G^{-1}e_0)>0$. Hence the strictly
positive root $z=(G^{-1}e_0)/H_-(G^{-1}e_0)$ has determinant $-\det G$,
by the same rank-one calculation. The implicit function theorem gives
stationary equilibria with all hazards of order $1/L$. Any positive
component of the minimum unrestricted four-finite maximum regret on this
line is therefore bounded on both sides. This uses continuity of the
minimum, since the fixed-clock gains are uniformly Lipschitz in the
two signed price coefficients. The right-hand zero-gap exterior has the
decaying-arm producer above; stationary solutions approaching blank there
are excluded.
