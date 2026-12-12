# A four-actor equilibrium near one core singleton threshold

Fix all 28 joining directions of a signed game, the centered singleton matrix $G$, four positive row multipliers $K_h$, the signed own singleton levels, and twelve higher passive receipts. The marked receipts are the three core owners' prices against their two fellow cores and the observer's price against the entire core triple. Write their normalized values as $\lambda_i,\lambda_n,\lambda_p,X$, respectively, where $i,n,p$ are the three cores and $o$ is the observer. The fixed row multipliers may have any positive sizes. For each core $j$ write $b_j=d_j(o)$ for the direction of joining the observer, and $g_j=G_{jo}/K_j$. Also write $g=G_{oi}/K_o$. Suppose
\[
 b_i\ne0,\quad \theta=g_i/b_i>0,\quad g\ne0,\quad
 L_n=\theta(b_n\theta-g_n)\ne0,\quad L_p=\theta(b_p\theta-g_p)\ne0.
\]
No restriction on the 25 other joining coefficients is needed. Select marked prices with $L_n/\lambda_n>0$, $L_p/\lambda_p>0$ and $-g/X>0$. Define positive odds scales by
\[
 w_iw_p=L_n/\lambda_n,\qquad w_iw_n=L_p/\lambda_p,\qquad
 w_nw_p=-g/X .
\]
These three equations uniquely specify the three $w$ by taking positive square roots. There is $\rho>0$, depending only on the fixed inputs, for which the four inequalities
\[
 w_i\le\rho,\quad w_n/w_i\le\rho,\quad w_p/w_i\le\rho,\quad
 |\lambda_i| w_nw_p\le\rho
\]
give a stationary signed uniform-equilibrium payoff with all four actors proper. There is no sign requirement on $\lambda_i$ and no mutual ratio requirement between $\lambda_n$ and $\lambda_p$ beyond the displayed tests. These are sufficient conditions at the original finite input.

**Example.** Suppose the three $b_j$ are positive and the positive maximum of $g_j/b_j$ is attained only at $i$, with $G_{oi}<0$. The three sign tests have positive reference values $L_n,L_p,-g$. Fix any $0<c<C$. There is a finite $D$ such that $\lambda_j=M s_j$, $c\le s_j\le C$, and $D M\le X\le M^2/D$ suffice for all $M\ge D^2$. In fact $w_i$ is of order $\sqrt X/M$, both $w_n/w_i$ and $w_p/w_i$ are of order $M/X$, and $|\lambda_i|w_nw_p$ is of order $M/X$, with constants uniform over all three $s_j$. The four multipliers remain fixed throughout, so there is no monetary smallness requirement on any unmarked receipt. In particular $X$ of order $M^{3/2}$ is covered at every fixed multiplier vector satisfying the indicated singleton comparisons.

**Proof.** With physical odds $u_j=w_j v_j$ and observer odds $t$, use the normalized comparison $E_h=J_h W_h-P_h/K_h$, where $J_h$ is the joining polynomial, $W_h$ is the sum of nonempty rival odds monomials and $P_h$ is their centered passive polynomial. A proper stationary actor requires $E_h=0$. Use $E_i,E_n,E_p,E_o/w_i$. Uniformly with first derivatives on a fixed compact neighborhood of $(t,v_i,v_n,v_p)=(\theta,1,1,1)$, as the four small quantities in the test tend to zero these equations converge to
\[
 \begin{split}
 &t(b_i t-g_i),\\
 &t(b_n t-g_n)-L_n v_i v_p,\\
 &t(b_p t-g_p)-L_p v_i v_n,\\
 &g v_i(v_n v_p-1).
 \end{split}
\]
Indeed the core rows see the observer odds $t$, with every core-rival odds tending to zero. The only growing passive terms are the marked pair terms. In row $i$ this term vanishes by the last smallness test. In rows $n,p$ its coefficient is exactly the fixed $L_n,L_p$ in the rescaled variables. For the observer, $J_oW_o/w_i=O(w_i)$ and all unmarked passive terms divided by $w_i$ tend to zero except its singleton term $g v_i$. The marked triple contributes $Xw_nw_p v_i v_n v_p=-g v_i v_n v_p$ to the normalized passive polynomial after that same division. All estimates hold with first derivatives since these are polynomials on the fixed box with convergent coefficients.

The first limiting equation has simple root $t=\theta$ with derivative $b_i\theta\ne0$. At that $t$ the other three equations impose $v_i v_p=v_i v_n=v_n v_p=1$. Their derivatives are independent at $(1,1,1)$ because the three pair sums of differentials determine all three differentials. Thus the limit has a simple positive root. On a sufficiently small fixed neighborhood its degree is nonzero and survives the above uniform perturbations for some $\rho>0$. At the resulting true root every actor has strictly positive finite odds. Any unilateral deletion leaves three geometric stationary rivals, giving the fixed uniform-equilibrium payoff for the original signed rewards.

This construction supplements the [small four-actor equilibrium with six positive singleton joins](CONSTRUCTIVE_FIN4__A_SMALL_FOUR_ACTOR_EQUILIBRIUM_WITH_SIX_POSITIVE_STAR_JOINS.md). Here the observer approaches a finite positive odds and the leading core probability is much larger than either neighboring core probability. The existence assertion concerns this branch of marked monetary prices and fixed unmarked data.

## A fixed lower bound for the normalized observer triple price

Assume now $b_j>0$ for all three cores, $\theta>0$ is the unique maximum of $g_j/b_j$ at $i$, and $G_{oi}<0$. Fix $0<c<C$ and keep every previously fixed factor and monetary input fixed. For any finite $R>0$ there are $D,M_0$ such that, simultaneously for $M\ge M_0$, $c\le s_j\le C$, the choices $\lambda_j=M s_j$ and $D\le X\le RM$ admit a four-proper signed uniform payoff. This part imposes no other joining signs. It requires no lower bound on the fixed row factors.

Here the observer odds $t$ will range over a positive interval. Set $r=1/\sqrt M$, $z=t r$, and $u_j=z v_j$. Dividing each core comparison by $t^2$ gives
\[
 b_j-g_j/t-s_j v_n v_p+O(r+z).
\]
The estimate and its first derivatives in the $v$ variables are uniform on bounded boxes whenever $t$ is bounded below by a fixed positive constant. Indeed the marked pair contributes exactly $s_j v_n v_p$, the unmarked singleton observer contributes $g_j/t$, and every extra term in $J_j/t$ or $W_j/t$ contains a factor $r$ or $z$. The other unmarked passive coefficients are finite and every such monomial contains a core rival. For fixed $t_0>\theta$ and $t\ge t_0$ the leading contact system specifies all three positive pair products $v_n v_p=(b_j-g_j/t)/s_j$. Its root is unique and simple. Over $1/t\in[0,1/t_0]$ and the compact ratio cube this graph stays in a compact positive box with invertible Jacobians. The rescaled core equations are polynomial in the small parameters $r,z$ and $1/t$ after the stated division, including at $1/t=0$. Thus the compact implicit-function theorem provides an actual continuous positive core root close to this graph uniformly when $r,z$ are sufficiently small.

Write $h_j=G_{oj}/K_o$, so $h_i<0$. Divide the observer comparison by $z$. On the actual core graph it is
\[
 -\sum_j h_j v_j-Xz^2 v_0v_1v_2+O(z)
\]
with all unmarked higher receipts and joining coefficients fixed. At $t_0$ the factor $Xz^2$ is at most $Rt_0^2$. On the leading graph as $t_0\downarrow\theta$, both $v_n/v_i,v_p/v_i$ tend to zero and $v_n v_p$ tends to zero uniformly in the ratio cube. Consequently one can fix $t_0>\theta$ sufficiently close to the threshold that the displayed sign at $t_0$ is strictly positive for every $X/M\le R$ and all large $M$. This argument includes the bounded limit $X/M\to0$.

At the other endpoint choose $T=B\sqrt{M/X}$. Select the constant $B$ so large that $T>t_0$ for $X\le RM$ and the negative term $-B^2v_0v_1v_2$ dominates all three singleton terms with strict margin over the whole compact limiting core graph. The continuous perturbed contacts preserve that margin when $r,z$ are sufficiently small depending on this chosen $B$. Here $z\le B/\sqrt D$ throughout, so $D$ and then $M_0$ may be fixed in advance. At $T$, $Xz^2=B^2$, which gives the strictly negative observer sign. The intermediate value theorem on the actual positive graph supplies a four-proper stationary product.

If the three core joining directions against their two other cores also satisfy $d_j(np)>0$, **all $X\ge D$ are covered**, with the same quantifier order, after increasing $D,M_0$ if needed. Apart from those six strictly positive joining entries all 22 joining coefficients are arbitrary. To prove the high-$X$ step set the observer quiet and take core odds $u_j=\sqrt M\,v_j$. Divide each core joining numerator and normalized passive mean by $M$. Uniformly with first derivatives on compact positive boxes they converge respectively to $d_j(np)v_n v_p$ and $s_j$. Indeed the normalized passive mean is a weighted average dominated by the pair with proportion tending to one. The limiting three pair products give a unique positive simple root, uniformly over the compact ratio cube. Thus for large $M$ there is a proper three-core stationary contact with all odds between two fixed positive multiples of $\sqrt M$. There the observer joining numerator has magnitude at most $C_2 M^{3/2}$ and its passive triple has conditional weight tending to one uniformly. Its other normalized receipts have a finite lower bound independent of the marked prices. A larger fixed $C_3$ therefore pays the observer's waiting guard whenever $X\ge C_3M^{3/2}$.

For explicit overlap first take $D_h$ from the singleton-threshold theorem for $D_hM\le X\le M^2/D_h$. In the lower branch use $R=2D_h$ before choosing its $D,M_0$. Increase $M_0$ so $M^2/D_h\ge C_3M^{3/2}$ and $M\ge D_h^2$ for $M\ge M_0$. This covers $X$ comparable to $M$ or $M^2$ with arbitrary positive proportionality constants. The choices are uniform in the three ratios and the eventual marked prices.

## A sufficient condition including all bounded and negative observer prices

The previous lower branch covers $X$ down to any prescribed fixed negative lower bound $-A$ if the compact family of ratios also satisfies
\[
 \inf_s\sum_j h_j s_j/b_j>0 .
\]
Indeed take a fixed $t_1>t_0$ so large that $\sum_j h_j s_j/(b_j-g_j/t_1)>0$ with uniform strict margin. Dividing the observer's limiting singleton expression by $v_0v_1v_2$ identifies its sign at $t_1$ with minus this sum. On $-A\le X\le D$ the marked contribution $Xt_1^2/M$ tends uniformly to zero, so the same fixed-interval graph has opposite signs at $t_0,t_1$ on the whole bounded range. This condition can hold on an open ratio set whenever some $h_j>0$ away from the distinguished $i$, by increasing its ratio relative to the others.

If, on the actual direction, the game of the three rivals conditional on a sure observer has any product equilibrium with all three rival probabilities strictly below one, there is a finite $A$ covering $X<-A$ as well. At that rival response the sure observer's joining numerator per blank is finite. On a refusal and a blank prescribe the certain core triple on the next date. The observer's best normalized continuation receipt is $X+\max(0,d_o(C))$, eventually below that finite threshold. Thus on these inputs the uniform payoff exists for **all real $X$** for large $M$. The redesigned direction of the [four-ceiling theorem](UNRESTRICTED_ENDGAME__SEVEN_UPPER_CEILINGS_BEFORE_EVERY_PRICE_AND_EVERY_FACTOR.md) has exactly such a proper sure-observer rival product, independently of the actual four factors. The direction-independent six-sign assertion above covers $X\ge D$; the all-real assertion adds the displayed singleton-ratio and rival-response conditions.
