# A small four-actor equilibrium with six positive singleton joins

Choose three core players and an observer $o$. Fix **all 28** joining coefficients before any monetary input. Assume only that the six singleton coefficients $b_i=d_i(o)$ and $c_i=d_o(i)$ are strictly positive for the three core players $i$. The other 22 coefficients have arbitrary signs and arbitrary finite magnitudes, including zeros. No singleton sign class or calibrated higher joining pattern is assumed. This theorem gives actual four-proper stationary payoffs at independently growing core-pair and observer-triple passive receipts. It arose from the positive corner of word 37203044 but applies to every direction with the indicated six joins.

## Finite-input test

Give the monetary singleton matrix and all signed own levels any values. All **twelve unmarked higher passive prices** are arbitrary. For core actor $i$ mark its pair price $P_i$ against the other two core actors $n,p$. Mark the observer's price $P_o$ against all three core actors. For each row let $B_i$ be the largest absolute value of its six *unmarked* centered passive receipts on nonempty rival sets, including its foreign singleton comparisons. Fix any positive row factors $K_i$ and let $\lambda_i=P_i/K_i$ for the core actors, $X=P_o/K_o$. Suppose all four marked normalized prices are positive.

Compute the unique positive $r_i$ satisfying $\lambda_i r_n r_p=b_i$. Explicitly, if $\beta_i=b_i/\lambda_i$, then $r_i=\sqrt{\beta_n\beta_p/\beta_i}$. Put
\[
 S=\sum_i r_i,\quad C=\sum_i c_i r_i,\qquad
 t_*=\frac{CS}{X r_0r_1r_2},
\]
where the product runs over the three core actors. There is a constant $\rho>0$, depending **only** on the 28 joining coefficients, for which the following simultaneous weak bounds suffice:
\[
 \max_i r_i\le\rho,\quad t_*\max_i r_i\le\rho,\quad
 B_i/(K_i t_*)\le\rho\quad(i\ {\rm core}),\qquad
 B_o/(K_o t_* S)\le\rho .
\]
Every finite table passing them has a uniform-equilibrium payoff given by a proper stationary product with all four actors active. Its observer odds are between $t_*/2$ and $2t_*$, and core actor $i$ has odds between $t_*r_i/2$ and $2t_*r_i$. The ratios $r_i/r_j$ need no bounds, although the hypothesis bounds each $r_i$ individually. This is a sufficient condition on actual scales and receipts; high values of four monetary receipts alone are not sufficient for this particular test.

For example fix positive constants $c<C_1$, choose any $\lambda_i=M s_i$ with $c\le s_i\le C_1$, and choose any $X>0$. There is a finite $D\ge1$, depending only on the direction, the compact bounds $c,C_1$ and the twelve unmarked higher and the singleton inputs, such that
\[
 M\ge D,\quad X\ge D,\quad
 K_i\ge D X/\sqrt M\quad(i\ {\rm core}),\qquad K_o\ge DX
\]
suffice. Indeed $r_i$ and $S$ lie between fixed positive multiples of $M^{-1/2}$, and $t_*$ lies between fixed positive multiples of $\sqrt M/X$. All four normalized prices and all four row multipliers can vary subject to the displayed comparisons. In particular $X$ can be of order $M^{3/2}$, where a core-only observer guard only supplies an upper bound of that order, or it can be larger. It can also be fixed at a sufficiently large constant before $M$ varies, in which case the observer odds grow with $M$.

## Transverse equations at the physical odds

Use physical odds $u_i=t_* r_i v_i$ for the three core owners and $t=t_*\tau$ for the observer. For every owner use its actual joining odds polynomial $J$, centered passive odds polynomial $P$, and nonempty rival-odds sum $W$. The true contact is $J W=P/K$. This identity does not normalize or change the game. It follows by writing the forced-Quit offer as rival blank probability times $P+KJ$ and the stationary wait payoff as $P/W$.

Divide active core row $i$ by $b_i t_*^2$. In any fixed neighborhood of $(v,\tau)=(\mathbf1,1)$, its limiting polynomial with its first derivatives is
\[
 \tau^2-v_n v_p .
\]
Indeed $J_i/t_* = b_i\tau+O(\max r_i+t_*\max r_i)$ and $W_i/t_*=\tau+O(\max r_i+t_*\max r_i)$. The marked monomial is exactly $b_i t_*^2 v_n v_p$. Indeed every rival monomial other than the observer singleton contains at least one core odds. In particular even when $t_*$ grows, any term involving the observer and a core has size relative to $t_*$ bounded by a constant times $t_*\max r_i$. Every remaining normalized passive coefficient is at most $\rho t_*$ in absolute value, and its rival monomials and first derivatives have total size $O(t_*)$ on the fixed box. The errors just displayed are $O(\rho)$ after division, with constants depending only on the chosen directions and fixed box. These estimates hold uniformly as a ratio $r_i/r_j$ tends to zero.

For the observer write $\pi_i=r_i/S$ and $\sigma_i=c_i r_i/C$. Division by $t_*^2 CS$ yields the limiting polynomial
\[
 \Big(\sum_i \sigma_i v_i\Big)\Big(\sum_i \pi_i v_i\Big)-v_0v_1v_2 .
\]
Here the marked monomial is exactly $X t_*^3 r_0r_1r_2 v_0v_1v_2=t_*^2 CS v_0v_1v_2$. All unmarked normalized observer receipts are bounded by $\rho t_* S$ and all rival monomials and their first derivatives have total size $O(t_*S)$. In the joining polynomial the linear terms are $t_* C\sum\sigma_i v_i$ and the higher ones have size $O((t_* S)^2)$, also in first derivatives. The factor $C/S$ stays between the smallest and largest of the fixed positive $c_i$. This proves a uniform $C^1$ error tending to zero with $\rho$.

Every limiting system has root $(\mathbf1,1)$. In the linearized kernel the first three equations give $dv_n+dv_p=2\,d\tau$ for every core row, hence $dv_i=d\tau$ for all three. The observer row on that diagonal equals $(1+1-3)d\tau=-d\tau$. Thus the joint derivative is invertible. The probability vectors $\pi,\sigma$ remain in compact simplices even on limiting faces with zero components. The family of inverse Jacobians is uniformly bounded and the limiting polynomials have uniformly bounded second derivatives on a fixed neighborhood. On a sufficiently small fixed sphere about the root their straight-line homotopies to the linearizations therefore have no boundary zeros and nonzero degree. Choose $\rho>0$ small enough that the true equations retain this degree on the same sphere, inside the stated factor-two box. A true four-proper product follows. After unilateral removal of any player three positive stationary rival hazards remain. Geometric absorption gives the fixed payoff for all sufficiently long horizons at any accuracy and allows the original signed own levels.

## Two other cores enter a proper pair at fixed row factors

There is a companion with only a reciprocal stationary contact, and without any six-sign requirement. Fix all joining coefficients, $G$, the four positive row factors, arbitrary own levels and twelve unmarked higher passive receipts as in the preceding theorem. It suffices that one core $i$ and $o$ have the two positive odds
\[
 a_0=G_{oi}/[K_o d_o(i)],\qquad
 t_0=G_{io}/[K_i d_i(o)]
\]
with nonzero denominators. Opposing signs across rows are permitted. Write $n,p$ for the other cores, and evaluate their physical residuals
\[
 A_j=J_j(a_0,t_0)W_j(a_0,t_0)-P_j(a_0,t_0)/K_j,\qquad j=n,p,
\]
with only actors $i,o$ active. These two numbers need no marked receipt. If $A_n,A_p\le0$, this pair already gives the original signed uniform payoff for **all four** marked prices. If both $A_n,A_p$ are nonzero, choose signs of $\lambda_n,\lambda_p$ so that $L_n=A_n/\lambda_n$ and $L_p=A_p/\lambda_p$ are positive. There exists $\rho>0$, depending only on the fixed data, such that whenever
\[
 L_n,\ L_p,\ |\lambda_i|L_nL_p,\ |X|L_nL_p\ \le \rho ,
\]
there is a four-proper stationary uniform payoff. Neither $\lambda_i$ nor $X$ needs a prescribed sign. This covers in particular two abnormally high positive prices when both corresponding actors want to join the original pair; it also includes mixed positive and negative prices when one actor wants to join and the other wants to wait.

For the proof set the odds of $i,o,n,p$ equal to $a,t,L_pv_n,L_nv_p$. The proper residuals are $JW-P/K$. On a compact positive neighborhood of the limiting point their coefficientwise limits, with first derivatives, are respectively
\[
 t[d_i(o)t-G_{io}/K_i],\qquad
 a[d_o(i)a-G_{oi}/K_o],\qquad
 R_n(a,t)-A_n a v_p,\qquad R_p(a,t)-A_p a v_n ,
\]
where $R_j$ is the physical residual against just $i,o$ and $R_j(a_0,t_0)=A_j$. In the last two rows the potentially large marked monomials are $\lambda_n a L_n v_p$ and $\lambda_p a L_p v_n$. In the first two rows the marked pair and triple terms vanish uniformly by the last two bounds; all other coefficients are fixed. The limit has root $(a,t,v_n,v_p)=(a_0,t_0,1/a_0,1/a_0)$. Its first two rows have nonzero derivatives in $t,a$ and the remaining two have nonzero derivatives $-A_n a_0,-A_p a_0$ in $v_p,v_n$. Hence the joint local degree persists on a sufficiently small positive box. All unilateral deletions leave a proper rival and geometric absorption. Equality cases $A_j=0$ with only one zero have not been included in this test.
