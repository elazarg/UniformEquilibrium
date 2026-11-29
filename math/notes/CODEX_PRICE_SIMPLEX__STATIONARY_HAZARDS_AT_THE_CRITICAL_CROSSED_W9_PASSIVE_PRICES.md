# Stationary hazards at the critical crossed-pair prices on W9

**Ordinary-mathematical result submitted for review.** At every hard W9 singleton magnitude there are open parts of the critical four-passive-price surface where a stationary original equilibrium persists with all forty other nonsingleton entries arbitrary and fixed. Elsewhere on the same surface a second stationary branch uses two hazards of order $1/A$ and two of order $1/\sqrt A$. It imposes one explicit strict inequality on the forty other entries, allowing every scheduled or off-phase joining entry to violate the corresponding two-period guard. The second branch persists under perturbations of order $1/\sqrt A$ in the normalized passive-price ratios on either side of the surface. The equalities and signs outside the tests below remain open for this construction.

## Data and statement

Use the [crossed W9 pairs and stationary equation](ASTRA_ARM_SEAM__A_PERIOD_TWO_RETURN_ON_TWO_CROSSED_W9_PAIRS.md#a-stationary-return-on-the-opposite-side-with-forty-free-rewards). Write $Z$ for the table centered on finite exits at each own singleton, and $G$ for the singleton matrix. The positive mates are $03,12$. Designate the four passive entries $Z_0(23)=A d_0$, $Z_1(23)=A d_1$, $Z_2(01)=A d_2$, $Z_3(01)=A d_3$, $A\to+\infty$. All other entries are arbitrary and fixed except for the single inequality where specified. Any fixed signed own levels are allowed. Set

$$
 a=-G_{21}/d_2,\quad b=-G_{12}/d_1,\quad
 C=G_{02}+d_0 b,\quad D=G_{31}+d_3 a .
$$

Assume $d_1,d_2<0$, $C,D>0$ and $CD=G_{01}G_{32}$. Put $p=-G_{01}$, $k=C/p$, $w=D/p$, and abbreviate $J_{ij}=Z_i(ij)$. Define

$$
 \begin{aligned}
 L={}&w[G_{03}b-d_0(G_{10}a+G_{13}b)/d_1]
       +G_{30}a-d_3(G_{20}a+G_{23}b)/d_2,\\
 N={}&w[d_0 J_{12}/d_1+k(Z_0(12)-G_{01}-C)
                      -(k+1)(kJ_{01}+J_{02})]\\
    &+d_3 k^2J_{21}/d_2+k(Z_3(12)-D-G_{32})
                      -(k+1)(kJ_{31}+J_{32}).
 \end{aligned}
$$

* If $L<0$, every sufficiently large $A$ has a fully mixed stationary equilibrium with all four hazards between positive multiples of $1/A$. No condition on the forty other entries is needed.
* If $LN<0$, every sufficiently large $A$ has a fully mixed stationary equilibrium with $q_0\sim a/A$, $q_3\sim b/A$, $q_2\sim\sqrt{-L/(NA)}$ and $q_1\sim kq_2$. This particular branch persists when $d_3$ is replaced by $d_3+\lambda/\sqrt A$ with $\lambda$ any fixed real number, or uniformly for $\lambda$ ranging in a fixed compact set. In the latter statement $\sqrt A q_2$ approaches the positive root of $L+ak\lambda Y+NY^2=0$ for the corresponding parameter.

In all cases each original opponent-deleted stationary profile absorbs geometrically. Its stationary indifferences verify every original replacement, and the uniform finite-horizon target follows as in [the full-profile terminal selection interface](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean), `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`.

## Compactness up to equality when $L<0$

The limiting stationary field from the companion paper, in $x=Aq$ coordinates, is $F_i=(Gx)_i+d_i x_2x_3$ in rows 0 and 1, and $F_i=(Gx)_i+d_i x_0x_1$ in rows 2 and 3. On every subcritical ray $C,D>0$, $CD<G_{01}G_{32}$ its degree modulo two on the positive orthant is one, with all positive roots in a bounded box away from its boundary. Keep $d_0,d_1,d_2$ fixed and approach the critical $d_3$ from below, starting on that subcritical side.

Suppose positive roots escape on this compact parameter arc. The two unpriced linear coefficients in rows 1,2 first force $x_0\to a$, $x_3\to b$, $x_1/x_2\to k$ with $x_1,x_2\to\infty$, as in the companion paper. More precisely those two equations give identically

$$
 d_1(x_3-b)x_2=-G_{10}x_0-G_{13}x_3,\qquad
 d_2(x_0-a)x_1=-G_{20}x_0-G_{23}x_3 .
$$

At a variable parameter $d'_3\le d_3$, summing row 3 and $w$ times row 0 therefore gives

$$
 0=a(d'_3-d_3)x_1+w[G_{03}x_3-d_0(G_{10}x_0+G_{13}x_3)/d_1]
             +G_{30}x_0-d'_3(G_{20}x_0+G_{23}x_3)/d_2 .
$$

Here $wG_{01}+D=wC+G_{32}=0$ at criticality. Escape can only converge to the critical endpoint. The first term is nonpositive and the other terms tend to $L<0$. This is impossible. Nonzero finite boundary roots and approach to zero are already excluded by the W9 signs and invertibility of $G$. One common box consequently carries the odd degree right up to the critical table. Uniform convergence on this box gives the first conclusion.

## The two hazard scales

Let $\epsilon=A^{-1/2}$ and parameterize physical hazards by

$$
 q_0=\epsilon^2(a+\epsilon l),\quad
 q_3=\epsilon^2(b+\epsilon m),\quad
 q_2=\epsilon Y,\quad q_1=\epsilon kY+\epsilon^2 V .
$$

Use the genuine stationary residual $F_i^{\rm phys}=P_i-(1-H_i)Q_i$ from the companion paper. All four constant and order-$\epsilon$ terms vanish identically because $G_{12}+d_1b=G_{21}+d_2a=0$, $G_{01}k+C=Dk+G_{32}=0$. Thus all four residuals divided by $\epsilon^2$ extend polynomially across zero. Their first two limits in row order 1,2 are

$$
 d_1 m Y+G_{10}a+G_{13}b-J_{12}Y^2,\qquad
 d_2 l kY+G_{20}a+G_{23}b-J_{21}k^2Y^2 .
$$

At positive $Y$ they solve uniquely for $m,l$. In row 0 the limit is

$$
 G_{01}V+d_0mY+G_{03}b+
   [k(Z_0(12)-G_{01}-C)-(k+1)(kJ_{01}+J_{02})]Y^2 .
$$

In row 3 it is

$$
 DV+d_3lkY+G_{30}a+
   [k(Z_3(12)-D-G_{32})-(k+1)(kJ_{31}+J_{32})]Y^2 .
$$

For instance, the marked term in row 0 is exactly $d_0(b+\epsilon m)q_2(1-q_1)$ and the fixed passive pair $12$ contributes $Z_0(12)q_1q_2(1-q_3)$. The product $(1-H_0)Q_0$ at order $\epsilon^2$ uses only the two forced singleton-rival offers involving 1 and 2. This verifies the odds-free phase scaling and the signs of the joining terms. If the normalized slope $d_3$ is perturbed by $\lambda\epsilon$, row 3 has the additional term $ak\lambda Y$ at this order.

Solve row 0 for $V$. After eliminating $m,l,V$ the last row is exactly $L+ak\lambda Y+NY^2$. When $LN<0$ this polynomial has one positive simple root for every finite $\lambda$. The remaining three pivots $d_1Y,d_2kY,G_{01}$ are nonzero. The implicit function theorem on these genuine four equations gives exact stationary profiles at the stated scales. Compact intervals of $\lambda$ have a common positive lower bound on the root and on its absolute derivative, so a finite cover gives the asserted uniform version.

## Both signs of $L$ occur at every hard singleton magnitude

Write $G_{12}=u>0$, $G_{21}=v>0$, $-G_{32}=e>0$. On expanding the definition, $L$ has the form

$$
 L=a(U_0-U_1/k)+b(V_1/k-V_0)
$$

where

$$
 \begin{aligned}
 U_0&=G_{30}-(-G_{31})(-G_{20})/v-e(-G_{10})/u,\
 V_1&=(e/p)[G_{03}-p(-G_{23})/v-(-G_{02})(-G_{13})/u],\\
 U_1&=e[(-G_{20})/v+(-G_{02})(-G_{10})/(p u)],\
 V_0&=(-G_{31})(-G_{23})/v+e(-G_{13})/u .
 \end{aligned}
$$

All four coefficients are strictly positive. Indeed $x=G^{-1}\mathbf1\gg0$ and $Gx\gg0$. In rows 1,2 this gives $u x_2>(-G_{10})x_0+(-G_{13})x_3$ and $v x_1>(-G_{20})x_0+(-G_{23})x_3$. Substituting into the respective inequalities of rows 3 and 0 gives $U_0>0$ and $V_1>0$. Now any $a,b,k>0$ can be prescribed by choosing the four $d$ at criticality. For $k$ sufficiently small or sufficiently large the coefficient of $a$ takes opposite signs. Taking $a/b$ large realizes each of the two strict signs of $L$. Moreover the unmarked passive $Z_0(12)$ enters $N$ with coefficient $wk>0$, so its choice can force $N<0$ for any fixed values of every participating award. The open sector $L>0>N$ thus exists at every hard magnitude even if the two-period guard inequalities fail with strict margins. This extension is local to the four-price critical surface and its stated collar. No Lean commands were run.
