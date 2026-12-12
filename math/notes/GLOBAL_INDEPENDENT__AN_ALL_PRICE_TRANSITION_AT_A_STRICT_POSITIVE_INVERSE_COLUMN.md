# An all-price transition at a strict positive inverse column

Use centered foreign singleton matrix $G$ with zero diagonal. Fix the
literal supplied $G$, with $\det G>0$ and $y=G^{-1}e_o\gg0$.
Then the core principal determinant is $(\det G)y_o>0$.
Define $g=G_{Co}$, $h=y_C/y_o$, $\alpha=G_{oC}h=1/y_o$ and
$H=\prod_{j\in C}h_j>0$. In particular $G_Ch=-g$.
These equalities use no generic perturbation. Existence of such a
column under hypothetical failure follows at the actual $G$ from
the [strict inverse-column theorem](../exports/FIN4_STRICT_INVERSE_COLUMN_AND_ALL_END_MINIMUM_REDUCTION.md).

Fix a compact box $S$ of signed core price ratios, the three actual
core prices being $Ms_i$; the triple receipt of $o$ is $X$.
All remaining higher passive receipts, every joining increment at all
28 entries (including ties), and all signed own levels may be fixed
arbitrarily. The following two statements concern actual games.

* For any bounded $S$, all $X\le-KM^2$ give a fully proper stationary
  equilibrium once $M$ is large. The constant $K$ depends only on
  $G,o,S$, before all joining magnitudes and the remaining prices.
* Suppose also that $g_i\ne0$ for all three cores. Put
  $A=-\operatorname{diag}(g)^{-1}G_C\operatorname{diag}(h)$.
  If $\det A<0$ or $\det A>1/4$, choose a compact positive-width
  box $S$ about $s_i^*=g_i/(h_nh_p)$ for $\{n,p\}=C\setminus i$.
  This box depends only on $G,o$. For all sufficiently large $M$,
  all $s\in S$ and **every real $X$**, the game has a signed
  uniform-equilibrium payoff, with at least three proper stationary
  actors. The cutoff on $M$ may depend on the remaining fixed data.
  The box and cutoff precede the varying triple price, including
  arbitrarily fast negative divergence.

**Small scale for the deepest tail.** Write $L=\sqrt{-X}$,
$\lambda=M/L$. Set the core and observer odds respectively to $b/L,z/L$.
Use $F_i=N_i-J_i W_i$ where $N_i$ is the nonempty rival passive sum
above the own singleton, $J_i$ the odds-weighted sum of joining
increments and $W_i$ the nonempty rival odds weight. Positive $F_i$
pays waiting. The exact equations multiplied by $L$ are polynomials
in $(b,z,1/L,\lambda,s)$, with limits at $1/L=\lambda=0$
$$G_Cb+gz=0,\qquad G_{oC}b-\prod b_i=0.$$
The first equation forces $b=zh$; the reduced last equation is
$\alpha z-Hz^3=0$. Its strictly positive root has derivative
$-2\alpha\ne0$. Invertibility of $G_C$ gives a unique nearby
strictly positive root by the implicit function theorem. For the
quantifier on $K$, first set $1/L=0$: only the term
$\lambda s_i b_n b_p$ is then added to each core row, and no
additional term to the observer. Hence choose a sufficiently short
closed $\lambda$-interval starting at zero on which these roots remain
positive and regular uniformly for $s\in S$, using only $G,o,S$.
Regularity and compactness now allow $1/L$ sufficiently small after
the remaining monetary data have been fixed. Choosing $K$ at least
the reciprocal square of the upper endpoint proves the first result.

**Transition.** At finite $\kappa=-X/M^2$, scale all odds by $1/M$.
The scaled fields $MF_i$ are polynomial in $1/M$ and the four scaled
odds $(b,z)$, jointly smooth also in $\kappa,s$. At $1/M=0$ they are
$$G_Cb+gz+(s_i b_n b_p)_i,\qquad G_{oC}b-\kappa\prod b_i.$$
For $s=s^*$ these have the exact branch
$b=t h$, $z=t-t^2$, $\kappa=\alpha/(Ht^2)$.
To check its Jacobian put $b_i=h_i x_i$, divide core row $i$ by
$g_i$ and linearize at $x=t\mathbf1$. The three rows in variations
$(v,w)$ equal $-Av+t((\sum v_i)\mathbf1-v)+w\mathbf1$.
Since $A\mathbf1=\mathbf1$, the induced two-dimensional map modulo
constant vectors is $-(\bar A+tI)$. Its determinant is
$t^2-t+\det A$ because $\operatorname{tr} A=0$ and its eigenvalue
on constants is one. Under the stated condition this never vanishes
on $[0,1]$. A kernel vector must have $v$ constant; the observer row
then gives $-2\alpha v_i=0$ and the core rows give $w=0$.
The fully proper branch thus persists on any compact subinterval
of $0<t<1$, uniformly in sufficiently nearby $s$ and $1/M$.

**The endpoint with a quiet observer.** Put $\kappa_0=\alpha/H$.
At $(t,z)=(1,0)$ the core derivative with $z$ held fixed is invertible:
the transverse map is invertible and the constant direction has
derivative $2t-1=1$. Thus the true core system has a smooth local
solution $b(z,s,1/M)$ with all three coordinates positive, defined
on both sides of zero even when negative $z$ is only an algebraic
parameter. At the centered limiting data $dt/dz=-1$; the observer
field after substitution has derivative $2\alpha>0$ with respect
to $z$ at $\kappa_0$. Both facts persist uniformly near this point.
The full system has its nearby root $z_*$; for $z_*>0$ use it, and
for $z_*\le0$ take the actual core at $z=0$. Monotonicity gives
$MF_o(0)\ge MF_o(z_*)=0$, exactly the quiet observer guard.

For $\kappa\le\kappa_0-\delta$ with fixed small $\delta>0$, the
same quiet core at $z=0$ is independent of $\kappa$. Its observer
field at $\kappa_0-\delta$ has a strict positive limiting margin,
which persists after shrinking $S$ and increasing $M$; the field is
affine decreasing in $\kappa$ with slope $-\prod b_i<0$ at every
finite $M$. This covers the entire remaining side, even $X/M^2$
unbounded positive. Choose the deepest-tail constant $K>\kappa_0+1$
on an initial compact box around $s^*$ and then shrink that box.
Cover the compact transition from the seam neighborhood to $K$ by
finitely many regular positive-root neighborhoods. Their parameter
widths are chosen first at $1/M=0$ using only $G,o$; persistence on
the resulting smaller closed box then holds at all sufficiently large
$M$ after fixing the other rewards. Alternatively treat the finitely
many scaled perturbation coefficients as independent parameters near
zero. At every retained equilibrium at least two proper active rivals
remain after deleting any owner; geometric absorption therefore gives
the signed original payoff and finite-horizon deviation bounds.

**Scope.** The no-counterexample singleton tests force named positive
inverse columns listed in [the sign classification](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md#which-inverse-columns-the-singleton-conditions-force).
Among those, the following literal choices have two negative entries
in $g$, forcing $\det A=-\det(G_C)H/\prod g_i<0$ independently
of the singleton magnitudes:
W1/2, W3/2, W4/1, W5/2, W6/2, W7/0, W8/2, W9/0,
W10/0, W20/1 (notation W-class/observer). Each other literal
singleton matrix with the numerical determinant criterion also works.
If the necessary condition fails, every completion already has an
equilibrium without any inferred support. The regular transition does
not address $0<\det A\le1/4$; the deepest-tail result still applies.
This strengthens the [quiet-observer cone](UNRESTRICTED_ENDGAME__A_THREE_CORE_PRICE_CONE_AT_THE_SUPPLIED_SINGLETON_MATRIX.md)
on a newly chosen box around the positive inverse column; an arbitrary
previously prescribed price cone need only admit the deepest-tail part.

Four more sign placements force the second regular case: W13/1,
W15/1, W17/2 and W21/2. In increasing order of the three remaining
labels, the normalized entries on the forward three-cycle are all
negative (their $G_{ij}$ has the sign of $g_i$), so those on the
reverse cycle are all greater than one by the row-sum identity.
Writing them as $1+p,1+q,1+r$ with $p,q,r>0$, the determinant is
$(1+p)(1+q)(1+r)-pqr>1$. These four tests and the preceding ten
are disjoint.

## Denominator-free transition with singleton ties

Drop the assumption that the entries of $g$ are nonzero. Write
$B=G_C\operatorname{diag}(h)$, so $B\mathbf1=-g$, and
$\beta_i=G_{oi}h_i$, so $\sum\beta_i=\alpha$. In the coordinates
$(x,z)$ above, before any row divisions, the full derivative along
the branch has determinant
$$-2\alpha\,[\det B-(\prod_i g_i)(t^2-t)].$$
Indeed when all $g_i\ne0$ its ratio to the determinant at $t=0$ is
$(t^2-t+\det A)/\det A$ by the quotient computation: the two
remaining equations on the constant direction and $z$ have determinant
independent of $t$. At $t=0$ eliminating the invertible block $B$
gives $-2\alpha\det B$. Substituting $\det A=-\det B/\prod g_i$
gives the formula. It continues to zeros in $g$ by approximating the
off-diagonal entries of the numerical derivative matrix $B$ with
nonzero row sums, always defining $g=-B\mathbf1$, with $\beta$
unchanged. This is just a polynomial identity for matrices.
At $t=1$ the core derivative with $z$ held fixed is invertible even
in this case: in each row its two off-diagonal entries become the
negatives of their interchanged original values, giving determinant
$-\det B$. The same seam derivative and compactness proof now apply.
Thus any $g_i=0$ suffices by itself for the all-$X$ conclusion at an
actual positive inverse column. The corresponding open box may be
centered on a zero component $s_i^*=0$.

[Independent transition and seam review](../feedback/GLOBAL_INDEPENDENT__AN_ALL_PRICE_TRANSITION_AT_A_STRICT_POSITIVE_INVERSE_COLUMN__BY_UNRESTRICTED_ENDGAME.md).
The deepest tail in isolation also follows from the
[all-scale signed-column test](../revisit/POSITIVE_GRAND_REWARDS_AT_EVERY_SCALE.md#an-all-scale-test-with-several-coalition-sizes-and-both-signs)
using $U_{o,C}=-X$ and $t=1/\sqrt{-X}$; the bound $|M s_i|t$
is uniformly small for large $K$. The middle transition and its
true quiet endpoint provide the additional coverage here.
