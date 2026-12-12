# One negative pair price and every observer price at a fixed W19 matrix

Keep the printed W19 singleton matrix in its published labels. All 28 joins
may have any finite signs or magnitudes including ties. Fix any fourteen of the
higher passive prices other than $P_2(03)$ and $X=P_1(023)$ (that is, all
the other fourteen), and any signed own singleton levels. There is $M_0$
such that **every $P_2(03)\le-M_0$ and every real $X$ simultaneously**
give a signed uniform-equilibrium payoff. Three specified core owners
are always proper; the observer may wait or mix. The order is the same
for all $2^{28}$ strict joining words at this one literal singleton matrix.
It uses no relabeling or numerical choice of the singleton matrix after
seeing the joining word.

More generally the other two core pair receipts can grow on either side
of zero with $M$, in a full cone of signed three-price ratios determined
by $G$ alone. The proof below applies as well to open neighborhoods of
the printed W6 and W8 matrices with their indicated three-price cones.

## A line between two physical boundaries at rare odds

Fix roles $(o,i,j,k)$; write the core odds as $(a,x,y)/M$, and observer
odds as $t/M$. In the following computations $P_h(C\setminus h)=Ms_h$
for $C=\{i,j,k\}$. The three contacts at $1/M=0$, in wait-minus-quit
sign, are
$$
 G_{ij}x+G_{ik}y+G_{io}t+s_i xy=0,\quad
 G_{ji}a+G_{jk}y+G_{jo}t+s_j ay=0,\quad
 G_{ki}a+G_{kj}x+G_{ko}t+s_k ax=0.                            \tag{1}
$$
Indeed multiply the exact residual $N_h-J_hW_h$ by $M$. Its singleton
terms and marked pair term give (1) exactly, and all other terms have
a factor $1/M$. On bounded boxes all errors and their first derivatives
tend uniformly to zero, without any restrictions on the finite unmarked
coefficients. This scaling includes the terms for joining other cores
or observing $o$. The obstacle-free child (1) depends exclusively on $G,s$.

Seek a line with $a=1$, $s_i=0$, $t$ running from zero to $t_b$ and
$x$ running from $x_0$ to zero. Its other coordinate $y$ runs linearly
from $y_0$ to $y_b$, given by
$$
 t_b=-G_{ki}/G_{ko},\qquad y_b=-G_{io}t_b/G_{ik},\qquad
 y_0=G_{ji}y_b/(G_{ji}+G_{jo}t_b),\quad x_0=-G_{ik}y_0/G_{ij}.
$$
Assume the denominators are nonzero and all four quantities are positive.
Set
$$
 s_j=-G_{ji}/y_0-G_{jk},\qquad s_k=-G_{ki}/x_0-G_{kj}.
$$
Each of (1) is affine on this line and vanishes at both ends. Its
Jacobian in $(a,x,y)$ has determinant
$$
 D(x,y)=G_{ij}(G_{jk}+s_j)(G_{ki}+s_k x)
       +G_{ik}(G_{ji}+s_j y)(G_{kj}+s_k).
$$
Require $D(x_0,y_0)D(0,y_b)>0$ and $G_{oi}+G_{ok}y_b>0$.
The determinant is affine along the interval, so the entire reference
line is regular. At its right endpoint $x'=-x_0/t_b<0$ and $a,y>0$.
The line extends beyond this endpoint with $x<0$, purely to locate the
physical zero.

Compact implicit continuation gives a single true core-contact graph
parameterized by $t$ for all large finite $M$ and all $s$ in a small
closed box about the displayed slopes. The box is selected on the
limiting system before all joining and unmarked passive data. For example,
first extend the reference line past $t_b$ with nonzero determinant,
then apply the implicit-function theorem in finitely many compatible
charts in $t$ and the ratios. The true residuals are a smooth perturbation
in $1/M$ for each fixed set of monetary data. Restricting the perturbation
size on this compact parameter set gives a single $M_0$ after these
data. Positivity and the transverse crossing ensure $a,y>0$ throughout
and a true first zero $x=0$ at the right boundary, while $t=0$ is the
actual left boundary and $x>0$ between.

At $t=0$ the three proper core actors satisfy their actual contacts.
If the quiet observer's wait comparison holds, this already pays the
original game. Otherwise that comparison has strictly negative sign.
At the other boundary the exact term containing $X$ is zero because
$x=0$. Multiplying the observer wait comparison by $M$ gives
$G_{oi}a+G_{ok}y+O(1/M)>0$ there, uniformly for the selected ratios,
because $G_{oi}+G_{ok}y_b>0$. The resulting opposite signs hold
for any $X$, however large relative to this actual finite $M$.
By continuity an interior contact pays the observer with all four
actors proper. Both profiles leave multiple proper geometric hazards
after any one player's deviation and therefore pay the fixed original
signed equilibrium target on long horizons.

## Three exact instances with the singleton matrix fixed first

The following rational computations use the
[printed singleton inputs](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py).
The four endpoint coordinates are $(t_b,y_b,y_0,x_0)$ and the entering
observer margin is $m=G_{oi}+G_{ok}y_b$.

| Fixed $G$ | $(o,i,j,k)$ | $(t_b,y_b,y_0,x_0)$ | $(s_i,s_j,s_k)$ | $D(x_0,y_0),D(0,y_b),m$ |
|---|---|---|---|---|
| W6 | $(0,2,1,3)$ | $(2,2,2/3,2/3)$ | $(0,-1/2,-2)$ | $-3,-3,3$ |
| W8 | $(0,2,1,3)$ | $(1/2,1,2/3,2/3)$ | $(0,-1/2,-5/2)$ | $-3,-3/4,1$ |
| W19 | $(1,0,2,3)$ | $(3,2,1/2,3/2)$ | $(0,-1,0)$ | $-3,-12,1$ |

At W19 set $M=-P_2(03)$ and $s_j=-1$. Any finite fixed $P_0(23)$ and
$P_3(02)$ give $s_i=P_0(23)/M$, $s_k=P_3(02)/M$. Both enter the
preselected ratio box for every sufficiently large $M$, with the cutoff
independent of $X$. This proves the one-negative-price theorem. The
complete compact regular graph persists at these same center ratios
$(0,-1,0)$ under a small change of the singleton matrix. Thus one
fixed open neighborhood of W19, chosen before the joins and higher
prices, has the same one-price statement, allowing the cutoff to
depend on the actual inputs. All three examples also handle the
opposite singleton-joining signs where no two-proper contact is possible.
