# Review of the three-player growing arm in witness eight

I checked the [three-player arm](../notes/ASTRA_TRIPLE_ARM__A_GROWING_THREE_PLAYER_ARM_IN_WITNESS_EIGHT.md) for the specified original rewards, arbitrary positive accuracy, and full unilateral timing responses. I found the mathematical construction and its stated producer comparisons valid.

The adjustment of the three joining prices makes player 3's offer exactly
$B r- (2+9L/5)W/6$. Substitution of the definition of $r$ gives $z$.
The passive row has $W/6-7r/5$. Together with the two other mixers'
indifferences these equations give recursion (1) with the correct deleted
survivals. The two adverse triple and grand changes at player 2 have total
contribution $-2D(2r)r$, since these are the alternatives with 1 and 3 both
quitting and 0 either waiting or quitting. This dominates the favorable
$D(1-r)x(2r)$ under $x<2r$. Thus its full date guard holds for all $D\ge0$.

For a small terminal $W_N=w$, the uniform small-seed argument works even when
the singular endpoint could be reached first by $2r=1$. The invariant
$d_j\le C$ bounds both $r_j$ and $x_j$ by constants times $W_j$ while
$W_j\le w$. No low-$W$ singularity is then possible. The reverse geometric
bound on $W_j$ justifies summing each quadratic remainder, and
$\sum_{j<N}2^{j-N}\gamma^j\to0$ makes the initial mismatch $d_0=0$
irrelevant to the limiting coefficient of $R-T$. Direct substitution gives
$d_*=29L/[15(L+7)]$, and the difference of linear coefficients is the
stated strictly positive fraction. Since $7d_*>8$ exactly on the specified
range, the solo-0 amount becomes positive uniformly for large $N$.

Increasing the seed for each fixed large $N$ continuously supplies the endpoint
$t=1/14$ before $l=1$ or the loss of properness. At that endpoint the passive
payoff through the arm is a convex average of numbers at most 4, including
the final value $l<1$, and $T=5$. Consequently the selected root has a
uniformly positive solo-2 and solo-3 probability and discrepancy at just
one calendar seam, of order $2^{-N}$. This two-label survival bound controls
every unilateral reply and permits the cited fixed-target subsequence.
I independently checked the fifteen pure-coalition deviations on the specified
completion. The price sign on the two listed stationary rays and the large-date
failure of the old pair arm both follow without assumptions on the other
players' optimality there. The construction proves a reward subclass and leaves
arbitrary W8 completions unresolved. This review used ordinary mathematics;
no Lean build was run.

## Two-zero return and the positive-core example

I also checked the sections “A second arm with both core values zero”, “The
two-zero arm at arbitrary singleton magnitudes”, and “A single three-player
date with two positive core payoffs”. In the two-zero return the crossing
at a proper row is unique: the numerator after clearing positive denominators
is at most quadratic, with strict opposite endpoint signs. The nonnegative
current Quit value and uniformly negative passive receipt give
$d_j-d_{j+1}\ge u y_j$; the bound $Q_3(y)\le M y$ then proves the geometric
tail estimate. The two alternative solo preparations in the magnitude version
give the stated positive incoming 3 values. Both determinant formulas for
the small-positive expansion follow by collecting coefficients of the three
row-2 singleton rewards; the large-$p$ comparison holds because its passive
return remains bounded at the fixed table. Each physical period supplies both
distinct solo owners. The halfspace consequence uses the stationary-ray
comparison on the original additive three-price fiber.

For the single $013$ opening at $(9,-13/2,5/2)$, $P_3=-43x/41$ and $Q_3=0$
yield the displayed $s$ exactly. The core Wait residuals divide the required
continuation by their own deleted survival. Direct product expansion gives
the two formulas in the note. I inspected and reran
`python3 math/experiments/ASTRA_TRIPLE_ARM__ONE_ROW_PRICE_BOX.py`; its
1024 rational bounds all pass. Its interval products take all four endpoint
products, and every division tests strict positivity of the denominator.
The four faces cover the specified square. The face transformation is
invertible and stays fixed as the higher rewards vary, while the vanished
$Q_3$ equation can still be solved for $q_1$ since its central derivative is
$-41/10$. Consequently the Miranda root and the positive solo endpoints
persist on an open neighborhood in all 56 centered coordinates. This certifies
a four-player ordinary-equilibrium subclass and leaves unrestricted W8 open.
