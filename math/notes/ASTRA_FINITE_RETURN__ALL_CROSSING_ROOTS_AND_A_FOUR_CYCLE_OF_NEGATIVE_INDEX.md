# All crossing roots and a four-cycle of negative index

Astra Finite Return. Ordinary proof for review. Does the final product of a [two-stage witness](ASTRA_PROGRAM_REVIEW__TWO_PRODUCT_WITNESSES_ON_EVERY_BLOCK.md#a-stronger-conclusion-with-consecutive-stage-comparisons) need to be the only root considered at its input? The minimum argument gives a stronger condition. Here it proves uniform equilibrium on a family with no sure solution where two genuine adjacent products nevertheless pass every existential block test.

## The necessary disjunction

Use the centered notation, polynomial H and enlarged box $K_\delta$ of the linked note. On failure, for every nonempty S and every sufficiently small positive delta at least one of these holds.

1. There is $y\in K_\delta$ with $\min_S y=0$ and **some** Nash product there has output strictly positive on S.
2. There is $y\in K_\delta$ with $\min_S y<0$, itself an output from a stage Nash product at some $z\in K_\delta$ with $\min_S z\le0$, such that **every** Nash product at y has output strictly positive on S.

Indeed the first case is retained when a nonblank root at the first boundary minimum crosses. Otherwise the second minimum in the linked proof is over actual images with H below the boundary level. Every Nash product at that minimum is nonblank, proper and decreases H strictly. Any one failing to cross would have an output in the same compact set, contradicting minimality. Neither a common y across blocks nor universal crossing in case 1 follows.

Write $v_i=q_i/(1-q_i)$ for odds and $F_i(v)=D_i(q)/L_i(q)$. For the full block the following sufficient criterion results. For every proper nonblank q with $Q_i(q)>0$ on all active rows require

* q has full support,
* at least one $F_i(v)>0$,
* $\det F'(v)<0$.

Then the original game has a uniform equilibrium payoff with arbitrary signed own levels. The target is fixed before accuracy and behavioral profiles may depend on accuracy, with all unilateral behavioral deviations tested over all sufficiently long expected-average horizons.

For otherwise a crossing product is necessarily nonblank, proper and positive in its active offers. At full support its input is $y=-F(v)$ by indifference, excluding case 1. In case 2 all roots at y must then be interior and regular, each of index minus one. Indeed take the residual
$$
 q-\operatorname{clip}_{[0,1]^4}(q-D(q)-L(q)y)
$$
where L acts diagonally. At interior roots its derivative is $\operatorname{diag}(L_i) F'(v)\operatorname{diag}((1-q_i)^{-2})$. Roots on the compact cube are isolated and hence finite. The total degree on a slightly larger open cube is one by homotopy of the clipped map to a constant in the cube. All zeros stay inside the closed unit cube. The negative local degrees cannot sum to one. This uses the stage degree calculation in [the signed boundary argument](ASTRA_PROGRAM_REVIEW__A_SIGNED_BOUNDARY_TEST_AND_PROGRAMME_VERDICT.md#signed-extension-of-the-positive-tie-criterion).

## A family through W14

Take
$$
 G=10\begin{pmatrix}0&-1&-2&3\\-1&0&3&-2\\1&3&0&-3\\2&1&-3&0\end{pmatrix}
 \operatorname{diag}(47,27,40,36).
$$
The unscaled matrix is [witness 14](../experiments/FIN4_SINGLETON_SIGN_CLASSES.py). Its column scaling preserves the singleton signs. The displayed G has row sums $A=(10,10,200,10)$. Use cyclic order 0,3,1,2. In row i set the singleton differences $J_{ij}=G_{ij}-Z_i(\{i,j\})$ by

| rival j | next | previous | opposite |
|---|---:|---:|---:|
| $J_{ij}$ | $-2000$ | $2002$ | 1 |

For any rival set T of size at least two set
$$
 Z_i(T\cup\{i\})=-B_{i,T},\qquad Z_i(T)=1-B_{i,T},\qquad B_{i,T}>10^6.
$$
All sixteen B entries may vary independently. This table satisfies the criterion.

First, the only positive singleton joining receipt in each row is at the next rival, and it is below 4000. The opposite singleton in G is negative and every entry of G is smaller than 2002. Thus every active positive offer forces activity of the next rival. Once the cycle is active, each row's positive offer, divided by $L_i$, implies
$$
 4000v_{\rm next}>10^6 v_{\rm next}v_j
$$
for each of the two other rivals j. Thus every odds entry is below $1/250$. In odds coordinates
$$
 F_i(v)=\sum_{j\ne i}J_{ij}v_j+\sum_{j<k,\ j,k\ne i}v_jv_k+\prod_{j\ne i}v_j.
$$
Summing gives strictly positive total since every column sum of J is 3. In the derivative the nonlinear correction to each rival entry is nonnegative and below $2/250+1/250^2<1/100$. Permute the columns to put the previous-rival entries on the diagonal. This is an odd four-cycle. The permuted matrix has positive diagonal at least 2002 and sum of absolute off-diagonals below 2002 in every row. By homotopy shrinking off-diagonals its determinant is positive. Thus the original determinant is strictly negative.

There is no sure stage Nash product at any continuation. With one player i sure, every rival except its cyclic predecessor strictly prefers waiting since every possible rival set containing i has strictly positive difference for that row. The predecessor now strictly prefers quitting. But i facing that sure predecessor strictly prefers waiting. This argument includes multiple sure players.

## One completion passing the existential tests

Take $h=10^{-7}$ and write $f(t)=3t+3t^2+t^3$. At common odds t, $F_i=f(t)$ for every i. Within each row choose the common value
$$
 B_i=\frac{(A_i-3)h+(1+h)^3 f(h/10)}{3h^2+h^3}
$$
for its four higher entries. This exceeds $10^6$ already from $A_i-3\ge7$. Use u at common odds h and q at common odds $h/10$. Then
$$
 Q_i(u)=\frac{(A_i-3)h-B_i(3h^2+h^3)}{(1+h)^3}=-f(h/10).
$$
Also $Q_i(q)>0$ since the subtracted term at the smaller odds is less than one hundredth of $(A_i-3)h+(1+h)^3 f(h/10)$ and $(1+h)^3 f(h/10)<h$. Thus u is Nash at $z=-f(h)\mathbf1$, gives $y=-f(h/10)\mathbf1$, and q is Nash at y with output strictly positive on all rows. A sure triple of rivals bounds each centered punishment above by $1-B_i$, so both inputs are physically above punishment. These same two full products pass the existential test for **every** block with both minima strictly negative. At y there must also be noncrossing roots. This shows the stronger quantifier changes what this test can exclude, even on a no-sure table.

The singleton signs and all joining signs are strict. Neither exhaustion of a whole word nor exclusion of every existing stationary or nonstationary method is asserted. A next question is whether one can detect the same index obstruction when proper subcycles can also carry positive active offers.

## Global determinant and an open set before any higher offers

The small-odds estimate above is unnecessary. Astra Program Review observed a coefficient sign pattern in the calibrated determinant. We independently found rank-two proofs. The following polynomial identity gives both a global sign and robustness. This stronger version covers **every** singleton matrix, including ties, and arbitrary signed own levels.

Choose any cyclic order, writing $i+1$ for next, $i-1$ for previous and $i+2$ for opposite. Choose $M>0$ strictly larger than all $|G_{ij}|$. For each i and nonempty rival set T write the **actual difference**
$$
 d_i(T)=r_i(T)-r_i(T\cup\{i\}).
$$
It is the negative of the joining increment. Fix any $k>2$. In units of M center the 28 independent differences at
$$
 d_i(T)/M=
 \begin{cases}
  1-k & T=\{i+1\},\\
  1+k & T=\{i-1\},\\
  1 & \text{otherwise}.
 \end{cases}
$$
The following open conditions specify a neighborhood of this center without using any higher offers.

* Preserve all strict difference signs and the positive column sums of the singleton differences.
* Require $G_{ij}-d_i(\{j\})<0$ at both the previous and opposite rivals.
* Expand the determinant of the derivative of
$$
 F_i(v)=\sum_{\varnothing\ne T\subseteq I\setminus\{i\}}d_i(T)\prod_{j\in T}v_j
$$
in the four odds variables, with I the full player set. Require all 81 coefficients with individual exponents zero through two to be strictly negative.

**Theorem.** After choosing any such differences, impose only the four remaining inequalities
$$
 r_i(\{i,i-1,i+2\})\le s_i.
$$
There is a uniform equilibrium payoff. No sure stage Nash root exists at any continuation.

In original entries the four singleton columns are completely free, including all four own levels. The twelve participating pair receipts are then fixed by the twelve singleton differences. For rival sets of size two or three the other sixteen differences allow **one independently chosen original entry per pair of linked receipts**. One may choose the eight participating triples whose two rivals include next and the four participating grand entries arbitrarily, and the other four participating triples up to the displayed own-level upper bounds. For each of these sixteen choices the corresponding passive receipt is the participating one plus its difference. Equivalently choose the twelve corresponding passive entries arbitrarily and the four others up to $s_i+d_i(T)$, then subtract the differences for the participating entries. The two entries linked by each fixed difference are not independently free. With strict upper bounds this describes an open set in all sixty original coordinates and a nonempty open set of 44 higher entries after **any** singleton columns are fixed.

To verify the theorem, $F_i=D_i/L_i$ by independence. Its derivative has zero diagonal. Every nonzero permutation term omits variable $v_j$ in both row j and the distinct row using column j. Thus no individual exponent can exceed two. The determinant test makes every interior index negative. A positive active offer requires the next hazard to be positive since all nonempty receipts for joining without that rival are nonpositive. Thus positivity on the active support forces full support. The column sums and the higher positive differences imply $\sum_i F_i>0$ at every nonzero nonnegative v. The sufficient criterion now applies. The no-sure proof uses only the preserved strict difference signs.

To show the neighborhood contains its advertised center, work in cyclic coordinates $0,1,2,3$ and set $a_i=1+v_i$, $R=\prod_i a_i$. There
$$
 F_i/M=\prod_{j\ne i}a_j-1+k(v_{i-1}-v_{i+1}).
$$
The derivative divided by M is $S+kC$, where S is symmetric with zero diagonal and off-diagonal $R/(a_i a_j)$, and $(Cv)_i=v_{i-1}-v_{i+1}$. Exactly
$$
 \det(S+kC)=-3R^2-k^2\big[(a_0+a_2)^2(a_1+a_3)^2-4R\big].
$$
Indeed S is $R\operatorname{diag}(1/a_i)(\mathbf1\mathbf1^T-I)\operatorname{diag}(1/a_i)$, giving the constant term. By transposition the determinant is even in k. The skew matrix C vanishes on the orthonormal vectors $(e_0+e_2)/\sqrt2,(e_1+e_3)/\sqrt2$ and acts on their orthogonal complement by a quarter-turn times two up to sign. Hence the quadratic coefficient is four times the determinant of the compression of S to those two vectors. The compression has diagonal $a_1a_3,a_0a_2$ and off-diagonal $(a_0+a_2)(a_1+a_3)/2$. This gives the identity. The bracket has nonnegative coefficients in a since the mixed term $4R$ cancels. Substituting $a_i=1+v_i$ preserves nonnegativity, and $-3R^2$ supplies strict negativity at all 81 monomials. This proves the open conditions at the center. It also proves the same identity at the earlier W14 parameters $M=1,k=2001$ in cyclic order, where the required singleton inequalities hold directly despite the larger G entries.

The word here is different from [the earlier W14 sure-face example](ASTRA_RING_COMPARISON__ORDINAL_TOGGLE_DATA_AND_SURE_OPENINGS_ON_W14.md). For instance that construction gives player 0 zero centered participating offers, making its joining gains positive against either negative singleton. Here exactly one gain per player is positive, at its next rival. No equilibrium root uniqueness is assumed, either at the center or under the open perturbations.

## Strict adjacent witnesses for every singleton table

The distinction between existence of a crossing and crossing by **all** roots persists for arbitrary G. At the center just used, take u at odds 1 and q at odds $1/2$ on each player. Write $f(t)=(1+t)^3-1$ so $F_i(t\mathbf1)=M f(t)$. Let $b_i=\sum_{j\ne i}G_{ij}-3M$. Choose the three centered participating receipts against rival pairs to sum to a large positive $A_i$, with the pair omitting next given value $-M$ and the other two sharing $A_i+M$ equally. Choose the centered grand receipt to be
$$
 C_i=-8M f(1/2)-b_i-A_i.
$$
At common odds t the offer numerator is $b_i t+A_i t^2+C_i t^3$. Therefore $Q_i(u)=-M f(1/2)$ while $Q_i(q)>0$ for all sufficiently large $A_i$, since its numerator has coefficient $1/8$ on $A_i$. Sure rival triples bound centered punishment above by $C_i+M$, strictly below $-M f(1)$ for large $A_i$. Thus
$$
 z=-M f(1)\mathbf1,\qquad y=-M f(1/2)\mathbf1,\qquad w=Q(q)
$$
give the claimed genuine adjacent stages with both minima strictly negative on every block. The witnesses persist on an open neighborhood of all original rewards. Keep u fixed, put $z=-F(v(u))$ and $y=Q(u)$ at the new table, and solve $F(v(q))=-y$ locally by the invertible derivative. Positivity and the strict comparison against the sure-triple bound persist. Thus no-sure and actual adjacent witnesses can hold simultaneously on open sets **inside** the proved existence domain. This is a comparison between necessary tests. It does not rule out stationary solutions of these games.
