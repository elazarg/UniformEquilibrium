# Two unrestricted rows from a compact surface of core responses

Fix the printed W9 singleton matrix. Give core owners 1 and 2 the joining directions of [word 197577](FIN4_POSITIVE_SWITCH__FOUR_SMALL_ROW_THRESHOLDS_IN_WORD_197577.md), scaled by the **same** $K$ with their eight centered higher passive receipts zero. There exists $K_0<\infty$ such that at every $K\ge K_0$ the higher rewards of **both leaves 0 and 3 are entirely unrestricted**, independently, after $K$ and after each other. These are 22 arbitrary real coordinates, including joining increments of either sign and zero. All four own singleton levels are arbitrary signed real numbers. Each resulting game has an original signed uniform-equilibrium payoff.

In fact the proof uses only the twelve singleton magnitudes and the six specified core increments against singleton rivals in its limiting formulas. The other eight core joining directions can be any fixed finite numbers and their normalized higher passive prices can be sufficiently small as specified below. A common threshold exists over compact such core sets. The two free rows need no common bound and their sizes do not affect $K_0$. The proof uses continuity of a scalar complementarity condition on a compact two-parameter family. It does not count equilibria of singular curves.

## The two core equations over a closed rectangle

Use odds $x$, scaled odds $z=Kx$ and $s=1/K$. Use $G_{ij}=r_i(j)-r_i(i)$ and $d_i(T)=r_i(T+i)-r_i(T)$. An unscaled core direction is $D_i(T)=d_i(T)/K$. For pair and triple rival sets let $P_i(T)=[r_i(T)-r_i(i)]s^{|T|-1}$. The scaled odds wait-minus-quit field is
$$
 F_i=(Gz)_i+\sum_{|T|\ge2}P_i(T)z_T-
 \left(\sum_{T\ne\emptyset}s^{|T|-1}z_T\right)
 \left(\sum_{T\ne\emptyset}D_i(T)s^{|T|-1}z_T\right).
$$
For each particular choice of finite leaf rewards these same formulas in their rows define continuous polynomials. Neither leaf can affect the two core equations.

Take $e\in[0,2]$, $\theta\in[0,1]$, and put
$$
 z_2=w,\quad a=e w,\quad
 z_0=\theta a,\quad z_3=(1-\theta)a,\quad z_1=a h .
$$
The normalized core equation $F_1/w=0$ is a polynomial in $(s,w,e,\theta)$, independent of $h$. At zero normalized passive prices and $s=0$ it is
$$
 2-e-w(1+e)[1+(1+9\theta)e]=0.
$$
It has a unique simple nonnegative root $w_*(e,\theta)$, equal to 2 at $e=0$, positive up to $e<2$, and zero at $e=2$. The derivative in $w$ is at most $-1$ throughout. For small $s$ the implicit-function theorem and compactness give a single continuous nearby root throughout the rectangle. The local inverses agree by uniqueness close to the calibrated graph. Also $w>0$ for $e<2$: the value at $w=0$ is exactly $2-e$ for every $s$, and the derivative on the selected branch stays negative with a small uniform collar. At $e=0$ the sole rival is 2, so $w=G_{12}/D_1(2)=2$ there at every $s$. At $e=2$ the polynomial has $w=0$ exactly.

The remaining core equation $F_2/(ew)=0$ is a polynomial in $(s,h,a,\theta)$, since all of player 2's rivals have odds proportional to $a$. At $s=0$ with zero passive prices it reads
$$
 -1+2h+a(1+h)(1+3\theta+20h)=0.
$$
For $a=e w_*$ one has $a(1+3\theta)<1$ on the entire closed rectangle. Indeed, for $e>0$ put $u=1/e\ge1/2$. Then $a=(2u-1)/[(1+u)(1+9\theta+u)]$, and denominator minus $(2u-1)(1+3\theta)$ is $u^2+3\theta u+2+12\theta>0$. At $e=0$ one has $a=0$. Thus the second equation has a unique positive simple $h$, with derivative in $h$ at least 2. It persists uniformly after the first root has been substituted, including at $e=0,2$ where $h=1/2$ exactly. Physically, in $0<e<2$ both core owners are proper and actually indifferent. At $e=0$ row 1 is quiet and indifferent and 2 is alone with odds $2/K$. At $e=2$ all odds vanish; this artificial edge will only be used through the signs of the limiting normalized residuals.

The same construction works for all core $|P_i(T)|<\epsilon$, with one $s_0>0$ and $\epsilon>0$ chosen before either leaf. Polynomial division by $w$ or $a$ above keeps each coefficient bounded and continuous. Each higher joining term contains at least one factor $s$; hence fixed higher directions can be chosen freely before the threshold, or chosen within any prescribed finite bound after the threshold with constants depending on that bound. The pure singleton faces and tangent values are unchanged. The core's singleton increments can also be perturbed slightly after passing to a smaller uniform neighborhood. In that case $w(0)=G_{12}/D_1(2)>0$ changes continuously. No change of the printed singleton matrix is needed for the statement.

## A scalar degree on the material core surface

Set $J=F_3/w$ and $I=F_0/w$, using their polynomial extensions at $w=0$ and the core roots just selected. These are continuous on the whole rectangle for every finite pair of leaf rows, however large those rows are. The third child is proper at $0<e<2$, $\theta<1$, and quiet at $\theta=1$. Consider the compact set
$$
 \mathcal S=\{0\le e\le2,\ 0\le\theta\le1:
   \ J=0\ \hbox{or}\ (\theta=1\ \hbox{and }J\ge0)\}.
$$
All its material points give physical best responses for the three children. At $e=0$, when it has points, $J\ge0$ there makes the quiet child 3 optimal. At $\theta=0$ the observer is quiet. The two top-edge residuals are independent of all higher entries, because there $w=a=0$, $h=1/2$:
$$
 J(2,\theta)=4\theta-2,\qquad I(2,\theta)=4-6\theta .
$$
Thus the two points of $\mathcal S$ at $e=2$ are $A=(2,1/2)$ and $B=(2,1)$. At $A$ the observer's initial normalized residual is $+1$; at $B$ it is $-2$.

The component of $A$ inside $\mathcal S$ must contain $B$, meet $e=0$, or meet $\theta=0$. To prove this, use the scalar ambient equation
$$
 N(e,\theta)=\theta-\min(1,\theta+J(e,\theta)).
$$
Its zeros on the rectangle are exactly $\mathcal S$. The root at $A$ has local degree $-1$, since $N=-J$ near $A$ on the top edge. The one at $B$ has degree $+1$, since $N=\theta-1$ near $B$. This uses a small ambient extension past $\theta=1$; all coefficients and both simple core roots extend there by compactness. There can be no zero with $\theta>1$ because $N\ge\theta-1$. The core functions on the chosen compact graph are semialgebraic, by selecting the locally unique root using a finite cover of semialgebraic boxes isolating the calibrated branch. Hence the closed semialgebraic set $\mathcal S$ has finitely many compact, path-connected components.

If the component of $A$ avoided the three stated exits, take a relatively open isolating neighborhood in the full parameter strip whose closure avoids every other component, $\theta=0$ and $e=0$. Include the small ambient collar above $\theta=1$ wherever necessary. Its lateral boundary has no zeros. The one-dimensional degree on its $\theta$ slices is constant in $e$. For clarity this follows locally at any slice by enclosing all its roots in finitely many intervals interior to the neighborhood, with nonzero endpoints. Compactness prevents extra roots in nearby slices outside those intervals, and interval degree is unchanged while the endpoint signs persist. At the top the total is $-1$; at the bottom the slice is empty and gives zero. This contradiction proves the component alternative, including when the material solution set has folds, branches or positive-dimensional fibers.

Follow a path in the component from $A$ to one of the stated exits. If it reaches $B$, the normalized observer residual changes sign between the two tangents, so there is a material point with $I=0$ (the two points at $e=2$ have strict opposite signs). Otherwise take a first point on $\theta=0$ or $e=0$. At either exit the observer actually has zero hazard. If $I\ge0$ there, use that point. If $I<0$ there, continuity from $A$ gives an earlier material point with $I=0$. Truncating at a first exit ensures every such comparison is physical. At interior material points both core owners mix, so every deletion faces a proper rival and geometric absorption makes the stationary target uniform in long horizons for all deviations, with the original signed payoffs. At an $e=0$ endpoint player 2 is the lone proper owner and all three quiet comparisons hold. The [completed solo profile](FIN4_POSITIVE_SWITCH__THREE_RATIOS_AT_A_SINGLE_ADVERSE_CORNER.md) gives the singleton-2 vector as one signed uniform-equilibrium payoff. It uses a long solo block, a hostile uniform clock and the final certain stop by owner 2. The printed singleton row 2 has hostile donors 0 and 3. No payoff is inferred at the empty top edge.

## Relation to previous two-row results

The previous [reciprocal-pair theorem](../revisit/TWO_FREE_ROWS_FROM_A_RECIPROCAL_PAIR.md) has a two-free-leaf criterion when fixed core comparisons at the two opposite mate-hazard walls hold across the entire leaf square. Those wall assumptions fail here: with leaf hazards zero and the mate of player 1 sure, player 1's singleton joining increment against 2 is positive, so its wait residual is negative at that wall rather than strictly positive. The dual wall with reversed signs also fails along the mate-only ray near zero, where $G_{12}>0$. The exterior theorem there keeps one entire leaf free and a pair and triple at the other leaf dominant relative to the core rewards. The compact core surface here imposes no size, sign or dominance inequalities on either leaf. The [designed free-row arc](CODEX_ROOT__ONE_FREE_ROW_AT_A_POSITIVE_INVERSE_COLUMN.md) supplies arbitrary values in one row at a general positive inverse column, whereas the present large-scale family frees its two specified rows together. Other two-row methods may overlap particular choices of the leaves. The result still leaves arbitrary core directions and every-scale coverage of an entire strict sign word open.

## Six ordinal joining comparisons, all hard W9 magnitudes and one large core row

Let $C=(1,2)$, $L=(0,3)$ and suppose
$$
 G_{12},G_{21}>0,\qquad G_{ik}<0\quad(i\in C,k\in L).
$$
Put $B=-G_{CC}^{-1}G_{CL}$ and $M=G_{LL}+G_{LC}B$. Suppose $M_{00},M_{33}<0$, $M_{03},M_{30}>0$ and $\det M<0$. These conditions hold throughout the hard branches of six strict singleton columns. In the printed labeling their eligible cores are W2 (13), W4 (03), W7 (13), W9 (03 and 12), W10 (12), and W20 (03). Either order of a core is available when its two joining rows have the required opposite signs. The corresponding canonical singleton sign masks are $(2,1,1,2)$, $(2,1,1,4)$, $(2,1,1,6)$, $(2,1,8,4)$, $(2,1,8,5)$ and $(2,1,9,6)$. [Hard reciprocal-core Schur signs](../revisit/TWO_FREE_ROWS_FROM_A_RECIPROCAL_PAIR.md#seven-strict-singleton-chambers-for-the-exterior)

Choose **any** fixed joining directions for the two core rows with
$$
 D_1(j)>0\quad(j=0,2,3),\qquad D_2(j)<0\quad(j=0,1,3).
$$
The other eight core joining directions can be arbitrary finite reals. Give the two rows actual joining increments $K_1D_1(T)$ and $K_2D_2(T)$ respectively. There exist $K_0<\infty$ and $\epsilon>0$, depending only on $G$ and the two directions, such that **all** $K_1\ge K_0$ and **all** $K_2>0$ work simultaneously. One may then independently choose the eight centered core passive prices with $|Z_i(T)|<\epsilon K_1^{|T|-1}$, and choose every one of the 22 higher leaf coordinates as an arbitrary signed real. There is an original signed uniform-equilibrium payoff in each game. In particular, any fixed finite table of higher core passive receipts is allowed by increasing $K_0$ before choosing the two leaf rows. The neighborhood and threshold can be made uniform on compact subsets of the stated strict core and singleton data conditions, including bounded sets of the eight unconstrained higher joining directions.

To construct the surface set $s=1/K_1$ and $b=K_2/K_1$. For $\theta\in[0,1]$ write
$$
 k_0=\theta/(-G_{10}),\qquad k_3=(1-\theta)/(-G_{13}),\qquad T=k_0+k_3.
$$
Let $0\le e\le G_{12}$, $z_2=w$, $a=e w$, $z_0=k_0a$, $z_3=k_3a$, $z_1=ha$. Select the core on this rectangle in two steps. With $R_1=k_0D_1(0)+k_3D_1(3)>0$, the first comparison at $s=P=0$ is
$$
 J_1=F_1/w=G_{12}-e-w(1+eT)[D_1(2)+eR_1].
$$
Choose a finite $W$ larger than the maximum nonnegative zero by at least one. On the full $0\le w\le W$, not only its zero set, the derivative in $w$ is strictly negative, and $J_1(W)<0$ uniformly. These conditions persist for small $s$ and $P_i(T)=Z_i(T)s^{|T|-1}$. At $w=0$ the value is exactly $G_{12}-e$, so there is a unique continuous candidate $w_1(e,\theta)\ge0$, positive if $e<G_{12}$. At $e=0$ it is exactly $G_{12}/D_1(2)$. Decreasing $w$ below $w_1$ preserves $J_1\ge0$ for a quiet owner 1.

Write $C_2=-G_{20}k_0-G_{23}k_3>0$, $R_2=-k_0D_2(0)-k_3D_2(3)>0$, $m=-D_2(1)>0$. The exact second comparison has the form
$$
 J_2=F_2/a=-C_2+G_{21}h+a V(a,h,\theta,P)+b a H(a,h,\theta,s),
 \qquad H(a,h,\theta,0)=(T+h)(R_2+mh).
$$
For example the factor of $a$ before $V$ comes from the pair and triple passive terms in $F_2/a$; its coefficients tend to zero with all the normalized passive prices. All the functions are polynomials on compact domains with bounded derivatives. Take $0\le a\le A=G_{12}W$ and $0\le h\le H_0$, with $G_{21}H_0>1+\max C_2$. There are strict positive lower bounds for $H$, $H_h$ and $\partial_a(aH)$ on these domains for all sufficiently small $s$. The first two hold because $T,R_2,m$ are bounded below by positive constants; the last holds because $H$ is independent of $a$ at $s=0$. Thus $J_2$ is strictly increasing in $h$ and positive at $H_0$ for all $b>0$, after restricting $P$ once. At $h=0$ it is $-C_2$ at $a=0$.

For $b$ small enough $J_2(a,0)<0$ throughout $0\le a\le A$, uniformly for small $P,s$. Choose the small-$b$ bound from $\min C_2>0$ and upper bounds on $aH$ and $aV$. For $b$ above this fixed positive bound, $\partial_aJ_2(a,0)>0$ by the lower bound on $\partial_a(aH)$ and a smaller uniform bound on the passive coefficients in $\partial_a(aV)$. These choices precede $b$, including arbitrarily large ratios of the two row scales.

Put $a_1=e w_1$. If $J_2(a_1,0)\le0$, take $w=w_1$ and the unique nonnegative root $h$ of $J_2(a_1,h)=0$. If $J_2(a_1,0)>0$, one necessarily has $e>0$ and is in the strictly increasing $a$ regime. Choose the unique $a\in(0,a_1)$ with $J_2(a,0)=0$, set $w=a/e<w_1$, and take $h=0$. Then owner 2 is indifferent and owner 1 wants to wait by $J_1\ge0$. The formulas match at equality, so give a continuous semialgebraic surface even if the switching set has singularities. The two end edges have $a_1=0$ and therefore never switch. At every $0<e<G_{12}$ both $a,w$ are strictly positive. Even with $h=0$ a material point then has owner 2 and at least one of the two leaves acting, which suffices for uniform geometric absorption under all single replacements.

On the empty edge $e=G_{12}$ the normalized tangent vector $z/w$ has leaf coordinates
$$
 v_L=G_{12}(k_0,k_3)
$$
and its two core coordinates are exactly $Bv_L$, since the two core linear equations vanish. For every material game the top $J=F_3/w$ equals $(Mv_L)_3$, negative at $\theta=0$ and positive at $\theta=1$. It has exactly one simple crossing. At that crossing the observer's $I=F_0/w$ is positive since $v_0>0$ and $I/v_0=\det M/M_{33}>0$. At $\theta=1$ one has $I=M_{00}v_0<0$. Thus the clipped scalar degree argument applies without changing any physical boundary. The solo-2 endpoint is completed by a hostile donor, available since both $G_{20},G_{23}<0$. This proves the one-large-row statement with two free leaves.

## Unbounded favorable passive prices in both core rows

The one-large-row theorem actually only requires the one-sided conditions
$$
 Z_1(T)<\epsilon K_1^{|T|-1},\qquad
 Z_2(T)>-\epsilon(1+K_2/K_1) K_1^{|T|-1}\qquad(|T|\ge2).
$$
For row 1 every negative passive term in $J_1$ is a nonincreasing monomial in $w$, vanishing at zero; its size improves the endpoint and slope tests. For row 2 all positive passive terms in $aV$ are nondecreasing monomials in $a$ and $h$ on the physical rectangle; their sizes improve the upper endpoint and both derivative tests. The possible negative contributions to $J_2(H_0)$ and $(J_2)_h$ have size $O(\epsilon a)(1+b)$. The parts independent of $b$ are absorbed by the unscaled strict constants, and those proportional to $b$ by $baH$ and $baH_h$. At $h=0$ the only possible passive contribution is $a k_0 k_3P_2(03)$. If this is nonnegative its derivative helps and $a\mapsto J_2(a,0)$ is strictly increasing for every $b>0$. If it is negative, small $b$ gives $J_2(a,0)<0$ throughout just as before, while for $b\ge b_0$ its negative derivative has size $O(\epsilon)(1+b)\le O(\epsilon)(1+1/b_0)b$. This retains the strict $a$ derivative. The switched surface is still continuous for each individual finite reward table. The compactness and horizon constants for the resulting leaf payoff need not be uniform across these unbounded prices.

## An all-scale core with a negative leaf-pair increment

Use the same six singleton columns, the same leaf/core labeling and **actual** signed core joining increments $d_i(T)$ in this paragraph. Assume $d_2(T)<0$ at all seven rival coalitions. In row 1 suppose all seven increments are positive except $d_1(03)<0$. Allow all four centered higher passive receipts of row 1 to be nonpositive and every one in row 2 to be nonnegative. Assume the single magnitude comparison
$$
 G_{12}|d_1(03)|\ \le\
 \left(\sqrt{(-G_{13})d_1(02)}+\sqrt{(-G_{10})d_1(23)}\right)^2 .
$$
Then both leaf rows' 22 higher entries are completely free, at every finite magnitude in the specified core rows, including arbitrarily small or independently scaled cores. The conclusion is invariant under separate positive scaling of the increments in either core row with all signed own levels and the stated passive inequalities preserved. In particular, at fixed admissible directions neither the scales themselves nor their ratio need any lower bound.

Work in unscaled physical odds ($s=1$) in the same rectangle. The joining polynomial in row 1, divided by $w$, has constant term $d_1(2)+e[k_0d_1(0)+k_3d_1(3)]>0$, linear coefficient
$$
 e[k_0d_1(02)+k_3d_1(23)+e k_0k_3d_1(03)]
$$
and nonnegative quadratic coefficient $e^2k_0k_3d_1(023)$. The linear coefficient is nonnegative even at $e=G_{12}$: its interior test is $d_1(02)/k_3+d_1(23)/k_0\ge G_{12}|d_1(03)|$, and the minimum of the left side over $0<\theta<1$ is the right-hand side of the displayed magnitude bound. Both endpoint cases use the original undivided coefficient. The nonempty rival odds sum, divided by $w$, also has nonnegative coefficients and positive constant. Their product times $w$ is strictly increasing to infinity. Every passive correction to $J_1$ is nonincreasing, so $J_1$ strictly decreases from $G_{12}-e$ and has the required unique nonnegative root. Its magnitude is bounded uniformly on the rectangle by $G_{12}/d_1(2)$.

With all seven increments negative in row 2, the two factors of its joining-loss product have nonnegative coefficients as polynomials in $a,h$, and their constant terms in $a$ are at least $T$ and $R_2$ respectively. Thus the term $aH$ is strictly increasing in $a$, nondecreasing in $h$, and the positive singleton term $G_{21}h$ makes $J_2$ strictly increasing in $h$. Its passive monomials have favorable signs. At $h=0$ the value starts negative and strictly increases in $a$. Cap at its unique zero if reached before $a_1$, or retain the first core root and solve for $h$ otherwise. At every finite table choose $H_0>\max C_2/G_{21}$. The same component proof yields an original signed payoff.

With core $12$ fixed in W9, exactly 2,048 of the 16,384 strict joining words whose two core sign rows have this form lie outside the entire current whole-word baseline. For example 100797065 is one such word. The magnitude comparison and the eight passive half-lines are additional hypotheses. The six-column conclusion addresses every hard singleton magnitude, but is thus conditional inside these words.

For one fixed ordered core the six-sign large-scale theorem meets 1,147,240 residual words out of its $2^{22}$ refinements. Counting both roles in the six columns gives 2,294,480 distinct residual words per column with a unique eligible core and 4,486,588 in W9, which has two eligible cores. For the all-scale negative-leaf-pair pattern the corresponding counts are 4,096 and 8,192. These counts measure intersections of the stated payoff regions with strict words after the full baseline filter. The [exact subcube checker](../experiments/FIN4_TWO_FREE_CORE_SURFACE_WORDS.py) verifies both canonical column/core choices and the stated counts, including overlap of the two W9 pairs. Run `python3 math/experiments/FIN4_TWO_FREE_CORE_SURFACE_WORDS.py`.

The [one remaining passive price theorem](FIN4_POSITIVE_SWITCH__ONE_REMAINING_PASSIVE_PRICE_AT_A_RECIPROCAL_CORE.md) removes the displayed joining-magnitude comparison and frees seven more passive half-lines at once by using the full three-dimensional component in place of a single-valued core selection. [Independent audit of the scalar surface and all-scale sign bounds](../feedback/FIN4_POSITIVE_SWITCH__TWO_FREE_ROWS_FROM_A_COMPACT_CORE_SURFACE__BY_FIN4_ORIGINAL_SOURCE.md)
