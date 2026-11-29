# A named positive stationary exterior and a finite W19 price return

In canonical W19 fix all entries except $J=Z_0(02)$, the native reward of 0 at the exact pair. For every hard singleton magnitude matrix $G$, **every sufficiently large positive $J$ gives an exact stationary terminal equilibrium with at least three positive hazards**. The other native higher rewards can have arbitrary fixed values. Thus any positive component of the sole-0 price gap starting at $J>0$ ends at a finite price on this very line. The choice of pivot and supplier coincides with the marked $02$ opening; the [all-matrix exterior theorem](../revisit/ONE_JOINING_PAYOFF_ON_EVERY_FOUR_PLAYER_SINGLETON_MATRIX.md) by itself selects some pivot and supplier from the input.

**A named supplier on the positive axis.** In fact let $o,j$ be distinct labels in any hard four-player strict matrix, and let $i,k$ be the remaining two. It suffices that $G_{ik}G_{ki}>0$. Here hard uses the established necessary conditions for failure: homogeneous complementarity is $R_0$, the minimum map has global degree one, and $\det G>0$. If a matrix is outside the necessary conditions, the existing matrix exits already exclude failure; no stationarity claim is needed for that case.

Consider $L_b(y)=\min(y,Gy-b)$ componentwise at $b=e_o$. The $R_0$ normalization bounds all zeros uniformly along bounded target homotopies, so the degree on a large ball is one. Every zero has $y_o>0$: if $y_o=0$, the constraints $Gy\ge e_o$ and complementarity would make $y$ a nonzero homogeneous zero. At least two rivals have positive coordinates, since the lone rival's active equation would be $G_{ro}y_o=0$, and with no rival the pivot equation cannot hold. For a support of size three the active system has at most one solution: the $o$-diagonal cofactor equals the nonzero negative product of the two rivals' off-diagonal entries, so a singular active matrix would make the system inconsistent. Full support has at most one solution since $G$ is invertible. All candidate zeros are isolated.

There is at most one zero omitting $j$, supported on $S=\{o,i,k\}$. If it exists then
$$
 0<y_o=\frac{-G_{ik}G_{ki}}{\det G_{SS}},
$$
so $\det G_{SS}<0$. If the inactive $j$ slack is strict, its local degree is $-1$: the derivative selects the identity in row $j$ and $G$ on the active rows. If the slack is zero, its local degree is **zero**. Indeed perturb the target to $e_o+\delta e_j$, $\delta>0$ small. In an isolating neighborhood the three old positive coordinates remain positive. On support $S$ the unchanged unique active solution fails the new $j$ inequality. On full support the only possible solution has $j$ coordinate
$$
 0+\delta (G^{-1})_{jj}
       =\delta\,\det G_{SS}/\det G<0.
$$
There are no more supports there. Compact boundary separation preserves the local degree under this small target change. No approximation of the original fixed matrix or strict inactive-slack assumption has been made. By additivity, at least one zero of nonzero local degree has **both specified coordinates $o,j$ positive**. In W19 take $o=0,j=2$, since $G_{13},G_{31}>0$.

**Stationary realization.** For clarity, the positive-price part of the [one-joining-payoff proof](../revisit/ONE_JOINING_PAYOFF_ON_EVERY_FOUR_PLAYER_SINGLETON_MATRIX.md#A-stationary-root-at-scale-1k) uses only this positive-axis zero. Write $F_i$ for the passive one-stage receipt minus the rival exit probability times the immediate Quit offer. For scaled hazards $q=x/J$, on bounded $x$ the functions $J F(x/J)$ converge uniformly to
$$
 Gx-H(x)e_o,\qquad H(x)=x_j\sum_{r\ne o}x_r .
$$
Indeed the priced exact pair appears only in the pivot's joining offer; all other bounded higher terms have vanishing scaled error. On $H>0$ the map $x\mapsto x/H(x)$ is an involution. It transports the positive-axis minimum map into the leading scaled minimum map up to positive rescaling, preserving nonzero local degree. Near the transported zero at least three prescribed coordinates are positive. Uniform boundary separation hence gives a zero of $\min(x,J F(x/J))$ there for all sufficiently large $J$. The resulting hazards are nonnegative, all below one, with those three between fixed positive multiples of $1/J$. The stationary stopping tests give zero full debt: an owner with rival survival $H_i<1$ compares the immediate payoff with the payoff of waiting forever, and every deterministic deadline lies between the two. Equality holds on active owners. Every unilateral replacement still meets geometric rival absorption, giving the native and original uniform payoff conclusions. If some inactive clocks are Never, finite completion at late cutoffs gives the same zero-debt limit on the four-finite carrier.

**Finite-price chronological consequence.** Suppose a W19 completion on this line has $m(J_0)>0$ at some $J_0>0$, where $m$ is the minimum sole-0 native debt with 1,2,3 obedient. On the hard matrix just proved, $m(J)=0$ eventually. The compact fixed feasible set for $m$ is described in the [paired price theorem](ASTRA_PAIR_PRICE__A_SECOND_PRESCRIBED_ZERO_TWO_EXIT_AT_SMALL_PRICE_SLOPE.md). Lipschitz continuity now forces a positive-measure set of finite differentiability prices strictly inside the positive component to the right of $J_0$ where $m'(J)<0$. At every such price, **every** proper priced core-only source with strict observer opening guards has a later material prescribed exact-$02$ exit; the [localized return and payment](ASTRA_PAIR_PRICE__A_LOCALIZED_RETURN_AND_ITS_NEGATIVE_RECEIPTS.md) applies when $0<J_2<G_{20}$. For the return mass itself the strictly negative slope suffices, with no lower bound uniform in price on the opening hazard. Other opening types remain possible. The stationary exterior solves all larger positive prices and leaves an intermediate interval of W19 completions open.

## A simultaneous supplier and passive-pair exterior

In W19 every positive-index zero at $e_0$ contains both 1 and 2. Indeed the proof above applies separately to the omitted label 1 (complementary pair $2,3$) and the omitted label 2 (complementary pair $1,3$). Each omitted-label zero has nonpositive index. Index additivity gives a positive-index zero $y$ supported on at least $0,1,2$.

Fix all native higher entries outside $Z_0(01),Z_0(02),Z_0(12)$. Let these three entries vary from arbitrary fixed baselines by $u,v,-w$ respectively, with all three increments nonnegative. Every sufficiently large $K=u+v+w$ yields an exact absorbing stationary equilibrium uniformly over the proportions of the increments. The threshold may depend on the fixed table. In particular, this includes the entire negative passive-price ray through a fixed endpoint of the alternating architecture.

To prove uniformity, consider any sequence with $K$ tending to infinity and pass to a subsequence with $(u,v,w)/K$ tending to $(l,m,n)$ on the probability simplex. On bounded scaled hazards $x$, the scaled passive-minus-joining equations converge uniformly to $Gx-H(x)e_0$, with
$$
 H(x)=(l x_1+m x_2)\sum_{r\ne0}x_r+n x_1x_2 .
$$
The last term comes from the passive receipt of the exact coalition $12$ conditional on 0 waiting. Since $y_1,y_2>0$, $H(y)>0$ even on the boundary of the price simplex. The degree transport by the homogeneous involution $x\mapsto x/H(x)$ and the local perturbation argument above give a stationary equilibrium along this subsequence at every sufficiently large index. A sequence of failures is therefore impossible. This controls simultaneous large prices of these signs with other entries fixed. It does not settle the bounded-price region.

For example, fix the two joining entries and vary only the passive price $R=Z_0(12)$. If the sole-0 optimum $m(R)$ is positive, its component has a finite left endpoint $r$ with zero gap. In each four-finite zero-debt sequence at $r$ let $T_i$ be its independent private deadlines. Then
$$
 \liminf \Pr(T_1=T_2<T_3,\ T_0\le T_1)\ \ge\ m(R)/(R-r).
$$
The competitors at $R$ have unchanged other debts. At most the displayed event's probability times $R-r$ can be added to owner 0's original debt: the maximal receipt frequency of the passive coalition is obtained by Never, and the assigned receipt frequency omits exactly this event. Projecting a subsequence into the compact payoff/cap carrier gives the inequality also for approximate original obedience. In particular a calendar on which 1 and 2 always use disjoint dates cannot represent such a boundary. The rival-only pair date may lie beyond a certain earlier 0 stop, so prescribed material reach there requires additional evidence.
