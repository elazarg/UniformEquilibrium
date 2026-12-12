# A bounded four-price remainder for alternating matched dates at every hard W9 matrix

Let $A,B$ be the two positive pairs in a strict W9 singleton matrix $G$. All crossed singletons are strictly negative. On the hard branch $G^{-1}$ is strictly positive and $G\Pi$ is a nonsingular irreducible M-matrix, where $\Pi$ interchanges the two mates in each pair. Equivalently for the matrix argument below it suffices that $Gy\gg0$ for some $y\gg0$ in this matching sign chamber. Use arbitrary finite original singleton levels and positive native row scales. For player $i$ let $m$ be its mate, $a_i=G_{im}$, let $O=\{u,v\}$ be its opposing pair, and write
$$
 M_i=Z_i(im),\quad T_i=Z_i(O),\quad d_i(j)=Z_i(ij)-G_{ij},\quad
 d_i(O)=Z_i(iO)-T_i .
$$
The eight singleton premiums in this note refer to the two *opposing* singletons of each player.

Fix $0<m_0\le M_0<\infty$, a negative-premium magnitude $D>0$, and any finite upper bound $D_2$ for the four opposite-pair joining premiums. There are $\delta>0$ depending only on $G,m_0,D$, and $K_0<\infty$ depending only on $G,m_0,M_0,D,D_2$, with the following property.

* Independently for each owner take $m_0\le M_i\le M_0$. Either opposing singleton may be designated; its joining premium is at most $-D$ and the other opposing singleton premium is at most $\delta$.
* Each opposite-pair joining premium satisfies $d_i(O)\le D_2$. All twelve upper-bounded premiums can decrease without limit.
* Whenever $K=\max_i|T_i|>K_0$, the original game has an exact proper two-date terminal equilibrium and a fixed signed uniform-equilibrium payoff. The four passive prices can have any signs, relative magnitudes, or zeros. All **24 remaining nonsingleton receipts are independently arbitrary**, uniformly in $K_0$.

Thus for the fixed tested bounds an unsolved completion must have all four $T_i$ in a compact box, regardless of the 24 unused entries. The entering triple moves with its passive receipt if its joining increment is kept fixed. For fixed increments the conclusion applies throughout the entire signed four-dimensional exterior in that chart. These physical changes preserve the joining word when the other increments are fixed and strict. This is an exterior for the stated open range of joining data at each hard matrix, not an unrestricted reduction of the entire W9 class. One can arrange that every singleton is invaded: set an allowed positive crossed premium at each of the four donors by choosing the positive positions to form a cyclic permutation of the donors. Take the matched awards below the mate singletons if desired.

## Physical complementarity on two dates

Use alternating dates for the two matched groups, with owner $i$ scheduled only at its own-group date. Write $q_i$ for its physical quitting probability there, including the possibility of zero. For row $i$ define the passive head and the opposing pair survival by
$$
 E_i=G_{iu}q_u(1-q_v)+G_{iv}q_v(1-q_u)+T_iq_uq_v,\qquad C_i=(1-q_u)(1-q_v).
$$
The finite scheduled contact, with a hypothetical forced Quit on the next own-group visit, is
$$
 F_i(q)=(a_i-M_i)q_m+(1-q_m)(E_i+C_iM_i q_m).
$$
We seek $F_i\ge0$, $q_iF_i=0$, with all $q_i<1$ and at least three positive. This field concerns physical alternating dates. On an active row the own-date value is exactly $M_i q_m$. For an omitted row its value by waiting at both dates is
$$
 V_i=\frac{a_iq_m+(1-q_m)E_i}{1-(1-q_m)C_i}
     =M_i q_m+\frac{F_i}{1-(1-q_m)C_i}\ \ge M_iq_m .
$$
The denominator is strictly positive because the other three players include a recurring positive hazard. Hence the following separate inequality at the opposing date suffices for both cases:
$$
 C_i M_i q_m \ \ge\ d_i(u)q_u(1-q_v)+d_i(v)q_v(1-q_u)+d_i(O)q_uq_v . \tag{1}
$$
The actual waiting value there is $E_i+C_iV_i$. This verifies the one-date comparisons against the genuine physical refusal even when a player's own hazard vanishes. [General matched phase equations](../exports/INDEPENDENT_PASSIVE_REWARDS_ON_MATCHED_PAIRS.md)

## A small root with three comparable positive hazards

Put $t_i=T_i/K$ and $x=Kq$. On every compact set of $x$ the scaled physical field has the expansion
$$
       K F_i(x/K)=(Gx)_i+t_i x_u x_v+o(1)
$$
in $C^1$, uniformly for all $m_0\le M_i\le M_0$. This follows directly from the displayed physical polynomial. The mate coefficient is $(a_i-M_i)+M_i=a_i$. The cubic correction to the passive double-hit term from $1-q_m$ is $O(1/K)$ on compacts. No quiet joining premium and none of the 24 unused coordinates enters the field.

We use the root argument in the [dominant matched-pair proof](../exports/STATIONARY_EQUILIBRIUM_FOR_DOMINANT_PASSIVE_MATCHED_PAIR_REWARDS.md#the-ratios-of-the-two-pair-products) at the level of its polynomial, without identifying stationary and alternating-date deviations. Its perturbation argument works for any $C^1_{\mathrm{loc}}$ remainder tending to zero. Specifically, for each fixed hard $G$ there are $c,C>0$ with this consequence: on any sequence of unit sup-norm directions $t$ and fields with vanishing remainders, all sufficiently advanced fields have a complementary root with $0\le x_i\le C$ and at least three $x_i\ge c$.

Here are the features needed for the transfer. Write $p_A(x)=\prod_{i\in A}x_i$, $p_B(x)=\prod_{i\in B}x_i$, $k=-t$, $U=G^{-1}k_A$ and $V=G^{-1}k_B$. After extracting $t$, the source uses $x=y/(p_A(y)+p_B(y))$ where the denominator is bounded away from zero on its trial sets. Introducing $s=p_A(y)/(p_A(y)+p_B(y))$ and complementary slack $\lambda$, the limiting solution is
$$
                   y=(1-s)U+sV+G^{-1}\lambda .
$$
The transformed remainder tends to zero in $C^1$ on each trial neighborhood; its Jacobian in $y$ tends to the invertible $G$. Each fixed-parameter solution therefore has a continuous nearby branch. If $U$ or $V$ has a negative coordinate, a single positive slack makes its own coordinate cross zero strictly, leaving three strictly positive coordinates and the required endpoint ratio. At a nonnegative endpoint with a coordinate tending to zero the same slack corrects a small negative displacement, since $(G^{-1})_{ii}>0$. Otherwise the pair-product ratio has opposite weak endpoint signs and yields the zero by the intermediate value theorem. When just one of $U,V$ is nonzero the source shortens the trial interval before its zero end. These constructions preserve exact nonnegativity and complementary products, including on perturbed boundary supports. Throughout the selected trial set at least three coordinates remain bounded away from zero. These arguments use only the matching matrix and $C^1$ smallness. Uniform $C,c$ follow by contradiction, taking a converging subsequence of directions and testing the expanding bounds $C=n$, $c=1/n$. Equivalently if necessary choose successively remainders smaller than $1/n$ on a ball of radius $n$ in $C^1$. Consequently the limiting ratio constants may be selected solely from $G$. For the physical polynomial, the threshold for obtaining these root bounds can depend on $M_0$.

## Bounding all opposing-date deviations

Choose, for example,
$$
  0<\delta<\min(Dc,m_0c)/(16C).
$$
Take the preceding root and $K$ large enough that $q_i\le C/K$, all $1-q_i\ge 3/4$ and $C_i\ge1/2$. If both opposing hazards are at least $c/K$, their negative-premium term is at most $-3Dc/(4K)$, the other singleton term at most $\delta C/K$, and the positive part of the triple term is at most $\max(0,D_2)C^2/K^2$. The right side of (1) is strictly negative for sufficiently large $K$. Otherwise both members of $i$'s own group must be among the three hazards at least $c/K$. The left side is then at least $m_0c/(2K)$; the singleton terms on the right together are at most $2\delta C/K$. The same quadratic upper error is harmless. These estimates are uniform over the named caps, all rate directions, and over the particular outside prices since the field never used them.

On the chosen profile and after every unilateral replacement at least two recurring rival hazards remain. A fixed pair of dates has survival bounded strictly below one against any such replacement at that table. The physical Bellman inequalities iterate to any randomized deadline, including Never. Geometric absorption restores the signed original singleton levels and positive native row scales and supplies one fixed original uniform target. After a unilateral change the only possible payoffs to its maker concern a singleton, a matched pair, an opposing singleton joint, or its own entry into the opposing pair. This gives the asserted freedom of all 24 higher entries.

The earlier signed [eight-receipt stationary exterior](../exports/EIGHT_SIGNED_REWARDS_ON_MATCHED_PAIRS_AND_JOINING_TRIPLES.md) permits independent unmatched triple growth in its scale chart, with the threshold depending on the other physical receipts. It supplies no uniform threshold when an unused grand receipt is taken arbitrarily large at fixed tested data. The earlier [two-date single-high theorem](../exports/INDEPENDENT_PASSIVE_REWARDS_ON_MATCHED_PAIRS.md) assumes common singleton and matched parameters and selects the quiet-premium tolerance after the four passive prices are given, while its negative orthant result assumes four one-sided passive caps. The physical field above yields uniform control over every signed exterior direction at every hard W9 magnitude under the stated singleton-premium conditions. No exclusion from every older existence test at individual tables is claimed.

## A single rising price with 31 entirely unrestricted higher coordinates

A three-player calendar has a less restrictive test and a sharp limit on how far its omitted observer's passive price may fall. Keep an arbitrary hard $G$ and call the joint pair $A=\{i,j\}$. Use only $k$ at the other date, leaving its mate $l$ out permanently. For $h\in A$ let $a_h=G_{hm}$, $b_h=-G_{hk}$ and $c_h=a_h-M_h$. Choose $0<M_h<a_h$. Define two positive numbers $v_i=b_j/a_j$, $v_j=b_i/a_i$ and the four matrix-dependent quantities
$$
 D_k=-G_{ki}v_i-G_{kj}v_j>0,\qquad
 S_{lk}=G_{lk}+G_{li}v_i+G_{lj}v_j,\qquad
 \lambda_c=-S_{lk}/D_k,\qquad
 K=T_k .
$$
In fact $S_{lk}>0$. With $S=G_{BB}-G_{BA}G_{AA}^{-1}G_{AB}$, its determinant is negative and its inverse is the strictly positive $BB$ block of $G^{-1}$. The two-by-two inverse formula therefore gives positive off-diagonal entries, and the defined $S_{lk}$ is exactly this Schur entry since $(v_i,v_j)^\mathsf T=-G_{AA}^{-1}G_{Ak}$.

Choose any fixed $\lambda_0>\lambda_c$. For all sufficiently large positive $K$, allow $T_l\ge\lambda_0K$, with no upper bound. Thus one may let the other passive donor fall linearly to minus infinity when $\lambda_0<0$. In row $k$ put $J_{kh}=Z_k(kh)$ and require either of these choices for the participating triple:
$$
 Z_k(ki j)\le\kappa K+C_2,\qquad
       v_iJ_{ki}+v_jJ_{kj}+\kappa D_k<0. \tag{2}
$$
Here $\kappa,C_2$ are any fixed real constants. The choice $\kappa=0$ permits every fixed participating triple, while $\kappa=1$ permits every fixed joining difference, including a positive difference. Give the two core singleton premiums the strict caps
$$
             d_h(k)< M_h b_h/a_h \quad(h=i,j).                  \tag{3}
$$
The omitted row $l$ may take any fixed finite awards for joining $i,j,k$ separately and any fixed finite upper bound for $d_l(ij)$. For uniformity one can specify finite upper caps on all four of these and decrease them arbitrarily. Likewise use fixed strict upper caps in (2) and (3). The threshold can depend on all the displayed bounds, the two matched awards, $G$ and $\lambda_0$. It is independent of the remaining **31 of the 44 higher coordinates**, simultaneously and without magnitude bounds. The thirteen used coordinates are the four matched and cross-participation receipts $M_i,M_j,Z_i(ik),Z_j(jk)$, the two cross-participation receipts in row $k$, its passive and participating receipts at $ij,kij$, and the five entries of row $l$ for waiting at $ij$ or joining $i,j,k,ij$.

Here is the proof. For $0<p<1$, solve separately for the mate hazard of each $h\in A$ by
$$
 q_m\big[c_h/(1-q_m)+M_h(1-p)\big]=b_h p .
$$
These genuine proper hazards increase strictly and continuously with $p$, and $q_h/p\to v_h$ as $p\downarrow0$. The solo contact for $k$ is $E_k=0$. It is equivalent to
$$
 K=(-G_{ki})(1/q_j-1)+(-G_{kj})(1/q_i-1).
$$
Its right side decreases from infinity to a finite endpoint, so the chosen $p$ exists uniquely for every sufficiently large $K$ and tends to zero. Exactly $Kq_iq_j/p\to D_k$. On the $k$ solo, each $h$ can wait because $(1-p)M_h q_m/p\to M_h b_h/a_h$, giving (3). At the opposite date, the solo owner $k$ has continuation zero and its own forced-Quit offer divided by $p$ has upper limit at most the strictly negative left side of (2).

One decrease in the omitted row's passive price is worst for its assigned continuation. Its true own-date value is
$$
 V_l=\frac{pG_{lk}+(1-p)E_l}{1-(1-p)(1-q_i)(1-q_j)} .
$$
At the lower choice $T_l=\lambda_0K$ its limit is $(S_{lk}+\lambda_0 D_k)/(1+v_i+v_j)>0$. Since this value increases with $T_l$, it uniformly exceeds the omitted player's offer $pZ_l(lk)$ on its mate's solo date. On the joint date $Q_l-E_l$ is the sum of the three probabilities times the corresponding joining differences. Their fixed upper bounds give $Q_l-E_l=O(p)$ as an upper bound, whereas $(1-q_i)(1-q_j)V_l$ has a strictly positive lower limit. This proves all four physical comparisons, uniformly even with arbitrarily large positive $T_l$. Every unilateral replacement still faces recurring proper rivals. The [general three-mixer equations](../exports/INDEPENDENT_PASSIVE_REWARDS_ON_MATCHED_PAIRS.md#four-independent-passive-rewards-and-heterogeneous-singleton-entries) supplied the hazards and four raw tests; the hard-matrix Schur identity proves the omitted observer inequalities without constraining any signs of its three singleton joining increments. If $T_l/K\to\lambda<\lambda_c$ and its own matched receipt $Z_l(lk)$ is fixed, its limiting $V_l$ is strictly negative and its solo-date offer tends to zero. This excludes this specific omitted-owner calendar on that side; equality at $\lambda_c$ requires its lower-order terms.

The 31 free coordinates include both passive opposite-pair receipts of the joint players, all grand receipts and all other entries absent from a unilateral comparison on this schedule. The full four-price theorem above works on both sides of $\lambda_c$ by allowing the support to change, with a different set of joining bounds.

## All eight crossed premiums may be positive near the negative directions

On a uniform angular neighborhood of the nonpositive passive-price directions the designated negative premium in every row can be removed. More precisely there are $\beta(G)>0$ and $\delta_-(G,m_0)>0$ such that the same conclusion holds for
$$
    K=\|T\|_\infty>K_0,\qquad
    \max_i T_i\le\beta(G)K,\qquad
    d_i(j)\le\delta_-(G,m_0)\quad(j\in O(i)).
$$
The upper bounds for the four $M_i$ and four triple joining differences and all other data are as in the four-price theorem. Every crossed premium can be strictly positive simultaneously. All four owners mix at proper hazards on this branch, and the 24 unseen entries remain arbitrary.

Indeed at a nonpositive limiting unit direction $t$, each of $U=G^{-1}(-t_A)$ and $V=G^{-1}(-t_B)$ is either zero or strictly positive in all four coordinates. If both are nonzero the limiting affine segment stays in the strictly positive cone, and the product-ratio field has **strict** opposite signs at its two ends since both opposite endpoint products are positive. If only $U$ is nonzero, shorten before 1 as in the earlier proof. Its lower sign is strictly negative and its upper sign strictly positive. The case with only $V$ uses the reversed interval. On each of these compact test intervals all four coordinates have a positive lower bound. The signs, lower bounds, solvability of the perturbed $y$ equations and positive pair-product denominator therefore persist throughout a neighborhood of each such direction. The nonpositive part of the unit sphere is compact. Passing to a finite cover supplies uniform $0<c_-<C_-$ for **all four** scaled hazards and an angular tolerance $\beta>0$ as claimed, reducing it if necessary. In (1) the mate now contributes at least $m_0c_-/(2K)$ in every row. Both singleton terms are bounded above together by $2\delta_- C_-/K$; the triple correction remains quadratic. Taking $\delta_-<m_0c_-/(8C_-)$ proves the assertion. The earlier requirement of a negative opposing premium was used only to handle a missing mate among the three comparable positive hazards.

## One explicit high threshold leaves three whole real price lines free

Fix any hard W9 matrix $G$, and fix **arbitrary** matched awards $0<M_i<a_i$ on all four rows. For each $i$ define
$$
       \tau_i=\sum_{j\in O(i)}(-G_{ij})\,\frac{a_j-M_j}{-G_{ji}} .
$$
Choose $D>0$ and any fixed reserve $\sigma>0$. There exists $\delta>0$ depending only on $G,M,D,\sigma$ with the following property. As before, in each row one of the two crossed singleton joining premiums is at most $-D$ and the other is at most $\delta$. The four opposing triple joining differences are now at most $\delta$. For **every**
$$
                  \max_i (T_i-\tau_i)\ge\sigma
$$
there is a proper alternating two-date equilibrium on the original signed table. In particular fixing one coordinate at or above $\tau_i+\sigma$ allows the **three other passive prices to range through all of $\mathbb R^3$**, independently and simultaneously. The upper caps on triple entries are relative to the actual $T_i$. The same $\delta$ works before any of the four passive prices are chosen. All 24 other higher receipts stay arbitrary. The result makes no assertion at the common threshold without the reserve.

Consider first the active complementarity equations without quiet caps. Let $\pi$ clip each coordinate to $[0,1]$, and $N(y)=F(\pi y)+y-\pi y$. The global degree on a sufficiently large ball is one since $N(y)-y$ is bounded. At any zero $q=\pi y$, the own-date residual is nonnegative at zero, zero at a proper positive hazard, and nonpositive at one. The local degree at the all-zero solution is one by the hard singleton normal-map degree, $R_0$, and $F(q)=Gq+O(|q|^2)$ for each fixed finite table. We classify all zeros with some hazard one.

If $q_i=1$, the mate's residual is $a_m-M_m>0$, forcing $q_m=0$. For each opposite row $j$ with mate $h$, its residual becomes $(a_j-M_j)q_h+(1-q_h)G_{ji}$. These two affine equations with endpoint inequalities allow either one sure and one absent, or exactly two strictly proper hazards fixed by $q_h=(-G_{ji})/[a_j-M_j-G_{ji}]$. The crossed sure pairs give four isolated vertices, all relevant endpoint inequalities strict and each having degree $+1$ because $\pi$ is locally constant. In the one-sure case the first owner's inequality is $E_i=q_uq_v(T_i-\tau_i)\le0$. For $T_i<\tau_i$ the two endpoint variables stay clipped near this zero. The remaining two-by-two derivative has zero diagonal and strictly positive off-diagonal terms, so this root has degree $-1$.

At $T_i=\tau_i$, fix the other prices and perturb only $T_i$ downward. Locally its mate stays absent and both opposite hazards stay proper. If $p=q_i<1$ is close to one, the opposite active equations are precisely the strictly increasing three-mixer responses in the preceding section. The scalar price required for its own contact is strictly greater than its endpoint value $\tau_i$, for every $p<1$. Thus on this downward homotopy there are no nearby proper zeros. The one-sure point remains isolated, and its degree at equality is also $-1$. This is the heterogeneous form of the [one-high normal-map proof](../exports/INDEPENDENT_PASSIVE_REWARDS_ON_MATCHED_PAIRS.md).

Remove small disjoint isolating neighborhoods of the origin and all these sure zeros. For the remaining open part of the ball the degree is $-\#\{i:T_i>\tau_i\}$. When any price is strictly high this is nonzero. Every zero there is a proper nonblank profile, and at least three players mix. With an entire other group waiting, $a_i-M_i>0$ precludes two proper mixers in the same group, and a sole mixer gives a strictly negative residual to an opposite waiting owner. With just one mixer in each group either mixer's own-date residual is a strictly negative opposing-singleton head. Both cases are impossible.

For a fixed finite $T$ with a strict high, the remaining zeros are compact, separated both from the sure boundary and from profiles with fewer than three positive coordinates. The same open set has nonzero degree for $T'$ sufficiently close, by continuity and its zero-free boundary. Any zeros there for such prices satisfy, with common local constants, $q_i\le1-e$ and at least three $q_i\ge c'>0$; otherwise compactness would give a forbidden zero for the original price. This argument permits several equalities $T_j=\tau_j$ at the same table whenever another price is strictly high.

Take the exterior threshold $K_0$ of the four-price theorem using $D_2=1$ and the present fixed $M,D$. For $\|T\|_\infty\le K_0$ and the indicated high reserve, compactness now gives common $e,c'>0$ by finite covering. At a selected root with both opponents at least $c'$, the singleton premium $-D$ contributes at most $-Dc'e$ to the right side of (1), and the other singleton and triple contribute at most $2\delta$. If one opposing hazard is smaller than $c'$, the mate is at least $c'$; the left side of (1) is at least $(\min M_i)c'e^2$ and the right is at most $3\delta$. Take $\delta$ smaller than the two finite-region margins and smaller than both 1 and the exterior singleton bound. Then all quiet comparisons hold in both the compact region and the entire exterior, proving the stated conclusion and quantifier order. In particular, for this joining-data region a hypothetical unsolved table must satisfy both $\|T\|_\infty\le K_0$ and $T_i<\tau_i+\sigma$ for every $i$.

More generally choose compact intervals $[M_i^-,M_i^+]\subset(0,a_i)$ **beforehand**, and a positive lower reserve $\sigma_0$. One $\delta$ works for every $M$ in their product, each possible high owner, every $\sigma\ge\sigma_0$, and all three other real prices. The exterior uses $m_0=\min_i M_i^-$ and $M_0=\max_i M_i^+$. On the bounded part the set of $(M,T)$ satisfying $\max_i(T_i-\tau_i(M))\ge\sigma_0$ is compact because the thresholds are continuous. The local isolating domain around proper zeros persists under simultaneous changes of $M$ and $T$. Taking its finite cover gives the same uniform lower bounds. If several other coordinates equal their individual $\tau_j$, their one-sure zeros are distinct and isolated (their sole sure labels differ). Assign disjoint small neighborhoods and compute each degree at the given table using its own downward perturbation of $T_j$ as above. Additivity uses their degrees at the common original table, without requiring a single perturbation to prove all the local index formulas. No uniform bound as $\sigma_0\downarrow0$ is asserted.

## Why the same small-hazard construction needs a quiet comparison on positive directions

For comparison, take $T_i\ge0$ in all rows and all eight crossed singleton joining premiums strictly positive. Keep the singleton matrix and the four matched awards fixed, and the four opposite-pair joining differences bounded below. No sequence of equilibria on these alternating matched dates with at least three mixers can have every hazard tend to zero. If exactly three mix, the sole mixer in one group has zero own-date value since its mate is absent. Its two opposing positive hazards then give a strictly positive gain from joining on the opposing date: the positive singleton premium terms dominate the bounded-below double-hit contribution when both hazards are small. If all four mix, write $F_i=(Gq)_i+(1-q_m)T_iq_uq_v+O(\|q\|_\infty^2)$, where the constant depends only on the fixed singleton and matched receipts. Multiplying the four equations by the strictly positive row vector $\mathbf1^\mathsf T G^{-1}$ gives $0\ge\sum_iq_i-O(\|q\|_\infty^2)$, impossible for sufficiently small nonzero hazards. Thus the additional all-positive-premium conclusion on the negative-direction side cannot be carried across to positive passive poles by the same near-zero two-date construction. Other physical supports and larger hazards are unrestricted by this calculation.

## An explicit crossed-singleton tolerance from the matrix

The four-price exterior tolerance can be read directly from the twelve singleton entries. For each ordering of the two pairs put $P_{BA}=-G_{BB}^{-1}G_{BA}$, entrywise strictly positive. Define
$$
       r_0=\min_{(A,B),(B,A)}
            \frac{\min(1/2,\min_{uv}(P_{BA})_{uv})}
                 {\max(1,\max_{uv}(P_{BA})_{uv})},\qquad
       \rho=r_0/4 .
$$
One may take **$\delta=\rho\min(D,m_0)/8$** in the all-directions theorem. Indeed any nonzero nonnegative $U$ used in the ratio proof satisfies $U_B=P_{BA}U_A$. In units $\sum U_A$, both $B$ coordinates are at least $\min P_{BA}$, at least one $A$ coordinate is at least $1/2$, and the largest of all four is at most $\max(1,\max P_{BA})$. Thus its third-largest coordinate is at least $r_0\|U\|_\infty$. The same holds for nonnegative $V$ after exchanging the pairs. In their nonnegative convex combination, one summand contributes at least half the maximum of the combination at an index attaining that maximum. At least three coordinates of the combination are therefore at least $(r_0/2)$ times its maximum. On the negative-coordinate dispatch the crossing vector with one positive slack in the $A$ rows is nonnegative and still has $y_B=P_{BA}y_A$; likewise in the exchanged case. The small-slack correction at a nonnegative endpoint converges to the same nonnegative endpoint. The uniform perturbation and compact-direction argument thus gives, at all sufficiently large $K$, an actual root with third-largest hazard at least $\rho\max q$ and $\max q\to0$. In (1) compare the linear terms in units $\max q$, using the same two cases as before; the positive triple error is $O((\max q)^2)$. This proves the advertised numerical tolerance with an existential finite $K_0$.

On the negative angular collar one may instead take $\delta_-=(m_0/16)\min(G^{-1})/\max(G^{-1})$, where extrema range over all entries. At each nonpositive limiting direction the relevant nonzero segment vectors are $G^{-1}$ applied to a nonnegative vector. Their smallest coordinate is therefore at least $\min(G^{-1})/\max(G^{-1})$ times their largest. By the same strict local trial intervals and compactness all four selected hazards retain at least half that fraction on a sufficiently small angular collar. Inequality (1) follows without any designated negative premium.

## Sixteen linear tests and the symmetric equality case

For each player $s$ define $w^s$ by setting its own coordinate to one, its mate coordinate to zero and its opposite coordinates to the corresponding column of $P_{BA}$, with the group containing $s$ called $A$. For fixed $G,M$, arbitrary finite singleton premium caps $D_{ij}$ and finite opposite-pair premium caps, a bounded four-price remainder suffices whenever
$$
                M_i w^s_m > D_{iu}w^s_u+D_{iv}w^s_v
                \qquad (i,s=0,1,2,3).
$$
Indeed a nonnegative endpoint $U$ satisfies $U_B=P_{BA}U_A$, hence is a nonnegative combination of the two $A$ rays. The negative-coordinate dispatch with one positive slack satisfies precisely the same two unaltered $B$ equations. The exchanged endpoint satisfies the exchanged identities. Every limiting root selected in the ratio proof is therefore in the cone of the four rays, including limits at a small slack correction. Strictness gives a positive margin on its unit section. Compare (1) at the fixed upper caps, divide by the largest hazard and pass to the limit. The quadratic terms vanish, giving the claimed uniform exterior independently of all 24 unused entries and every downward change to a cap.

For the symmetric matrix put $a=G_{im}>2b>0$, $G_{iu}=G_{iv}=-b$ on every row. Fix common $0<M<a$. On each row allow crossed premium caps $+d,-d$ in either order, with $d\ge0$ and $M>d a/b$. Require each opposite-pair premium to be nonpositive. Then a finite $K_0(a,b,M,d)$ suffices for **every** signed direction $\max_i|T_i|>K_0$, including simultaneous saturation of all twelve caps. This applies in particular at $a=3,b=1,M=8/3,d=1/10$. The bound is existential. The proof at equality uses the exact opposing active equations.

Write $r=b/a$. On each ray and hence on their nonnegative cone, $|x_u-x_v|\le x_m/r$. For a limiting root with $x_m>0$ this gives a strict first-order margin in (1). When $x_m=0$, the other three limiting coordinates are positive. If the finite mate is absent, the two opposite active equations force $q_u=q_v$ and the right side of (1) is nonpositive. In detail both active equations have the same scalar function $\phi(z)=(a-M)z/(1-z)+MC_u z$ of their respective mate's hazard, equated to minus the passive head of their row. Here $C_u=C_v$ since the opponents of $u,v$ are identical. Their heads differ only by $(T_u-T_v)q_iq_m$. Subtraction gives the exact identity
$$
 |q_u-q_v|\left[\frac{a-M}{(1-q_u)(1-q_v)}+MC_u\right]
          = |T_u-T_v|q_iq_m .
$$

It remains to select roots when the finite mate is positive but its scaled limit vanishes. A negative-coordinate dispatch takes an exactly absent player and was handled above. On the nonnegative segment this vanishing can occur only at an endpoint. Consider the left endpoint $U_i>0,U_m=0$; then $U_u=U_v=rU_i$. Put $w(s)=(1-s)U+sV$ and $f(s)=s p_B(w(s))-(1-s)p_A(w(s))$. If $f'(0)<0$ restrict the left end to a small fixed positive $s$ where $f<0$. It has strictly positive coordinates when $V\ne0$; when $V=0$ this derivative is positive. Use the exchanged rule independently at the right end, choosing disjoint short cuts. Each cut has the strict trial sign needed in the original ratio proof. At each retained endpoint use the original slack correction or weak endpoint sign. A root converging to the retained weak left endpoint must therefore satisfy
$$
 0\le f'(0)=r^2 U_i^2-U_i V_m,\qquad
 V_m=r(V_u+V_v),\qquad |t_u-t_v|=a|V_u-V_v|.
$$
The last identity follows by subtracting the $u,v$ rows of $GV=-t_B$. Since $V\ge0$ it follows that $|t_u-t_v|\le arU_i$. At this endpoint $x_i=U_i/p_B(U)=1/(r^2 U_i)$. The displayed exact identity, for positive finite $q_m$, now gives $\limsup |q_u-q_v|/q_m\le1/r$ since the bracket tends to $a$. The right side of (1) is at most $d|q_u-q_v|$ even at simultaneous saturation. The strict inequality $M>d/r$ and $C_i\to1$ prove (1). The right endpoint uses the exchanged argument, including the negative derivative test with its exchanged sign convention. If just one endpoint vector is nonzero, truncate before the zero end as in the original ratio proof. Any failure at arbitrarily large prices would give a converging unit direction to which this construction applies, a contradiction. The original signed payoff and complete unilateral replacement comparisons are those of the physical two-date proof above.
