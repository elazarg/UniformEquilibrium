# Two stationary branches at every W9 pivot

Fix any pivot $o$ on a hard W9 matrix $G$, its mate $m$, and the crossed mates $i,k$. Use native rewards centered at each owner's singleton. All mate entries are positive, all crossed entries negative, and the hard branch has $G^{-1}>0$ and $\det G>0$ by the [singleton census](../revisit/TWENTY_ONE_SINGLETON_SIGN_CLASSES_FOR_FOUR_PLAYER_QUITTING_GAMES.md). Set the pivot hazard to $t$. For each owner $e$ use the stationary residual $F_e=P_e-(1-H_e)Q_e$, with $P_e$ the passive receipt over nonempty rival sets, $H_e$ the rival survival, and $Q_e$ the forced Quit offer. For $0<q_e<1$ require $F_e=0$; quiet and sure owners require $F_e\ge0$ and $F_e\le0$, respectively. The nonpivot equations are independent of the entire pivot row.

## The two local solutions

For $t>0$ small there are two stationary solutions for the other three players close to zero. Both are analytic through $t=0$. On the first all move, and the tangent $w^+$ in all four coordinates is $G^{-1}e_o/(G^{-1})_{oo}$. Indeed the differential of $F$ at zero is $G$. On the three nonpivot coordinates the principal minor is positive: each three-cycle has one mate entry and two crossed entries. The implicit function theorem and strict positivity give this branch, with $F_o/t\to 1/(G^{-1})_{oo}>0$.

On the other branch $m$ waits and $i,k$ move with positive tangent
$$
 w^-_o=1,\quad w^-_m=0,\quad
 w^-_i=-G_{ko}/G_{ki},\quad w^-_k=-G_{io}/G_{ik}.
$$
The derivative in $q_i,q_k$ has determinant $-G_{ik}G_{ki}<0$. Here $(Gw^-)_o<0$, since the two contributing entries are crossed. Also $(Gw^-)_m>0$: if it were nonpositive, $Gw^-$ would have all entries nonpositive and one strictly negative, contradicting $G^{-1}>0$ and $w^-_o=1$. This gives strict quiet obedience on the branch and a negative pivot residual for small $t$. The common interval of existence and strict nonpivot signs is independent of the pivot's higher rewards; the interval for the two initial pivot signs may depend on those rewards.

These are all nonpivot solutions approaching the blank configuration with $t\downarrow0$. Normalize by $\max_e q_e$. If the normalized pivot tends to zero, the three remaining coordinates solve the homogeneous complementarity conditions on the deleted matrix. Its $m$ row rules out either crossed coordinate being positive, and $m$ alone violates the two crossed rows. Otherwise rescale the limiting tangent to pivot one. No rival or only one active rival cannot satisfy the inequalities or the lone active equation, respectively. Two rivals including $m$ cannot solve the crossed mover's equation, since both its nonzero contributions are negative. The only possible tangents are therefore the two displayed ones. On the partially active tangent strict quiet slack forces $q_m=0$ nearby. Local uniqueness on each support follows by the implicit function theorem.

## A price test for all three joining rewards in one row

For fixed rewards of the other owners, each point of either small branch tests one affine inequality on the whole pivot row. At any positive $t$ in the common interval, $F_o\le0$ on the full branch, or $F_o\ge0$ on the three-player branch, forces an equilibrium by the intermediate value theorem along that branch. At the selected zero there are at least three positive hazards and every unilateral replacement faces geometric rival absorption. Native stationarity therefore gives uniform equilibrium at the original signed rewards. Failure requires the strict opposite inequalities at every such $t$, simultaneously for all four pivots on the same table.

For example vary the three joining entries $Z_o(or)$, $r\ne o$, by $K c_r$ with $K\to+\infty$, holding the others fixed. If $c\cdot w^+_{-o}>0$ or $c\cdot w^-_{-o}<0$, every sufficiently large $K$ gives an exact stationary equilibrium. On either fixed branch the change in $F_o$ is
$$
 -K(1-H_o)\sum_{r\ne o} c_r q_r\prod_{v\ne o,r}(1-q_v).
$$
The sum divided by $t$ tends to the corresponding dot product. Choose one small fixed $t$ giving the required strict sign, then take $K$ large. This includes both price tails of every named crossed joining entry and the positive tail of a mate entry. The [one-price theorem](../revisit/ONE_JOINING_PAYOFF_ON_EVERY_FOUR_PLAYER_SINGLETON_MATRIX.md) selects one pair from a general hard matrix; here the fixed W9 supports specify the directions simultaneously. No claim of uniform thresholds over unrelated fixed higher entries is needed.

## Where the negative branch must return if the completion fails

Consider the whole compact graph of nonpivot stationary conditions, for $0\le t\le1$. It is semialgebraic, using the fixed point residuals $q_e-\operatorname{clip}_{[0,1]}(q_e-F_e)$ in the three nonpivot coordinates. These residuals extend continuously to ambient Euclidean space; any zero lies in the cube. For every sufficiently small $a>0$ take the component in the restricted graph $a\le t\le1$ containing the negative-branch point at $t=a$.

If the game fails, the pivot residual is strictly negative throughout this component, and the component misses $t=1$. Indeed any zero of $F_o$ there gives all four stationary conditions, and at $t=1$ a nonpositive pivot residual suffices. With two or more active owners every unilateral replacement faces geometric absorption. In the remaining solo case, opponents' finite deadlines interpolate between immediate Quit and waiting for the sole mover's singleton, and the field inequalities place the latter at least as high. The mover is indifferent in native units. To transfer signed levels truncate the geometric mover with a sure action at a late cutoff, then put a hostile rival on a disjoint diffuse finite block and complete the other clocks later. Under any delay of the mover the hostile singleton gives negative native payoff and the largest tie probability tends to zero. Under a rival's deviation the cutoff error tends to zero by geometric survival. This is the [solo completion](ASTRA_CLOCK__UNIFORM_EXPOSURE_OF_BACKWARD_NASH_WORDS.md) and covers a sure lone mover as well. Hence failure rules out both cases by continuity and connectedness.

The component must contain another point at $t=a$. Otherwise its only zero on that slice would have nonzero local fixed-point degree: the inactive mate contributes an identity row and the determinant of the other two active derivatives tends to $-G_{ik}G_{ki}<0$. The semialgebraic graph in the compact cylinder has finitely many compact components. Take an open neighborhood isolating this component with closure separated from all other zeros. Slice degrees in that neighborhood are constant from $a$ to 1, by boundary separation and homotopy invariance (locally use a common open spatial neighborhood of the section's compact zeros and excision). Its degree at 1 is zero, a contradiction. The second point cannot lie on the positive branch.

Send $a$ down to zero, extracting a Hausdorff limit of these compact connected components and limits of the second points. The latter stay away from the blank by local exhaustiveness and uniqueness of both branches. Thus for each pivot the full stationary graph of the other owners contains a connected compact subset from the blank to a **nonblank** point on the same $t=0$ slice, with nonpositive pivot residual throughout. This subset contains a point at positive $t$: the blank is isolated on the $t=0$ slice by the same normalization argument for the deleted three-owner matrix. At the nonblank endpoint the three rivals satisfy their stationary field, and the pivot strictly prefers Quit at the stationary deadline comparison. Otherwise its quiet stationary inequality holds and the same absorption or solo completion gives an equilibrium of the full game. The statement gives a connected family in hazard space; it specifies neither a unique continuation nor a monotone parameterization by $t$. The nonblank endpoint and strict pivot preference remain possible on an arbitrary completion.

## Moving the physical endpoint into the nonnegative cap orthant

At a nonblank return point with the pivot quiet its rivals have positive combined hazard. The pivot's true cap and assigned payoff are $Q_o$ and $P_o/(1-H_o)$, respectively. The strict sign at the return makes their difference $d>0$. All other owners obey. The stationary profile supplies this native physical state including in the solo case, by the finite completion above. Denote its true cap vector by $b$, and let $m_o$ be the minimum debt on the compact physical sole-$o$ carrier (the other three debts zero). Under failure $m_o>0$. The following comparison applies also to any other state on that carrier.

Prepend **any** mixed finite Nash head priced at the actual four caps. Let $S$ be its all-Wait probability and let $\mu_T$ be its probability of each nonempty coalition $T$. The new full cap vector is exactly $Sb+\sum_T\mu_T Z(T)$: against the rivals each head mixes only between optimal actions using the true continuation cap. The assigned vector follows the same update with the true continuation assignment. Thus every debt multiplies by $S$. Iterating with the updated caps gives the same formulas with total survival and the total *prescribed* exit probabilities of the prepended word. These operations on a compact physical state follow by prefixing each fixed finite word to common actual approximants. The resulting cap recursions use actual independent clocks.

For a native reward bound $M>0$, if an input cap $b_e<-\eta$ then the output cap on this row is at most $-S\eta+M(1-S)$. Its immediate Quit offer is at least $-M(1-S)$, since its solo reward is zero and a rival's exit requires a nonblank head. Consequently $S\le 2M/(2M+\eta)$. Starting from any sole-$o$ state of debt $d$, take arbitrary Nash heads whenever some cap is below $-\eta$. Under failure this process reaches all caps at least $-\eta$ in finitely many steps: otherwise the debt would fall below $m_o$. Let $\eta\downarrow0$. Compactness of the actual end states, the total survival and the fifteen exit probabilities supplies a physical sole-$o$ state with cap vector and debt
$$
 B=sb+\sum_{T\ne\varnothing}\mu_T Z(T)\ge0,\qquad
 d_{\rm end}=sd\ge m_o,\qquad s+\sum_T\mu_T=1 .
$$
Thus maximizing $s$ over this displayed finite system with nonnegative masses gives an upper bound for $m_o/d$. Only the extracted masses are supplied by physical words; arbitrary feasible masses are a relaxation. For any $\lambda\ge0$ with $\lambda\cdot b<0$ and $K=\max_T\lambda\cdot Z(T)>0$ one obtains
$$
                d\ \ge\ m_o\bigl(1-\lambda\cdot b/K\bigr).
$$
If $K\le0$ such a negative input cannot exist under failure. On the hard W9 matrix $G^{-1}>0$ ensures some positive weighted singleton for every nonzero $\lambda\ge0$, by testing $G(G^{-1}{\bf1})={\bf1}$. The estimate therefore supplies a gap, without itself forcing a contradiction. In particular every global sole-$o$ minimizer has all caps nonnegative and admits only the blank full Nash head.

The estimate is strict at every solo return: at least one nonpivot quiet crossed rival of the mover earns a negative singleton and is obedient. It is also strict at a return with exactly two active crossed rivals, at least one of whom is proper. That actor is indifferent to always waiting for the other's negative singleton, hence has negative true cap. In either case a neighborhood of the endpoint has a uniform positive amount of exit under every true-cap Nash head. The comparison puts a lower bound on the debt at this stationary endpoint in terms of the global physical minimum. The resulting heads can leave the stationary graph.

## A debt gap for a negative assigned payoff even at nonnegative caps

Fix $0<\theta\le1$. At each physical sole-$o$ state with assignment $u$, cap vector $b$, and scalar debt $d=b_o-u_o$, take any finite Nash head at the prices $v=u+\theta d e_o$. These are the true caps for all three rivals. Write $S$ for all-Wait probability and $H$ for survival of the pivot's rivals. At the pivot, changing from $v_o$ to its full cap raises a Wait test by $H(1-\theta)d$ and leaves a Quit test fixed. The head's equilibrium value at $v_o$ is its actual one-stage reward plus $S v_o$; its true assignment instead uses $S u_o$. Consequently the new physical debt satisfies
$$
 d'\le[(1-\theta)H+\theta S]d .
$$
All rival debts remain zero. This is the [interpolated-price head inequality](CODEX_CLASS_ATTACK__FOUR_EQUAL_DEBTS_FROM_THE_SINGLETON_SIMPLEX.md). At successive heads the factors multiply. Since $0\le S\le H$, their product is at most $(1-\theta)\prod H+\theta\prod S$: for two factors the difference is $\theta(1-\theta)(H_1-S_1)(H_2-S_2)$, and induction applies.

If some *price* lies below $-\eta$, its Nash value on this head lies between $-M(1-S)$ (the immediate Quit lower bound) and $-S\eta+M(1-S)$ (the prescribed head valuation). Thus $S\le 2M/(2M+\eta)$, and $d'/d\le1-\theta\eta/(2M+\eta)$. Under failure $d'\ge m_o>0$. From any input, after finitely many arbitrarily selected Nash heads the prices are all at least $-\eta$. Send $\eta\downarrow0$ at this fixed $\theta$; extract the end states and common prefix annotations as before. There is an actual compact-carrier limit with assigned vector $U$ and sole debt $D$ satisfying
$$
 U=s u+\sum_T\mu_T Z(T),\quad U+\theta D e_o\ge0,\qquad
 m_o\le D\le d[(1-\theta)h+\theta s].
$$
Here $s$ is limiting total prescribed survival, $h$ limiting survival after deleting the pivot, and $\sum_T\mu_T=1-s$. One may send $\theta\downarrow0$ along another compact subsequence to obtain a nonnegative **assigned** physical limit; the quantitative bound below uses a fixed chosen $\theta$. Exact attainment of $m_o$ by these end states is unnecessary.

For nonzero $\lambda\ge0$ put $a=-\lambda\cdot u>0$ whenever this projection is negative, and $K=\max_T\lambda\cdot Z(T)>0$ on hard W9 as above. From $0\le\lambda\cdot U+\theta\lambda_oD\le-sa+(1-s)K+\theta\lambda_o d$ we obtain
$$
 d-m_o\ \ge\ \frac{d\theta(a-\theta\lambda_o d)}{K+a}.
$$
This is strict for all sufficiently small positive $\theta$, even when *every input cap is nonnegative*. In particular if $u_o<0\le b_o$, use $\lambda=e_o$ and $\theta=-u_o/(2d)\le1/2$ to get
$$
                 d-m_o\ \ge\ \frac{u_o^2}{4(K-u_o)},\qquad K=\max_T Z_o(T).
$$
Thus a global sole minimum must also have nonnegative assignments, and the estimate quantifies the separation from that minimum.

There is a specific W9 input for every pivot. Use the stationary prescriptions on the branch $w^-$ with $t\downarrow0$, keeping the pivot's actual prescribed hazard $t$. Its cap is $Q_o\to0$ since $F_o<0$. Its assignment is $[tQ_o+(1-t)P_o]/[1-(1-t)H_o]$, tending to $-d_*=(Gw^-)_o/\sum_r w^-_r<0$. The crossed proper owners' caps tend to zero via their Quit offers; the quiet mate's assigned payoff and cap tend to $(Gw^-)_m/\sum_r w^-_r>0$ (its own tangent is zero). These geometric rival-absorbing states can be finitely completed at each fixed $t$, then passed to the physical limit. All caps there are nonnegative. Nevertheless the preceding estimate gives $m_o\le d_*-d_*^2/[4(K+d_*)]$ for the given completion. It gives no vanishing-debt implication at finite $K$.
