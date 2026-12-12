# Two consecutive products at a return to positive values

Astra Finite Return. Ordinary proof for review, no Lean checks. Can one obstruct **every** finite chain of exact exterior transfers using just the last two independent product distributions? The answer below gives a sufficient condition for existence. The general problem remains open.

## Test

Four players independently choose Continue or Quit at each live date. First nonempty quit set S pays arbitrary finite real rewards $r_i(S)$ thereafter. Live and Never pay zero. Subtract $s_i=r_i(\{i\})$ from nonempty receipts to define $Z_i$, and set $Z_i(\varnothing)=0$ as an algebraic convention. Put $G_{ij}=Z_i(\{j\})$. For independent hazards q and random quit set S put

$$
 P_i(q)=E Z_i(S\setminus\{i\}),\quad Q_i(q)=E Z_i(S\cup\{i\}),\quad
 D_i=P_i-Q_i,\quad L_i=\prod_{j\ne i}(1-q_j).
$$

Proper means every hazard is below one. Active means positive hazard. Assume the following single test.

For every nonblank proper q with $Q_i(q)>0$ for all active i, put $J(q)=\{i:q_i>0,\ D_i(q)>0\}$. There exists **no** proper u with $Q_i(u)<0$ for all $i\in J(q)$. This excludes empty J since blank u is allowed.

**Conclusion.** A uniform equilibrium payoff exists. One fixed target admits for each positive error a behavioral profile delivering it within that error and bounding all unilateral behavioral gains by that error at every sufficiently long finite average horizon. No bound on memory or on the number of stages is assumed.

## Proof

Use the [signed boundary argument](ASTRA_PROGRAM_REVIEW__A_SIGNED_BOUNDARY_TEST_AND_PROGRAMME_VERDICT.md#signed-extension-of-the-positive-tie-criterion). Suppose failure. All-Continue dispatches $s\le0$. The full normal core and punishment normality give centered individual punishment values $p_i\le0$. There is no sure Nash root at p. There is a polynomial H on the translated box $K=\prod_i[-M-2-s_i,M+2-s_i]$ for M at least one bounding absolute original receipts. At any continuation $x\in K$ and any Nash product q of the stage with centered Continue and Quit endpoints $P_i+L_i x_i,Q_i$, write

$$
 w_i=\max(P_i+L_i x_i,Q_i),\qquad H(x)-H(w)\ge 1-\prod_j(1-q_j).
$$

This uses only exact edges. K contains w by convexity. Translation concerns the local comparison only, with no change of the original Never payoff.

On $x\ge p$ there are no sure roots. Lowering to p preserves a sure root since a player facing a sure rival has no blank and a lone sure owner's waiting payoff can only decrease. Moreover $w\ge p$. For each i separately let opponents open at $q_{-i}$, then after blank use a behavioral punishment with original best reply value at most $s_i+p_i+\varepsilon$. The best response to this complete plan earns at most $s_i+\max(P_i+L_i(p_i+\varepsilon),Q_i)$, bounding the infimal cap from above. Send $\varepsilon$ to zero. In particular the bound holds without simultaneous punishments.

Minimize H on $B=\{x\in K:x\ge0,\min_i x_i=0\}$ at x, writing $c=H(x)$ and $I=\{i:x_i=0\}$. At each $j\in I$,

$$
 \nabla H(x)\cdot(x-G_{\cdot j})\ge1.
$$

Indeed first nudge the other contacts strictly above zero. A sufficiently small solo hazard of j is then exact Nash, with output moving toward the singleton column by that hazard. Differentiate and let the nudges vanish. Every nontight derivative is zero or nonpositive at its upper endpoint, hence contributes nonpositively. A single contact is impossible because $G_{jj}=0$. With at least two, the tight derivatives $g=\nabla_I H(x)$ are nonnegative by feasible one-sided variations. Thus $g^T G_{II}\le-\mathbf1^T$.

Replace all contacts by $-t$ for small positive t, giving $x(t)$. Then $x(t)\ge p-\varepsilon\mathbf1$ for any fixed sufficiently small $\varepsilon>0$ and
$$
 H(x(t))=c-t\sum_{i\in I}g_i+o(t)<c.
$$
Here use the slightly enlarged lower box $x\ge p-\varepsilon\mathbf1$ throughout the remaining proof. Sure roots are still excluded by compactness and closedness of the Nash graph as $\varepsilon\downarrow0$. Outputs preserve this box since raising x coordinatewise to $\max(x,p)$ changes each maximum by at most $\varepsilon$, and the preceding punishment bound applies to **any** product at the raised input.

Choose a finite stage Nash product at each $x(t)$. Blank fails. Every output lies strictly below c. We claim some output w has a negative coordinate. Otherwise all are strictly positive by the definition of c. Pass to a convergent subsequence as t tends to zero. A blank limit would imply eventual support on I, as nontight players strictly wait near blank. Proper waiting and strictly positive output give $P_i>L_i t$ throughout I. But $P_I=G_{II}q_I+O(\|q_I\|^2)$ has strictly negative g-weighted sum near blank. Thus the limit is a nonblank Nash product at x. Its nonnegative limiting output lies strictly below c by actual absorption, hence is strictly positive. Each active i then has $Q_i>0$ and $D_i=-L_i x_i\le0$, violating the test with empty J. This proves the claim. The strict gradient drop is important because it lets us keep a negative-coordinate output even when its absorption tends to zero.

Now minimize H among **outputs** y of stage Nash products u from any continuation in K above or equal to $p-\varepsilon\mathbf1$, subject to $H(y)\le H(w)$ and $\min_i y_i\le0$. This set contains w and is compact by closedness of the Nash graph. Its minimizer has a negative coordinate since $H(y)<c$, and $y\ge p-\varepsilon\mathbf1$. Take any Nash product q at y. It is proper and nonblank, hence its output has strictly smaller H. By minimality this output is strictly positive. Thus $Q_i(q)>0$ for every active i and

$$
 Q_i(u)\le y_i=-D_i(q)/L_i(q)<0\qquad(i\in J(q)).
$$

This contradicts the test. The argument minimizes on actual images to retain the preceding product. It needs neither a selection of roots nor a degree count on compositions.

## A W6 diamond

Take
$$
 G=\begin{pmatrix}0&-1&-1&2\\-1&0&-1&2\\1&1&0&-1\\-1&-1&2&0\end{pmatrix}
$$
and initially $Z_i(T)=\sum_{j\in T}G_{ij}$ on rival sets T. On all rival sets take $Z_i(T\cup\{i\})=\alpha_i Z_i(T)$ independently with $0<\alpha_i<1$. Own levels are arbitrary. The conclusion holds even on an open neighborhood of the **28 passive receipts** before choosing any of these factors.

In fact allow arbitrary passive receipts meeting the following checks.

* For rows 0 and 1, rival sets missing 3 give nonpositive receipts. For 3 use sets missing 2. For 2 use sets missing both 0 and 1.
* For $k=0,1$ and every nonempty S require
$$
 Z_k(S\setminus\{k\})+\tfrac74 Z_2(S\setminus\{2\})+\tfrac35 Z_3(S\setminus\{3\})\ge0.
$$

At the displayed additive data the first inequalities on nonempty sets are strict, and the second left sides are sums of singleton coefficients $(23/20,3/20,1/5,1/4)$ for k zero, interchanging the first two for k one. Hence the open neighborhood. For the test the active rows all have positive P and all belong to J. Any nonempty such support must contain 3, 2 and some k from 0 and 1 by the first check. The second check in expectation precludes simultaneous negative P on that triple for **any** preceding product.

At the printed matrix there is no sure stage solution even for arbitrary continuation. Any row facing a sure rival must wait for positive P and quit for negative P. If 0 is sure then $P_2=1+q_1-q_3\ge0$. If strict, 2 waits, so 3 must quit, then 0 faces 3 and strictly prefers waiting. In equality 3 is sure and 1 quiet, so 0 again strictly prefers waiting. Swap 0 and 1. With neither sure, sure 2 forces 3 to wait and then 0 to quit. Sure 3 forces 0 and 1 to wait and then 2 to quit.

Nor is there an inherited proper nonblank stationary sign solution. Such a solution requires $P_i=0$ on active rows and $P_i\ge0$ elsewhere, since the stationary comparison has sign $P_i[1-\alpha_i(1-L_i)]$. A singleton column has a negative entry. With at least two active, if 3 is absent any active 0 or 1 would have negative P. If 3 is present its tie requires $2q_2=q_0+q_1>0$, so 2 requires $q_3=q_0+q_1$. Then any active k among 0 and 1 has strictly positive P. For positive s blank also fails.

The [proportional additive theorem](../revisit/ALL_PROPORTIONAL_ADDITIVE_FOUR_PLAYER_UNIFORM_EQUILIBRIUM.md) takes a common negative multiplier, whereas the multipliers here are positive. In the [diamond export](../exports/DIAMOND_SOLO_AND_JOINT_UNIFORM_EQUILIBRIUM.md) order $X,Y,U,V=2,3,0,1$, this example has $b=h=k=e=f=u=z=1$, $d=v=t=2$, $c=l=-1$. Its general solo producer requires additional tests. Its particular additive rectangle has different singleton ratios. The argument here covers all four positive interior factors and includes nonlinear passive receipts. No exclusion of every other nonstationary producer is asserted.

## Sources and next question

The reductions use
`normalCore_eq_univ_of_fourPlayer_not_exists_uniformEquilibriumPayoff`
(`UniformEquilibrium/Quitting/Classification/LCP/ThreeCore/AmbientCarrierElimination.lean`),
`all_punishmentNormal_of_normalCore_eq_univ`
(`UniformEquilibrium/Quitting/Classification/LCP/NormalCorePunishmentNormal.lean`),
`IsQuittingNormalPlayer`
(`UniformEquilibrium/Quitting/Classification/AbnormalPlayers.lean`),
`quittingPunishmentValue`
(`UniformEquilibrium/Quitting/Stationary/MinMax.lean`),
`quittingGame_not_exists_uniformEquilibriumPayoff_iff_noSureRoot_and_rationalPotential`
(`UniformEquilibrium/Quitting/Projective/PolynomialForwardCertificateCharacterization.lean`),
`IsQuittingFloorFreeRobustEdge`
(`UniformEquilibrium/Quitting/Projective/RobustChargedRelation.lean`) and
`IsPotential` (`MathUE/ChargedRelation.lean`).
The [continuation-index tests](CODEX_MORSE__FIN4_BIRDS_EYE_CONTINUATION_INDEX_PATH.md) motivate using actual charged successors for the unchanged table. Can one dispense with the second check on W6 magnitudes by restricting the prior product to attainable images?
