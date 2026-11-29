# A decaying reciprocal-core race after a four-player date

This sufficient test uses the original higher rewards on a strict W2 singleton fiber. A finite periodic word need not satisfy the equalities of the test: increasingly long periodic words approach a common target. It complements the [backward reset for a mutually negative pair](CODEX_ROOT__COUPLED_PAIR_RETURN_AND_ITS_LIMIT.md) by using a mutually positive pair in chronological order.

For cores $i,j\in\{1,3\}$ put $g_i=G_{ij}>0$, $J_i=Z_i(13)>g_i$, $p_j=g_i/J_i$, $c_j=1-p_j$. Fix a candidate four-player product row $q\in(0,1)^4$. Write $Q_i,P_i,H_i$ for its forced Quit offer, passive one-date receipt from nonempty rival exits, and rival survival, respectively. Require for each core
$$
 Q_i=0,\qquad 0<t_j=-P_i/(H_i g_i)<1.
$$
The core values at this four-player date will be zero and each leaf's value will be $U_h=Q_h$.

After the four-player date insert an arm on which the leaves wait. Independently, core $j$ attempts to stop with probability $t_j$ and, conditional on attempting, uses a geometric date on $1,2,\ldots$ with hazard $p_j$. At date $n$ of the arm let $z_j=t_j c_j^{n-1}/(1-t_j+t_jc_j^{n-1})$ be its remaining attempt probability conditional on private survival. Its hazard is $p_j z_j$. Treat no attempt on this arm as a return to the original four-player date. Its precise finite implementation is given below.

For a leaf $h$ put
$$
 M_h=\frac{p_1 c_3 G_{h1}+c_1p_3 G_{h3}+p_1p_3 Z_h(13)}{1-c_1c_3},
$$
and write
$$
 V_h(z)=z_1(1-z_3)G_{h1}+(1-z_1)z_3G_{h3}+z_1z_3 M_h+
 (1-z_1)(1-z_3)U_h.
$$
This is its passive payoff through the remaining arm at the next four-player date's value: conditional on both attempts the two geometric clocks retain hazards $p_1,p_3$. Require the two leaf equations
$$
 Q_h=P_h+H_h V_h(t).
$$
Finally require $V_h(z)\ge Q_h^{\rm arm}(z)$ at the four corners of
$[0,t_1]\times[0,t_3]$, where the latter is the forced Quit offer against the two core hazards $p_jz_j$ and a quiet other leaf. Both sides are bilinear, so the inequality holds everywhere on the rectangle. This is a finite system of rational equations and inequalities for the four unknown four-player hazards; all denominators have specified positive signs.

**Physical realization.** At an arm date the core $i$ has Never value $g_i z_j$ when the next four-player value is zero: its rival is $j$ alone before that date. Its Quit offer is exactly $J_i p_jz_j=g_i z_j$. At the four-player date its Wait value is $P_i+H_i g_i t_j=0$. The four tests above give the corresponding leaf recursions and inequalities. For period $N+1$ play the four-player date then the first $N$ arm rows, repeating these actual private hazards. Use the displayed values as candidate phase continuations rather than assuming a literal infinite arm returns. Only the last row's transition to the four-player value introduces an error: $z_j(N+1)=O(c_j^N)$, and each displayed value at that omitted start differs from the four-player value by $O(\max_j c_j^N)$. Every owner faces a strictly positive rival hazard on the four-player date. Thus each individual's rival survival per period is bounded by a constant $\sigma<1$ independent of $N$. Iterating the one-step inequalities, one error per reached period, bounds the difference from candidate assigned payoff and the excess over the candidate of every unilateral test by $O(\max_j c_j^N)/(1-\sigma)$. For each fixed period the finite-horizon approximation is uniform over replacements by geometric rival absorption. This gives an original signed uniform-equilibrium payoff with fixed target the four-player value plus the own-singleton shifts.

All four players can be first quitters on the common four-player date. No finite nonblank arm can satisfy these same core indifferences with the same fixed four-player row. In its last row the pure Quit and Wait values would be $q_j J_i$ and $q_j g_i$ respectively against zero return; hence $q_j=0$ for both proper-core indifferences, and the same conclusion propagates backward. This concerns the supplied word, not all finite-period equilibria of the table.

**Open realizability at every strict W2 singleton matrix.** Fix all four burst hazards at $1/2$, both $t_j=1/2$, and $J_i=2g_i$. In each core row, the passive rival triple fixes $P_i=-H_i g_i t_j$ by its positive coefficient. Choose the participating rewards so that $Q_1=Q_3=0$ and their gradients in $(q_0,q_2,q_1,q_3)$ are the first and second coordinate rows, respectively. These assignments preserve $J_i$: in variables $u=q_0,v=q_2,w=q_j$ the adjustable polynomials include $u,v,uv,uw$. The first three span value and both leaf derivatives at $u=v=1/2$; the fourth supplies the mate derivative. Each polynomial vanishes when both leaves are absent, as required. All singleton values remain fixed.

For each leaf choose finite participating rewards against only the cores; they may make the stationary pair at $p$ fail its quiet guard (for example increase $Z_0(01)$). Choose $U_h$ large enough that the four arm guards are strict: the terminal coefficient is at least $(1-t_1)(1-t_3)>0$ throughout. Assign the leaf's participating rewards involving its other leaf to set $Q_h=U_h$. Set its passive triple reward in the four-player row to enforce $P_h=U_h-H_h V_h(t)$, without altering arm rewards. In the last two equations $Q_h-P_h-H_h V_h(t)=0$, the coefficient on $Q_h$ is $1-H_h(1-t_1)(1-t_3)>0$. Holding $Q_h$ fixed at the original point, prescribe its derivatives in $q_1,q_3$ arbitrarily via the three free polynomials $v,vq_1,vq_3$ where $v$ is the other leaf hazard. This affects neither $P_h$, the computed $t_j$, nor any arm immediate offer. Choose these derivatives so the bottom right $2$ by $2$ block of the four-equation Jacobian is the identity; the upper rows already form the first two coordinate rows. The resulting nonsingular system persists under arbitrary sufficiently small perturbations of the higher rewards. Properness, both $t_j$ bounds and the strict arm tests persist as well.

This proves a growing-period producer on open sets in every W2 singleton fiber, including examples with a violated stationary pair guard. It does not give the required four-player row at every completion. For example, strictly positive higher participating rewards for a core prohibit $Q_i=0$ at a fully proper four-player row.
