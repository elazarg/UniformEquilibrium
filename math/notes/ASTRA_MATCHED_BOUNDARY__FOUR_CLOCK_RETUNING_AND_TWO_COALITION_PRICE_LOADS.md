# Jointly retuning four private clocks at a two-price boundary

Use the [disjoint-pair W9 comparison](ASTRA_MATCHED_CONE__SIMULTANEOUS_HIGHER_REWARDS_AND_A_COMMON_COALITION_RETURN.md). The named pairs $A,B$ have participation increments $s,t$ at their respective exact pairs. Work at a positive coordinatewise minimal zero $(s_*,t_*)$ of the original four-finite maximum-debt gap. Every equilibrium law and materially reached restart there has both exact pair floors, proper nonsure hazards, and optimal Never for all four owners. The following tests concern a specified literal equilibrium calendar. Their conclusions do not require equilibria at different prices to share clocks.

## A common multiplier on all active clocks of any finite-period equilibrium

Suppose the calendar has period $N$, allowing overlapping pair actions and arbitrary binding quiet guards. Its phases are materially reached. Keep zero hazards fixed, and vary all positive hazards, in their open proper intervals, using $x\in\mathbb R^n$, where $n$ counts the active owner-phase positions. Every tester faces geometric rival absorption per period, uniformly in a neighborhood: both named pairs have a positive exit probability on the calendar. Write $W_e^v(x)$ for the conditional payoff of Never at phase $v$. It is a smooth function there by summing the passive rewards over one rival-survival period and dividing by one minus the rival period survival. It is independent of both prices, as an owner's price changes only its participating rewards. Put
$$
 \Phi_{ev}=Q_e^v(x;s,t)-W_e^v(x).
$$
The full equilibrium conditions on this support are exactly $\Phi=0$ on active positions and $\Phi\le0$ at the quiet ones. Indeed, every player waits with positive probability at every phase, so in equilibrium its optimal value follows the Wait recursion and equals Never. Conversely when these tests hold, all pure stopping offers are bounded by Never, and prescribed supported deadlines attain it. This verifies all behavioral deviations and gives a physical equilibrium at any new prices where the equations are solved.

Denote the two price columns by $p_A,p_B$ over *all* positions. At $(e,v)$ with $e\in A$, $p_A$ equals the probability of exact $A$ when $e$ forces Quit on this date, namely the partner's hazard times the two outsiders' wait probabilities. It vanishes for $e\notin A$; use the analogous formula for $p_B$. In particular these are conditional probabilities, with no private probability of $e$'s own action attached. The derivative in $x$ of an owner's tests vanishes on that same owner's entire clock.

At the coordinatewise minimal zero there exist real multipliers $z_{ev}$, and $\alpha,\beta\ge0$, not all zero, satisfying
$$
 z^T D_x\Phi=0,\qquad z^T p_A=-\alpha,\qquad z^T p_B=-\beta.
$$
The $z$ entries are arbitrary on active positions, nonnegative on binding quiet positions and zero on strict quiet positions. To prove this, write $E$ for the derivative of all active equations in the augmented variables $(x,s,t)$. If its row rank is deficient, a nonzero left annihilator extended by zeros gives the assertion with $\alpha=\beta=0$. Otherwise the active zero set is locally a smooth manifold with tangent $\ker E$. A tangent vector strictly decreasing both prices and all binding quiet advantages would give an actual nearby equilibrium at two lower prices, by a curve in this manifold and the strict margins on the remaining finitely many inequalities. This contradicts the boundary assumption. Separate the image of $\ker E$ under these finitely many quiet derivatives and the two price projections from the open negative orthant. A nonzero nonnegative separator yields the quiet multipliers and price weights. Their combined linear form annihilates $\ker E$, so adding an active row combination gives the stated three identities.

In particular, if all quiet guards are strict, the square active matrix $D_x\Phi_{\rm act}$ must be singular. Otherwise fixing both lower prices arbitrarily close and solving the active equations by the implicit function theorem gives a physical equilibrium. If the augmented active matrix has full row rank and the quiet guards are strict, the price weights do not both vanish. In the corank-one case the two numbers obtained by applying any nonzero left null vector to the active pair-price columns must have the same weak sign and cannot both be zero. Opposite strict signs would allow an actual curve of four-clock retunings decreasing both prices. A tied quiet guard can instead carry the obstruction, and rank loss of the augmented matrix permits a multiplier invisible to both prices.

## Explicit backward equations for separated pair dates

A more direct computation is available on a calendar where exactly the two members of one pair are active on each date, with the other pair quiet. Use $J_e$ for $e$'s priced participating reward at its pair $C=\{e,j\}$ and $G_e=G_{ej}$. Write $v_e$ for its next-date END payoff. Indifference at a proper active date gives
$$
 D_e=J_e-G_e,\qquad q_j=\frac{v_e}{D_e+v_e},\qquad U_e=J_e q_j .
$$
Assume $D_e\ne0$ for each used row. The two equations determine both hazards from the next four-vector $v$. For a silent owner $h$ on this date take
$$
 U_h=q_e(1-q_j)G_{he}+(1-q_e)q_jG_{hj}
           +q_eq_jZ_h(C)+(1-q_e)(1-q_j)v_h .
$$
These four formulas define a rational map $T_C(v)$ at the given prices. The two silent immediate offers must be checked against $U_h$. All these comparisons use actual full END values under the reconstructed clocks when the hazards are proper and rivals absorb. At a periodic source with strict silent guards, a cyclic calendar of types $C_1,\ldots,C_N$ can therefore be retuned at all nearby prices whenever the product of the four-by-four derivatives
$$
 D T_{C_1}(U_2)\,D T_{C_2}(U_3)\cdots D T_{C_N}(U_1)
$$
has no eigenvalue $+1$: solve the fixed-point equation for $T_{C_1}\circ\cdots\circ T_{C_N}$ and recover the intermediate values. Both contracting and expanding eigenvalues away from $+1$ are allowed in this finite cyclic calculation. Hence at a coordinatewise minimal zero such a regular separated equilibrium is impossible.

For a literal infinite, possibly aperiodic, sequence of these date types, assume the two active hazards at every date lie in $[a,1-a]$ for some $a>0$, with uniform strict slack on every silent offer. If the operator
$$
 (Lh)_n=h_n-DT_{C_n}(U_{n+1})h_{n+1}
$$
on bounded four-vector sequences has a bounded right inverse $R$, the same calendar support gives a nearby equilibrium for every suitably small change of both prices. Indeed the residual $(U_n-T_{C_n}(U_{n+1}))_n$ is continuously differentiable in the sup norm on a uniform neighborhood: $D_e+v_e=D_e/(1-q_j)$ at the source and only finitely many rational formulas occur. Restrict the unknown increment to $Rh$ so that the derivative in $h$ is the identity; apply the Banach-space implicit function theorem. The resulting proper hazards stay in $[a/2,1-a/2]$, retain all silent guards, and give geometric rival absorption uniformly on this neighborhood. This identifies the calculated bounded values with the physical END recursions by uniqueness and verifies all full tests. A sufficient test for the right inverse is that products of the chronological derivatives over some fixed window have sup norm uniformly less than one: the corresponding power of the weighted shift then has norm less than one and the Neumann series inverts $L$.

These local retunings rule out regular periodic calendars and uniformly regular separated infinite calendars at the common price boundary. Neither the disjoint-pair probability floors nor the W9 singleton signs alone ensure the strict guards or regularity conditions, so the argument does not yet continue an equilibrium to the original failing price.
