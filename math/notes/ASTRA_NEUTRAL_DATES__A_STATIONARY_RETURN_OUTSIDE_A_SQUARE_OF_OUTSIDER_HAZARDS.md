# A stationary return outside a square of outsider hazards

At every W9 singleton magnitude an open set of two original higher-reward rows guarantees a uniform-equilibrium payoff for all completions of the other two rows. Some open completions meeting this test have **no physical sure opening against any refusal continuation**. The test then supplies a stationary original equilibrium with at least two properly mixing players at outsider hazards bounded away from zero. All signs and magnitudes of the own singleton levels are allowed. This original-table construction passed [independent mathematical review](../feedback/ASTRA_NEUTRAL_DATES__A_STATIONARY_RETURN_OUTSIDE_A_SQUARE_OF_OUTSIDER_HAZARDS__BY_ASTRA_COALITION_MASS.md). It has no Lean check. Arbitrary controlled rows and the complete sign class remain open.

## Changing a fixed point equation near the blank

Use two owners $A,B$ and let $z=(x,y)$ be the independent hazards of their two rivals. For each owner $i$, write $P_i$ for its unconditional centered receipt on a nonempty rival quit set when waiting, $Q_i$ for its centered forced-Quit offer, and $H_i$ for rival survival. Its stationary Wait-minus-Quit residual is $F_i=P_i-(1-H_i)Q_i$. Write $F_A(t,z)$ with $t$ the hazard of $B$, and $F_B(t,z)$ with $t$ the hazard of $A$. When at least one rival acts at positive hazard, $P_i/(1-H_i)$ and $Q_i$ are the endpoint offers of every deterministic stopping deadline, including Never. These comparisons protect all private behavioral changes. Assume each potentially sole mover has a hostile rival singleton; this holds at every hard strict sign matrix.

Let $D$ be a closed subset of the outsider square containing a relative neighborhood of $(0,0)$. Suppose
\[
 \begin{array}{ll}
 F_A(0,z)\le0,\quad F_B(1,z)>0 & (z\in D),\\
 F_A(t,z)\le0 &(z\in\partial D,\ 0\le t\le1),
 \end{array}                                                        \tag{1}
\]
where the boundary is relative to the square. All tests use only the original rows $A,B$. The other owners' higher receipts are arbitrary. Under (1) either the original game has a stationary comparison solution with $A$ sure and $B$ silent, or it has a nonzero stationary comparison solution with $z$ outside the relative interior of $D$.

Indeed, on $D$ replace $F_A$ by $\min(F_A,0)$ and elsewhere keep $F_A$. The boundary condition makes this scalar field continuous. Subtract $\epsilon>0$ from it, keep all three other fields literally unchanged, and apply Brouwer to the cube map subtracting each row's resulting field from its own coordinate and projecting it back to $[0,1]$. If the fixed point lies over $D$, $A$ must be sure, so $B$ must wait because $F_B(1,z)>0$. The true stationary comparison for $A$ now holds by $F_A(0,z)\le0$. This is already an original solution. Otherwise take limits as $\epsilon\downarrow0$. Each selected point outside $D$ uses the original $F_A$ up to $\epsilon$, so its limit satisfies all four original comparisons, and $(0,0)$ cannot be its outsider vector. This proves the alternative.

With two or more positive hazards all deleted rival streams absorb geometrically, so the original stationary solution is exact. With one positive hazard, prescribe it up to a long finite cutoff; if all continue through it, let a hostile rival draw a uniform private stopping date over a long subsequent finite interval. The sole mover's centered payoff against this tail is at most the tie payoff bound divided by the interval length. Every other replacement, and the prescribed profile, reaches the altered tail with vanishing probability. Thus the sole singleton target is attained to all accuracies at the same original signed table. The true semantic equivalence consulted is `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors` in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean). The earlier [reciprocal endpoint test](../revisit/TWO_FREE_ROWS_FROM_A_RECIPROCAL_PAIR.md) requires $F_A(0,z)\le0$ and $F_B(1,z)\ge0$ on the *whole* outsider square. The [choice of a sure volunteer](ASTRA_CORE_VOLUNTEERS__CHOOSING_THE_SURE_PLAYER_AFTER_TWO_OUTSIDERS_RESPOND.md) constructs a sure opening. Neither argument gives the second alternative from a region satisfying (1).

## Original rows at an arbitrary W9 magnitude

Let $A,B$ be positive mates and the leaves $j,k$ the other positive mates. Each core owner sees either leaf's solitary quit strictly negatively. Take $a=1/4$, $0<e<a^2$, $D=[0,a]^2$, and define
\[
 U_A(x,y)=\kappa[e-(x-a)(y-a)], \qquad U_B(x,y)=-\kappa .
\]
Choose $\kappa>0$ small enough that $g_i+U_i$ is strictly positive on the square for $g_A=G_{AB}>0$, $g_B=G_{BA}>0$. For each core owner $i$, prescribe:

* if its mate is absent and a nonempty leaf set exits, its joining receipt is $N$; its passive receipt is its fixed foreign singleton for a single leaf and $2N$ at the leaf pair;
* if the mate exits together with any leaf subset $T$, the passive receipt is $g_i$ and the joining receipt is $g_i+U_i(1_{j\in T},1_{k\in T})$.

All singleton data remain original. Bilinear interpolation makes the expected joining increment conditional on the mate quitting exactly $U_i(x,y)$. In particular $F_B(1,z)=\kappa$ everywhere. With $v=x+y-xy$ and $P_0=G_{Aj}x(1-y)+G_{Ak}(1-x)y+2Nxy$, the first row at mate zero is $F_A(0,z)=P_0-Nv^2$. On $D$, $v\ge(1-a/2)(x+y)$, so $v^2\ge4(1-a/2)^2xy>2xy$ whenever $xy>0$. Hence $F_A(0,z)<0$ on $D-\{0\}$, with equality at zero. On the relative boundary $v\ge a$ and $U_A=\kappa e>0$. For $t=q_B$ direct product expansion gives
\[
 F_A=(1-t)[P_0-Nv^2-t(1-v)(Nv-g_A)]
       -[t+(1-t)v]t U_A .
\]
Take $Na>g_A$. At every boundary point $F_A(t,z)<0$ uniformly over $0\le t\le1$ by compactness. This verifies (1) for every completion of the leaves' rows. These conditions persist on a full-dimensional open set of core rows: the two compact strict conditions have a margin, and near $z=0$ the fixed negative leaf singleton slopes bound $F_A(0,z)$ above by a negative constant times $x+y$, uniformly over small changes in finite higher rewards.

## A completion excluding every sure opening

Take $N$ sufficiently large in addition to the previous bound. Whenever at least one core quits, give leaf $j$ the joining increment $3$ if $k$ waits and $-1$ if $k$ quits. Give $k$ the joining increment $-3$ if $j$ waits and $1$ if $j$ quits. Against either core subset these increments are obtained by setting the appropriate own joining receipt equal to the passive receipt plus this specified amount. Also prescribe the increments $-1$ for $j$ and $1$ for $k$ at the pair of leaves without any core quitting. These assignments preserve all singleton levels and comparisons.

If any core is sure, the leaves' best replies are the resulting two-person matching-pennies game with its unique Nash hazards $z_*=(3/4,3/4)$. At $z_*$ both $U_A,U_B<0$, so the other core strictly waits. The sure core $i$'s assigned native reward is $N v_*$ against the silent mate, while its refusal already earns the passive exit contribution
\[
 G_{ij}(3/16)+G_{ik}(3/16)+2N(9/16)>N(15/16)=Nv_*
\]
for all sufficiently large $N$. On the rival blank, immediate Quit on the next date guarantees at least zero centered since all of $i$'s finite joining receipts are nonnegative. This excludes the suggested sure core even against an arbitrary punishment tail.

If $j$ is sure, $k$ strictly joins regardless of both core actions, and $j$ strictly prefers withdrawing against sure $k$. If $k$ is sure, $j$ strictly waits. At outsider hazards $(0,1)$, $A$ strictly joins whether or not $B$ quits: alone its joining receipt is $N>G_{Ak}$, and with the mate its increment is $U_A(0,1)>0$. Thus $A$ must be sure, already excluded. The comparisons exclude every sure owner. The strictness is stable under small perturbations: on a sequence with a sure core, the leaves' Nash probabilities would converge to $z_*$; the next-date refusal guarantee is still at least zero natively because the core's nonempty participating receipts are all strictly positive. The remaining cases use finitely many strict pure comparisons. This gives an open no-sure family for the same two-row existence theorem.

A sole leaf cannot be the stationary root in this family. Against only one positive leaf with hazard $p$, the quiet $A$ residual is $pG_{A\ell}-Np^2<0$. A sole core would put $z=0$ and the first branch of the construction would require $A$ sure. Therefore the returned solution has at least two positive proper hazards and every owner has hazard below one. The original two-row global endpoint test fails for this designated pair in both orders: at $z_*$ each core prefers waiting over a full stationary solo volunteer stream in its comparison at mate hazard zero, since $P_0>Nv_*>Nv_*^2$. The selection of a sure volunteer cannot solve any of the displayed no-sure tables. This gives an actual return on original data outside those named sure and global endpoint cases. It leaves the complete class and the case where every qualifying boundary passes through a positive $F_A$ open.
