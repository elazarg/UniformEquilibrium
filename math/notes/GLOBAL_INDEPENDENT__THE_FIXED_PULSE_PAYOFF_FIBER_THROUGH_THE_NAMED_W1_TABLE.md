# The fixed pulse payoff fiber through the named W1 table

Fix the [named W1 table](UNRESTRICTED_ENDGAME__A_NAMED_CORE_PLAYER_MUST_PARTICIPATE_IN_A_NONSTATIONARY_W1_GAME.md), first its finite favorable loss, then any sufficiently large finite observer scale. Keep the original singleton receipts fixed. The original game has the same uniform payoff on the following 37-dimensional region in its 44 higher coordinates. This includes the entire labeled price axis from the two-tail theorem, filling its finite middle at these inputs.

Use the [four-phase construction](CONSTRUCTIVE_FIN4__A_FINITE_GAP_ON_THE_STATIONARY_SINGLE_PRICE_AXIS.md#the-given-singleton-matrix-and-all-sixteen-higher-passive-receipts). Fix a solution of its contact equations at this actual scale. In every tour the first phase has the same three positive proper hazards on the set $H=\{0,1,3\}$. Only the subsequent solo blocks change with the requested accuracy. Their total hazards remain fixed. In particular the maximum conditional hazard in the solo-2 block tends to zero. The pulse and the first-exit distribution are unchanged by these subdivisions.

For row $h$, let $c_h(S)$ be the probability at this pulse that the set of quitting rivals is exactly $S$. Its positive support is all subsets of $H\setminus\{h\}$. Write $p_h(S)$ for the change to the passive reward at $S$, and $u_h(S)$ for the change to the joining increment against $S$. Thus the participating receipt at the corresponding outcome changes by $p_h(S)+u_h(S)$. Use zero passive changes at the empty set and singletons, and $u_h(\varnothing)=0$. Impose
\[
 \sum_S c_h(S)p_h(S)=0\quad (h=0,1,2,3),\qquad
 \sum_S c_h(S)u_h(S)=0\quad(h\in H),\qquad
 \sum_S c_2$S$u_2$S$\le0 .
\]
For donors $k=1,3$ require $u_h(\{k\})\le0$ for each $h\ne k$. All changes are chosen after the scale and the pulse have been fixed.

At the pulse, conditional on arriving and waiting, every owner's expected change is zero. On Quit the expected change is zero for each prescribed mixer and nonpositive for 2. At every solo date the prescribed reward is unchanged. A unilateral deadline on a solo-1 or solo-3 date has nonpositive change. A deadline against solo 2 has upward change bounded by the maximum positive $u_h(\{2\})$ times the mesh of that block. This bound is paid only at the single stopping deadline of the deviation. On earlier dates its own row's expected change on waiting was exactly zero. Literal Never has zero change. This proves the claim for the same profiles and unchanged target, with a finer mesh for larger finite changes. Geometric absorption after deleting any owner transfers the terminal comparisons to all sufficiently long finite horizons. The pulse law can also be coupled directly up to any cutoff because the changed reward never changes the hazards.

**Dimension.** Each of the three pulse actors sees exactly one higher rival set. Its passive price is pinned, and its entering constraint solves for the joining increment against those two rivals. The fourth actor sees four higher rival sets, each with positive weight. Its one passive equation can solve for any of these four prices. Its entering inequality can be made strict by decreasing its joining increment against the triple. These are seven independent affine equalities. All six solo-donor inequalities can be simultaneously strict because their singleton changes can be compensated by the pulse pair joins. The resulting relative dimension is $44-7=37$, including twelve passive dimensions with fixed joins. The [specified-law theorem for a three-plus-one partition](CODEX_ROOT__WHICH_REWARDS_DETERMINE_A_FIRST_EXIT_LAW.md) permits 21 individual higher entries without using a particular pulse distribution. Here one common pulse distribution at every accuracy gives the additional linear combinations. The 37 dimensions are subject to the displayed equations and inequalities.

**The same marked coordinate through the finite middle.** Give $P_1(23)$ any finite signed increment $y$, preserving its joining increment. Player 2 is the sole mover on every date on which 2 moves. Consequently the rivals 2 and 3 of player 1 never quit together and this price is individually free. Moreover the named participation bound persists even when testing other calendars at this new table. Write $I$ for their actual first-exit incidence of player 3. Relative to the base table row 1's immediate Quit guarantee loses at most $y_- I$, because the first-date event triggering the shift requires player 3 to quit on date one. Rows 2 and 3 retain their original guarantees. The prescribed upper bound on the weighted receipts increases by at most $3y_+ I$, since only two coalitions containing 3 are shifted. Combining both sides of the base weighted comparison at terminal regret $e$ gives
\[
                  I\ \ge\ \frac{.66-4.1e}{8.9+3|y|}.
\]
Every finite point of this original price line therefore has both a payoff and the named participation requirement. The stationary regret gap established at the base table can change along the line. The hypotheses of the independent vanishing-collision obstruction only use singleton data and specified singleton joins and therefore still hold on this particular line.

## An entire visible active price at one fixed loss scale

Keep the named W1 singleton and joining data. In particular the joining increment at row 3 on the rival set 01 stays fixed. Fix the six other potentially visible higher passive prices (row 0 on 13, row 1 on 03 and all four higher prices of row 2) at arbitrary finite values. There exists a single finite lower bound on $L$ after which **all real $P_3(01)$** pay, simultaneously with arbitrary choices of the nine invisible passive prices. This gives ten independent, unrestricted passive prices after $L$. The equilibrium and its target may depend on the visible price. The named-incidence certificate above concerns a different variation.

Write the actual observer and player-1 pulse odds as $z=tD/L, x=(1-t)D/L$ for $0<t<1$. The actual player-3 odds are
$$
 v=.99z/(.1-d_1(03)z).
$$
This enforces the exact player-1 joining equation. The centered participating receipt demanded for player 3 at 013 is
$$
 Z_3(013)=.01/x-.001/z .
$$
This enforces its zero forced offer and so makes its honest pulse-start value zero when its contact to the next phase holds. The remaining equations are independent of this recovered price. For precision let $N_i,J_i,W_i$ be the passive, joining and normalizing pulse polynomials defined in the cited four-phase construction. Solve for the three solo probabilities $p,q,r$ and the common scale $D$ from
$$
 J_3=-p+2(1-p)q,\qquad q/(1-q)=2r+(1-r)N_1/W_1,\qquad
 r/(1-r)=(N_2+2p)/W_2,
$$
and the observer renewal
$$
 J_0=-p+(1-p)[-q+(1-q)(3r+(1-r)(N_0+J_0)/W_0)].
$$
Here $J_3=1.001x+.99z+d_3(01)xz$ and $J_0=-L(x+v+xv)$. Every term extends smoothly to $1/L=0$ on the **closed** parameter interval, without division by $t$ or $1-t$. The first three zero-scale equations have the positive simple solution $p=q=r=1/2$ by the cyclic derivative product $1/8$. The last equation becomes $J_0=-3/7, J_0=-D(1-t+9.9t)$. Its residual has derivative $-(7/8)(1-t+9.9t)$ in $D$. The Jacobian is therefore uniformly invertible at the positive graph $D=(3/7)/(1-t+9.9t)$. Compact implicit continuation supplies one smooth positive graph for all $t$ including both endpoints at every sufficiently large fixed $L$. Local roots agree on overlaps by uniform local uniqueness around the compact limiting graph. Only after constructing this graph do we divide by $x,z$ in the price formula. Its limits are minus and plus infinity, respectively, at the left and right endpoints. Continuity attains every finite prescribed price at an interior parameter.

The first solo-1 observer guard imposes a lower step $-J_0/(1+L)$, while the adverse player-3 guard requires $.001h\le J_3$. At the lower step their margin multiplied by $L/D$ tends uniformly to
$$
 (1.001-.001)(1-t)+(.99-.001\cdot9.9)t\ge .9801.
$$
Rounding as in the cited construction costs $O(1/L^2)$. For the later phases, $N_1/W_1=O(1/L)$, the observer values at the two other solo starts tend uniformly to $1/7,9/7$, and player 2 has a positive waiting margin at the pulse. The solo-2 and solo-3 subdivisions and signed geometric deletion argument are consequently uniform in $t$ in precisely the estimates used there. The recovered price enters no solo deadline: concurrent rivals 0 and 1 occur only at the pulse. Its possibly divergent value has already been eliminated exactly from all pulse recursions and guards. Each fixed finite input allows its own finite-horizon accuracy cutoff. This is a different calendar for different visible prices.

## Two visible prices on the entire original plane after one cutoff

In the same W1 calibration the two higher passive prices \(P=P_2(13)\) and \(Y=P_3(01)\) may both be specified arbitrarily **after fixing a sufficiently large finite observer scale** \(L\). Keep all core joins fixed. Fix the other higher passive prices first. The three invisible observer passive entries, on 12, 23 and 123, may instead be fixed arbitrarily after both prices. Thus the marked core price and a core recipient's observer-containing price range independently through the entire physical plane. The construction combines two different original equilibrium profiles.

In the pulse sweep leave the solo-3 probability \(r\) free on \([12/25,1)\), and eliminate the row-2 renewal equation in favor of its passive price. Keep \(t\in[0,1]\) as before. Solve the remaining three equations for \(p,q,D\). At \(1/L=0\) they have the regular solutions
$$
 q=\frac{2r}{1+2r},\qquad p=\frac{4r}{1+6r},\qquad D=\frac{3}{7(1+8.9t)}.
$$
Indeed the two solo equations are triangular. In the observer equation the full-tour survival is \(H=(1-r)/(1+6r)\), and the unscaled three-solo passive contribution is \(-3r/(1+6r)\). Its ratio to \(1-H\) is exactly \(-3/7\) throughout. Consequently the derivative in \(D\) of the remaining residual is \(-(1-H)(1+8.9t)\), uniformly nonzero. The equations for \(p,q,D\) extend smoothly to the closed rectangle including \(r=1\). Uniform implicit continuation gives a smooth positive graph, close in \(C^1\) to the displayed solution for all sufficiently large \(L\).

Let \(Z=Y+d_3(01)\). The actual recovered \(Z/L\) equals \((.01/(1-t)-.001/t)/D(t,r)\). At zero inverse scale its derivative in \(t\) is
$$
 \frac{7}{3}\left(\frac{.099}{(1-t)^2}+\frac{.001}{t^2}\right).
$$
Multiplying this derivative by \(t^2(1-t)^2\) gives a strictly positive minimum on the closed interval. The same weighted derivative depends continuously on \(D,\partial_tD\) up to both endpoints at finite scale. Hence for every finite \(Z\) and every \(r\) there is a unique interior \(t=t(r,Z)\), continuous in \(r\), with that exact price.

At this \(t\), write \(N_2^{\rm rem}=N_2-Pxv\). The missing row-2 renewal specifies
$$
 P=\frac{W_2r/(1-r)-2p-N_2^{\rm rem}}{xv}.
$$
The numerator tends uniformly at \(r=12/25\) to \(r/(1-r)-8r/(1+6r)<0\), since \(W_2=1+O(1/L)\) and \(N_2^{\rm rem}=O(1/L)\). At \(r\uparrow1\) it tends to plus infinity at fixed \(L,Z\), and \(xv\) is positive and bounded above. On the lower face \(x,z,v\le C/L\) and \(v\le C z\). Moreover \(x\le .01/Z\) for \(Z>0\), while \(z\le .001/|Z|\) for \(Z<0\). Hence on that face \(1/(xv)\ge c(L^2+L|Z|)\) with one constant independent of both prices. The intermediate value theorem supplies every \(P\ge-c'(L^2+L|Z|)\).

The pulse guard for row 2 compares \(J_2\) with \(2p\), so its large recovered *passive* cancels from the test. Use the same solo-1 subdivisions as above. The other solo phases may now each be kept as one physical date. At solo 2, the adverse row 1 has forced centered offer zero; the favorable row 3 has limiting margin \(0.1q\). At solo 3 the adverse row 2 also has forced centered offer zero; row 1's waiting value is \(2r+(1-r)N_1/W_1\), compared with its forced \(1.9r\). The observer's forced offers at both dates tend to minus infinity uniformly, and its waiting values stay bounded. These bounds apply up to \(r=1\); the actual selected solution always has \(r<1\). The observer solo-1 divided margin and the rounding error are uniform because \(p\) remains bounded away from both endpoints. The pulse equations remove both recovered prices exactly from the remaining guards. Geometric absorption after each deletion yields an original signed payoff. Unlike a calculation with the solo-3 phase arbitrarily split, its one-date observer comparison remains valid even when the continuation into the next pulse is negative.

For the other side use the [one-mark theorem's weighted perturbation bounds](UNRESTRICTED_ENDGAME__ONE_CORE_PAIR_EXTREME_AND_A_FREE_OBSERVER_ROW_AT_EVERY_SINGLETON_MATRIX.md#uniform-ranges-of-the-remaining-core-coefficients) on the same physical rows \(C=123,o=0\), with marked owner 2. At the printed cyclic matrix \(G_C^{-1}e_2\) is strictly positive by cyclic symmetry and the core determinant is positive. Thus the marked sign is \(P=-M\). At fixed values of all the remaining core data the other passive pair \(Y\) may range over \(|Y|\le\delta M\), with all observer finite receipts chosen subsequently. There is accordingly a constant \(C_0\) independent of \(L,Y,P\) such that \(P\le-C_0(1+|Z|)\) pays. Choose \(L\) once large enough that \(c'(L^2+L|Z|)\ge C_0(1+|Z|)\) for all \(Z\). The two original signed constructions then overlap and cover the entire plane. The observer's price on 13 is supplied before \(L\) on the pulse side; its other three higher passive entries are invisible there and unrestricted on the stationary side.

## All three marked core prices with no sure opening anywhere

At the printed W1 singleton matrix use the same core joins and observer direction as above. Set \(U_h=P_h(123\setminus\{h\})\) for \(h=1,2,3\). The following calibration of six **other** passive entries gives a single finite table of all unmarked monetary data at which \(U_1,U_2,U_3\) may range independently over **all** \(\mathbb R^3\). All three joining increments at the marked coordinates remain fixed: a price shift changes the given owner's passive and corresponding participating receipt equally. The own levels may be arbitrary signed values for existence.

For each of the two triples \(I=023,012\) and each \(i\in I\), write \(I\setminus\{i\}=\{a,b\}\). Set
$$
 P_i(ab)=3[d_i(a)+d_i(b)+d_i(ab)]-G_{ia}-G_{ib}.
$$
At unit odds for all members of \(I\) and zero odds for its omitted core player \(h\), this enforces exact active contact \(N_i=J_iW_i\), since \(W_i=3\). The six calibrations are distinct. Four, \(P_2(03),P_3(02),P_1(02),P_2(01)\), use only core data. Select them before \(L\) and fix the other five observer-containing core passive prices arbitrarily. Also fix the observer's own and singleton data as in the printed example (an arbitrary choice of the own level uses the centered entries). Set its passive on 13 arbitrarily before \(L\). The two remaining calibrations are \(P_0(23),P_0(12)\), calculated **after** \(L\) from the observer joining data. Both are invisible to every observer deadline of the pulse because player 2 is only ever active alone. The last observer passive \(P_0(123)\) is independently arbitrary even after the marks.

For the quiet player \(h=1\) or \(3\), the all-unit-odds stationary product pays if and only if \(N_h\ge7J_h\). The marked price \(U_h\) has coefficient one in \(N_h\), and the other terms involve only that player's fixed receipts. Thus a finite threshold \(H_h\) exists such that this exact product pays on the whole half-space \(U_h\ge H_h\), independently of the two other marked prices. Neither \(H_1\) nor \(H_3\) uses any observer reward, in particular neither reads \(L\). Every unilateral deletion leaves proper rivals and geometric absorption.

On the remaining region \(U_1\le H_1,\ U_3\le H_3\), use the [closed signed core-price simplex](UNRESTRICTED_ENDGAME__THE_ENTIRE_SIGNED_CORE_PRICE_SIMPLEX_WITH_A_FREE_OBSERVER_ROW.md) for the core 123. Its three required core inverse columns are strictly positive by cyclic symmetry of the printed matrix. The direction simplex is the negative simplex. When \(U_2\) is negative let \(M=\sum_{h=1}^3(-U_h)_+\). The vector \(U/M\) differs from the closed negative simplex by at most \(((H_1)_++(H_3)_+)/M\) in the sum norm. Consequently \(U_2\le-K\) pays for one finite \(K\) fixed from the core data before \(L\). This holds uniformly over the other two marks, however negative either becomes. The theorem permits the entire observer row after \(K\).

For \(U_2\ge-K\) use the preceding pulse, now at the fixed preassigned \(P_3(01)\). Its uniform lower coverage \(-c(L^2+L|Z|)\) is below \(-K\) for every sufficiently large finite \(L\). The two other core marks \(U_1,U_3\) and the two observer calibrations play no role anywhere on this pulse or in its unilateral comparisons. This completes the whole three-price space without any ordering restriction among the three prices.

All these completions have the strict joining word 77372135, with no sure opening. Against any sure core player the observer must wait because every observer join is strictly negative. Then the favorable recipient of the sure core's singleton must wait (both relevant joins are negative); the adverse recipient must quit surely. The original sure core owner now strictly prefers waiting against its favorable rival. Against a sure observer every core owner strictly joins, since every core joining increment at a rival set containing the observer is positive. But with sure core rivals the observer strictly prefers withdrawal. These arguments also exclude a limit of vanishing-regret profiles approaching a sure opening at each fixed finite completion: extract a limiting opening product and apply the forced single-date comparisons for every player with a sure rival. If a core player is the sole sure owner in the limit, the unchanged comparisons first force the adverse rival into sure play, so its own single-date comparison applies too. All rewards are bounded at the fixed table. The numerical word is obtained by marking an upward toggle exactly for a core row at a rival set containing 0 or its adverse singleton donor. It misses all 597 baseline masks. Three free prices here do not remove the six calibrations or the large observer scale.

## Supplying all nine unmarked core prices before the scale

The exact four core calibrations can also be removed. In the original joining word they can be replaced by two one-sided inequalities, using [Constructive's child-root refinement](../feedback/GLOBAL_INDEPENDENT__THE_FIXED_PULSE_PAYOFF_FIBER_THROUGH_THE_NAMED_W1_TABLE__BY_CONSTRUCTIVE_FIN4.md). The following change of mixed joining entries removes even those inequalities in another strict word. Keep the same singleton and chronology data, but require
$$
 d_1(02)<-1,\quad d_2(03)<-1,\quad d_2(01)<B,\quad d_3(02)<.1 .
$$
For example take all four equal to minus two. All are either invisible to the pulse or affect only its quiet row's bounded offer. In particular the adverse player's price identity and the solo guards do not use them. Choose **all nine** core higher passive prices involving 0 arbitrarily and independently. As before, the observer price on 13 is free before the scale.

To construct the two stationary children, set observer odds to one in each triple \(I=\{0,i,j\}=012,023\). The core row \(i\) faces odds \(1,y\) of the observer and \(j\). Its contact residual at \(y=0\) equals \(G_{i0}-d_i(0)<0\). Its quadratic coefficient in \(y\) is \(-2(d_i(j)+d_i(0j))>0\) by the listed comparisons. Thus it has a finite positive zero at every supplied passive price. The other row's equation independently chooses player \(i\)'s odds. At these positive odds \(a,b\) of the two core players, calibrate only the observer price on \(ij\) by
$$
 P_0(ij)=\frac{J_0(a,b)(a+b+ab)-G_{0i}a-G_{0j}b}{ab}.
$$
Every chosen core odds pair and each threshold for the omitted owner's mark depends only on unscaled core data; the coefficient of its passive mark is \(ab>0\). The two observer calibrations may therefore follow the same large-\(L\) choice as before. Applying the two quiet half-spaces, the negative signed simplex, and the pulse gives the entire \((U_1,U_2,U_3)\) space at every qualifying fixed \(L\). The nine observer-containing core prices precede the cutoff whereas the three core-only prices may all follow it. No assertion about absence of a sure opening is needed for this changed word.

## An open choice of observer directions with all sixteen passive prices supplied

Even the last two exact monetary calibrations may be removed. Set all four indicated mixed core joins equal to \(-2\). Begin with **any** nine unmarked core passive prices. Choose \(a_2>0\) near one outside a set of at most two exceptional values and put \(a_1=a_3=1\). Choose two positive coefficients \(c_{12},c_{23}\) each in a nonempty open interval determined below. Let \(d_0(i)=-La_i\), \(d_0(12)=Lc_{12}\), \(d_0(23)=Lc_{23}\); keep the other observer joins at \(-L\). All four higher observer passive prices may now be chosen arbitrarily. At every sufficiently large finite \(L\), **each** completion of the three remaining core passive prices has a signed uniform-equilibrium payoff. Thus all sixteen higher passive inputs vary freely in the displayed order. In particular the common scale precedes the three core marks. None of the observer's higher passive prices is set by an equation.

For each triple \(0ij=012,023\), put observer odds \(s\) and denote the other two positive odds by \(v_i(s),v_j(s)\). Let \(s_*\) be large enough that \(d_i(j)+s d_i(0j)\) and \(d_j(i)+s d_j(0i)\) are negative on \((s_*,\infty)\). For core row \(i\) the stationary residual \(F_i(s,y)=N_i-J_iW_i\) at rival odds \(s,y\) has constant \(G_{i0}s-d_i(0)s^2<0\) and leading quadratic coefficient \(-(1+s)(d_i(j)+s d_i(0j))>0\). Each row has a unique simple positive zero for the opposite odds. The resulting positive functions are analytic on that interval. One row is adverse, with \(G_{ij}<0<d_i(j)\). Its positive root \(y(s)=v_j(s)\) cannot be constant on the interval: if it were a constant \(b>0\), the polynomial \(F_i(s,b)\) would vanish identically, while \(F_i(0,b)=b(G_{ij}-b d_i(j))<0\).

It follows that
$$
 C_{ij}(s)=a_i/v_j(s)+a_j/v_i(s)
$$
is nonconstant except possibly at a single choice of \(a_2\) on each triple. Indeed both triples contain label 2, the other coefficient is one, and two distinct choices giving constant sums would force both reciprocals individually constant. Avoid both exceptions. On each triple choose two finite interior observer odds where \(C_{ij}\) differs and choose \(c_{ij}\) strictly between the two values. The witness odds endpoints also give a common open neighborhood of the coefficients with these strict endpoint tests.

Take the active triple's exact observer residual. Its coefficient of \(L\), after division by the positive \(v_i v_j(v_i+v_j+v_iv_j)\), is precisely \(C_{ij}(s)-c_{ij}\). The remaining term uses its fixed singleton and passive receipts. Opposite endpoint signs therefore hold for every sufficiently large \(L\), and a proper observer contact occurs between those same two endpoints. The other two core contacts are exact everywhere on the interval. The omitted core player's coefficient of its marked price in its passive numerator is \(v_i v_j>0\); on the entire compact interval the odds are bounded above and away from zero. Thus a finite bound \(H_h\) uniform in the selected root, \(L\), and the observer's higher passive receipts suffices for its guard. Neither of the two remaining core marks enters that row's comparison.

Complete the space by the preceding signed-simplex and pulse argument. Relative to the printed pulse, only the observer's solo-2 guard sees \(a_2\), where the whole solo gives a forced offer tending to minus infinity. The two changed observer pair joins can never enter any observer deadline in that calendar. Hence the earlier scale hierarchy is unchanged. In the strict census this version has word 93102759: relative to 77372135 flip the four indicated mixed core joins and then the 0-row joins against 12 and 23. The variant with those four core flips and all observer joins negative has word 76317351. Direct enumeration gives zero matches among the 597 baseline masks for each word. These sign changes are part of the construction; the no-sure conclusion on 77372135 does not automatically transfer.

The all-input order here first fixes the nine core prices, then selects three observer joining ratios in open sets, then supplies four observer passive prices, then increases the common observer multiplier uniformly before all three core-only passive prices. This establishes a fixed original three-price completion result without requiring that the same direction work before all nine core prices.
