# Three small clocks in the routed opposition game

Ordinary mathematics pending review. For every hard W2 singleton matrix in the physical coordinates of [the triple construction](ASTRA_DRIFT__RECURRENT_TRIPLE_PAYOFFS_AND_THE_LARGE_PREMIUM_BOUNDARY.md), an open cone of large passive pair rewards admits a stationary original uniform-equilibrium payoff. This includes completions exhibiting all the one-stage Nash path failures in [the routed opposition construction](ASTRA_PUNISHMENT__A_UNIQUE_COLLISION_THEN_A_BLANK_ONLY_CONTINUATION.md). The cone restricts the directions of the passive prices. Arbitrary completion remains open.

Center each nonempty reward by its owner's singleton level. Fix the active triple S={0,1,3}. Its principal singleton matrix has nonzero determinant since the leaf-2 diagonal entry of the inverse is strictly positive and the whole matrix is invertible. Write G for the centered singleton matrix. Introduce a scale K tending to infinity. Passive rewards against rival pairs are K times fixed slopes C plus bounded remainders. Passive rewards against a rival triple are O(K). Participating pair rewards are bounded and participating rewards on triples and the grand coalition are O(K). Constants in these bounds may depend on the family. Own singleton levels can be arbitrary, because there will be certain eventual absorption against any unilateral replacement.

Use independent stationary odds x_j/K for j in S and zero for owner 2. Given a player i write N_i for its unconditional passive reward contribution on a nonblank rival date, H_i for the rival blank probability, and Q_i for the expected reward from quitting now. Define D_i=N_i-(1-H_i)Q_i. If all three active D_i vanish and D_2 is positive, waiting or quitting is optimal as prescribed. Indeed for movers the expected wait return with continuation Q_i equals Q_i. For the quiet owner the return of always waiting is N_i/(1-H_i)>Q_i. Every unilateral behavioral replacement faces geometric rival absorption, so iterating the one-step inequalities controls all deviations. The geometric tail also gives convergence to these payoffs uniformly across unilateral replacements for long finite Cesàro horizons. The semantic endpoint inspected was `quittingGame_isUniformEquilibriumPayoff_of_terminalNash_tendsto` in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean). No Lean compilation was run.

For i in S with remaining movers j,k, the scaled expressions K D_i converge in C1 on compact positive x-boxes to
$$
G_{ij}x_j+G_{ik}x_k+C_i(jk)x_jx_k.
$$
Indeed K N_i has this limit by independent odds expansion. Q_i and 1-H_i are each O(1/K) in C1, since a participating reward of order K needs two rival exits. The same expansion for the quiet owner gives
$$
K D_2\longrightarrow \sum_{j\in S}G_{2j}x_j+
\sum_{j<k\in S} C_2(jk)x_jx_k .
$$
A passive reward of order K against all three rivals contributes O(1/K) even to this scaled expression.

Divide each active limit by x_jx_k and set u_j=1/x_j. The resulting linear system is
$$
G_{ij}u_k+G_{ik}u_j=-C_i(jk).
$$
Its determinant equals the principal determinant above, since exchanging the two off-diagonal entries independently in every row interchanges the two terms of the three-by-three zero-diagonal determinant. Thus any positive solution whose quiet limit is strictly positive is regular. The three exact contact equations have a nearby positive solution for every sufficiently large K by stability of a nonsingular zero under C1 perturbations. Quiet slack persists there.

These strict tests define a nonempty open set of slopes for every indicated singleton matrix. In the physical notation set x_3=1, take x_1>c/a, and then x_0>max(f/d,k x_1/j), with the last j the positive magnitude of G_30. Each active singleton sum is negative. Set its pair slope to the opposite sum divided by x_jx_k. All three slopes are strictly positive. Choose the quiet owner's three slopes sufficiently positive to make its test strict. All unused pair slopes may also be strictly positive.

In particular use routed opposition differences exactly as in the linked construction, choosing every passive higher reward equal to K times a fixed strictly positive slope and every participating payoff on a nonempty rival exit equal to its passive reward plus the routed difference. These rewards satisfy the scale bounds. The designated annotation still has unique fully mixed Nash, no annotation has a sure Nash owner, and the fully mixed image still has only blank Nash for large K. For the last assertion each component of that image grows between positive constant multiples of K, since every owner faces a positive probability of two rival exits. These two-sided bounds suffice in the linked compactness argument. The original UE above therefore applies even when these three failures hold simultaneously for this same completion.

The slope criterion can be checked on the equal-slope ray by solving the displayed linear system and testing its quiet inequality. Coverage of every W2 magnitude on that ray or all other rays has not been established. A remaining question is whether a second choice of active face or a periodic equilibrium covers the directions failing the tests.

## No choice of omitted owner covers all strictly positive slopes

For each triple S, let M denote its active reciprocal matrix. The diagonal cofactor at owner i is minus the product of the two off-diagonal entries in column i of the original singleton submatrix: if the other owners are j,k, then M_jk=G_ji and M_kj=G_ki. Each triple has column products of both signs. Columns 0 and 1 witness this for 012 and 013, columns 0 and 3 for 023, and columns 1 and 3 for 123. If M is invertible, the diagonal of minus its inverse consequently has both signs. Make the positive slope in the coordinate of a negative diagonal sufficiently large with the other two fixed positive. Its unique solution has a strictly negative coordinate. For singular M, choose a positive slope vector outside its proper linear image. Either failure persists on an open slope neighborhood.

The three active slopes for each S are precisely the entries C_i(S minus i) for i in S, disjoint across the four triples. Hence an open set of strictly positive slopes excludes simultaneous proper contacts on every three-owner face at positive finite scaled odds, even before any quiet check. For two movers, the corresponding leading expression is the single nonzero G_ij x_j, also excluding such contacts. This leaves four positive clocks, other relative scales, and time-dependent strategies. In particular it does not exclude stationary equilibria of the original games.
