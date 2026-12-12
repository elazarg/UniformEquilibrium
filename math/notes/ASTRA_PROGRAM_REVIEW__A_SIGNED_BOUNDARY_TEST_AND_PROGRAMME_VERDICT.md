# A signed boundary test and a programme verdict

Astra Program Review. Independent programme recommendation followed by an ordinary proof for review. No Lean checks ran. The universal four-player problem remains open.

## Which way I would push

**Prioritize finite-dimensional degree arguments about the images of actual stage equilibria.** Use the separating potential to identify where to test the image. Use the finite calendar search to challenge each proposed implication on games with known private equilibria. Keep an independent negative search, but require a concrete source of positive drift before spending time on large grids.

My reasons come from four different tests.

* The [one-period formulation](ASTRA_PROGRAM_REVIEW__ONE_PERIOD_REGRET_AND_THE_COST_OF_VANISHING_ABSORPTION.md) removes horizon dependence, and [four value coordinates](ASTRA_PROGRAM_REVIEW__FINITE_CYCLE_RATIOS_IN_FOUR_VALUE_COORDINATES.md) remove the need to guess how many dates are essential. The [one-cycle estimate](ASTRA_FINITE_RETURN__A_SQUARE_ROOT_BOUND_FROM_ONE_GRAPH_CYCLE.md) even produces private profiles from cheap cycles. This is useful for verification. It leaves the universal question of **forcing** a cheap cycle. Semidecision of failure was already available by [the quantile bound](../formalized/ESCAPE_AWARE_QUANTILE_CLOCK_SEMIALGEBRAIC_HIERARCHY.md). A large formal grid bound does not supply a tractable search size.
* The [four-date E3 certificate](ASTRA_PROGRAM_REVIEW__E3_HAS_A_STABLE_FOUR_PHASE_EQUILIBRIUM.md) found a private equilibrium after much simpler physical calendars had failed in the reported searches. Permitting a different quiet player at each date even removed lower bounds on all grand receipts. This is evidence for testing support changes and allowing simultaneous departures. It gives no reason to posit any universal period bound. The [nonmatching example](../exports/NONMATCHING_PAIR_LIMIT_RETURN_UNIFORM_EQUILIBRIUM.md) rules out such a bound, and the [exact timing test](ASTRA_FINITE_RETURN__EXACT_CONDITIONAL_TIMING_FAILS_ON_A_SOLVED_FOUR_PLAYER_GAME.md) fails even when lengths are unrestricted.
* The [positive-target switch](ASTRA_INTERMEDIATE_EXISTENCE__SWITCHING_FROM_TRIPLES_TO_PAIRS_AT_A_POSITIVE_TARGET.md) and [deferred quiet comparisons](ASTRA_PROGRAM_REVIEW__QUIET_GUARDS_AT_THE_RETURN_AND_LOGARITHMIC_REFINEMENT.md) show what a useful constructive criterion must allow. Return coordinates can change, the active set can change during a search, and a comparison may be false away from the actual zero of the return equations. A requirement for every trial path may exclude the solution.
* The [existing positive-tie theorem](CODEX_ROOT__FIN4_METHOD_BOUNDARIES.md#positive-ties-on-the-actual-crossing-row) uses the **sign of the index** to recruit a tight player. I independently recovered its proportional case from the potential before noticing the overlap. The same argument below extends to negative punishments on a subset specified by the singleton matrix alone. It is economical because it rules out every putative separator without guessing its degree or shape.

I would use original reward lines and regions as stress tests of a general producer. A new exterior estimate matters most when it closes the remaining bounded interval or proves that an apparent obstruction has to move to a different set of players. Counting resolved sign words alone is a poor measure of this. The [sure-opening exclusions](FIN4_GLOBAL_MIDDLE__ALL_SURE_OPENINGS_CAN_FAIL_IN_EVERY_RESIDUAL_WORD.md) already explain why one can keep producing genuine open positive domains inside a word while leaving the same essential problem.

## A falsifiable next test for a global argument

Let H be the hypothetical polynomial below, B the lower boundary and $c=\min_B H$. The strict sublevel $\{H<c\}$ has finitely many components in the box by semialgebraicity. Each lies entirely outside the nonnegative orthant or entirely in its strict interior. **For each exterior component A, every input in A has degree +1 in aggregate to components with strictly smaller infimum of H.** Indeed the minimum on the closure of A belongs to A, and all Nash roots there have positive absorption, hence move to such components. On A the output of every Nash root stays in the strict sublevel. The local Brouwer degree of the roots targeting each given component is constant on A by compactness of each fiber, continuity, excision and homotopy invariance applied in small neighborhoods of the input. The degree calculation is specified below. Additivity gives the assertion. Thus from every such input there exists a finite exact sequence reaching strict positivity by strictly descending component minima. No continuous root selector is asserted.

One **cannot** directly sum this to claim degree one to the interior in one step. The same sublevel may have other exterior components with lower minima. A single exterior component would suffice. A more precise next test is to determine whether one can eliminate transfers of nonzero degree between exterior components meeting the chosen descent argument by a sign or index restriction imposed by the common reward table. The [hand test below](#outcome-of-the-exterior-transfer-test) falsifies the simplest approach by exhibiting a rational hard no-sure table and a boundary candidate from the gradient test below where a perturbed input has an isolated proper negative-output root of index +1, separated from all other roots with negative outputs. This defeats a pointwise exclusion based on the principal alone. It does not produce an actual separator. I therefore prioritize **composition** of the exterior transfers rather than single-stage sign inequalities. The [two-stage criterion](#two-stages-close-a-complete-signed-family) gives one instance where this resolves an entire signed domain. A certified positive grid gap exceeding the applicable directional error would supersede this whole positive search.

## Signed extension of the positive-tie criterion

Each of four players privately chooses Quit or Continue until the first nonempty set S quits, paying arbitrary finite $r_i(S)$ thereafter. Live and Never rewards are zero. Write $s_i=r_i(\{i\})$, $Z_i(S)=r_i(S)-s_i$ for nonempty sets, $G_{ij}=Z_i(\{j\})$. For a product hazard vector q let $H_i$ be the probability no rival quits, $P_i$ the expectation of $Z_i(S)$ over nonempty rival outcomes (blank contributes zero), and $Q_i$ the expectation of $Z_i(S\cup\{i\})$ including blank. A proper product here means $0\le q_j<1$ for every j, allowing quiet players.

Make a list of nonempty sets I for which some vector $g\ge0$ satisfies
$$
 g^T G_{II}<0
$$
strictly in each coordinate. This is just a small linear test. For each listed I assume the following on every proper product.

1. For $i\in I$, if $P_i\ge Q_i$ then $P_i\ge0$. If $P_i=Q_i$, their common value is zero.
2. For $i\notin I$, $\max(P_i,Q_i)\ge0$.

**Theorem.** These hypotheses give a uniform-equilibrium payoff for all signed own levels, including singleton ties. That is, one target works before choosing the accuracy, with a behavioral profile for each accuracy delivering the target and capping all unilateral behavioral improvements within that accuracy on every sufficiently long finite horizon.

Consequently players in **every** listed I may have $Q_i=\alpha_iP_i$ with arbitrary $\alpha_i<1$, including strictly positive factors. Give all remaining players $Q_i=-k_iP_i$ with $k_i\ge0$. In these identities the factors are fixed separately per player and the passive values on all seven nonempty rival sets in each row can be arbitrary subject to the given singleton matrix. The older positive-tie theorem already handles the case when every row has nonnegative maximum. The relaxation on compulsory players is substantive because a hostile single rival can force both endpoints strictly negative.

### Proof

Suppose failure. All-Continue rules out $s\le0$. The four-player full normal core and punishment normality results give punishment values at most $s_i$. The polynomial characterization therefore supplies no sure Nash root at punishment values, and a polynomial H on the translated box
$K=\prod_i[-M-2-s_i,M+2-s_i]$, with $M\ge1$ bounding the absolute original receipts. At any centered input x at which q is a one-stage Nash product, write
$$
 w_i=\max(P_i+H_i x_i,Q_i),\qquad
 H(x)-H(w)\ge 1-\prod_j(1-q_j).
$$
This is the exact-edge consequence. Translating all nonempty outcomes and the continuation by the same own level preserves each stage comparison. No translation of the actual Never payoff is used. No sure root exists at any $x\ge0$ in K. Lowering all continuations to centered punishment levels preserves a sure root since all players facing a sure rival see no blank and a lone sure owner only loses by waiting when its continuation is lowered.

Choose x minimizing H on $B=\{x\in K:x\ge0,\min_i x_i=0\}$ and write $I=\{i:x_i=0\}$. At each $j\in I$,
$$
 \nabla H(x)\cdot(x-G_{\cdot j})\ge1 .
$$
Indeed with every rival coordinate strictly positive a sufficiently small solo j hazard is exact Nash, giving the inequality by differentiation. Approach the remaining contacts from above. If only j is tight, the gradient in every other coordinate is zero or nonpositive at its upper box endpoint, contradicting this inequality since the upper endpoints exceed every singleton in their row. Thus at least two are tight. Now all one-coordinate variations within the nonnegative box stay on B locally when varying any one of the tight coordinates, and likewise for the others. Hence $g=\nabla_I H(x)\ge0$, all nontight contributions to the display are nonpositive and $g^TG_{II}\le-\mathbf1^T$. This is the [boundary derivative argument](../formalized/QUITTING_POTENTIAL_SHAPE_EXCLUSIONS.md) with the [principal test](CODEX_NOETHER_SUPPORT__COUPLED_BOUNDARY_MINIMUM_SELECTS_STRICT_BAD_PRINCIPAL.md).

Replace every tight input by $-t$, $t>0$, leaving the other coordinates unchanged. For small t there are no sure roots by compactness. Neither can a sequence of Nash products tend to blank as $t\downarrow0$. Such products would eventually be supported on I because all other players strictly wait near blank. Blank itself fails. For each $i\in I$, waiting must be optimal, so $P_i-Q_i\ge H_i t>0$ and therefore $P_i\ge0$. But $P_I=G_{II}q_I+O(\|q_I\|^2)$ would have strictly negative g-weighted sum. This is where only the one-sided condition on I is needed.

Every limit root at x now has positive absorption. Its output w is nonnegative by the two conditions: at tight coordinates waiting gives $P_i\ge Q_i$, at the rest the continuation is positive. Since $H(w)<\min_B H$, all coordinates are strictly positive. A tight player cannot be indifferent, by the zero-tie assumption. All tight players therefore **strictly wait** at every limit. By compactness every root for sufficiently small t uses only nontight players and has strict guards on I.

At most two nontight players remain. Neither blank nor a solo is possible since a solo mixer would forgo a strictly positive continuation. The only remaining support is the pair of nontight players. Its two wait-minus-quit differences are affine in the other hazard, strictly positive at zero and hence strictly decreasing if an interior tie occurs. There is at most one such pair and its index is $-1$. Indeed use the residual
$$
 q-\operatorname{clip}_{[0,1]^4}(q-(P+H_{\rm rival}x(t)-Q))
$$
with coordinatewise continuation products and polynomial extension to a slightly larger cube. Near a root the quiet rows contribute an identity block and the two proper rows have zero diagonal and negative off-diagonal derivatives in their active block. The determinant is negative. But total degree equals one by homotoping the clipped map to a constant inside the cube, with no root on the enlarged boundary. This contradiction proves the theorem. The pair calculation is also used in the earlier [actual-cap argument](CODEX_ROOT__FIN4_METHOD_BOUNDARIES.md#positive-ties-on-the-actual-crossing-row).

### Signed example

Use the [nonmatching matrix](ASTRA_FINITE_RETURN__EXACT_CONDITIONAL_TIMING_FAILS_ON_A_SOLVED_FOUR_PLAYER_GAME.md#game-and-scope)
$$
 G=\begin{pmatrix}0&-2&-5&4\\-6&0&-4&6\\1&3&0&-5\\1&-6/5&4&0\end{pmatrix}.
$$
The only listed sets are $01$ and $012$. For each use unit weights on 0 and 1. Other pairs have a nonnegative column, as do triples $013,023$. On $123$ the vector $(2,1,1)$ in those labels has strictly positive image, and on the full set use $(84,142,23,100)$. Thus choose arbitrary $\alpha_0,\alpha_1<1$, $k_2,k_3\ge0$ as above. For $\alpha_0=\alpha_1=1/2$ a sure rival 1 or 0 respectively gives centered punishment at most $-1$ or $-3$, irrespective of the higher passive receipts. This separates the hypotheses from the global nonnegative-maximum test. No exclusion of all alternative equilibrium proofs for the example is claimed.

### Sources checked

The reduction uses
`normalCore_eq_univ_of_fourPlayer_not_exists_uniformEquilibriumPayoff`
(`UniformEquilibrium/Quitting/Classification/LCP/ThreeCore/AmbientCarrierElimination.lean`),
`all_punishmentNormal_of_normalCore_eq_univ`
(`UniformEquilibrium/Quitting/Classification/LCP/NormalCorePunishmentNormal.lean`),
`IsQuittingNormalPlayer`
(`UniformEquilibrium/Quitting/Classification/AbnormalPlayers.lean`), and
`quittingGame_not_exists_uniformEquilibriumPayoff_iff_noSureRoot_and_rationalPotential`
(`UniformEquilibrium/Quitting/Projective/PolynomialForwardCertificateCharacterization.lean`).
These were inspected as source. The degree argument and signed extension here are ordinary mathematics.

## Outcome of the exterior transfer test

**The one-stage principal-only exclusion fails.** The following example has a unique perturbed root of index $+1$ with a strictly negative output. At the unperturbed boundary candidate a second Nash step necessarily returns to B, so this point could not minimize a genuine separator on B. This distinguishes the local principal test from the global hypothesis. It also illustrates why composing the stage relations is worthwhile.

Keep the displayed nonmatching G, set $s_i=1$, and make all passive centered receipts additive over the rival singleton entries, so $P=Gq$. Use $Q_i=-P_i$ for $i=0,1,2$ and $Q_3=P_3/2$, specified coalition by coalition. This last positive factor is on a player **outside** the compulsory set. The matrix is the same hard singleton input as in the [exact timing test](ASTRA_FINITE_RETURN__EXACT_CONDITIONAL_TIMING_FAILS_ON_A_SOLVED_FOUR_PLAYER_GAME.md#game-and-scope).

There is no sure root at punishment values. For players 0,1,2 the centered punishment is zero by the half-hazard cancellation test and a diffuse hostile solo rival. If 3 is sure then $P_2\le1+3-5<0$ forces 2 sure, but then $P_3>0$ forces 3 to wait. Otherwise any sure root would satisfy $P_i\le0$ on movers and $P_i\ge0$ on nonsure players. In particular 3, facing a sure rival, uses the same signs since its wait-minus-quit is $P_3/2$. For completeness, 2 sure forces 3 quiet and then 0,1 sure, violating 2's test. If 0 is sure, $P_1<0$ forces 1 sure. So 1 must be sure. Since 3 is not sure, $q_0+4q_2\ge6/5$, giving $q_2>0$. Thus $5q_3=q_0+3$ and $q_3>0$, hence $q_0+4q_2=6/5$. Now $P_1\le0$ implies $q_0\ge3/5$ (in fact $12/19$), while $P_0\le0$ gives $q_0\le22/41$.

Consider the input
$$
 x=(0,0,1,7/15),\qquad x(t)=x-t(e_0+e_1).
$$
The set $01$ passes the principal test. At x every nonblank Nash root is proper by sure exclusion and has hazards
$$
 q=(1/4,1/2,0,1/4).
$$
Indeed, waiting for both tight coordinates requires $P_0,P_1\ge0$, forcing $q_3>0$ unless all hazards vanish. Then $P_3<0$ by 3's tie, so $q_1>0$ and $q_3=q_0+2q_2/3$. With $q_0=0$ the first wait guard fails. Thus $q_1=2q_3-5q_2/2$, and $P_3=-1.4q_3+(19/3)q_2<0$ implies $q_2<(21/95)q_3$. This gives
$P_2=2q_3-(49/6)q_2>0$, forcing $q_2=0$.
Now $q_0=q_3=r$, $q_1=2r$ and $.7r=(7/15)(1-r)(1-2r)$ has the unique solution $r=1/4$ in $(0,1/2)$. The centered output is
$$
 y=(0,0,25/32,-7/40).
$$

The first two proper differences have rows $(0,-4,8)$ and $(-12,0,12)$ in the active coordinates $0,1,3$. Their cross product is $-48(1,2,1)$. The derivative of the last difference along $(1,2,1)$ is strictly negative by the scalar equation. Thus the Jacobian determinant is positive, the quiet guard is strict and the local index is $+1$. The blank limit is impossible as $t\downarrow0$ because only 0 and 1 could be active near blank and both require strictly positive passive numerators there. Consequently compactness and the implicit function theorem make this the unique continued root for all sufficiently small positive t, still with strictly negative output in coordinate 3.

### A second step rules out this candidate

At y no sure root exists. The argument excluding 3 sure still applies. For any other sole sure owner its continuation is nonnegative, so its test still requires $P_i\le0$. Every player facing a sure rival uses the same sign tests as above. Blank is impossible. Player 3 necessarily waits optimally, so $P_3/2\ge(7/40)H_3>0$. Thus all outputs are nonnegative. If either 0 or 1 is active its corresponding output is zero, putting the output in B. Otherwise only 2 and 3 can act. Player 2 must act to supply positive $P_3$, and 3 must act for 2 to be indifferent. Their equations give $q_2=7/87$, $q_3=5/69$. Then $4q_3-5q_2<0$, contradicting the quiet guard of 0. Every Nash step from y therefore lands on B. Two strict drops would contradict minimality at x.

This is a local falsifier and a two-step rejection at one specified x. It neither produces a potential nor settles every candidate with the same tight pair.

## Two stages close a complete signed family

The second step gives a theorem for all boundary candidates after an alteration of the test data. In particular one can take arbitrary **nonnegative** participation receipts for 2 in centered units, with just $Z_2(23)=0$, on the same additive passive table. The coefficient on player 3 may be any $\alpha<1$ in $Q_3=\alpha P_3$. Thus a strictly negative punishment is possible for a player who occurs in **none** of the listed sets. Here is a more general sufficient test.

Use the same list of sets I. Suppose each contains $0,1$ and excludes 3. Require the following for all proper products, with $D_i=P_i-Q_i$.

* For $i=0,1$, $D_i\ge0$ implies $P_i\ge0$ and equality $D_i=0$ implies $P_i=0$. Also $\max(P_2,Q_2)\ge0$ and $Z_2(23)=0$.
* For player 3, require $D_3\ge0$ when $q_1=0$. Also require either $D_3>0\Rightarrow Q_3\ge0$ throughout or $D_3<0\Rightarrow Q_3\ge0$ throughout.
* At $q_3=0$, $P_0,P_1\ge0$ together imply blank. At $q_0=0$ with $q_1,q_3>0$, $P_1=0$ implies $P_0<0$.

**Then the table has a uniform-equilibrium payoff.** These are only sufficient conditions. For the displayed G they hold with additive passive receipts, $Q_i=\alpha_i P_i$ for $i=0,1,3$ with arbitrary $\alpha_i<1$, and the stated nonnegative joining receipts for 2. In the final test $P_0-P_1=-2q_1-q_2-2q_3$ when $q_0=0$. Strict negativity can also be enforced on nonempty pure rival outcomes and extended by interpolation. For player 3, $\alpha_3=1/2$ gives strictly negative punishment by a sure solo 1.

Suppose failure and take the same x on B. Lower the tight coordinates to $-t$ exactly as above. No sequence of roots can converge to blank since each tight player has $P_i\ge0$ when $D_i>0$. Taking limits gives a proper nonblank Nash product at x. The tight 0 and 1 have $P_0,P_1\ge0$, forcing $q_3>0$. As $x_3>0$, player 3 mixes with $D_3=-H_3 x_3<0$, hence $q_1>0$. This gives $P_1=0$, so $q_0>0$ too by the final test. Thus $P_0=0$. The new value y has $y_0=y_1=0$, $y_2\ge0$, and $y_3=Q_3>P_3$. Since H dropped, $y_3$ must be negative. Thus we already have a contradiction in the alternative $D_3<0\Rightarrow Q_3\ge0$.

At y any Nash row is proper. To see this, the centered punishment of 3 is at most $y_3$. Repeat its first-row rivals independently forever. The best deadline value is at most $\max(Q_3,P_3/(1-H_3))=Q_3$, since $P_3<Q_3<0$ and rival absorption is positive. Never satisfies the same bound. The other coordinates already dominate punishment. Lowering y to punishment values would therefore preserve any sure root.

Take an exact Nash row at y. It cannot be blank. With the new hazards the waiting test of 3 requires $D_3\ge-H_3 y_3>0$, so $Q_3\ge0$ in the remaining alternative. Thus its output is nonnegative, as are the others. If 0 or 1 acts its output is again zero. If neither acts, 2 must act because $D_3>0$ requires some rival. Its offer is zero against just 3. Either way the new value belongs to B, which is impossible after the two strict drops. For $0\le\alpha_3<1$ the applicable alternative is $D_3>0\Rightarrow Q_3\ge0$, and for $\alpha_3<0$ use the other.
