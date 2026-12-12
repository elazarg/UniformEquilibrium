# A negative mate join at a safe Quit row

Consider any signed four-player quitting game, own levels s_i and centered finite rewards Z_i(S)=r_i(S)−s_i. Write d_i(T)=Z_i(T+i)−Z_i(T) for nonempty rival sets. At four distinct labels a,b,c,d assume

* Players c,d have nonpositive centered participating receipts on every nonsingleton coalition to which they belong.
* Player a has nonnegative centered participating receipts on every coalition to which it belongs, and d_a(b)≤0.

Then the original signed game has a uniform-equilibrium payoff. Player b's whole payoff row is arbitrary. The singleton matrix is arbitrary. The signs in the first condition concern receipts; the joining increments in those rows may have either sign. No assumption on the other higher passive receipts is imposed.

## Proof

We first take the two outside participation conditions and d_a(b)<0 strictly. Positive row scales preserve positivity of the native absorbing regret infimum A: the new sum of four nonnegative regrets lies between the smallest and largest scales times the original sum on every profile. Failure at the original signed table implies A>0 by the signed original absorbing reduction. Fix a large L and multiply just the native rows of c,d by L. Apply the [one-escape theorem](../exports/ONE_ESCAPE_OBLIGATION_FOR_ARBITRARY_FOUR_PLAYER_GAMES.md), sections 1–3, to this native table and add its selected common positive constant t on every nonempty receipt. This yields a positive infimum m and a quadratic lower support of total debt in joint Never at its minimizing mass v>0. The first substantial dates of a minimizing sequence have a vanishing preceding exposure. At one limiting product q their aggregate premium is strictly positive:
$$
 q_a Q_a+q_b Q_b+L(q_cQ_c+q_dQ_d)>0.
$$
Here Q denotes the original centered forced-Quit payoffs. The common raise cancels from each premium. Only strict positivity is needed, so the quantitative constants may depend on L.

Let C bound all absolute centered receipts, and let η>0 be the smallest absolute outside nonsingleton participating receipt. Write u=q_a+q_b and z=q_c+q_d. Union bounding the events on which a or b meets any rival shows that the positive contribution of these two rows is at most C(2q_a q_b+uz). For each outside owner its probability of meeting a or b is at least u/2, regardless of the other outsider. Its corresponding receipt is at most −η, and all its other participating receipts are nonpositive. Therefore
$$
 (Lη/2-C)uz<2Cq_aq_b .
$$
Both q_a and q_b must be positive and z/q_b≤2C/(Lη/2−C). The joint Never floor also makes both hazards strictly below one.

At this exact first substantial row change b's hazard, holding its literal child and every other hazard fixed. The [single-hazard kink](SAME_TABLE_ESCAPE__RIVAL_CAP_TIES_AT_EVERY_FUNDED_MARK.md), first section, gives a distinct rival's genuine tie between forced Quit and the after-mark full cap. It applies to **any positive limiting hazard at the mark**. Indeed the changed total debt is a sum of finitely many maxima of affine functions minus an affine function. The quadratic lower support in the altered Never probability precludes affine behavior in any neighborhood of that interior minimum. The prior deadline branch is below the limiting cap by vanishing prefix exposure and the cap margin; b's own cap is fixed when changing b. The tying rival's forced-Quit premium is strictly positive by that same cap margin. Hence it must be a: players c,d have nonpositive forced premiums at every product. This uses no late-END selection and no second change of row weights.

The child cap of a is at least t, by quitting immediately on that child, since every centered participating receipt is nonnegative. Write H for rival blank probability and p(T) for rival subset probabilities at the marked product. The tie gives
$$
 \sum_{T\ne\varnothing}p(T)d_a(T)=H(B_a^+-t)\ge0.
$$
If neither outside player quits, the only possible nonempty rival coalition is b. With C' bounding absolute joining increments, the left side is at most
$$
 d_a(b)q_b(1-z)+C'z
$$
when z<1. Choose L before the raise sufficiently large that z/q_b<−d_a(b)/(2(C'+|d_a(b)|)). This makes the upper bound strictly negative. The contradiction proves the claim. The weak version follows by lowering each outside nonsingleton participant receipt by a vanishing amount and, if necessary, slightly increasing a's passive singleton receipt at b. These changes preserve all of a's participating entries. Uniform payoff existence on the limiting fixed table follows from uniform terminal-debt continuity in the finite payoff array. The proof is ordinary mathematics.

## A full-dimensional hard singleton example with no sure opening

Take roles a=0,b=1,c=2,d=3. In rows 0,1,2,3 choose joining increments in increasing order of the seven nonempty binary rival masks as
$$
\begin{array}{c|rrrrrrr}
0&-1&-1&-1&4&2&-1&-1\\
1&1&-1&-100000&1&1&1&1\\
2&1&-10&-1&1&1&1&1000\\
3&-1&1&-1&1&-1&-1&-1 .
\end{array}
$$
Set the foreign singleton matrix to
$$
 G=\begin{pmatrix}
0&3&8&-3\\
4/5&0&8/5&-6/5\\
-21/20&189/20&0&-21/20\\
9/10&-9/5&-6/5&0
\end{pmatrix}.
$$
It is the printed hard W12 witness in reversed label order (3,2,1,0), with donor-column weights (1,3,4,1) and recipient weights (1,2/5,21/20,3/10). Pair participant receipts are G plus their joining increments. Give every triple and grand participant in rows 0,1 the centered receipt 1, and each in rows 2,3 the centered receipt −1/2. Assign higher passive receipts from the stated directed differences. Every centered nonsingleton participant receipt in row 0 is positive and those in rows 2,3 are negative. In particular the weak inequalities of the theorem persist throughout an open neighborhood. Signed own levels are arbitrary independently.

This example fails the full product-low test. On any nonblank proper product supported on 01, both active pure-Quit premiums are positive. Their pair joining increments have opposite signs, excluding the same-sign pair exception. Every choice of nonempty ordered anchor blocks fails as well. If the marked set contains 0 or 1 its first block meeting coalition 01 has strictly positive participating receipts on that intersection. If only 2,3 are marked, each likes a donor outside the marked set (2 likes 1, 3 likes 0). The payoff-domain orientation test on support 01 has positive determinant sign because the two joining gains have opposite signs. The singleton columns 3 and 0 have first two coordinates (−3,−6/5) and (0,4/5). Their convex hull with zero admits a point with first coordinate negative and second positive. This projection equals the indifference map for suitable positive odds, and both forced offers are positive there. For the first-action enlarged domain use arbitrarily small positive odds, since zero is in N1 via the blank product. Thus both raw orientation domains fail.

This is strict residual joining word 117376035, one of the fourteen explicitly checked in the [three-owner graph note](FIN4_GLOBAL_MIDDLE__THREE_STATIONARY_OWNERS_AND_THE_QUIET_MATES_TRIPLE_PRICE.md). Its last section excludes every sure opening for the same directed gains with d_0(3)=−1. The only comparison changed here is d_0(3)=4. It never enters that proof: sure 3 forces 1 and 2 both sure and is rejected by 3; sure 0 forces 3 quiet; conditional on either 1 or 2 sure the isolated 3 increment in row 0 is never read. The old proof requires a centered post-refusal floor of −1 for each of 0,1,2. Here all their participating rewards, including the singleton and all finite pairs, are strictly above −1, as read from the two displayed arrays. Quitting immediately guarantees the needed floor on any child. All strict exclusions persist under small perturbations, by compactness of the four closed sure faces with the favorable blank comparison at −1. This is a payoff on an open subset of the word, independently of the untested possibility of a nonsure stationary equilibrium.

[Independent proof and W12 witness review](../feedback/FIN4_GLOBAL_MIDDLE__A_NEGATIVE_MATE_JOIN_AT_A_SAFE_QUIT_ROW__BY_CONSTRUCTIVE_FIN4.md)

## The exact child-floor test and a hard W12 table with no safe constant hazard

One may replace the nonnegativity of a's participating entries by the following raw scalar test. For each independent rival product y let Q(y) be the unconditional centered forced-Quit payoff and P(y) the unconditional centered passive contribution on nonempty rival exits. Require

$$
                       \max\{Q(y),P(y)\}\ge0\quad\text{for every }y .
$$

This is equivalent to a nonnegative native full response cap on **every** literal child. The [stationary punishment formula](CODEX_ROOT__FINITE_MENU_PUNISHMENT_COMPLETION.md) already supplies this connection. To check the zero threshold directly, truncate a specified calendar with zero terminal value. At each preceding row a child value at least zero yields current optimized value at least max(Q,P), hence at least zero. Replace the cutoff with forced Quit; the unconditional cost is at most a payoff bound times the probability that the first rival exit is exactly at that cutoff, which tends to zero. This constructs finite private deadlines or mixtures and restores the full common raise t even on paths with no rival exit. Conversely, if Q and P are both strictly negative on any product with rival blank probability H, then H<1, and repeating the product gives full native cap max(Q,P/(1−H))<0. The new use of this scalar floor is at the actual child's rival tie of the weighted funded-row argument.

A simple sufficient test is the existence of a single hazard p in [0,1] such that for every nonempty rival coalition T,
$$
                       Z_a(T)+p\,d_a(T)\ge0 .
$$
A stationary finite clock earns its zero singleton when it quits before the rivals, and conditionally on surviving to their first exit it earns the displayed mixture. If p=0, use positive hazards tending to zero, with error bounded by the hazard times the largest joining increment. This geometric lower bound is related to the evaluated geometric security construction in [DeadlineWithdrawalSecurityEvaluated.lean](../../UniformEquilibrium/Quitting/Classification/QuietExtension/DeadlineWithdrawalSecurityEvaluated.lean). Neither the scalar punishment formula nor the geometric security mechanism is claimed as new.

The exact test also covers a full-dimensional subfamily which has no such common p. In the preceding W12 example set the row-0 participating values at 012 and 013 equal to −1/2 and 3 respectively, preserving each joining increment by moving its passive partner. Keep the other entries in row 0. The only negative participating result in this row is at 012, and the only negative passive result is at singleton 3. Against the certain rival coalition 12 a safe constant hazard requires p≤1/2; against certain 3 it requires p≥3/4. Nevertheless the one-stage product test passes. Write u_T for each rival subset probability. At the distinct cross outcomes 1 and 23 both participating and passive receipts are at least one. If both Q and P were negative, then
$$
          \tfrac12 u_{12}>u_1+u_{23},\qquad
                      3u_3>u_1+u_{23}.
$$
Independence gives u₁u₂₃=u₁₂u₃, so multiplication contradicts the arithmetic-geometric mean inequality. This proof works on product boundary faces and with small independent perturbations because 3/2<4 and all other nonempty entries have strict signs.

The two outsider rows can simultaneously have positive participating entries at 023 for player 2 and at 123 for player 3. Set these to 1/10, keeping their joining increments fixed and retaining the −1/2 receipt of the other outsider there. The [weighted coalition-sum extension](GLOBAL_INDEPENDENT__ONE_FUNDED_PAIR_AND_A_SAFE_CHILD_REFUSAL.md) applies: total outsider premium on each nonempty mixed core/outsider coalition is strictly negative, and on 23 it is negative. Once the funded row forces outside hazards to be negligible relative to each core hazard, their individual immediate offers are negative. Thus the same safe-child tie proves a uniform payoff. This completion has all four owners positive on some nonsingleton participation, lacks a safe constant hazard for owner 0, and retains the preceding exclusions of sure openings, ordered anchors, product-low and payoff-domain orientation. In the no-sure check immediate Quit still guarantees a floor strictly above −1 for the three relevant owners. On sufficiently small positive 01 products, both core immediate offers and every positive weighting's aggregate are positive; both core joining numerators, namely −x₁ and x₀, strictly exceed the immediate floors of their own rows. Both outsiders are inactive. Consequently using only the minimum participating receipt as each child floor cannot certify this completion for any choice of weights. All these strict comparisons survive independent sufficiently small perturbations at the fixed signed table.
