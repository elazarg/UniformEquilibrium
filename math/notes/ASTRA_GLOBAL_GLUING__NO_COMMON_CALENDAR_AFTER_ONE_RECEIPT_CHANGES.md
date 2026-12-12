# Adaptive W11 returns and separation of fixed equilibrium calendars

The [all-magnitude W11 construction](#both-full-producers-at-every-hard-w11-singleton-magnitude) gives an original uniform payoff with all sixteen passive higher receipts fixed arbitrarily in advance, in two regions of the participating receipts. The [material-date inventory](#which-participating-receipts-enter-the-material-dates) specifies the entries that may be fixed in absolute units. A separate fixed-calendar obstruction below explains why retuning at a changed table is necessary. No whole strict class is closed here.

## Changing any single receipt separates the equilibrium calendars

At each original signed Fin4 table in the [open compulsory-coalition example](../exports/EVERY_FIRST_QUITTER_COALITION_CAN_BE_COMPULSORY.md), changing any one of the sixty receipts by a nonzero amount precludes a common sequence of approximate terminal equilibria. This holds even when the perturbed game remains inside the same open set of solved games. The other three recipients' rows in the second table may change arbitrarily. The quantitative conclusion below is ordinary mathematics using the cited export, without a Lean check.

Write e(r,D) for maximum original terminal regret of a product D of four private deadlines on the positive dates and Never. The cap allows arbitrary unilateral behavioral replacements. Retain all signed own levels and give Never its literal zero payoff. Fix a table r with the following property: there are c,δ>0 such that any profile with regret at most δ has a single date at which each of the fifteen first-quitter coalitions has unconditional probability at least c. Write r' for any table identical in row i except for adding h at a single nonempty coalition C. There is a constant k>0 depending only on r,c,δ such that for all i,C,h,r' and every D,

$$
 e(r,D)+e(r',D)\ge k\min(1,|h|).
$$

The connection from unrestricted terminal approximation for each fixed table to the fixed-target uniform contract is `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors` ([TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean)). The strict sign-class endpoint is `finFourUniformPayoff_iff_strictClasses` ([FinFourCompleteSingletonReduction.lean](../../Research/Quitting/FinFourCompleteSingletonReduction.lean)).

## Materially occupied deadlines

Put ρ=c⁵, m=⌈2/c⌉, α=ρ^{m−1}, b=cα. If the original regret exceeds δα, the conclusion holds with k≤δα. Otherwise recursively select m distinct dates with the stated fifteen conditional coalition floors at each restart. Indeed, at a selected date the conditional pre-date reach is at least c. Each player's continue probability at that date is at least c, by considering any singleton of another player. Independence gives conditional post-date reach at least ρ. After restarting on survival, conditional maximum regret is at most original regret divided by the restart reach: each response can be spliced after that history. Thus every one of the m restarts has conditional regret at most δ. At each selected date every named exact exit has unconditional mass at least b, and at the first the stronger bound c holds. Each selected date t has private mass p_t=Pr(D_i=t)≥b by considering an exit containing i.

Let u,U(t),B denote the row's prescribed payoff, forced-date offer and full cap at r. Since the distribution of D_i represents the actual prescription, each occupied date satisfies p_t(B−U(t))≤B−u≤e(r,D). Hence |U(t)−u|≤e(r,D)/p_t. The same bound holds at r', for the same clock masses. If a(t) is the probability of first exit C under the forced deadline, and P is its prescribed probability, subtraction gives

$$
 |h|\,|a(t)-P|\le [e(r,D)+e(r',D)]/b
$$

at every selected date. Here the residual h multiplies the exact coalition indicator at the same terminal law. The pure deadline description is `sSup_range_quittingTerminalPayoff_update_eq_pureTime` ([BehaviorPureTimeExtremality.lean](../../UniformEquilibrium/Quitting/Cycles/BehaviorPureTimeExtremality.lean)).

* If i belongs to C and C has at least two members, a(t) is the probability that the first rival arrivals occur at t and form exactly C minus i. The events at distinct dates are disjoint. Thus some selected date has a(t)≤1/m≤c/2, whereas P≥c.
* If i is outside C, a(t) is the probability the first rival arrivals occur strictly before t and form exactly C. Between the first and second selected deadlines it increases by at least c, since the original exact C at the first date is a subevent of that rival outcome. One of those two values differs from P by at least c/2.
* If C is the own singleton, a(t) is the probability of no rival arrival on or before t. It drops by at least b between the first and second selected deadlines, by considering the prescribed singleton of any rival at the second date. One of the values differs from P by at least b/2.

Taking k=min(δα,b²/2) proves all cases. In particular the infimum of the joint regret is bounded away from zero at each nonzero h, even for original tables in the interior of the solved open set and arbitrarily small h.

## What a persistent cone would require

For an arbitrary original table, let V(D) be the closed convex hull of its unilateral first-coalition probability displacements, each placed in its changing owner's row. The set depends on the physical calendar alone, contains zero, and is compact. Let C be a closed convex cone of original reward perturbations and let η denote the infimum of full terminal regret over all calendars. Then

$$
 \inf_{H\in C}\eta(r+H)=
 \inf_D\max_{v\in V(D),\ H\cdot v\ge0\ (H\in C)} r\cdot v.
$$

Indeed the two infima commute. At each fixed D the compact convex maximizing set allows minimax interchange for the affine payoff (r+H)·v. The infimum over the cone is zero on its nonnegative dual for the linear term H·v and minus infinity elsewhere. The closure of the response hull matters, as a deadline tending to infinity can have different payoffs from literal Never. This identity states which common response signs on each individual calendar would suffice to propagate a positive gap. It allows a different witnessing convex combination for every calendar. Positive gap at r alone supplies only the unrestricted maximum over V(D).

It remains open to obtain a direction from a failing strict class by constructing these signed witnesses on every calendar. The separation above concerns one common calendar for multiple *solved* prices. It does not assert that choosing independent calendars as prices change is impossible or that any strict class has been solved.

## An adaptive return on the additive W11 table with small positive participation receipts

Fix the singleton matrix G of determinant 4568 in the [all-fifteen example](../exports/EVERY_FIRST_QUITTER_COALITION_CAN_BE_COMPULSORY.md), in its displayed labels. Give each recipient on every passive coalition the sum of its foreign singleton comparisons on that coalition, in native units. For every sufficiently small η>0, independently fix the seven participating higher receipts in row 0 in [η,2η], those in each of rows 1 and 3 in [η²,2η²], and those in row 2 in (0,2η]. All of these are native receipts. Every resulting table has an original uniform-equilibrium payoff for arbitrary signed own levels. In particular no large grand receipt or passive interaction is required. This is an ordinary-mathematical application of the [W11 paired reset and truncation](ASTRA_CAP_SECTION__THE_COST_OF_RETURNING_THREE_W11_CHILDREN_TO_ZERO.md#an-open-set-of-full-reward-tables-through-each-specified-25-coordinate-fiber). The all-equal positive table lies outside these parameter boxes when η is small.

First put every participating higher receipt equal to zero for a limiting calculation. Starting backward at (0,0,D,0) with D>0, use the two solo entry blocks of the W11 construction, first 0 then 2. Explicitly their added masses in units of input-tail mass are D/7 and D/2. The resulting values are (U,ρU,0,0), where ρ=16/21 and U=3D/(1+9D/14)<14/3. No award on a nonsingleton enters the prescribed values of these blocks. Each solo mover has zero continuation, and silent players' Wait continuations are nonnegative throughout.

Use a single 013 joint row, with hazards v,p,y respectively and 2 quiet. At the central calculation the active recipients have zero forced offers. Their three ties are equivalent to

$$
 v=Kp,qquad 10y=9v+(1-v)(1-y)ρU,qquad
 (1-p)(1-y)U=8p+2y,qquad K=3/14 .
$$

Eliminating U gives y=p F(p), with

$$
 F(p)=\frac{9K(1-p)+8ρ(1-Kp)}{10(1-p)-2ρ(1-Kp)}.
$$

This function increases wherever its denominator is positive starting from zero: after dividing numerator and denominator by 1−p its argument (1−Kp)/(1−p) increases, the numerator increases, and the denominator decreases. On [0,7/19] the denominator exceeds 4.79 and the numerator is below 8.03, so F<1.7 and y<1. The function U=(8p+2y)/[(1−p)(1−y)] increases strictly from zero and exceeds 14/3 at p=7/19, since 8p/(1−p)=14/3 there and y>0. Thus every entry U has a unique strictly proper solution with nonsingular Jacobian, by the same elimination and positive derivative. The quiet recipient 2 earns

$$
 E=(15-7K)p-4y>6.7p
$$

and has zero Quit offer. This single joint row already returns to the 2-axis. Its map D↦E exceeds D for small D: writing F₀=F(0)<1, the derivative at zero is 3(15−7K−4F₀)/(8+2F₀)>1. At D=16 the output is below 16 since the largest passive receipt in row 2 is 15. Fix positive shooting endpoints with these strict signs.

Now consider the actual small positive table, keeping these endpoints fixed. Compact implicit continuation of the same three active ties for 013 produces strictly proper hazards, close to their central values uniformly on the compact seed interval. The silent 2 continues to have strictly positive Wait margin against its actual small Quit offer. At the output, 0 has a positive value comparable to ηp and 1 and 3 have positive values bounded by a constant times η²p. This follows directly by evaluating each active forced offer, between its smallest and largest participating fees times the probability of a nonblank rival. Apply the exact 13 reset of the cited W11 construction: with J₁₃,J₃₁ positive of order η² and G₁₃=−10,G₃₁=−3, the repeated reset ties both and brings their values to zero with total hazard O(η²p). The loss in the other two Wait values is O(η²p), and their forced offers on any reset step are O(η²p) or smaller. Hence 0 and 2 obey throughout. At reset completion the remaining 0 value A is comparable to ηp and the remaining 2 value is strictly positive and O(η)-close to the unperturbed return, uniformly over the starting seeds.

From (A,0,E,0), use the same 013 chart now with zero input for row 1. At the central table it has v=Kp, y=9Kp/10, and (1−p)(1−y)A=8p+2y. The passive increment to 2 is (15−7K−(36/10)K)p>0. The central roots are smooth and nonsingular down to A=0 by the three equations just displayed, and the zero root persists under every indicated perturbation. Consequently the perturbed positive root hazards differ from their central counterparts by O(ηA), by smooth dependence and the common root at zero, with p comparable to A. The quiet-2 Wait-minus-Quit comparison stays strictly positive as a multiple of p plus its surviving continuation H₂E: the perturbation of its passive increment is O(ηp), and its actual forced offer is O(ηp). The three active outputs again have sizes comparable to ηp for 0, and at most a constant times η²p for 1 and 3. The same 13 reset leaves 0 with a new positive A′≤CηA. Recipient 2 remains nonnegative, with absolute change O(A) from the preceding E. These bounds are uniform on the small chart, with bounded E by convexity of the passive Wait updates. Thus successive cleanup and reset rounds converge to a continuous 2-axis return, with total change O(η) after the first material row. Uniform convergence and the two strict central signs give a fixed seed at the original prescribed entries.

Truncate the outer iteration and then each retained 13 reset, making the sum of all omitted hazards tend to zero. Each splice discrepancy is bounded by a constant times the corresponding omitted hazards. Split the two entry solo blocks into increasingly fine slots. At a split slot the active owner is indifferent, and a silent owner's one-time Quit can exceed the nonnegative Wait value by at most a constant times the mesh. Repeat this finite word in chronological order. At least one of the two entry owners supplies a positive rival stopping probability per period after any unilateral replacement. Telescoping across periods bounds splice discrepancies by a constant times their total per period; the single attempted Quit incurs at most one mesh error. This controls all private deadlines including Never and also gives convergence of sufficiently long horizon payoffs uniformly over responses at each fixed accuracy. The target is the fixed seed vector plus the signed own levels; all these laws and their unilateral replacements absorb almost surely. The entries are fixed before shooting or choosing any horizon approximation.

### All participating receipts on one small scale

The preceding producer also works with every row-0 participating fee equal to 3ε and every other participating fee equal to ε, for each sufficiently small fixed ε>0. There is an absolute c>0 for this singleton matrix for which every one of the 28 fees can independently change by at most cε. Passive rewards stay additive and exactly fixed. The earlier η and η² estimates alone do not imply this assertion.

Write v,p,y for the central joint hazards of 0,1,3. The original 013 root and its small-input cleanup chart persist as in the preceding proof. Their perturbed hazards differ from the central hazards by O(εp), using compactness on the first chart and the common zero on the second. Put a=p+y−py, b=v+y−vy, c₃=v+p−vp at the central hazards. On either row the positive outputs of 0,1,3 are respectively 3εa, εb, εc₃ up to O((c+ε)εp), uniformly. Here εb and εc₃ are small but have the same order as 0's output. At the first 13 reset step the hazard of 1 is εc₃/3 and that of 3 is εb/10 with the same error order, since G₃₁=−3 and G₁₃=−10. The resulting Wait value of 0 is therefore

$$
 ε\bigl(3a-8c₃/3-b/5\bigr)+O((c+ε)εp).
$$

The forced offer at this reset date is O(ε²p). The subsequent 13 reset steps have total hazard O(ε²p), because after the first step both 1 and 3 have stocks bounded by their O(ε) fees times O(εp) rival hazards. Thus a strictly positive margin proportional to εp in the display protects all the actual quiet-0 comparisons. Quiet 2 has positive passive increment at least a fixed multiple of p on both 013 charts and can absorb the O(εp) total cost on the whole 13 reset.

For the material chart v=Kp, 0.94<y/p<1.7, and p≤7/19. Thus a/p≥1+0.94(12/19) and (8c₃/3+b/5)/p≤(8/3)(1+K)+(K+1.7)/5. Their ratio is below 2.3. On the cleanup chart y/p=9K/10 at the central game and p=O(ε) throughout its use. The limit of (8c₃/3+b/5)/a there is

$$
 \frac{(8/3)(1+K)+(19/50)K}{1+(9/10)K}<2.79 .
$$

Taking first c and then ε sufficiently small retains a uniform positive multiple of εp in 0's Wait value on both charts. The completed reset leaves A′ comparable to εp, which again gives geometric contraction on cleanup. Its remaining effect on row 2, the shooting endpoints, and the finite implementation are as before. At no point is the table rescaled or retuned during play.

### One linear inequality instead of a rowwise size condition

Keep the additive passive awards and the same fixed matrix. Choose all 28 native participating awards as ε times independently specified positive constants. In the following let jᵢₖ denote the constant for recipient i joining the single rival k. Set K=3/14 and λ=9K/10. It suffices that

$$
 S=j_{01}+λ j_{03}-(8/3)(K j_{30}+j_{31})-(1/5)(K j_{10}+λ j_{13})>0.
$$

Then for all sufficiently small ε>0 the fixed original table has a uniform-equilibrium payoff for all signed own levels. No term for a participating triple or the grand coalition occurs in this condition. The threshold can depend on the entire vector of constants. This proof uses the [adjustable 13 material pulse](ASTRA_CAP_SECTION__THE_COST_OF_RETURNING_THREE_W11_CHILDREN_TO_ZERO.md#adjustable-solo-duration-at-equal-positive-fees-on-the-additive-4568-table), with a strictly positive intermediate stock for 0.

Use the material rectangle, the two solo blocks and the subsequent 13 reset of that proof. The hazards on the first 13 date converge uniformly to its central proper hazards u,v. They satisfy u/v>0.60 on the rectangle, and give recipient 2 a positive increment 15u−4v bounded away from zero. For arbitrary fixed positive constants j₃₁,j₁₃ the sum of *all later* pair hazards is O(ε), uniformly; this follows directly from the two independent scalar reset recursions. Hence 2 remains strictly solvent there, including its O(ε) immediate offers. Write A₀(D,t), E₀(D,t) for the limiting values of 0 and 2 after this completed reset, always using their Wait updates when defining the functions on the rectangle. They are continuous and uniformly O(ε)-close to the zero-fee outputs. No guard for 0 is asserted at every trial pair (D,t).

Independently prepare a small 013 cleanup with inputs (a,0,E,0), where a>0 is fixed below and E ranges over the compact positive output range of E₀. The central triple chart is v=Kp, y=λp, q₂=0; the perturbed proper chart has errors O(εp) in the three hazards relative to these central solutions. Its zero at a=0 and its smooth nonsingular linearization give these estimates uniformly for small a. Recipient 2 gains a positive passive increment comparable to p. The three active outputs, divided by εp, are

$$
 j_{01}+λj_{03},\qquad Kj_{10}+λj_{13},\qquad Kj_{30}+j_{31}
$$

respectively, with errors O(p+ε). Indeed each immediate offer is a multiaffine expectation with zero constant and the pair fees as its linear coefficients. Follow this with a complete 13 reset. The first backward reset pulse uses hazards C/3+O(ε²p), B/10+O(ε²p) when the previous outputs of 1 and 3 were B,C=O(εp). All subsequent pair hazards sum to O(ε²p). Thus 0's completed Wait stock is εp[S+O(p+ε)], bounded between two positive multiples of εp throughout the small chart if a,ε are sufficiently small. Since all passive increments to 0 on these pair pulses are negative, each preceding Wait stock within the reset is at least this completed positive stock. Its immediate offers there are only O(ε²p). Recipient 2 stays solvent by its positive material seed and the small total errors. The completed cleanup can now be iterated from its new 0 stock A′≤Cεa; the remaining change in 2 is O(a), including the first cleanup. As in the preceding proof this gives a continuous return to the 2-axis, uniformly in the starting row-2 value.

Choose a sufficiently small that the O(a) disturbance to row 2 preserves both strict signs on the D faces of the material rectangle and that subtracting a preserves the strict opposite signs on its t faces for the central row-0 residual. Then choose ε sufficiently small for these signs and all chart estimates. Simultaneously impose A₀(D,t)=a and that the completed cleanup, seeded with the *fixed* a and the actual E₀(D,t), returns D. These continuous equations have a common zero by Poincaré–Miranda. Only at this root splice the two constructions. The material 13 path indeed preserves 0's full quiet incentive: every intermediate Wait stock is at least its limiting a since each material passive increment is negative and survival is at most one. Its immediate offers are O(ε)<a. Finite truncation, the two refined solos and deletion absorption now give the same fixed-target transfer as above. The all-equal vector has S<0 and is covered by the separate adjustable-duration argument. The complete negative halfspace is open.

### A controlled small reset on the other side of the same halfspace

Assume instead S<0 and use the same positive directions and small fixed ε. For every sufficiently small B,C≥0, and any incoming E bounded below by a fixed positive number and above by a fixed finite number, there is some A≥0 of size O(B+C) at which the three owners 0,1,3 can be reset to zero while owner 2 obeys and its value changes by O(B+C). More precisely there is a bounded sequence of backward 013 heads whose three input stocks are (A,B,C), whose limiting three output stocks are zero, and whose sum of hazards is O(B+C). All decisions use the fixed table. This result allows every input ratio of B and C. The new A is selected along with the heads, so it need not match a specified material date.

Here are the finite systems giving the reset. Denote the current stocks of 1 and 3 by B,C at each step and their hazards by u,v; x is the hazard of 0. Fix constants K₁ large and then θ,ε small depending on the direction. Impose x=z K₁(B+C) for a control z∈[0,1]. Whenever B+C≤θ use the actual 1 and 3 indifference equations to determine v and u, respectively, as smooth rational functions of B,C,x. For example the equation for 1 is

$$
 Q_1(x,v)=9x-10v+(1-x)(1-v)B .
$$

Its value at v=0 gives numerator (9−εj₁₀)x+(1−x)B when solving for v. Its denominator tends to 10 at the origin, uniformly as ε→0, and is positive for small stocks. The analogous numerator for u is (14−εj₃₀)x+(1−x)C with denominator tending to 3. In particular both hazards are nonnegative, strictly below one, and

$$
 u=(C+14x)/3+O((θ+ε)(B+C+x)),\qquad
 v=(B+9x)/10+O((θ+ε)(B+C+x)).
$$

For lower bounds one may also use the displayed nonnegative numerators directly: u≥(1/3−o(1))C and v≥(1/10−o(1))B uniformly. Here θ can be chosen smaller after K₁. Set B′=Q₁(x,v), C′=Q₃(x,u). These are nonnegative, and B′+C′≤C₁ε(B+C) with C₁ independent of the step. Choose ε sufficiently small to make this a contraction. All hazards over the entire word then have sum O(B+C) in terms of the starting stocks.

For N dates in backward order choose a control vector z∈[0,1]^N and run the preceding two-stock equations. Initialize the owner-0 stock at the *end* of these N backward steps to B_N/5+8C_N/3. Determine all earlier 0 stocks by reversing the actual Wait equations, dividing by H=(1−u)(1−v) and adding the costs 8u+2v before division. All stocks are nonnegative. The product of the H stays bounded away from zero by the total hazard bound for sufficiently small starting stocks. In particular the initial 0 stock is O(B+C). The 0 stock A′ associated to the output stocks B′,C′ of any step satisfies

$$
 A'\ \ge (1/5-o(1))B'+(8/3-o(1))C' .
$$

At the very last step this follows from the terminal assignment. Otherwise it follows by retaining only the first subsequent pair costs in the sum and using the separate hazard lower bounds. The orders here are uniform over all N and control vectors.

At a step with B+C>0 and z=1, take K₁ sufficiently large, then θ and ε sufficiently small. Here u/x is arbitrarily close to 14/3 and v/x to 9/10. Taylor expansion of the original three multiaffine offers gives

$$
 \frac{A'-Q_0(u,v)}{εx}\ \ge (j_{10}+(9/10)j_{13})/5
 +(8/3)(j_{30}+(14/3)j_{31})
 -(14/3)j_{01}-(9/10)j_{03}-o(1)
 =-S/K-o(1)>0 .
$$

The error can be made arbitrarily small by the stated order of choices. This is the reason for the sign of the halfspace. For each date update z by projecting z+Q₀−A′ onto [0,1]. The simultaneous update on the finite cube is continuous, including when B=C=0. At a Brouwer fixed point an upper-saturated z with positive B+C is impossible by the strict upper-face sign. A zero z permits waiting, and an interior z gives the actual indifference for 0. When B+C=0 all hazards and all remaining stocks are zero. This proves all three comparisons using the actual physical Wait recursions, with no averaging over controllers.

Extract a diagonal subsequence of these finite solutions as N→∞. The geometric stock bounds and bounded inverse survival products show that the 0 stock after any given step is O(B′+C′) there, uniformly in N (apply the same total-hazard estimate to the suffix). Thus the subsequential infinite word has limiting 0 stock zero, as well as zero stocks for 1 and 3. For 2 the cumulative change along its true Wait updates is O(B+C), and every immediate Quit offer is O(ε(B+C)). Small enough starting B+C therefore protects all its comparisons from the fixed positive E floor. Finite truncations have vanishing endpoint discrepancy.

To use this reset on the whole negative halfspace one still needs a material entry with the compatible A, including its own true Quit guard. The small reset alone supplies neither the material entry nor a full original uniform payoff. In contrast, the preceding S>0 argument supplies both shooting signs and the full uniform-payoff conclusion for its stated directions.

### Paying for a material 0 entry by its effect on 3's next stock

There is a full original-game use of the controlled small reset. On the same fixed additive passive table, prescribe *all 27 other positive participation directions* before choosing the direction j₃₀ that will be received by 3 upon joining 0 alone. For every sufficiently large fixed j₃₀ and then every sufficiently small fixed ε>0, the table with these literal awards εj has an original uniform-equilibrium payoff. No stipulated lower bound on εj₃₀ is needed: it too tends to zero along the family. This covers directions in S<0 on which the quiet-0 pure-13 tail may fail, for instance j₀₁>8j₃₁/3 and j₃₁/3>j₁₃/10. In that example the asymptotic 13 hazards are dominated by owner 1 for sufficiently small ε, and 0's direct joining offer on that tail exceeds its remaining waiting stock if its endpoint is zero.

Use the same two-solo material rectangle as in the equal-fee calculation, but now let the first 13 pulse invite 0 with hazard x=h z₁, 0≤z₁≤1. Here h>0 is a fixed small number selected *before* j₃₀. For each such x solve the two active ties of 1 and 3 with their incoming solo-block stocks B,C and with 2 quiet. At ε=0 these are
$$
 u=\frac{14x+(1-x)C}{3+(1-x)C},\qquad
 v=\frac{9x+(1-x)B}{10+(1-x)B}.
$$
They are uniformly close on this cube to the old material pair hazards when h is sufficiently small. In particular both are proper, the row-2 passive increment 15u−4v−7x is bounded below, and on the four faces the row-0 required-input and row-2 residual signs persist uniformly over z₁. For row 0 the zero-fee required input is (8u+2v)/[(1−u)(1−v)], exactly the old expression at x=0. For row 2 the zero-fee return is 15u−4v−7x. All strict rectangle margins persist by compactness before choosing any participating direction. The true two active ties are rational perturbations of these formulas for each fixed direction and small ε.

After this one material pulse both stocks B′,C′ are O(ε), uniformly in D,t,z₁. Use the N−1 controlled small steps of the preceding construction, then its linear terminal stock for 0 and its inverse Wait equations through *all* N steps, including the material one. The required initial stock for 0 is (A′+8u+2v)/[(1−u)(1−v)], where A′=O(ε) is its required output on the material date. All constants here may depend on the fixed j₃₀ but are uniform in N. At the upper material dose x=h the 3 output obeys
$$
 C'=Q_3(x,u)\ge εj_{30}h(1-u).
$$
Since u is bounded away from one on the compact rectangle, the lower estimate A′≥(8/3−o(1))C′, including when computed from the small next pulse or its terminal stock, makes A′ strictly exceed Q₀. Indeed Q₀≤ε times the largest of the three *previously specified* joining directions of 0 against 1,3 or both. First choose j₃₀ large enough for this strict inequality and S<0, and only then choose ε. The argument does not require the initial sign at z₁=0 in advance.

On the compact cube of normalized controls use the preceding update z↦proj(z+Q₀−A′), now including the material date. Couple it with two continuous projected interval updates for t and D. The t update subtracts the residual of available minus required initial stock of 0; that residual is negative at the lower t face and positive at the upper. The D update adds the final row-2 Wait value minus D; it is positive at the lower D face and negative at the upper. The stated uniform material face signs persist for the small positive ε: all smaller controlled pulses have total hazard O(ε), and every provisional row-2 value stays bounded. Consequently at any Brouwer fixed point both interval coordinates are interior and the two physical shooting equations hold. At all control upper faces the associated quiet surplus is strictly positive, by the high j₃₀ estimate for the material date and S<0 for small steps. The 0 comparisons are therefore actual quiet choices or indifferences. Recipient 2 obeys on the material pulse by its positive fixed increment and on all later backward pulses by the uniformly bounded positive stock. All monetary values refer to this one unmodified table.

Take a convergent subsequence of the finite shooting roots. The small-step stocks contract geometrically and the total hazards beyond their first n steps decay geometrically, uniformly in N. On the limiting rectangle and control coordinates the completed word returns to its fixed original seed. Equivalently the finite solutions have endpoint errors tending to zero and their original seed vectors converge along the chosen subsequence. The two solo blocks give a uniform positive absorption probability under every deletion, so finite repetition and solo refinement yield vanishing original terminal regret and the same signed payoff target.

In this last theorem the fourteen higher passive receipts other than those of 0 and 2 on the coalition 13 can in fact be fixed arbitrarily in absolute units *before* selecting h. Keep the two indicated passive 13 receipts at their additive values (sufficiently small independent perturbations also preserve the strict margins). At zero invited hazard on the material 13 date, those are the only higher passive cells that enter any equation. A small positive h keeps all the zero-fee face signs, the two proper active roots, and the quiet-2 margin by compact continuity for the fixed other cells. The active 1 and 3 equations remain affine in their respective opposing hazard for fixed x. At small stocks, all extra passive terms are O((x+u+v)²); the hazard formula for each active row still has its separate positive numerator from the singleton columns when its opposing hazard is zero. Hence the lower estimates by C/3 and B/10, with vanishing relative slack, also hold there. The quiet-0 passive 13 increments control the inverse Wait costs and are unaffected. The other quiet comparisons and the deletion argument follow unchanged with constants depending on the fixed passive table. This extension retains both orders of selection: the material cap h may depend on the passive entries and the direction j₃₀ is subsequently chosen sufficiently large for that cap.

### Every passive higher receipt can be fixed in advance

In both the S>0 theorem and the sufficiently large j₃₀ theorem one may in fact independently prescribe **all sixteen higher passive receipts** as arbitrary finite constants before selecting a participating direction or amplitude. Neither additivity nor a sign requirement on the two remaining passive 13 receipts is necessary. The material shooting region now depends on these passive receipts. In the notation below δ and γ are their differences from the additive 0 and 2 values −10 and 11, respectively.

First study the zero-fee state after one material 13 pulse, with 0 waiting and the two solo entry masses D/7 and tD. Set W=1+D(1/7+t), B=(9/7+2t)D/W, C=(2−4t)D/W, u=C/(3+C), v=B/(10+B). Let E=15u−4v+γuv be the resulting stock of 2, which was zero on entry to this pulse. The row-0 assigned stock has the sign of the following scalar residual, obtained by multiplying it by W/[D(1−u)(1−v)]:

$$
 F(D,t)=L(t)+\frac{δ-10}{30}
              \frac{(2-4t)(9/7+2t)D}{1+(1/7+t)D},\qquad
 L(t)=6t-8(2-4t)/3-(9/7+2t)/5 .
$$

All trials below have D>0 and 0≤t<1/2. The two solo blocks give nonnegative quiet values throughout. Let t₀=587/1708 be the zero of L. Along any branch F=0 tending to (0,t₀), E/D tends to 5(2−4t₀)−(2/5)(9/7+2t₀)>2. This strict sign is independent of the two passive perturbations. E is bounded above for all hazards for each fixed receipt table.

If δ≤10, F is strictly increasing in t on [0,1/2]. The product (2−4t)(9/7+2t) is strictly decreasing, as is its nonnegative quotient by 1+(1/7+t)D. The values of F at the ends are strictly negative and strictly positive. Its unique continuous root t(D) therefore tends to t₀ at zero. Along it E/D eventually falls below 0.9 by boundedness. Choose a small positive D₋ at which E/D>1, and let D₊ be the first value thereafter at which E/D=0.9. A thin strip parametrized by D∈[D₋,D₊] and t=t(D)+ζ, |ζ|≤w, stays inside 0<t<1/2 with E uniformly positive. F has uniform opposite strict signs on its ζ faces and E−D has the desired strict signs on its D faces.

If δ>10, F is strictly increasing in D at each t<1/2. Write c=(δ−10)/30 and g(t)=(2−4t)(9/7+2t). Starting at t₀ and decreasing t, the positive root is

$$
 D(t)=-L(t)/[c g(t)+(1/7+t)L(t)] .
$$

Continue on the interval where the denominator is positive. The branch either reaches t=0 at a finite value or becomes unbounded when the denominator first vanishes, possibly at zero. Start at t_H<t₀ close to t₀ where E/D>1. Decrease t until E/D first equals 0.9 or the branch reaches t=0. A divergent D necessarily encounters the 0.9 level first. Let t_L denote this final parameter. A thin compact strip t∈[t_L,t_H], D=D(t)+ζ, |ζ|≤w, retains strictly positive D and E, with F strictly negative on its lower ζ face and strictly positive on its upper ζ face. The t_H face has E−D>0. If t_L>0 its face has E−D<0. At t_L=0 no sign assumption on that entire face is needed.

For S>0 impose the same two splicing conditions as before, using the positive seed a on the second chart. For sufficiently large j₃₀ impose the two finite controlled-word conditions with invited hazard x∈[0,h] on the material date, choosing h small first. In either case the new available-minus-required 0 residual is close on the strip to the central 0 residual (up to an everywhere strictly positive bounded factor in the definition of F). Its displacement can be made as small as needed by choosing a or h, then ε; in the second theorem j₃₀ is fixed sufficiently large between h and ε. The resulting row-2 return-minus-D, denoted by R, is likewise uniformly close to E−D. At x=0 only the two passive 13 cells enter the material pulse; all other fixed passive interactions enter continuously in h. The subsequent small-pulse comparisons tolerate arbitrary passive perturbations as before: interactions between at least two rivals are quadratic in their hazards. In particular for 0 its passive cost is 8u+2v−δuv on a 13 reset, with linear lower bounds retaining arbitrarily small relative slack on the small pulses. For the initial material 13 date in the S>0 construction its *post*-stock tends to a at the root, and its actual Quit offer is O(ε). The material 2 Wait guard uses the uniformly positive central E.

On the first kind of strip use the two strict face signs. On the second, for the ζ update subtract the 0 residual, and for the t update subtract R before projection back to the respective intervals. All finite controls in the sufficiently large j₃₀ construction use their original simultaneous projected updates. At a fixed point the ζ coordinate is interior and gives a genuine 0 splice. The t coordinate gives R=0 whenever t>0; a lower endpoint t=0 instead gives R≥0. This latter alternative is sufficient: there is no solo-2 mass and 2 is quiet on *every* date. Replacing its fictitious input D by its actual repeated-word payoff increases all its Wait continuation values and leaves all other owners' calculations unchanged. In the limiting word the physical seam value for 2 is D+R/(1−s), with s the period survival probability; this follows from its scalar affine Wait recursion. Positive survival loss is uniform because D is separated from zero and both rivals on the material date have positive hazards bounded away from zero on the strip. Truncations thus still control every complete replacement and the original horizons. If finite solutions have t decreasing to zero through positive values, they already have R=0; along a subsequence with a strictly positive limiting surplus all sufficiently late t are exactly zero. This accounts for boundary shooting and fixes the payoff target before choosing the accuracy.

### Both full producers at every hard W11 singleton magnitude

Use the [W11 letter matrix](ASTRA_CAP_SECTION__THE_COST_OF_RETURNING_THREE_W11_CHILDREN_TO_ZERO.md#two-joint-dates-at-every-hard-w11-magnitude-when-all-four-singleton-intervals-fail), with rows
$$
 (0,-a,b,-c),\quad(d,0,e,-f),\quad(-g,h,0,-i),\quad(j,-k,-l,0).
$$
All letters are positive and the hard singleton hypothesis gives G inverse column 2 strictly positive. Keep all sixteen passive higher receipts arbitrary and fixed. Let rᵢₘ denote the fixed positive direction of the participating pair receipt of i joining m; the actual native fees are ε times their directions. Write K=k/j, α=d/f and replace the directional test by
$$
 S=r_{01}+αK r_{03}-(a/k)(K r_{30}+r_{31})-(c/f)(K r_{10}+αK r_{13}).
$$
At every such magnitude the original uniform payoff exists for every sufficiently small ε>0 when S>0. Independently, prescribe any 27 other positive participating directions; for every sufficiently large fixed r₃₀ and then all sufficiently small ε>0 the same conclusion holds. All four signed own levels are arbitrary. These conclusions retain the original constraints on their order of choices. They apply to arbitrarily nonadditive passive rewards.

For the material rectangle replace the two solo masses by D/g and tD, and put T=j/(gl), W=1+(1/g+t)D. Its three incoming stocks are btD/W, (d/g+et)D/W and (j/g−lt)D/W. At the central pure 13 pulse u=C/(k+C), v=B/(f+B). If Z denotes the actual native passive receipt of 0 on 13, its scaled residual is now
$$
 F=L(t)+Z (j/g-lt)(d/g+et)D/(kf W),\qquad
 L(t)=bt-(a/k)(j/g-lt)-(c/f)(d/g+et).
$$
This uses Z itself as the coefficient after clearing denominators, since the additive singleton cross terms in the two costs cancel those in the passive correction. L(0)<0 and L(T)>0: L(T)/T=b−c(dl/j+e)/f>0 by the hard identity b−cβ>0 in the W11 notebook. Thus L has an interior simple root t₀. Write E for the central 2 output h u−i v plus the passive 13 correction times uv.

As D tends to zero on F=0, t=t₀+O(D). The limit E/D exceeds one without a numerical test. Along these three central rows (the two aggregated solo rows and 13) every assigned coordinate obeys the Wait recursion. In the small-D limit each row's value increment is Gq+O(D²), since all values and hazards are O(D) and higher passive terms are quadratic. The 0,1,3 residuals at the end are zero. Multiplying the resulting increment (E−D)e₂ by e₂ᵀG⁻¹ gives the accumulated 2 hazard t₀D+O(D²), supplied only by the second solo row. Since (G⁻¹)₂₂>0, this proves the strict sign. The return E remains bounded for all D at a fixed passive table.

For Z=0 fix t=t₀ and use D as the path parameter, surrounding the compact path by a strip in t. For Z>0 use the preceding explicit positive-D parametrization from t₀ towards 0. For Z<0 move in the opposite direction, from t₀ towards T. The denominator
$$
 [Z/(kf)](j/g-lt)(d/g+et)+(1/g+t)L(t)
$$
is strictly negative at t₀ and strictly positive at T. Up to its first zero, D(t) equals −L(t) divided by this denominator, starts positive, and tends to infinity. Choose the compact strip from the initial strict E/D>1 side to the first E/D=0.9 crossing, exactly as for the other sign. The ζ=D−D(t) faces have signs controlled by the strict sign of ∂F/∂D; this derivative now is negative. The t faces at small and large t have respectively positive and negative R, so add R in their projected update. All other orientations and the t=0 alternative are as in the preceding proof. No monotonicity of the product (j/g−lt)(d/g+et) in t is necessary.

The central small 013 chart has v₀=Kp+O(p²) and y=αKp+O(p²) at p=q₁; its 0 equation is (1−p)(1−y)A=ap+cy at first order, with arbitrary fixed passive interactions contributing O(p²). Thus it has a smooth proper branch down to zero. Its leading quiet-2 increment divided by p is h−gK−iαK>0, directly from the hard singleton identities. A 13 reset consumes a/k times the outgoing 3 stock plus c/f times the outgoing 1 stock to first order; these are exactly the coefficients used in S. This proves the S>0 cleanup and its O(a) total disturbance (with a here denoting the small seed, distinct from the matrix entry).

For the S<0 control argument the early pulse bounds are u≈(C+jx)/k and v≈(B+dx)/f. The inverse Wait lower estimate becomes (c/f−o(1))B′+(a/k−o(1))C′, using finite passive 13 cross term only at quadratic order. At the high controlled dose x≫B+C the lower bound over the Quit offer, divided by εx, is −S/K up to an arbitrarily small error. The arbitrary fixed higher passive entries perturb the material active equations continuously as the small invited cap tends to zero, and leave the diagonal numerators for the two active hazards positive at the small reset. At the material cap C′≥εr₃₀x(1−u), with 1−u bounded below on the compact strip. Taking r₃₀ large therefore makes the material cap strictly suboptimal for 0 in the same fixed-point construction. The deletion absorption and target arguments use only compact strict positivity of the material pair and the first solo block. This completes the two stated original-payoff extensions; it does not cover every fixed choice of the 44 higher receipts.

### Which participating receipts enter the material dates

The [two full producers](#both-full-producers-at-every-hard-w11-singleton-magnitude) admit the following extension in absolute native units. All sixteen higher passive receipts and sixteen of the 28 higher participating receipts can be fixed arbitrarily, including either sign and unbounded magnitude at the time of selection.

* For each recipient 0,1,3, all four of its participating cells containing 2 are absent at every 013 or 13 comparison. A unilateral replacement by another player is evaluated only by that player's row. A replacement by the named recipient still faces an inactive 2 on every material date. These twelve cells therefore need no bounds. Any pair fees they introduce on solo entry slots are controlled by subdivision of those slots for the fixed finite table.
* The four remaining freely fixed cells are the receipts of 2 on 02, 012, 023 and 0123. On the material 13 baseline their coefficient is zero. On the invited material date the probability of 0's action is at most the small cap selected *after* these absolute values, so their total influence on 2's forced offer is arbitrarily small. The central material Wait value of 2 has a fixed positive floor on the compact shooting strip. On the S>0 cleanup the aggregate and individual hazards can be made small by choosing the seed a sufficiently small before ε. On the S<0 controlled steps the sum of hazards is O(ε) after the material pulse. In both cases all fixed 2 receipts give vanishingly small forced offers as these choices are made, since the native own singleton is zero. These receipts affect no other owner's equations.
* The remaining participating cells are the three each in rows 0,1,3 against the other members of 013 (nine in total), and the receipts of 2 on 12, 23 and 123. Only the former nine enter the active or quiet-0 shooting equations. The latter three can be fixed in absolute units with each positive part sufficiently small after the passive shooting strip is chosen. Indeed on the material 13 date the offer to 2 is at most their maximum positive part; on invited dates add the already bounded O(h) contribution. There is no lower bound needed for any of these three fees, since 2 is always quiet outside its refinable initial solo band.
 
In particular there is no requirement that corresponding unused directions be positive or that their actual rewards shrink with ε. The hypotheses on S or on the last selected large direction and the small-amplitude order still apply to the nine relevant participating cells in the first three rows. This extension leaves open arbitrary choices of those strategic cells and of the three quiet-2 fees at the same material opening.
