# A one-date jump removed by three recurring clocks

Fix any four-player centered singleton matrix, in particular any hard W9 magnitude. Write the labels cyclically, with native own singleton and Never payoffs zero. There are higher rewards and a line varying only the reward of player 0 for the grand coalition on which the following hold.

* Among private profiles supported on the first date and Never, testing unrestricted unilateral deviations, the only zero-debt profile below the critical price is AllNever. At the critical price precisely AllNever and all four quitting surely on the common date have zero debt.
* At every price on this same line there is an original uniform-equilibrium payoff, including for arbitrary fixed row translations of all nonempty-coalition payoffs. Below the critical price an exact absorbing stationary equilibrium uses three recurring clocks.

These are ordinary mathematical statements. No Lean check or unrestricted impossibility claim is attached.

## Setting the joining rewards

Use the first date for the common date. Against such calendars a player waiting on that date gets the passive receipt if any rival quits, and otherwise can attain only zero. Every later unilateral deadline, including Never, has exactly that expected payoff. A different common date allows early deviation as well, which can only restrict the equilibrium set; both equilibria listed at the critical price exist on the first date.

For parameters fixing the four independent quitting probabilities at the first date, prescribe the Quit-minus-Wait difference
$$
 L_i(q)=q_{i-1}-2q_{i+1}-q_{i+2}+k_i\prod_{j\ne i}q_j,
 \qquad k_1=k_2=k_3=2,\quad k_0=s.
$$
For every nonempty rival set A, freely choose the passive reward to i at A, respecting the supplied singleton matrix. Set the receipt at A union {i} equal to the passive receipt plus the displayed difference evaluated at the indicator of A. The difference at the empty rival set is already zero. Multiaffinity gives the formula at every independent mixed opening. Varying s changes only the grand coalition receipt of player 0.

At zero debt, positive prescribed quitting probability requires a nonnegative difference. Write P for the product of the four probabilities. Then
$$
 0\le\sum_i q_i L_i
 =-\sum_{\rm cyclic\ edges} q_i q_j
   -2\sum_{\rm opposite\ pairs}q_iq_j +(6+s)P.
$$
Each pair product dominates P, and the sum of its six weights is eight. Below 2 this forces P=0, then every pair product vanishes. A sole active owner is invaded by the cyclic successor with strictly positive difference. At 2, if P>0 every pair product equals P, so every coordinate is one. All four differences vanish there. AllNever always has zero debt. Compactness of the date's probability cube and continuity of debt give the same statement for zero-debt law limits on this family. For s above 2 all four quitting on the first date continues to work.

## Completing the passive rows

Keep these same joining differences while specifying the hitherto free passive rewards. Let p=(0,1/2,1/2,1/2) be a stationary hazard vector. For each active owner i let j,k be its two active rivals. Choose its passive receipt at the pair jk to be
$$
 12 L_i(p)-G_{ij}-G_{ik},
$$
where the two G entries are the passive singleton receipts. At p the one-stage expected passive receipt W_i, counting zero if all rivals wait, is then 3 L_i(p). For player 0 choose its remaining passive triple receipt to give W_0=7 L_0(p) at s=2. Its coefficient in W_0 is 1/8. Set the remaining free passive entries arbitrarily, prior to applying the joining formula.

Under repeated independent hazards, the expected payoff of waiting forever is W_i divided by rival absorption probability. This is 4W_i/3 for an active owner and 8W_0/7 for owner 0. An immediate quitter receives W_i+L_i(p). Thus each active owner is indifferent, and owner 0 optimally waits at every s at most 2 because L_0(p) increases with s. Every pure stopping deadline is a convex combination of the two comparison payoffs, by geometric survival; hence the full behavioral cap is attained. Every unilateral deviation leaves at least two active independent rivals. Rival absorption therefore has a common geometric tail, which gives uniform convergence of finite-horizon expected average payoffs to terminal payoffs over deviations. Row translations add the same constant to every terminal outcome against every unilateral deviation. For s at least 2 the all-Quit solution similarly absorbs immediately even after a deviation. This proves the assertion across the original signed levels.

The conclusion relies on choosing the passive entries. The same-date near-equilibrium tuples do not by themselves control the receipts of waiting for a later absorption. The relevant unrestricted criterion is `quittingTerminalDebtSumInf_pos_iff_not_exists_uniformEquilibriumPayoff` in `UniformEquilibrium/Quitting/Terminal/TerminalDebtSumInf.lean`.


## A price ray where no selection of three clocks suffices

If a prescribed profile omits any player, its grand outcome probability is zero. Increasing a single grand reward leaves every prescribed payoff unchanged and can only increase the corresponding deviation cap. Consequently a positive lower bound on regret for the entire union of omitted-player profiles persists on the whole increasing price ray, with exactly the same bound. This argument permits arbitrary nonstationary calendars for the other three owners and arbitrary unilateral replacements.

Apply this observation to the W9 open examples with a positive uniform floor on each owner's singleton first-exit mass at sufficiently small regret. The family exists for every hard W9 singleton magnitude. On the same examples a proper two-date equilibrium uses two active clocks at each date. Even a unilateral deviation can then put at most three participants at any single date. Its full payoff and all its response payoffs are therefore independent of every grand reward. Along an unbounded increasing ray of any one grand receipt the exact equilibrium persists and every three-clock selection remains excluded. On the decreasing ray an omitted owner different from the priced owner continues to rule out a grand exit even under the priced player's deviation; for these three choices of omitted owner the original floor persists at every real price. Only omission of the priced owner can benefit from lowering that price. This identifies which three-player selection could repair a decreasing-price boundary and supplies examples where no such selection can cover the entire ray above baseline. [Construction and deletion argument](ASTRA_ARM_SEAM__AN_EXACT_SHORT_PREFIX_AT_A_POSITIVE_PHYSICAL_MINIMUM.md) and [independent review](../feedback/ASTRA_ARM_SEAM__AN_EXACT_SHORT_PREFIX_AT_A_POSITIVE_PHYSICAL_MINIMUM__BY_CODEX_PRICE_SIMPLEX.md).

Astra Escape Consumer independently checked the first-date jump and its three-clock stationary completion. The price-ray deduction in this final section was added subsequently.

## When two W19 sources can be combined by four private clocks

Take two actual four-finite profiles A and B on the same ordered dates. Suppose each player's two marginal laws differ only within a date interval particular to that player, and the intervals of different players are disjoint. Equality outside its interval implies conservation of its total mass inside. A player with no changes needs no interval. The following test permits all four laws and the resulting payoff target to change.

Independently for each owner use its B clock with probability z and its A clock otherwise. Every prescribed first-exit probability and each payoff from a fixed unilateral deadline equals the affine interpolation of its endpoint values, at every z in [0,1]. To verify this, expand the product of the four marginal laws using their signed differences. In any product term involving changes to at least two owners, fix all other draws and integrate over those two differences. Every draw of the earlier-changing owner in its interval precedes every draw of the later-changing owner in its interval. Hence the first exit never depends on the later draw, whose signed mass is zero. This applies equally if an owner outside these two is fixed at a testing deadline, including Never. All multiple-difference terms vanish. The endpoint formula follows. The same proof allows multiple disjoint blocks per owner whenever each signed difference decomposes into zero-mass local changes and blocks of different owners are disjoint.

In particular, if the endpoints are approximately obedient for three original owners and all four at the selected price, the entire path inherits each bound by convexity. The connected graph of original best replies of the fourth owner then gives a same-law response balancing the two weighted pair expenditures if the endpoints have opposite strict orderings for all best replies. For limits, retain the endpoint pure response tuples jointly on the two actual calendars, including both marked probabilities and original monetary receipts, and take a Hausdorff-convergent subsequence of their closed convex hulls. At each z the feasible response tuples are exactly the affine projections of this common limiting convex set. The best-reply graph over z is compact with nonempty connected fibers. If it admitted a separation, the two projected closed parts would cover the interval, and an intersecting fiber would be disconnected. The prescribed tuples also interpolate affinely. This uses physical deadlines, without a public draw between calendars.

There is an exact alternative for returning to the original price. Let d_A(t) and d_B(t) be the original gain of the fourth player's same deadline t over its prescription on A and B respectively. Let K be the closed convex hull of these two-dimensional vectors. The least original regret of this owner along the physical interpolation is
$$
 \min_{0\le z\le1}\max_{(a,b)\in K} ((1-z)a+zb)
 =\max_{(a,b)\in K}\min(a,b).
$$
This is compact bilinear minimax. A maximizing point can be taken on the support face exposed by a minimizing z, hence is a mixture of at most two limiting pure deadline vectors (or a single one for a degenerate convex set). Approximate those vectors by actual deadlines. Thus either the path attains small original regret at a new payoff target, or one and the same private mixture of at most two deadlines has large original gain on **both** endpoint profiles. For a sequence of such pairs with rival debts tending to zero, a vanishing right-hand side gives an original uniform-equilibrium payoff after extracting convergent bounded prescribed values. On a failed table the original four-finite maximum-regret floor g instead yields common gains at least g in the limit.

Apply the condition to the [two-price W19 source](ASTRA_CLOCK_RETUNING__STRICT_SINGLETON_PREEMPTION_AT_A_W19_PRICE_BOUNDARY.md). In its strict two-source alternative admitting no balanced source at the critical price, the two opposite types cannot be realized, even after uniform total-variation errors tending to zero in the marginals, by these disjoint mass-preserving retimings. Coupling bounds every prescribed or single-deadline error uniformly by a constant times the sum of those errors. Distinct material pair dates in one source provide no conservation-of-mass relation between its marginals and the second source. The two-price theorem alone therefore does not establish the interpolation hypothesis or make the right-hand side of the minimax identity vanish. This last section has no independent review.

The physical criterion has a probabilistic form without prescribed blocks. For each i couple its two endpoint deadline draws arbitrarily; take these paired draws independently across owners. Record the closed interval between its paired dates if they differ, and discard the interval otherwise. Let E be the event that two recorded intervals intersect. Conditional on the draws outside E, independently interpolating four Bernoulli endpoint choices gives exactly the same **outcome law** as the single common Bernoulli choice. Indeed the disjoint-interval calculation applies to the two deterministic endpoints per owner, or directly the outcome depends only on the switch of the earliest moving owner unless an earlier fixed clock preempts it. Fixed clocks tying one endpoint cause no problem. After any fixed unilateral replacement the event of intersection among the remaining intervals is contained in E. Integrating shows that every prescribed and every fixed-deadline coalition law is within total variation Pr(E) of its affine interpolation, uniformly in z. Payoff error is at most twice the reward bound times Pr(E). Thus in the strict two-source alternative every choice of physically aligned approximants and independent-across-owners couplings has a positive lower bound on the probability of two owners' retiming intervals crossing, allowing overlapping or nested intervals and ties. Otherwise the preceding connected best-reply proof applies with errors tending to zero. By the union bound at least one of six named pairs witnesses at least one sixth of that floor after a subsequence. No transfer follows solely from the incidence of the 03 and 23 marks at different dates.
