# Full terminal regret separates stationary hazards from blank

**Ordinary-math handoff.** Fix any finite nonempty player set of cardinality $n$ and any signed finite quitting table with zero live and Never reward. Let $M\ge1$ bound the absolute original entries, $s_i=r_i(\{i\})$, and $G_{ij}=r_i(\{j\})-s_i$. For stationary quit hazards $q_i$ put $h=\sum_iq_i$. Let $e\ge0$ bound each player's terminal gain from a unilateral replacement. In fact just the two replacements immediate Quit and literal Never suffice.

For $0<h\le1$ put $y_i=q_i/h$ and $g_i=(Gy)_i$. Then
$$
 g_i\ge -e-6Mh,\qquad y_i g_i\le(1-y_i)(e+8Mh).                 \tag{1}
$$
Consequently $\operatorname{r0Margin}(G)\le (2n-1)(e+8Mh)$, using the repository's homogeneous violation. No ratio between terminal regret and hazard is assumed. Every limit of the normalized directions of nonblank shrinking stationary products of vanishing regret solves the homogeneous singleton complementarity problem. Thus an $R_0$ table has a positive regret floor near the punctured all-Continue corner. If some $s_i>0$, the corner itself has regret at least $\max_i s_i$. If instead all $s_i\le0$, AllNever is an equilibrium and the punctured statement still holds.

## Original payoff proof

At a fixed date let $a$ be its probability of at least one exit, $b_j$ its probability of exact singleton $j$, and $c$ its probability of two or more exits. Independence and the elementary pair union bound give
$$
 h-h^2/2\le a\le h,\qquad c\le h^2/2,\qquad
 \sum_j(q_j-b_j)\le\sum_j q_j\sum_{k\ne j}q_k\le h^2.
$$
At $h>0$ eventual absorption is certain, and the terminal payoff $V_i$ is the single-date unconditioned reward divided by $a$. Comparing its numerator with $\sum_jq_jr_i(\{j\})$ costs at most $M(h^2+c)$. Replacing denominator $a$ by $h$ costs at most $M(h-a)/a$ in the normalized average. Since $a\ge h/2$, this gives
$$
 |V_i-s_i-g_i|\le4Mh .
$$
Immediate Quit pays $s_i$ unless some rival acts on that date, of probability at most $h$. This yields the first inequality in (1). If $y_i<1$, the rivals alone have total hazard $h(1-y_i)>0$; they absorb almost surely against literal Never. Applying the same singleton estimate to the deleted vector gives its terminal payoff as $s_i+g_i/(1-y_i)$ up to $4Mh(1-y_i)$. Comparing that payoff with $V_i+e$ and multiplying by $1-y_i$ proves the second inequality. If $y_i=1$, $g_i=G_{ii}=0$ and the inequality holds exactly, without division or evaluating a nonabsorbing rival stream. For each fixed product the raw row level $s_i$ cancels between the honest and deleted payoffs only when the latter absorbs; the separate vertex argument is essential for signed levels. At $h=0$ honest and Never pay zero in the original units.

The homogeneous violation in MathUE is $(\sum_i y_i g_i)_+ +\sum_i(-g_i)_+$. The first summand is bounded by $(n-1)(e+8Mh)$ and the second by $n(e+6Mh)$. Compactness of the simplex and (1) also give the qualitative statement directly. If a direction is a simplex vertex $j$, the first inequality forces its column $G_{*j}$ to be nonnegative and $G_{jj}=0$, already a homogeneous solution. An $R_0$ matrix excludes it without an additional assumption on individual singleton signs.

## Scope of the suggested formalization

A reusable first target is (1), or just its compactness corollary for genuine terminal gain. The entry points already checked in source are:

- `quittingRootAbsorptionMass_mul_stationaryTerminalValue` in [Stationary/Gain.lean](../../UniformEquilibrium/Quitting/Stationary/Gain.lean) gives the honest stationary identity.
- `quittingStationaryUnilateralCap_eq_max_div` and `exists_quittingTerminalPayoff_update_stationary_eq_cap` in [Stationary/MinMax.lean](../../UniformEquilibrium/Quitting/Stationary/MinMax.lean) identify the original stationary cap and an attaining unilateral replacement.
- `r0Margin_le` and `r0Margin_pos_iff_isR0Matrix` in [R0Margin.lean](../../MathUE/LinearProgramming/R0Margin.lean) consume the simplex bound.
- `singletonLCPFeasible_of_stationaryEndpointNash_tangent` and `exactStationaryEndpoint_or_nearAllContinue_of_stationaryApproximable` in [ApproximabilityCompactification.lean](../../UniformEquilibrium/Quitting/Stationary/ApproximabilityCompactification.lean) treat endpoint Nash errors. The present proof tests actual infinite-horizon unilateral replacements and does not require endpoint error to be little-o of hazard.

The remaining compact support-face adapter additionally needs limiting positive-hazard solo and sure comparisons. For a limit with at least two active owners, rival absorption remains uniformly geometric, so the original stationary Bellman comparisons pass to the limit. A single active owner's *rivals* retain positive deletion absorption, which permits testing their immediate Q/Never comparisons, while that sole owner's deletion requires a separate argument. These are additional hypotheses in the [one-ratio W7 application](FIN4_ORIGINAL_SOURCE__ONE_JOINING_RATIO_REQUIRES_FOUR_STATIONARY_OWNERS.md#original-signed-payoff-and-limiting-profiles). This handoff adds no Lean declaration.
