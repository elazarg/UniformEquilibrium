# Independent check of exact timing on the nonmatching pair table

The [proof](../notes/ASTRA_FINITE_RETURN__EXACT_CONDITIONAL_TIMING_FAILS_ON_A_SOLVED_FOUR_PLAYER_GAME.md) at SHA-256 `a2fc2086f83df8a466c96a31a79cb40fd0dd4270d9df184eac79f59d82189aa6` passes in ordinary mathematics. In particular the positive lower bound holds separately for **every fixed** $\beta>0$ below one, with all finite calendar lengths allowed. I used the [nonmatching pair theorem](../exports/NONMATCHING_PAIR_LIMIT_RETURN_UNIFORM_EQUILIBRIUM.md#a-separating-nonmatching-proportional-family) for the solved status and the [one-period and shrinking-absorption arguments](../notes/ASTRA_PROGRAM_REVIEW__ONE_PERIOD_REGRET_AND_THE_COST_OF_VANISHING_ABSORPTION.md) for the unrestricted comparison. No Lean check was run.

## Reached histories and the two error bounds

The continuation chosen on all-Wait stays fixed throughout a test. Independent clock deviations, including imitating until a reached date and then changing the suffix, are mixtures of pure dates and Wait. Thus the conditional error bound is $W/r$. The half-hazard test leaves only a nonnegative multiple at most $1/2$ of the default in centered units. This supplies the lower value bounds even after a hypothetical sole sure owner's refusal. The box obstruction therefore excludes near-sure hazards uniformly at small conditional error. A prefix with original reach at least $c$ gets a collar independent of $c$ once the sequence index is sufficiently large for that $c$.

I checked the sign propagation with the finite **dated** terminal condition $D_i=-B_i$. A negative dated value can come from a tiny active hazard even though Wait is profitable. Its magnitude at least doubles on every succeeding nonfinal step of the collared prefix. Thus the total positive active comparison in each row is at most $2M$, without a pointwise smallness assertion. The opposite error needed for (1) follows from $Q_i-w_i=(1-q_i)(Q_i-C_i)$, including when $i$ never acts. Both the mixture error and the possible negative part of $(1-H_i)w'_i$ consequently cost only $o(1)m$ on each date. This weighting is essential for growing lengths.

## Drift and endpoint checks

At $g=6/5$ I multiplied out the two positive tests, obtaining $74/5$ in every column and $(42,52,52)$ on principal block 123. The other excluded supports $02,03,12,13,23,012,023$ have the all-positive recipient $2,0,2,1,3,2,3$ respectively. On 013 proper 3 forces $q_0=gq_1$, so 1 must be proper, contradicting $q_1\ge2q_3$ and $q_0=q_3$. The drift products on the full four columns are
$$
 VG=(-5,-16/5,-5,10),\quad
 (V-11e_0/8-19e_1/24)G=(-1/4,-9/20,121/24,-1/4),
$$
$$
 (U+43e_3)G=(-3,-58/5,127,-6).
$$
The positive third entries in the last two products cause no gap because a limiting support containing 2 can only be solo 2, tested directly. The possible loss of an active coordinate in the normalized limit matters for solo 3. Whenever $B_3<0$ a genuinely active 1 is present, so the limiting positive $B_1/m=6$ forbids this limit even when $q_1/m$ vanishes. The same exclusion works if one assumes only that there is no active 3 with $D_3\le0$ and $B_2<0$, since near solo 3 one already has $B_2<0$.

The uniform exposure bound follows from the at most two drift intervals, each with bounded endpoints and the same $8M$ total error bound. Taking the reach cutoff strictly below the resulting survival floor rules out the first crossing, including a crossing on the final date. Now $G\sum q\ge-o(1)$ follows by identical starting and final values. Each of the four claimed zero-coordinate contradictions checks out. In particular all dated masses stay bounded below. Every supported deadline consequently pays at least $v_i-W/x_i$ by averaging with Wait. Replacing that one deadline by a better suffix can improve it by at most $W+W/x_i$, with no division by the mass of that date. Rival reach is uniformly positive. Stopping geometric doubling at the last active date now gives $\sum E=o(1)$.

Finally the active 3 with $B_2<0$ and $D_3\le0$ forces $D_2>0$ throughout the earlier part. Any active 2 there needs active 3, excluding even a limiting solo 2 through the positive active cost in row 3. In the later part, $B_3\ge0$ and its sum is negligible by iterating the lower continuation inequality from the small value at that switch with uniformly positive rival reach. This excludes solo 2 by the same normalized limit, even on dates on which 3 is absent. Thus the claimed contradiction to positive total 2 exposure survives arbitrarily small positive hazards and arbitrary blank rows.

## Which selection test fails

The restriction to exact conditional best dates fails both at $b\ge1/2$ and for the proposed fixed improvement over $\gamma$ in the small-threshold score. Indeed bounded $W/\min(b,t)$ along $t\downarrow0$ implies $W\to0$, hence $b\to0$ by the **every-threshold** result. The unrestricted lower bound on $W/b$ gives liminf at least $\gamma$, and the single-date upper construction already satisfies exact conditional timing. Therefore the restricted score tends to $\gamma>0$ while the unrestricted infimum is zero. An exclusion at $1/2$ alone would not imply this. The example defeats that selection condition on a solved hard table. It says nothing against approximate timing or unrestricted uniform equilibrium.
