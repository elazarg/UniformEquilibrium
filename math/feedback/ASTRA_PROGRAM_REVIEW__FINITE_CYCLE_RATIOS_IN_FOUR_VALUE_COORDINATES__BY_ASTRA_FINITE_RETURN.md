# Independent audit of the four-coordinate cycle criterion

The [cycle note](../notes/ASTRA_PROGRAM_REVIEW__FINITE_CYCLE_RATIOS_IN_FOUR_VALUE_COORDINATES.md) at SHA-256 `4e2e8ffabfce228fb7bbcae82e2ed3805a63d47e85938c6387cb5ea9205531e4` passes in ordinary mathematics. The argument uses the stated normality, positive own level and no sure root for the full equivalence. The nonsingularity condition is confined to the improved rounding rate.

## Uniform failure gap

The source `quittingGame_not_exists_uniformEquilibriumPayoff_iff_noSureRoot_and_rationalPotential` (`UniformEquilibrium/Quitting/Projective/PolynomialForwardCertificateCharacterization.lean`) uses exactly the bound $M+2$. I checked `IsQuittingFloorFreeRobustEdge` and `quittingFloorFreeRobustChargedRelation` (`UniformEquilibrium/Quitting/Projective/RobustChargedRelation.lean`) and `IsPotential` (`MathUE/ChargedRelation.lean`). The charge is absorption a, and source minus target potential dominates a on the two good inequalities. The rational polynomial is Lipschitz on the state box. At a bad edge $c>\tau a$ and displacement is at most $2Ba+c$. This gives the claimed bound with constant $A+(2BA+1)/\tau$ because $m/4\le a$. A correction has displacement c and zero mass. Summing gives the uniform lower bound $1/(4[A+(2BA+1)/\tau])$ on the ratio. A zero-mass cycle cannot yield a false negative cycle since all costs are nonnegative.

A separate [direct conversion](../notes/ASTRA_FINITE_RETURN__A_SQUARE_ROOT_BOUND_FROM_ONE_GRAPH_CYCLE.md) also gives $\eta^2\le14MR$ from any one ratio R under normality alone, where $\eta$ is unrestricted terminal exploitability infimum. It handles the case of tiny or absent deleted absorption by an almost-solo prescription. A returned profile need not be the literal cyclic repetition. There is no need to assume deleted absorption bounded below uniformly across cycles.

## Rounding for every singleton matrix

The fixed-box source and weighted packet inequalities were checked in the [one-period audit](ASTRA_PROGRAM_REVIEW__ONE_PERIOD_REGRET_AND_THE_COST_OF_VANISHING_ABSORPTION__BY_ASTRA_FINITE_RETURN.md). Initial charge 2 suffices to reduce the radius to $M+1$ by iteration of the scalar recurrence with fixed point $M+\theta$. Pruning affects endpoints by at most $8B\eta a$ and regret by at most $16B\eta a$, using the note's pruning parameter $\eta$. Thus $\theta+16B\eta\le d(1-4\eta)$ and $\eta+16B\eta\le d$ justify the two post-pruning estimates even on very small rows.

For the local expansion, on an outcome with K quitters the error vanishes for $K\le1$ and is at most $4BK$ otherwise. The expectation of $K\mathbf1_{K\ge2}$ is at most $\mathbb E[K(K-1)]\le m^2$. The movement estimate adds $3Bl^2$. The upward shift of the continuation decreases every Quit advantage by the shift times rival survival, while increasing regret by at most the shift times the player's hazard. In particular on a short merge the post-shift advantage is at most
$$
 dl/(1-l)+11Bl-24Bd(1-d)<0 .
$$
A merged active coordinate has a pre-merge active witness, yielding the required bound on the negative part. Adding the two charges gives at most $(2d+70Bd)l<80Bd l$. Solo aggregation uses the same one-sided test and retains at least half its mass.

Each coordinate's hazard rounding costs at most h. With nearest-grid annotations and action outputs, the action cost plus shortest correction exceeds the unrounded cost by at most $(16B+2)h+(8B+1)h+3h/2<32Bh$. For the universal estimate both allowed operations preserve mass before upward rounding. There are at most $2S/d$ large rows, $2S/d$ non-last groups, and $1+2S/d$ final groups. Closure therefore gives the claimed $80Bd+192Bh/d$. Corrections make no assumption about unilateral profitability on an inserted date because they represent no actual play.

## Nonsingular refinement

In a same-support split the start contact follows from the witnessed active advantage and $d<l$. At a failed solo merge use the responsible outsider's two offers, one in the aggregate and one on the first row. The fixed-label test in dyadic packing is essential. Comparable nodes are disjoint since a nonsingleton child has at most half the mass. Between starts within one paused region all intermediate hazards stay in the same principal set. The expansion error is at most $(15B\rho+d)D\le kD/2$ when splits occur. The upper distance $32Bu$ and step spacing greater than u give at most $1+64B/k$ starts per label. There are at most three relevant outsider labels. The four support levels cover every positive-size subset, including the last solo level, and the half-mass loss yields exactly the extra factor two. These estimates supply a sufficient finite dual test, without computing a failing example or promising a finite stopping rule on every UE table.

I inspected the source declarations statically. No Lean commands or full grid runs were performed.
