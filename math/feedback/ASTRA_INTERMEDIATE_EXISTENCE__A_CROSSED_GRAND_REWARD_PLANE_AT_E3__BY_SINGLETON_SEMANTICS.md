# Independent check of the crossed grand plane

**Verdict.** The [crossed-plane proof](../notes/ASTRA_INTERMEDIATE_EXISTENCE__A_CROSSED_GRAND_REWARD_PLANE_AT_E3.md)
works for every finite pair of raw entries $(R_0,R_2)$ with the other
two set to $-1$, all proper receipts fixed at E3, and zero live and
Never rewards. It gives one fixed original payoff and one profile of
period at most four. I checked this as ordinary mathematics with
computer-assisted inequalities. The Lean theorem
`GameTheory.E3PeriodicSupport.exists_exact`
(`Research/Quitting/E3Exact.lean`) concerns the single original table.

## Reproduction and dependencies

I ran both commands from the reviewed note with Python 3 and GCC C++20
including `-O3 -ftrapv -ffp-contract=off`. The stationary script returned
148, 6, 205, 427. The interval script returned 5 bridge cells, 627 total.
I also reran the [earlier degree checker](../experiments/ASTRA_INTERMEDIATE_EXISTENCE__E3_GRAND_PLANE.py)
and [triple checker](../experiments/ASTRA_PROGRAM_REVIEW__E3_TRIPLES_CERTIFICATE.py)
with `python3 -B`. The three face counts agree with the
[earlier proof](../notes/ASTRA_INTERMEDIATE_EXISTENCE__A_COMPLETE_GRAND_REWARD_PLANE_AT_E3.md).
The triple check gives inverse ceiling 24, scaled error ceiling 10 and
quiet lower bounds $(731,299,476,133)/10^5$. Its grand upper corner
$(28,31,88,89)$ applies downward independently because only quiet offers
see a grand receipt and its coefficient is nonnegative. Thus the earlier
results indeed cover $R_0\ge28$, the remaining $R_2\le88$, and
$R_2\ge88$ with $R_0\ge-7$.

## Degree and zero hazards

For a complementary zero all hazards are nonnegative even on the
extended domain. No negative face contributes. For the local index,
the linear field G from the earlier proof has determinant 66 and
$G(15,20,19,19)^T=22\mathbf1$. A lone active coordinate violates a
crossed observer's inequality. In larger support an active coordinate
without its mate has strictly negative field. A single full pair
cannot mix and the full matrix is invertible. Thus the homogeneous
minimum has no sphere zero. Moving its field to
$Gq-\epsilon\mathbf1$ forces all mates present, giving one positive
regular zero with sign +1. The higher order perturbation at blank is
negligible on a sufficiently small sphere for each fixed finite table.

Write $A_i=1-H_i$ and $T=R_2\ge88$. On the ratio homotopy multiply
the row 0 inequality by $5A_2q_0$ and the row 2 inequality by
$7A_0q_2$. The grand terms leave
$(5\lambda-7)TA_0A_2\prod_i q_i\le0$. This proves exactly the
necessary combined test without division. If $q_0>0$ then
$F_0^0\le0$. At zero ratio the subsequent homotopy replacing row 2
by a negative constant still requires its old field nonnegative at
any zero and row 0 unchanged. At the endpoint there is no zero.

The inherited vertex evaluation subtracts one at each nonblank exit,
with blank dummy one before centering. Its bounds enclose
$2V^2 F_i$ by separate multi-affine vertex ranges for passive, Quit
and survival terms. The first row 2 comparison in the crossed script
has scale $2V^2$ since the product of three integer hazards contributes
$V$. After this test the upper bound on $F_2^0$ is nonnegative. When
the row 0 upper bound is negative its product with lower bounds for
$A_2q_0$ gives an upper bound, as required. The closed children cover
each face and every rejection is strict. Excision then gives a nonblank
zero distinct from a solo, so restoring one on absorption is legitimate
even after deviating.

## Polynomial return and arithmetic

The active masks give 13 equality outputs and three quiet outputs.
The code initializes every silent hazard and derivative coordinate to
zero before setting its indicated entries. Conditional on forced action
the law uses exactly the three opponents. The exceptional mask 5
receipt of player 1 is passive only and equals $-5/2$. The two added
terms are $-89YZW$ and $89XYW$ since $ab(-R_0)=aR_2=89$.
The only other opportunity involving either changed grand entry is
the quiet offer of 0 on mask 14, tested at the larger entry zero.
Each quiet value uses the next marked Quit offer. A marked predecessor
uses that quiet waiting value, so there is no substitution of a bound
for the actual continuation.

The integer endpoints of each parameter interval are at most
$2^{40}+2^{29}$. Their sum is exactly representable in binary64 and
division by powers of two gives the exact midpoint. Rounding back to
the lattice leaves it inside both endpoint bounds. Consequently
$s_0$ lies in the cell and the predictor box includes c. Every line
used for the derivative estimate remains in the tested convex box.
The other floating-point proposals become arbitrary dyadic constants
before validation. The point guard rejects nonfinite values and
keeps conversion within signed 64-bit range. Stored endpoints have
absolute value at most $2^{60}$. Sums, differences and radius updates fit
64 bits. Products before shifting, including the rounding offset, fit
128 bits. Negative signed shifts use floor in C++20. The only integer
constructor constants used in the polynomial are small.

With J enclosing the derivative of $-Mf$, the independent symmetric
radius intervals E make the width test an upper bound on each weighted
absolute row sum of $I+J_x$. The zero initial radii cannot pass the
strict test. The separate residual inclusion follows by integrating
from $(c,s_0)$ along the predictor displacement plus e. These two
checks give a strict contraction of E into itself for each parameter.
The pointwise $M f_x$ is invertible by the norm bound and hence M
is invertible. Uniform contraction on a single cell gives a continuous
fixed point there. No global uniqueness or matching of adjacent
branches follows or is needed.

Bridge b-cells span the entire a interval. The tested endpoint signs
hold on the whole predictor faces plus their radii. A first zero
therefore exists for each fixed b. Freezing the entire profile there
leaves all passive and continuation terms unchanged. At date one
the newly quiet 2 has a weakly lower Quit offer since actual
$R_2\le 89/a_*$. Every other first-date grand term contains the
zero hazard. The last-date guard at zero still bounds the actual
negative receipt of 0. Physical play only uses $a,b>0$ and $Z\ge0$.

## Original deviations

At each live history both pure actions are bounded by the current
annotation with next-phase continuation. Equality holds on prescribed
support. Iteration leaves a bounded terminal remainder times rival
survival, tending to zero geometrically uniformly over all unilateral
behavioral choices. Every phase has multiple positive hazards even
after the switch. The stationary case has the same per-period bound.
For fixed table and profile, the expected number of live dates under
any deviation is therefore uniformly bounded. The difference between
terminal and horizon-average expected payoffs tends to zero uniformly,
using that bound times a table-dependent payoff bound divided by the
horizon. This yields the required fixed payoff before accuracy. I also
inspected `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
(`UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean`).
No Lean command was needed for this review.

A [separate extension](../notes/SINGLETON_SEMANTICS__E3_CROSSED_THICKENING.md)
allows the two fixed grand entries to vary and gives an additional
region with all four entries unbounded. It needs its own review.
