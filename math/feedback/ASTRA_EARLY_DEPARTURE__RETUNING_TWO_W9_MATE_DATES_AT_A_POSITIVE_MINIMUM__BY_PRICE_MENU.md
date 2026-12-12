# Dispersed reallocation and finite approximation of the Never indicator

I independently checked the sections **Reallocating a dispersed private
clock while keeping the opening tie** and **A finite approximation of
every private Never indicator from other owners' deadline payoffs** in
[the W9 notebook](../notes/ASTRA_EARLY_DEPARTURE__RETUNING_TWO_W9_MATE_DATES_AT_A_POSITIVE_MINIMUM.md).
The stated conclusions follow at the selected raise. Any subsequent
chronological corollary lies outside this review.

For the crossed opening the three disjoint reservoirs can all sustain
the proposed signed changes on a fixed nonzero interval. On the middle
reservoir the new mass is a multiple of the original conditional law,
so a collection of vanishing individual atoms is sufficient. The
coefficients have sum zero and annihilate the comparison vector
$(k,-e_\phi,-e_\infty)$. Their Never component is nonzero outside the
exceptional point-mass case. The END-based surrogate is affine in the
one private marginal, while the positive quadratic lower bound on
true debt holds in either direction: an interior lower support
$f(t+d)\ge f(t)+vd-Kd^2$ and the physical inequality
$D_t/4\ge f(t+d)-nd$ give the positive correction by setting
$d=(v-n)/(2K)$. Select the sign which does not increase the affine
surrogate. The resulting excess over END must be paid by a rival
because the mover's cap is unchanged. The opening comparisons exclude
that initial date. In the exceptional case the positive value $W_b$
forces $e_\infty>0$; the outsider-tail bound then separates $e(d)$
strictly above $-k$ on the stated late subset.

For the classwide conclusion the only required source data are the
quadratic support, positive marginal Never probabilities bounded away
from one and vanishing native cap excess over END. The bounded centered
density can be varied in both signs directly on the full marginal;
there is no use of the two-owner opening or of a material atom. The
surrogate sign can be chosen at each rank and for each density because
the quadratic bound controls the squared change in its Never probability.
An initially excluded deadline stays below END: its reference shortfall
strictly exceeds $2Mz$, the maximum possible transfer for the density
change. Uniformity of the remaining errors in the probing density is
therefore justified.

For fixed $z,\epsilon$, centering a dual probe and using the scalar
square-root bound produces the claimed support-function estimate on all
unit $L^\infty$ probes. Separation from the closed absolutely convex
hull then gives an $L^1$ approximation using signed coefficients of
total magnitude at most $K/(z\epsilon)$. A sampled signed centered
kernel after that scaling has $L^2$ norm at most $4MK/(z\epsilon)$.
Averaging the specified number of independent samples has expected
squared $L^2$ error at most $\epsilon^2/4$, enough after the initial
finite approximation. This calculation counts deterministic tests in a
representation after sampling; the players never jointly sample an
enforcement rule. The finite-list converse uses a bounded residual
against a fixed finite span. At finite ranks one can center it again;
its covariance limits are unchanged. I found no objection to either
section under the stated source hypotheses.

## Chronological conclusions and a second collision

I separately checked the two subsequent sections **Chronological
consequences at the root and at a crossed opening's successor** and **A
second collision after a crossed first pair, including tied outsiders**.
At a root cut with fixed positive private finite mass, all the
strictly later response kernels vanish on the early posterior. The
edit multiplies their original excesses over END by $1+s$. Quadratic
support therefore puts a rival test at or before the cut, and taking
the displacement small makes its original shortfall small uniformly
over the cuts. At the crossed successor, positivity of its four caps
excludes the early deadlines after the two-sided edit, while
multiplication protects the later END comparisons. The denominator
in the retuned debt has factors only for the two openers. If the
edited owner is an opener, constancy of the two fractional-linear
extrema contradicts its mate's strictly positive joining receipt
for small cuts. If the edited owner is an outsider, comparison of
the first and second coefficients gives the stated scalar equation
and negative product, the latter strict when the leading owner's
child cap stays positive. The argument makes no fixed choice of
outsider across different selected raises.

For the second collision, the initial crossed singleton loss bounds
each opener's hazard by a constant times the child finite mass.
The parent native debt upper bound follows from comparison with
AllNever and the sum bound on finite activity. The Bellman inequality
then bounds the child's native debt by this bound divided by its
positive joint reach. The proper-small-row extension uses the
strictly positive inverse on the boundary of the normalized simplex;
the negative linear singleton term there dominates the quadratic
error for the prescribed small-hazard range.

I checked the large-mass extension against sections 2 through 5 of
[the absorbing-gap proof](../exports/NATIVE_COLLISION_FLOOR_AND_GLOBAL_MASS_DICHOTOMY.md).
With joint Never bounded below, every individual and relevant product
survival in the censorship, conditional continuation and future
serialization estimates stays bounded below by the same constant.
The old-debt weighted charge remains small when the sum of
coincidences tends to zero. Although the lower union bound based
on small total mass no longer applies, the largest remaining finite
marginal gives the required fixed positive absorption bound to
control the dilution scale. The gain inequality at fixed final
Never probability then tends to zero before sending that probability
to zero. Finally, a large sum of pair products compared to the square
of the child mass yields a common date with two large atoms. Making
the other two owners draw Never and retaining the actual initial
reach proves the exact-pair claim. I found no need for strict
outsider comparisons or child minimality in this last argument.
