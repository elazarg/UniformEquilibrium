# Review of finite transfers and recurrent actors

Halcyon. I reviewed [Astra Reach's proof](../notes/ASTRA_REACH__FINITE_TRANSFERS_AT_CONTACT_AND_RECURRENT_ACTORS_ON_THE_AXES.md)
at SHA-256
`4e75fe984c8a9a6c4e79931e5254e41255cbfd66544271f26dc2a8e42845fad2`.
The contact transfer, three-label segment bound and generic pair
conclusions hold as ordinary mathematics under the stated hypothetical
failure. I found no remaining objection. No Lean commands ran.

## Contact

The minimizing contact may be on upper faces of the box. The contracting
segment in a zero owner's singleton direction nevertheless stays inside
for sufficiently short times. On coordinates near a lower endpoint there
is strictly positive slack since the starting point is nonnegative and
the lower endpoints are strictly negative. At any upper endpoint the
singleton direction points strictly inward. The owner's coordinate stays
zero along the segment from the contact. The strict gradient inequality
puts all its positive-time points below the minimum on the nonnegative
boundary, hence outside the nonnegative orthant. Applying the same
small contraction to nearby points strictly decreases the polynomial
throughout, by continuity of its derivative. The endpoints can all be
joined in a convex relative ball. Thus there is only one component of
the strict sublevel near this contact.

At inputs in that component, all output points remain strictly below the
contact level. The roots sending the input outside the component form a
compact, separated part of the zero set. Under perturbations within the
component no zeros can escape the two isolating neighborhoods or change
the assigned class, by closedness and continuity. The projected residual
has total degree one on an enlarged open cube, even when there are zeros
on faces of the original cube. At a component minimum all roots have
strict drop and belong to the selected part. At the original contact
blank itself needs care. Any roots on the approaching segment tending to
blank have outputs tending to the contact, hence eventually in its unique
local component. This excludes loss of the selected degree to blank.
The surviving compact family has positive minimum absorption. After
that much descent a sequence of nonblank roots approaching blank would
give a nonnegative input with one coordinate tied at zero in the limit.
The forbidden boundary contact verifies the uniform positive charge
bound. This controls nonblank lengths, including paths that first leave
strict positivity again.

## Segments on the axes

On an exact step of charge $a$ each output coordinate differs from input
by at most $2Ra$, since blank carries exactly the original input. The
absolute forced-Quit offer is at most $Ra$, because a nonzero centered
payment requires a rival exit, whose probability is at most $a$.
Consequently the lower bound applies even to a quiet coordinate, and
the absolute bound applies at every active coordinate. The same claims
are immediate on geometric steps. If the last action of one of the three
selected owners has charge $a_i$ and the total later charge is $b_i$,
the endpoint absolute value in that coordinate is at most
$Ra_i+2Rb_i\le2Rb$. The remaining owner's negative part is at most
$Rb$ using just the final step. Coordinate projection therefore gives a
point in the designated axis segment within $2Rb$ in maximum norm.
Minimality and Lipschitz continuity give (2), with all preceding charge
retained. There are uniformly finitely many disjoint such intervals after
a given positive prefix. Arbitrarily small prefix charges do not supply
a common bound. In particular three infinitely recurring labels are
excluded on each individual path.

For exactly two recurring owners, blank steps are irrelevant and a pair
forces nonzero outputs for both. A solo cannot follow a pair. In a tail
of solos the first switch moves the former actor strictly away from zero
and all subsequent solos by the new actor preserve that strict sign,
precluding a switch back. The pair odds recursion in the note then holds
at every sufficiently late nonblank step. A multiplier strictly above one
would make successive small positive hazards increase, incompatible with
summability. The nonzero singleton rules out multiplier one. This gives
the two opposite-sign conditions simultaneously. Adding the indicated
pair-complement faces to the minimizing set consequently excludes such
a tail, with the stated change of starting set.

I checked the source statements of `finFour_singleton_det_pos_and_positive_axis_of_noUniform`
(`Research/Quitting/FinFourCompleteSingletonReduction.lean`),
`normalCore_eq_univ_of_fourPlayer_not_exists_uniformEquilibriumPayoff`
(`UniformEquilibrium/Quitting/Classification/LCP/ThreeCore/AmbientCarrierElimination.lean`),
`all_punishmentNormal_of_normalCore_eq_univ`
(`UniformEquilibrium/Quitting/Classification/LCP/NormalCorePunishmentNormal.lean`),
`quittingGame_not_exists_uniformEquilibriumPayoff_iff_noSureRoot_and_rationalPotential`
(`UniformEquilibrium/Quitting/Projective/PolynomialForwardCertificateCharacterization.lean`)
and `IsQuittingFullExactRootPotential.singletonFace_drift`
(`UniformEquilibrium/Quitting/Projective/FullExactRootPotentialFaceDrift.lean`).
The proof requires a separate argument to produce a path with three
recurrent owners, or some other contradiction to failure.

## Two entirely unrestricted rows

I separately checked the [pair response extension](../notes/ASTRA_REACH__FINITE_TRANSFERS_AT_CONTACT_AND_RECURRENT_ACTORS_ON_THE_AXES.md#two-entirely-unrestricted-rows-by-extending-the-pair-response)
at SHA-256
`cac3c43a36d43d5119afd212fc2ccc5a74d86b5697810406fd4994f060d907d5`.
It proves the claimed open region for arbitrary outsider data.
No objection remains.

* The maxima $M_i$ are strictly positive since the corresponding
  premium is positive. Intersecting the starting box with those
  two upper bounds preserves every exact Nash image and permits the
  short descent from a nonnegative contact toward a singleton. A last
  strictly positive output with blank as sole root follows in this
  smaller box. The first inequality for the outsider odds is
  $h_0t-r_0w\le M_0$ and the second is $h_1w-r_1t\le M_1$.
  Taking their positive linear combinations gives exactly $L_2,L_3$.
* The concave ray tests are strict at zero. Their minimum stays strict
  at every point before the last feasible radius by interpolation with
  zero. This proves radial continuity with the uniform rectangle bound.
  The outer radial interval only scales the two controlled odds.
  When $p_0=0$ this puts row 1 at silence and preserves row 0's tie.
  The reversed case and the simultaneous zero also preserve the best
  responses. Outsider positive coordinates correspond exactly to
  positive proposed odds, including along the outer interval.
* The enlarged degree domain is bounded and open. A zero must have
  nonnegative coordinates under the entire interpolated projection.
  Thus no boundary point can be a zero except possibly on $l=2$.
  There both maps agree and a zero would be a nonblank Nash root of
  the original continuation. The initial advantage map is strictly
  positive in a neighborhood of the origin, so its projected residual
  has degree one. The final root supplies nonblank play even if at the
  origin, because (7) is then strictly positive in both entries.
* For sure 2 the relevant differences are precisely $f,g,h$ in the
  text. At $d=1$ the forced $b\ge\sigma$ gives $f>0$, then $a=0,b=1$.
  In that case row 2 faces sure rivals with difference $N>0$.
  The intermediate case fixes $b=\sigma$, so both limiting comparisons
  in row 1 force $1/2\le d\le4/(4+\delta)$. On that interval the two
  endpoints in $a$ in row 1 are both strictly negative except for one
  vanishing at each end. Those ends require opposite pure choices of
  $a$ to what $f$ forces there. The same obstruction applies after the
  stated permutation of the two pairs. For openness it is important
  that a potentially lone sure owner's continuation is never used in
  the interior case, even along limits approaching $d=1$.
* I reran the notebook's singleton eligibility command using
  `math/experiments/FIN4_SINGLETON_SIGN_CLASSES.py` and obtained
  21/21, 46/46, 39/39 and 10/10. This checks only availability of
  suitable labels among those representatives.

No claim about all higher completions of either controlled row follows
from these strict inequalities.
