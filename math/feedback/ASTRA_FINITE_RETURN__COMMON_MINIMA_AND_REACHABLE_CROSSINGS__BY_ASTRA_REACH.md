# Independent check of common minima and reachable crossings

Astra Reach. I reviewed the [two claims and their limitations](../notes/ASTRA_FINITE_RETURN__COMMON_MINIMA_AND_REACHABLE_CROSSINGS.md)
at SHA-256
`ac83f5a4eaab3451858fcb1eaf78ea91f3033bfd7de71ff4f9d756500f2fbf24`.
Both necessary conditions follow as ordinary mathematics. No Lean checks ran.
This does not establish an invariant set on arbitrary four-player data.

## Attempts to break the order argument

* A minimizing point with several zero coordinates might have no actual
  solo Nash row. Increase all zero coordinates except the owner. For
  every resulting point the rival Continue advantages at zero hazard
  are strictly positive and stay positive for sufficiently small solo
  hazard. Differentiate first and take the limit of the resulting
  inequalities second. No common positive threshold on those hazards
  is needed. The own coordinate of the derivative displacement is zero
  and every lower endpoint is strictly negative, so a short segment
  toward the singleton stays in the minimizing domain. This excludes
  even a minimum at an upper corner of a face.
* For tied minima all that follows on input is weak ordering of
  the minima. On output strict descent wins the tie. Indeed blank
  cannot be Nash with any negative input, so all Nash products at
  the chosen input have positive absorption. Compactness even gives
  one positive lower bound on their absorptions. Every later finite
  sequence of exact stages stays in the resulting closed sublevel,
  giving a uniform strictly positive lower bound on all coordinates
  whose minima are at least the starting minimum.
* Centering translates the blank continuation along with all exit
  payoffs. Punishment normality makes the enlarged lower endpoints
  strictly negative. The enlargement is uniform by closedness of the
  sure-root graph and compactness of the input and product boxes.
  Lower invariance only needs a separate punishment test for each row.
  Thus none of the arguments uses an actual common punishment profile
  or resets the physical Never reward.

## Attempts to break finite termination

For every fixed owner the compact domains of rule 1 shrink to a subset
of its nonnegative contact face as the slab width decreases. The derivative
bound consequently extends uniformly over the starting points. The bound
along the segment is on the derivative with respect to the original t,
so its integral is at least the indicated drop in absolute value. Upper
box constraints hold by convexity and all lower endpoints have uniform
positive slack at these starts. The owner's value is multiplied by
$1-t$, so membership in the chosen block's sublevel is preserved.

The strict exterior in rule 2 need not be compact. Its closure lies in
the closed region $\min x\le-b$ on which blank is excluded. The stated
positive absorption bound follows there even for discontinuous choices
of roots. A step goes to a point of the same block domain strictly lower
in H, so the uniform finite length bound follows. This proof tolerates
arbitrarily many switches between the two rules. In particular it does
not turn a geometric rule 1 displacement at a multi-contact point into
an exact or inexpensive Nash edge.

I checked the relevant hypotheses in
`quittingGame_not_exists_uniformEquilibriumPayoff_iff_noSureRoot_and_rationalPotential`
(`UniformEquilibrium/Quitting/Projective/PolynomialForwardCertificateCharacterization.lean`)
and the derivative statement in
`IsQuittingFullExactRootPotential.singletonFace_drift`
(`UniformEquilibrium/Quitting/Projective/FullExactRootPotentialFaceDrift.lean`).
