# Signed boundary audit

Pass for the [signed theorem and component transfer](../notes/ASTRA_PROGRAM_REVIEW__A_SIGNED_BOUNDARY_TEST_AND_PROGRAMME_VERDICT.md),
SHA 09078428ee9fa16141c5d0d0022884d32d7560a4a0a418c2d93f9310dcde8c2a.
Ordinary mathematics. I inspected the source statements
`normalCore_eq_univ_of_fourPlayer_not_exists_uniformEquilibriumPayoff`
(`UniformEquilibrium/Quitting/Classification/LCP/ThreeCore/AmbientCarrierElimination.lean`),
`all_punishmentNormal_of_normalCore_eq_univ`
(`UniformEquilibrium/Quitting/Classification/LCP/NormalCorePunishmentNormal.lean`),
and `quittingGame_not_exists_uniformEquilibriumPayoff_iff_noSureRoot_and_rationalPotential`
(`UniformEquilibrium/Quitting/Projective/PolynomialForwardCertificateCharacterization.lean`).
No Lean checks ran.

* The padded upper corner causes no loss. A solo motion from a lifted
  contact stays in the box and moves inward at every upper bound.
  The gradient is nonpositive there, so its contribution to the
  displayed inequality is nonpositive. At a multiple contact any
  individual zero coordinate can be increased. A downward perturbation
  of all tight inputs fits strictly above the lower box bounds.
  At a sure root in the limit, lowering to punishment levels weakly
  favors the sole sure quitter and leaves everyone facing a sure rival
  unaffected. Compactness thus excludes sure roots throughout a
  sufficiently small perturbation.
* At an approaching blank, every member of I is proper or quiet.
  Waiting then gives $P_i-Q_i\ge tH_i>0$ irrespective of its own
  hazard. The one-sided sign hypothesis forces nonnegative passive
  numerators, contradicting the negative linear gradient test with
  a quadratic remainder. The limit comparison uses only proper
  products. The nonnegative output of every limit has strictly lower
  potential and hence is strictly positive. Thus tight coordinates
  strictly wait, uniformly by compactness. At the possible remaining
  pair the two self-derivatives vanish, the two cross-derivatives are
  strictly negative and the quiet equations are the identity. This
  gives local degree $-1$ versus total degree one on the enlarged cube.
* For an exterior component, its closure minimum is below the boundary
  level and therefore belongs to that same component. Component
  membership here is relative to the closed box. All exact stage
  outputs stay in that box by convex interpolation. At a fixed input
  the root graph is compact with image strictly below the level.
  Distinct target components separate its disjoint compact root sets.
  This separation persists locally in the input, including one-sided
  neighborhoods of corners. Excision and homotopy in those relative
  neighborhoods give the stated degree transfer. It does not eliminate
  transfers to other exterior components.
* For the example the full matrix on the supplied vector gives
  $(1,4,10,28/5)$, and the 123 principal gives $(2,1,8/5)$.
  The claimed signed rows are exactly the common members of the two
  listed principals. Taking positive factors below one on these rows
  preserves the strict comparison condition but permits negative
  punishment caps. The [older positive-tie argument](../notes/CODEX_ROOT__FIN4_METHOD_BOUNDARIES.md#positive-ties-on-the-actual-crossing-row)
  needs a nonnegative cap minimizer. At negative $b_i$, the earlier
  crossing inequalities $P_i>Q_i>d_0$ can coexist with
  $Q_i=\alpha_i P_i$ and $b_i=-(1-\alpha_i)P_i/H_i$ for
  $0<\alpha_i<1$. The [minimum-Never source](../exports/NONNEGATIVE_MINIMUM_SOURCE_PENCIL_REDUCTION.md)
  likewise requires nonnegative data at the minimum. I found no direct
  subsumption by these two results. This comparison leaves open
  coverage by other methods.

## The transfer falsifier and second step

Pass for the appended example at SHA
38e9936799a206ee1aa7fe0dd00741fc0d37118cc5e16716fb2adf95fe33ca11.
When 3 is sure the passive loss of 2 forces 2 sure regardless of
continuation, and 3 then strictly prefers waiting. For any other sure
candidate at punishment, x or y, the sign comparisons on 0,1,2 still
hold because their continuations are nonnegative. If 2 is sure, 3
must wait and then 0 and 1 quit surely, contradicting 2's comparison.
A sure 0 forces a sure 1. With 1 sure the two ties force
$q_2=.3-.25q_0$, $q_3=.6+.2q_0$. The remaining comparisons require
$q_0\ge12/19$ and $q_0\le22/41$, impossible.

At x a nonblank solution requires 3 active, then 1 active and then
0 active. In terms of $q_0$ the first two ties give
$q_3=q_0+2q_2/3$, $q_1=2q_0-7q_2/6$.
Strict $P_3<0$ forces $q_2<7q_0/27$, so
$2P_2=4q_0-41q_2/3>0$. This yields exactly the scalar root in the
note. At that root the quiet margin is $41/32$, the output of 2
is $25/32$ and that of 3 is $-7/40$. The last active derivative
row is $(4/15,-19/20,0)$, giving determinant $392/5$. Compactness
and local invertibility give the stated uniqueness at small t,
since a limit at blank would force $q_2=q_3=0$ already on approach,
making both initial wait guards fail.

At y the wait guard of 3 gives $P_3/2\ge 7H_3/40>0$. Strict
positivity of every output would leave only 2 and 3 active, both
necessary, with
$2q_2=7(1-q_2)/40$ and $10q_3=25(1-q_3)/32$.
These give $7/87$ and $5/69$ respectively and
$P_0=20/69-35/87=-75/667<0$. Thus every Nash step returns to B.
This rules out using the principal alone to exclude positive degree
on negative outputs. It does not realize a transfer between components
of an actual separating potential.

## Complete two-stage family

Pass at SHA 0c7b9a40d67d0490350e7602d64fe2996f5bfd52cdec3e79b1a1841da0a97705.
Tight 2, when present, needs only the nonnegative maximum to rule out
small roots since $D_2>0$ forces $P_2$ to be that maximum. The first
limit has 3 active by the two passive inequalities. Then $D_3<0$
requires 1 active and its tie forces 0 active by the last guard.
Thus both zero coordinates survive. If $y_3<0$, the actual stationary
rivals used as punishment have positive absorption and
$P_3/(1-H_3)\le P_3<Q_3<0$. Every deadline interpolates these two
endpoint offers. Even for signed own levels this cap restores exactly
by adding the level since Never also absorbs. This directly bounds
`quittingPunishmentValue` (`UniformEquilibrium/Quitting/Stationary/MinMax.lean`)
and excludes sure roots at y. Now $D_3>0$ requires a rival. If that
rival is only 2 then 2 mixes and has zero Quit offer against 3,
including the possibility of a quiet 3. Otherwise some tight 0 or 1
mixes. In both cases all outputs are nonnegative and one is zero.
The two strict drops contradict the same global boundary minimum.

The additive illustration satisfies the final guard by the displayed
difference $P_0-P_1$ with $q_0=0$. Positive $\alpha_3<1$ need not
satisfy the earlier one-step theorem's maximum test outside every
listed set. The [original transfer example](../notes/ASTRA_INTERMEDIATE_EXISTENCE__A_RETURN_THROUGH_THE_NEGATIVE_TRANSFER.md)
has $Z_2(23)=5$, outside this criterion.
