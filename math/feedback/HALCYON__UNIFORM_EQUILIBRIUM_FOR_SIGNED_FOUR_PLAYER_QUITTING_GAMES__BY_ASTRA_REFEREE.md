# Independent referee report on signed four-player quitting games

I checked the exact file
`HALCYON__UNIFORM_EQUILIBRIUM_FOR_SIGNED_FOUR_PLAYER_QUITTING_GAMES.md`,
SHA-256 `d49d56571b6269b59e4f59f2c82f74cf0efb57c6547e28691b33bc687915831d`.

**Verdict.** I accept this version as a complete mathematical argument for
the signed Fin4 result. I found no outstanding mathematical objection or
required repair. This is an independent falsification attempt and static
source review. I did not invoke Lean or Lake, check compiled artifacts,
or audit all transitive proofs. The new exclusion and its application
still need formalization. I assign no Lean, adapter or consumer seal.

## Claim and scope

For each table of 60 freely specified real rewards on nonempty coalitions,
there is one payoff vector before the accuracy
is chosen. For every positive accuracy a behavioral profile and a threshold
then work simultaneously for all longer horizons, giving coordinatewise
expected average payoff accuracy and an upper bound of that accuracy on
every unilateral gain. Nothing relies on genericity, strict signs,
nonnegative own rewards, or a particular ordering of players.

The improvement is the exclusion of **every** continuously differentiable
potential on the full signed box with the exact-root charge inequality (1).
For comparison, `IsQuittingFullExactRootPotential.not_quasiconvex`
(`UniformEquilibrium/Quitting/Projective/FullExactRootPotentialQuasiconvexExclusion.lean`)
only rules out a shape, and
`not_isQuittingFullExactRootPotential_of_selectedSingletonSublevelReturn`
(`UniformEquilibrium/Quitting/Projective/SelectedSingletonSublevelReturnSmoothDrift.lean`)
requires a selected return hypothesis. The accepted mixed premium traps
argument imposes pair and larger trap restrictions. For example setting
all own rewards to one and every pair participant reward to two creates
overlapping pair traps and gives positive singleton premium sums in each
triple, violating its larger trap test. Here even such cases need no
special branch. This example tests the difference in hypotheses, without
claiming to evade other existence criteria.

The actual increment is universal closure of the outstanding Fin4
obligation. The reverse implication of `finFourUniformPayoff_iff_jointSoloRoles`
(`Research/Quitting/FinFourCompleteSingletonReduction.lean`) still needs
existence for every completion in its restricted family. This argument
covers that whole family directly. The accepted one-escape reduction
leaves a consumer open. Here every original table, hence every table with
escape data, has the required payoff. No impossibility of escape data
alone is inferred. This is a direct new route to the full Fin4 endpoint,
so its significance does not depend on finding a special table outside
every existing existential selection test. I found no equivalent universal
result in the relevant implementation or accepted handoffs. I make no
publication priority claim. No paper-specific game theorem is invoked.

## Original-data adapter and semantic checks

I checked that all Lean files cited in the manuscript are Git tracked.
The following are the substantive interfaces I read.

* `quittingUniformEquilibriumPayoffConjecture`
  (`UniformEquilibrium/Quitting/Conjecture/Basic.lean`) is the proposition
  whose Fin4 instance is needed. In `quittingGame`
  (`UniformEquilibrium/ProofView/Concepts/Stochastic/Models/Quitting/Game.lean`)
  a live stage pays zero even when the action triggers absorption. The
  terminal vector is paid from the following stage. Remaining live
  indefinitely pays zero.
* `Hist`, `BehaviorStrategy`, `stageActionDist` and `finiteAveragePayoff`
  (`UniformEquilibrium/ProofView/Concepts/Stochastic/Core/Basic.lean`)
  give the past states and actions plus current state, a time and history
  indexed PMF, the product law at the given history and expected total
  payoff divided by horizon. Only one history can still be live at a
  given date. There is no shared randomization or observation of this
  date's opponents before acting. `IsUniformEquilibriumPayoff` and
  `IsεHorizonNash`
  (`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`)
  use a whole-strategy update for one player inside the horizon quantifier.
  This includes a different optimizing deviation for each horizon,
  random waiting and literal perpetual waiting. Raising a natural
  threshold to at least one is harmless. There is no pointwise-in-deviation
  convergence argument requiring interchange with a supremum.
* Under failure, `IsQuittingZeroSolo` and
  `exists_uniformEquilibriumPayoff_of_zeroSolo`
  (`UniformEquilibrium/Quitting/Punishment/ZeroSoloDisjunct.lean`)
  force some positive own receipt. Independently, against perpetual
  Continue every deviator's realized payoff is either zero or a nonnegative
  fraction of its own singleton receipt. This proves the excluded branch
  even for ties and unbounded stopping times.
* `normalCore_eq_univ_of_fourPlayer_not_exists_uniformEquilibriumPayoff`
  (`UniformEquilibrium/Quitting/Classification/LCP/ThreeCore/AmbientCarrierElimination.lean`)
  uses exactly nonemptiness, cardinality four and failure for this reward.
  `all_punishmentNormal_of_normalCore_eq_univ`
  (`UniformEquilibrium/Quitting/Classification/LCP/NormalCorePunishmentNormal.lean`)
  applies to that same normalized solo matrix. Its consequence
  `IsQuittingNormalPlayer`
  (`UniformEquilibrium/Quitting/Classification/AbnormalPlayers.lean`)
  bounds the individual punishment value by the own singleton.
* The forward direction of
  `quittingGame_not_exists_uniformEquilibriumPayoff_iff_noSureRoot_and_rationalPotential`
  (`UniformEquilibrium/Quitting/Projective/PolynomialForwardCertificateCharacterization.lean`)
  needs just these data and an absolute reward bound. The no-sure-root
  clause is output. The proof uses
  `exists_positiveRationalTolerance_hasFiniteRobustBudget_of_noUniformPayoff`
  (`UniformEquilibrium/Quitting/Projective/RobustCapacityFromPacketFailure.lean`)
  at radius $M+3$ and
  `exists_quittingRobustChargedRelation_rationalPotential_of_finiteBudget`
  (`UniformEquilibrium/Quitting/Projective/RobustChargedRelationPolynomialSeparator.lean`)
  at radius $M+2$, with tolerance divided by four. No finite budget,
  packet supply, payoff floor, or strategy class restriction is an
  independent premise. In particular the packet contradiction uses
  `quittingGame_exists_uniformEquilibriumPayoff_of_absorptionWeightedPackets`
  (`UniformEquilibrium/Quitting/Projective/AbsorptionWeightedForwardPacketProducer.lean`)
  with exactly the original existential payoff conclusion.
* `isQuittingFullExactRootPotential_add_one_of_robust_add_two` and
  `IsQuittingFullExactRootPotential`
  (`UniformEquilibrium/Quitting/Projective/ExactRootPotentialRestriction.lean`)
  give (1) on the entire original radius $M+1$ box. The input tolerance
  is nonnegative after casting. The quantifiers range over all tails
  in that box and all exact roots there. `contDiff_evalReal`
  (`MathUE/Interval/RationalPolynomialRegularity.lean`) gives smoothness
  at order one in particular.

I checked the coordinate conversion against `quittingRootPayoff` and
`quittingRootExpectedPayoff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Models/Quitting/RootContinuation.lean`).
Writing $p_i$ for a replacement Quit probability, its expectation at
original continuation $x+s$ is exactly
$s_i+p_iQ_i(q)+(1-p_i)W_i(x,q)$. The increment $s_i$ occurs even on
blank because the continuation itself was translated. Thus a maximizer
over all Bernoulli laws is exactly the specified support condition,
including pure ties. This agrees with `IsεQuittingRootNash`
(`UniformEquilibrium/Quitting/Root/FirstBranch.lean`),
`quittingRootSuccessorPayoff_eq_endpointMix`
(`UniformEquilibrium/Quitting/Root/SuccessorCertificate.lean`) and
`isZeroQuittingRootNash_iff_coordinateNashDefect_eq_zero`
(`UniformEquilibrium/Quitting/Root/NashDefect.lean`).
`quittingRootAbsorptionMass`
(`UniformEquilibrium/Quitting/Stationary/LiveMass.lean`) is one minus
all-Continue mass, exactly $a(q)$. The shift never changes the actual
game or Never payoff. The image lies in the translated box even at
sure quitters since it is a convex combination of translated terminal
vectors and the translated continuation.

## Attempts to break the topological argument

**Wrong sign or lost boundary roots.** At $q_i=0$ the projection equation
requires $Q_i-W_i\le0$, at $q_i=1$ it requires $Q_i-W_i\ge0$, and in
between it requires equality. The extension lies on an enlarged domain,
so even cube vertices count in ordinary ambient degree. Contract the
clipped term to zero. Every intermediate fixed point lies in the unit
cube, giving total index one. At a strictly positive input the arguments
of all clips are strictly negative at blank, hence throughout an ambient
neighborhood there. Its index is one. No claim about an isolated blank
at an input with a binding zero is used.

**Continuum of roots, disconnected outputs and changing neighborhoods.**
For fixed $h$ a component $V$ of the strict sublevel is relatively open
by local convex neighborhoods and relatively closed in that sublevel.
At an input in $V$ the compact zero fiber maps entirely into this
sublevel. Its preimages of $V$ and the complementary part are compact
and disjoint, even if the latter involves infinitely many components.
Open isolators with disjoint closures exist inside the enlarged cube.
If an isolator lost any of its class at arbitrarily close inputs, take
a convergent subsequence of the offending hazards. At the limit the
output is still strictly below $h$, where both membership possibilities
are relatively open. Thus the limit has the original class, impossible
outside its open isolator. This covers disappearance of an entire
class as well as creation in it. On sufficiently short relative segments
the fixed isolators have zero-free frontiers. Homotopy invariance applies,
and excision through intersections reconciles choices. No enumeration,
generic regular value, or continuous selection of equilibria enters.

**Minima and signed faces.** A minimum over the component closure has
level strictly below the cut, hence belongs to the component. If the
minimum coordinate is negative there is no blank. If positive the only
returning root is blank. In both cases a nonblank return to the closure
would lower its minimum. For a zero minimum coordinate $j$, the solo
probe works while the others are strictly positive by finitely many
strict inequalities. Approximation of additional zero coordinates is
inside the box, and only the derivative inequality is passed to the
limit. This agrees with the sign in
`IsQuittingFullExactRootPotential.singletonFace_drift`
(`UniformEquilibrium/Quitting/Projective/FullExactRootPotentialFaceDrift.lean`).
The direction to the singleton column stays inside the signed box even
from an upper face and may immediately cross another coordinate below
zero. Local descent contradicts minimality there. Restricting to
nonnegative inputs would invalidate this reasoning. The manuscript's
sure-0 example checks out since player 1 receives $-1$ both for waiting
and for joining, and all other comparisons tie.

**Failure of uniformity near blank.** In the two-active example the
active Wait values are $u-(1+u)q_j$, the Quit values are zero, and the
inactive Wait values are $(1+u)^{-2}$. The inactive residual rows
are identity rows. The active block has determinant $-(1+u)^2$.
Thus the index really is negative and the root approaches blank.
A uniform lower bound over all positive inputs would be false.
For $m\ge\eta/2$ continuity on the compact input slice instead gives
one strict-Wait neighborhood of blank. Outside it $a$ has a positive
lower bound. If no nonblank roots occur the bound is vacuous.

**Dependence of the cut on the descent constants.** The derivative in
(4) is continuous jointly in input and segment parameter. Compactness
on each binding face and finiteness of the labels suffice for uniform
constants. The derivative estimate applies even when a later point of
the segment already has a negative entry, since its hypothesis concerns
the initial input. At any positive minimizer with $m\le\eta$ it gives
an immediate descent. At the marked point $D u_1\le\eta/2$ and the
drop is at least $u_1/2$. If a different coordinate reaches zero first,
this happens after the mark. Otherwise at $u_0$ the remaining correction
costs at most $L(1-u_0)\eta<u_0/4$, against a drop of at least $u_0/2$.
Thus the entire late part has the required drop. Both constants and
the charge separation are fixed before choosing a witnessing level.

**Nonattainment or merger at the infimum.** The set of witnessing
levels is nonempty above the maximum and bounded below. A witnessing
component at $t$ would contain a compact path between its positive
minimizer and its nonpositive point, lying strictly below a smaller
cut $h'<t$. The smaller component is contained in the original one,
so their closures are nested and this minimizer remains a minimizer.
Equation (3) then supplies a witness below the infimum. Hence $t$ is
excluded and witnesses exist arbitrarily close from above, even
without monotonicity of the witnessing predicate. If the strict
sublevel at $t$ were empty, the marked point itself disproves that
case.

**Loss of index on the last path.** The last crossing exists by
compactness and continuity. The reversed early part and the path from
that crossing to the minimizer stay at $m\ge\eta/2$. Every nonblank
output there is strictly below $t$, while blank can leave this sublevel.
To avoid tracking a class across the cut, first split the compact
path-parameter/root graph into blank and nonblank by the uniform gap.
On the nonblank part only, pull back the fixed relatively clopen
component $W$ of $K_t$. This gives a clopen part of the full graph.
The fiberwise isolator argument above now applies on parameter
intervals even when an input itself leaves $W$. At $b$ the total
return index is zero by (3) and the infimum argument, with blank
contributing one. Thus this part has degree $-1$. At the minimizer
it is empty because $W\subseteq V$. This contradicts constancy.
The contradiction uses neither local uniqueness of the minimizer nor
any sign restriction on individual nonblank indices.

## Consumer and remaining checks

**Unproduced strategic inputs — none.** The only given data are the
original rewards. The failure hypothesis supplies every classification
and potential premise above. The contradiction eliminates that very
negation by classical logic and gives the fixed target, profiles and
common thresholds with unrestricted behavioral deviations. No
punishment strategy, stopping law, return selection, or realization
of a box point by an actual tail is demanded. The conditional exception
is unnecessary. No higher-player failure implication follows from
the dimension-independent degree step.

For formalization the principal remaining work is the clopen division
of the zero graph, the component argument, and the uniform passage.
The statements of `ambientDegree_excision` and `ambientDegree_additive`
(`MathUE/Topology/AmbientDegreeProperties.lean`) and
`ambientDegree_homotopy` and `ambientDegree_identity_eq_one`
(`MathUE/Topology/AmbientDegreeHomotopyNormalization.lean`) fit bounded
open isolators with continuous fields on their closures. These are
source-level suggestions. The separate formal check should derive the
negation of `IsQuittingFullExactRootPotential` for any smooth potential
at the displayed radius and then instantiate the failure implication.
This review applies only to the digest above and counts as one review.
