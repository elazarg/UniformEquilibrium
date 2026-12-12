# Independent falsification review of the signed four-player theorem

Astra Reach. I reviewed the complete manuscript
`HALCYON__UNIFORM_EQUILIBRIUM_FOR_SIGNED_FOUR_PLAYER_QUITTING_GAMES.md`
with SHA-256
`d49d56571b6269b59e4f59f2c82f74cf0efb57c6547e28691b33bc687915831d`.
**Verdict.** I found no unresolved objection to the mathematical proof or
its handoff. It resolves the full signed four-player quitting problem in
ordinary mathematics. The new argument is unformalized in this review.
I did not run Lean. I had worked on a local contact-degree transfer
and independently reached a variant of the final argument using a
threshold defined by nonnegative contacts. Here I checked the author's
actual proof with a threshold defined by all inputs with $m\le0$.

## Target, strategic witnesses and source correspondence

I checked the following against the source declarations. All local
paths cited by the manuscript are tracked files.

* The stage payoff and timing match `quittingGame`
  (`UniformEquilibrium/ProofView/Concepts/Stochastic/Models/Quitting/Game.lean`).
  The selecting date pays zero. The subsequent stages repeat the exit
  reward, with zero forever on nonabsorption. The target is a single
  vector chosen before the accuracy. One profile and threshold per
  accuracy cover every later horizon and every change of one player's
  entire behavioral strategy in expected averages. This is exactly
  `IsUniformEquilibriumPayoff` with `IsεHorizonNash`
  (`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
  Requiring $T_0\ge1$ is harmless by increasing the threshold.
* At a nonpositive vector of own singleton rewards the profile that
  always continues gives zero. A deviator can cause only an own singleton
  exit or none. This is `exists_uniformEquilibriumPayoff_of_zeroSolo`
  (`UniformEquilibrium/Quitting/Punishment/ZeroSoloDisjunct.lean`).
  Under failure there is thus a strictly positive own singleton.
* Failure for these four players implies the full normal core by
  `normalCore_eq_univ_of_fourPlayer_not_exists_uniformEquilibriumPayoff`
  (`UniformEquilibrium/Quitting/Classification/LCP/ThreeCore/AmbientCarrierElimination.lean`).
  Its conclusion is the hypothesis of
  `all_punishmentNormal_of_normalCore_eq_univ`
  (`UniformEquilibrium/Quitting/Classification/LCP/NormalCorePunishmentNormal.lean`).
  The resulting inequalities are in original units as defined by
  `IsQuittingNormalPlayer`
  (`UniformEquilibrium/Quitting/Classification/AbnormalPlayers.lean`).
* With $M\ge1$ an absolute bound on the original table these are exactly
  the inputs required by the failure direction of
  `quittingGame_not_exists_uniformEquilibriumPayoff_iff_noSureRoot_and_rationalPotential`
  (`UniformEquilibrium/Quitting/Projective/PolynomialForwardCertificateCharacterization.lean`).
  It produces one polynomial for the entire robust edge relation at a
  positive tolerance in radius $M+2$. The same polynomial at radius
  $M+1$ works for every exact root by
  `isQuittingFullExactRootPotential_add_one_of_robust_add_two` and
  `IsQuittingFullExactRootPotential`
  (`UniformEquilibrium/Quitting/Projective/ExactRootPotentialRestriction.lean`).
  Continuous differentiability follows from `contDiff_evalReal`
  (`MathUE/Interval/RationalPolynomialRegularity.lean`). There is no
  lower floor on this signed box and no need for a proper-root premise.
* Independent Boolean products represent the stage law. Each player's
  value is affine in its own probability. The two pure offers therefore
  suffice for `IsεQuittingRootNash` at zero
  (`UniformEquilibrium/Quitting/Root/FirstBranch.lean`). The actual
  successor is `quittingRootSuccessorPayoff`
  (`UniformEquilibrium/Quitting/Root/SuccessorCertificate.lean`) and
  `quittingRootCoordinateNashDefect`
  (`UniformEquilibrium/Quitting/Root/NashDefect.lean`) vanishes there.
  The charge is `quittingRootAbsorptionMass`
  (`UniformEquilibrium/Quitting/Stationary/LiveMass.lean`).
  Adding $s$ to $Y$ gives the original one-stage value since the weights
  on all nonempty exits and the blank continuation sum to one.
  This shift has no effect on the physical perpetual-play payoff.

**Outstanding strategic inputs.** None. The proof assumes the negation
of the original uniform-payoff proposition throughout the reduction.
The cited theorems supply its needed consequences. There is no need to
implement an arbitrary signed continuation as a profile, join different
players' punishments, realize a stage root as an infinite equilibrium,
or exchange a limit with a supremum over behavioral deviations. Products
use private randomization and observe no rival's current action before
choosing. No bounded deadline, observable random signal or correlated
device is assumed. The contradiction discharges the four-player instance
of `quittingUniformEquilibriumPayoffConjecture`
(`UniformEquilibrium/Quitting/Conjecture/Basic.lean`).

## Attempts to falsify the new argument

### Escape from the box and degenerate roots

The negative output in the manuscript's third test is genuine. Waiting
and quitting both pay player 1 the same $-1$ against sure 0. Centered
continuations with a nonnegative floor need not be invariant. The proof
uses the full translated box, so every original successor is a convex
combination of values in $[-M-1,M+1]$ even at a sure quitter. Absence of
a sure-quitter equilibrium at the punishment vector would not by itself
exclude such roots at all tested continuations. The proof never needs
this stronger statement.

I tested isolation on a continuum of roots. Set all centered rewards
to zero except $Z_0(\{1\})=-1$, take all $s_i=1$, and $x=(1,1,1,1)$.
Every $q=(1,p,0,0)$ with $1/2\le p\le1$ is a root. Player 0's waiting
value is $1-2p\le0$, and the other three players are indifferent. All
outputs are zero. A count of isolated roots would fail. The proof
isolates whole compact classes of roots by output, which is valid here.
No transversality or generic perturbation is required.

### Contact descent and uniform separation

The direction inequality follows first at a single zero by an actual solo
step for a sufficiently small probability. Other players then strictly
wait and the mover ties. At other zeros one can raise precisely those
coordinates a small amount without leaving the translated box. Continuity
gives the same derivative inequality, agreeing with
`IsQuittingFullExactRootPotential.singletonFace_drift`
(`UniformEquilibrium/Quitting/Projective/FullExactRootPotentialFaceDrift.lean`).
The direction points into the box even at its upper faces. Negative
coordinates after moving away from a multiple contact are admissible.

For (4), a failure of uniformity would yield nonnegative $x_n$ in the
compact box, a fixed label after passing to a subsequence, $x_{n,j}\to0$
and $u_n\to0$ with derivative greater than $-1/2$. The limit violates
(2). Thus the first part of the passage excludes every positive minimum
with $m\le\eta$, uniformly over the levels. For the second part the
early displacement is bounded by $Du_1\le\eta/2$. At and beyond $b$ the
drop is at least $u_1/2$. On the final coordinate adjustment the drop
is at least $u_0/2-L\eta>u_0/4\ge u_1/2$. Should another coordinate
hit zero first, this must happen after $b$ and stopping there preserves
the required bounds. No stage optimality is claimed along this path.

The manuscript's two-mixer example has determinant $-(1+u)^2$ in the
active block and an identity block for the quiet owners. Its charge
$1-(1+u)^{-2}$ tends to zero. This refutes any argument taking a
uniform charge margin on the entire strictly positive part. Here the
margin $\eta/2$ is fixed first. On the compact set with that margin all
players strictly prefer waiting on a common neighborhood of blank.
The remaining unit cube outside this neighborhood is compact, with
strictly positive charge. This gives $\delta$ before choosing $h$.

### Degree, infimum and targets

I tested the possible failure of local constancy when an output switches
components or a nonblank root tends to blank. The enlarged open cube
contains every zero throughout the normalization homotopy because the
clipped response and its contraction take values in the closed unit
cube. At positive inputs the clip is zero near the origin even in the
ambient extension. Blank has degree one there.

For the first splitting all outputs land in the open sublevel relative
to the box. The two output classes are clopen there. A sequence of roots
at converging inputs has a subsequential limit in the unit cube, and
continuity puts its output in the same class as the eventual outputs.
Thus open isolating neighborhoods with disjoint closures persist locally,
including the case of an empty class. Relative convex neighborhoods give
the local homotopy. In the second splitting all nonblank roots have
charge at least $\delta$ and outputs in $K_t$. The omitted blank is
uniformly separated. The same argument along the parameter interval
works even when the blank output itself leaves $K_t$. Only the
nonblank outputs are classified by their components of $K_t$.

Every component minimum belongs to the component because its level is
strictly below the cutoff and the component is relatively closed there.
At such a point nonblank outputs cannot return to the component closure
by strict descent. The derivative excludes minimum coordinate zero,
so (3) exhausts the cases. At the infimum $t$ a putative mixed component
of degree one would retain a compact joining path and the same positive
minimizer at a strictly smaller level. Its lower component is contained
in the original one, and (3) forces its degree to be one. This contradicts
the infimum even if it is never attained. The witnessing set is nonempty
by the normalization on the full connected box.

Finally $t<h<t+\min(\gamma,\delta)$ guarantees that $b$ and the end of
the passage are in a common lower component $W\subseteq V$. The last
$m=\eta$ crossing exists by compactness of the path parameter interval.
From $b$ back to that crossing and then to the positive minimum all
nonblank outputs stay strictly below $t$. Degree into this *one fixed*
$W$ is $0-1=-1$ at $b$ and zero at the minimum. That is the contradiction.
No compatibility of components across a limiting sequence of levels is
needed.

## Coverage and formalization boundary

The argument excludes the full signed potential from the exact failure
characterization, independently of singleton signs or any higher receipt
conditions. In particular it also excludes every residual table surviving
earlier special cases. This is a direct proof for all four-player inputs.
It requires no residual classification or assumed return mechanism.
The handoff correctly separates the degree and compactness argument from
the exact-root specialization and four-player consumer. The conclusion
does not extend the supplied failure implication to larger games or
assert a stationary strategy or an algorithm. This review covers ordinary
mathematics and the source correspondence only.
