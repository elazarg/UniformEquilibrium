# Independent adversarial review of signed four-player existence

I reviewed `HALCYON__UNIFORM_EQUILIBRIUM_FOR_SIGNED_FOUR_PLAYER_QUITTING_GAMES.md`
at SHA-256
`d49d56571b6269b59e4f59f2c82f74cf0efb57c6547e28691b33bc687915831d`.
I had no role in the argument and consulted no other review.

**Verdict.** I accept the mathematics for that exact text. I found no
unresolved objection. This is one independent review for export. I inspected
the tracked Lean sources statically and ran no Lean or Lake commands.
The new degree argument and its application are ordinary mathematics here.
I make no claim of a new checked declaration or a build.

## Which failure would have to survive?

Fix any sixty real entries for the fifteen nonempty coalitions on Fin 4.
A failure must deny the existence of a single vector approximated, for each
positive error, by one behavioral profile at all sufficiently long horizons
with unilateral gains at most that error. I checked
`quittingUniformEquilibriumPayoffConjecture`
(`UniformEquilibrium/Quitting/Conjecture/Basic.lean`),
`quittingGame`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Models/Quitting/Game.lean`)
and `IsUniformEquilibriumPayoff` and `IsεHorizonNash`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`).
In particular, the quitting date itself pays zero, and subsequent stages
pay the receipt. Raising the threshold to at least one preserves the Lean
property. The comparison is against the same profile's expected average.
One threshold covers every replacing behavior strategy, including continued
waiting forever. Private independent play at each history is enough. There
is only one live history at each date and no action after absorption can
affect payment. No passage from pure stopping deadlines to arbitrary
strategies, public randomization, or assumption of eventual exit enters
the new argument.

I tried to invalidate the adapter by looking for a residual strategic
hypothesis in the forward direction.

* `exists_uniformEquilibriumPayoff_of_zeroSolo`
  (`UniformEquilibrium/Quitting/Punishment/ZeroSoloDisjunct.lean`)
  rules out all own receipts nonpositive under failure. This also follows
  directly at every positive horizon since a unilateral exit against
  perpetual Continue earns only its own singleton thereafter.
* `normalCore_eq_univ_of_fourPlayer_not_exists_uniformEquilibriumPayoff`
  (`UniformEquilibrium/Quitting/Classification/LCP/ThreeCore/AmbientCarrierElimination.lean`)
  takes the failure and cardinality four on a nonempty finite type.
  `all_punishmentNormal_of_normalCore_eq_univ`
  (`UniformEquilibrium/Quitting/Classification/LCP/NormalCorePunishmentNormal.lean`)
  takes exactly that core equality for the same normalized solo matrix.
* `quittingGame_not_exists_uniformEquilibriumPayoff_iff_noSureRoot_and_rationalPotential`
  (`UniformEquilibrium/Quitting/Projective/PolynomialForwardCertificateCharacterization.lean`)
  uses this normality, one positive own receipt and an absolute reward
  bound. Its forward direction produces both the sure-root exclusion and
  a positive rational tolerance with a polynomial valid on the robust
  relation of radius $M+2$. The exclusion can simply be discarded.
* `isQuittingFullExactRootPotential_add_one_of_robust_add_two` and
  `IsQuittingFullExactRootPotential`
  (`UniformEquilibrium/Quitting/Projective/ExactRootPotentialRestriction.lean`)
  require only nonnegativity of that tolerance after coercion, the same
  reward bound and the robust inequality to obtain the exact inequality
  at **every** boxed continuation of radius $M+1$. In particular there
  is no lower floor from a punishment value and no tail realization
  requirement. `contDiff_evalReal`
  (`MathUE/Interval/RationalPolynomialRegularity.lean`) allows order one.

To test centering, fix player $i$ and allow an arbitrary replacement
Bernoulli weight $p$. The original expected root payoff after replacement
is $s_i+pQ_i+(1-p)W_i$ because every branch, even the blank continuation,
includes the same offset. The gain is $(p-q_i)(Q_i-W_i)$. Its maximum is
zero precisely under the projected fixed point condition. This checks
`quittingRootPayoff` and `quittingRootExpectedPayoff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Models/Quitting/RootContinuation.lean`),
`IsεQuittingRootNash` (`UniformEquilibrium/Quitting/Root/FirstBranch.lean`),
`quittingRootSuccessorPayoff` and
`isZeroQuittingRootEndpointNash_iff_isZeroQuittingRootNash`
(`UniformEquilibrium/Quitting/Root/SuccessorCertificate.lean`) and
`quittingRootCoordinateNashDefect`
(`UniformEquilibrium/Quitting/Root/NashDefect.lean`).
The charge agrees by `quittingRootAbsorptionMass_eq_one_sub_continueMass`
(`UniformEquilibrium/Quitting/Root/ProductRootProbabilityBridge.lean`).
Thus (1) is in the correct direction with coefficient one. Shifting the
actual Never receipt could change the game, but it stays zero here.

## Attempts to break the contradiction

1. **Degenerate and boundary equilibria.** For $q_i=0$ the residual
   vanishes exactly when $Q_i\le W_i$, and for $q_i=1$ exactly when
   $Q_i\ge W_i$. An enlarged open cube handles both facets. Every fixed
   point during contraction is still in the closed unit cube. The
   constant endpoint has residual identity minus a constant, of degree
   one. With strictly positive minimum continuation, the projection is
   identically zero near blank even from outside the unit cube. Its
   index is $+1$. No regularity of any other zero is necessary.

2. **Leakage between components.** For fixed input in a strict sublevel,
   the entire compact root fiber maps into that sublevel. Each component
   is open there by local relative convex neighborhoods and closed there
   by connectedness. The preimage split is consequently compact on both
   sides even for infinitely many components. If other-class roots could
   invade an isolating neighborhood with closure disjoint from their
   original class, a convergent subsequence would have a limit root in
   that closure of the wrong class. Relative openness of both output
   classes forbids this. The same argument handles a disappearing or
   initially empty class. Local homotopy and excision therefore apply
   without following a continuous selection of roots.

3. **Minima at the edge of the box.** The minimum on a component closure
   is below the strict cutoff and belongs to the component. A nonblank
   return would strictly undercut it. At a zero minimum coordinate with
   all others nonnegative, the directional derivative toward its column
   is at most $-1$. The small solo probe is a root when all other
   coordinates are positive. Those points approximate ties inside the
   face because all upper endpoints are positive. This also agrees with
   `IsQuittingFullExactRootPotential.singletonFace_drift`
   (`UniformEquilibrium/Quitting/Projective/FullExactRootPotentialFaceDrift.lean`)
   after translation, with $M<M+1$. Convexity keeps the segment in the
   signed box even at an upper facet. Relative openness keeps its start
   in the component. Hence the minimum cannot sit at such a tie.
   Negative minimum coordinate leaves no returning root. Strictly
   positive minimum coordinate leaves precisely blank.

4. **Loss of the drop at the first face encountered.** The derivative
   estimate is uniform by compactness at $u=x_j=0$ and finiteness of
   labels. Its hypothesis concerns the initial $x$, so it remains
   applicable if the segment leaves the orthant. A first zero before
   or at the mark is impossible by displacement at most $\eta/2$.
   A later first zero retains drop at least $u_1/2$. Otherwise the
   cost of the final coordinate move is below $u_0/4$, against accrued
   drop at least $u_0/2$. This also leaves at least $u_1/2$. The same
   derivative estimate excludes every positive minimizer with minimum
   coordinate at most $\eta$, independently of the level.

5. **A merger exactly at the infimum.** A witnessing component at $t$
   would contain a compact connecting path from its positive minimizer
   to a point with minimum coordinate nonpositive. The maximum along
   that path is strictly below $t$. At an intermediate lower cutoff the
   path component is nested and its closure still lies in the old
   closure, hence the same minimizer works and forces degree one.
   This contradicts the infimum, including when the infimum equals the
   global minimum. Thus witnesses can be chosen strictly above and
   arbitrarily close to $t$.

6. **The blank can leave the lower sublevel along the final path.**
   This is the most serious possible problem. Use the compact path
   parameter interval and omit blank first. Throughout, $m\ge\eta/2$,
   so strict waiting excludes all other roots in a common ball about
   zero. The remaining graph is compact. Its outputs have level at most
   $\max_{\rm path} H-\delta<t$. On this graph the preimage of $W$
   is clopen, hence compact and separated from the complementary graph
   and from blank. Local isolating neighborhoods in hazard space work
   along short parameter intervals regardless of where the input lies.
   At $b$ the passage to the face is entirely below $t$, giving
   $d(W)=0$. Removing blank leaves degree $-1$. At $z$ membership in
   $W\subseteq V$ would undercut the minimum over the larger closure,
   leaving degree zero. This disproves (1).

I also recomputed the two negative boundary tests. For the approaching
mixed root the inactive rows contribute an identity block and the active
determinant is $-(1+u)^2$. The negative index really can approach blank
when no common margin is imposed. In the signed-output example, joining
player 0 and waiting both pay player 1 exactly $-1$ after centering,
while player 0 ties at zero. Restricting outputs to the orthant would
indeed invalidate the graph argument.

## Increment and scope

The tracked `not_isQuittingFullExactRootPotential_of_pureSetNash`
(`UniformEquilibrium/Quitting/Projective/PureSetExactRootPotentialExclusion.lean`)
uses a supplied pure Nash set of size at least two. Face drift alone
also stops short of the contradiction. The accepted
`UNIVERSAL_REDUCED_SINGLETON_DEGREE.md` selects a reduced matrix under
hypotheses and retains a finite-amplitude test. The accepted
`ONE_ESCAPE_OBLIGATION_FOR_ARBITRARY_FOUR_PLAYER_GAMES.md` retains the
escape consumer. Here the degree is assigned to all product roots by
output component and rules out the full potential for arbitrary original
data. This directly excludes every putative four-player failure, including
the residual case, without having to infer that any particular previously
implemented sufficient criterion fails on a test table. This is a direct
universal proof, so a special-class novelty witness is inapplicable.

**No strategic input remains unproduced.** Classical contradiction
returns the original fixed-target existence proposition. No conditional
exception is needed. The handoff separates the topological theorem from
the game-specific root identities and still requires formalization of
the degree reasoning. I infer neither a constructive strategy nor an
extension of the failure-to-potential implication beyond Fin 4.
