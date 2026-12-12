# Independent adversarial review of the restricted degree argument

## Verdict and scope

**Pass for the complete ordinary mathematical proof.** I found no unresolved
objection after attempting to falsify the argument from the reward table to
the uniform quantifiers. This review applies only to the bytes of
`CODEX_FACET__ABNORMAL_MINMAX_BOUNDS_IN_THE_DEGREE_ARGUMENT.md` with SHA-256

```text
e091463b68ba6f836de8d758a0791b64fb07509a581d05e48022fa1de95e5f54
```

For every finite player set and every real reward vector on each nonempty
quitting coalition, the statement selects a single payoff target. For each
positive error it gives an independent behavioral profile delivering that
target to the stated accuracy and deterring every unilateral behavioral
replacement at every sufficiently long expected-average horizon. The
threshold is common to the players and deviations. This is one independent
review of a full-conjecture claim. I did no Lean or Lake run.

## Attempts to break the reward and topology arguments

**Incompatible punishments.** An infimum need neither be attained nor admit
one plan serving every player. For fixed $i$ and a first row of opponents,
one can concatenate an independent near-minimizing opponent profile for $i$
after unanimous waiting. Conditional on this history, the deviator's own
continuation is one of the replies covered by that profile. If the history
has probability zero its term has zero coefficient. Thus the best reply is
bounded above by $\max(Q_i,C_i(q,P)+c_{-i}\lambda)$, and the infimum is
below this bound. Sending $\lambda$ to zero gives (1) separately in each
coordinate. Monotonicity in just that coordinate is enough for invariance
at roots. For an abnormal player, the strict gap excludes the quit offer
against a sufficiently small single opposing hazard, so the wait offer
forces the other owner's singleton reward up to the floor. A positive solo
reward guarantees at least one normal player by testing silent opponents.
If all solo rewards are nonpositive the all-silent strategy works even
for a lone deviator who can choose any date. The empty player case is
vacuous.

**One-sided averaging.** For the restricted box both source and target
move by the same $h\ge0$. Their distances from the outer upper faces
permit $\|h\|_\infty\le\rho\le1$. The output mismatch has norm
$a\|h\|_\infty$, and the positive change of a pure gain is at most
$q_i c_{-i}h_i\le a\rho$. The quit gain changes by $-ch_i$. This also
works at $a=0$ and $c=0$. For bounded lengths the empty path makes the
supremum nonempty and compactness gives a maximum. The resulting Borel
functions have a countable supremum. Under the finite-budget assumption
its zero extension is bounded and compactly supported, so convolution
with the reflected smooth kernel is smooth. Only the translated **root**
steps need the path inequality. Averaging loses none of the charge.

**A tied contact on a new face.** I tested the following five-player table,
with $M=2$. For every nonempty coalition $S$ use these coordinates.

* Player 1 gets $2$ if $1\in S$ and $|S|\ge2$, and $-1$ otherwise.
* Each $j=2,3,4$ gets $2$ if $\{1,j\}\subseteq S$, and $1$ otherwise.
* Player 5 gets $-1$ on $\{5\}$, $2$ if $\{1,5\}\subseteq S$, and $-1/2$
  otherwise.

Here $P_5=-1/2$ by waiting against any opponents and testing a sure exit by
2. The players $2,3,4$ have $P_j=1$ by immediate quitting and silent
opponents. Player 1 has $P_1=-1$. Indeed, a constant hazard $u>0$ of 2
alone caps 1 at $-1+3u$ since waiting forever yields $-1$ and any deadline
can improve only by meeting 2. No opponent plan attains the infimum.
Quitting at the first date of positive opponent hazard yields strictly
more than $-1$, and if no such date exists waiting forever yields zero.

Thus $G^1=x^*=(0,0,0,0,1/2)$. At this point a positive solo hazard of
player 1 fails the root test because each of $2,3,4$ would join. Raise their
three continuation coordinates by $h>0$ small. A solo hazard
$0<u<\min(h/(1+h),1/6)$ is then a root. Their wait offer is $1+(1-u)h$
against $1+u$ for quitting, and 5's wait offer is $-1/2$ against $-1+3u$.
The limit in (3) now forces the impossible inequality $DH(x^*)[0]\le-1$
under the potential hypothesis. This test shows why perturbing the other
tied margins **before** taking the limit is essential.

In general the upper endpoints of $K$ permit that perturbation, every
zero-margin owner is normal and her solo vector belongs to $K$. No
uniform root radius as ties approach is needed. Continuity of the
directional derivative gives the common $u_0,\eta_0$ only after (3).
Choosing $\eta$ below the abnormal gaps leaves a normal minimizer of the
coordinates throughout the strip. The segment may run on a new face,
which still excludes a relative local minimum of $H$. At a crossing from
$m=\eta$, the first displacement is at most $\eta/2$. The remaining path
has drop at least $u_1/2$, including the final coordinate correction since
$u_0/2-L\eta>u_0/4\ge u_1/2$. Lowering the normal coordinate to zero
is inside its interval. Abnormal coordinates never need correction.

**Moving and nonisolated zeros.** For a stress test, let each of players
1 and 2 receive $2$ when both quit together and $1$ on every other
nonempty coalition. Player 3 always receives $1$ on exit. Use continuation
$(1+w,1+w,2)$, $0<w\le1$. All $(1,1,q_3)$ are roots. With $q_3=0$ the
first two quit advantages are $(1+w)q_j-w$ for the other $j$, so there is
also an isolated root $(w/(1+w),w/(1+w),0)$. Its residual determinant is
$-(1+w)^2$ because the third player strictly waits and the first two
coordinates are interior. This negative-index root meets the blank root
in the limit $w\downarrow0$. A separation claim on the closed nonnegative
strip would fail. The proof uses only $m\ge\eta/2>0$ for the nonblank
selection. There the strict sign in the clip at zero is uniform by
compactness. Thus the nonblank zero graph is closed and separated from
zero, and its absorption charge has a positive lower bound whenever
nonempty.

The homotopy scales the clipped vector, keeping all zeros inside the
cube and away from the boundary of $(-1,2)^I$. Its endpoint is the
identity. Local degree at the blank is one at positive margin. A clopen
selection and its complement on a compact path's zero graph are both
compact. Separating their fibers at one parameter by open sets with
disjoint closures inside the degree domain remains valid nearby.
Otherwise a convergent subsequence of offending roots would violate the
separation at that parameter. This also handles empty fibers. Excision
and homotopy invariance therefore transport the selected degree without
an isolated-root assumption.

**Critical level and components.** Relative open sublevels have a basis of
convex neighborhoods given by intersection of small balls with $K$.
Components are open there, relatively closed there and path connected.
All root outputs remain in the strict sublevel of the input, so returning
to its component is clopen on the corresponding zero graph. A minimizer
on the component closure has value strictly below the level and belongs
to that component. It is a local minimum relative to $K$. Strict decrease
forbids any returning nonblank at this minimizer. The two possibilities
for the margin therefore give exactly degrees zero and one.

The witness levels are nonempty by taking the entire box and bounded
below by $\min H$. At the infimum a degree-one witness would give a
compact path from a nonpositive margin to its minimizer wholly below
that level. A strictly lower sublevel containing the path retains that
minimizer, hence degree one. This excludes attainment and permits the
strict choice of $h$. Following the descent at the last $\eta$ crossing
stays in the witnessing component by connectedness. Its portion starting
at $b$ lies in $K_t$ because $h-t<\gamma$. The resulting $W$ meets
$m=0$, lies in $V$ and has degree zero. On returning to the minimizer
the inputs may leave $K_t$, but all nonblank outputs stay there since
$h-t<\delta$. Restricting to these separated nonblank roots makes the
preimage of $W$ clopen even when the blank output crosses the level.
At $b$ additivity gives $0-1=-1$, while at the minimizer strict decrease
leaves no selected roots. This is a genuine contradiction.

## Attempts to break the strategy and horizon arguments

* The first crossing of weight $2j$ overshoots by less than one. Among
  $J+1$ marks, two in one cover element therefore yield a block of weight
  at least one and at most $2J+1$. Reversal puts the output at the current
  date. The two errors sum to at most $2\rho(2J+1)$. Compactness of one
  endpoint and vanishing distance control both endpoints on one thinned
  sequence. At a join only the preceding last continuation changes. The
  residual increases by at most the change in sup norm and regret by at
  most twice that. These changes are summable even for arbitrarily long
  blocks. The relaxed floors in the Lean handoff would also suffice since
  the tolerance goes to zero and every block is finite.
* Sure exits can hide later rows on prescribed play. Starting each suffix
  as a fresh calendar avoids conditioning on reaching it. For a unilateral
  replacement, multiply the one-row upper bound by survival to that date
  under the **replacement**. The remaining signed term is bounded in
  magnitude by $(M+2)$ times final survival. It tends to zero with any
  persistent opponent, even for a deviation that never quits. Prescribed
  play has the analogous two-sided estimate. Two persistent players thus
  suffice for the $2D_k$ bound.
* With only one persistent player the union bound on other attempts and
  prescribed absorption force $u^k\to r^p$. The strict abnormal gap then
  excludes an abnormal $p$. The entire vector of quit offers has the same
  subsequential limit parameter $\alpha$. If $\alpha=0$, taking
  $0<\beta\le\min(1,\lambda/(2M))$ works simultaneously. In the five-player
  test above, the limiting inequalities for $p=1$ permit only $\alpha=0$.
  For $0<\lambda<1$, $\beta=\lambda/3$ and the tail hazard $\lambda/3$
  of 2 give the required bounds despite nonattainment of $P_1$. This
  tests the limiting inequalities and repair, without assuming this
  particular table must produce a particular path.
* After the finite prefix only the single persistent player needs a
  punishment. Even if she forces survival she faces the prescribed
  near-minimizers. Every other deviator reaches that tail with probability
  at most $(1-\beta)^L$, including through a private choice of Never.
  Replacing the artificial survival payoff costs at most $2M(1-\beta)^L$.
  With the prescribed payoff error this yields $3\lambda$. The packet's
  own two-player test also checks out. Repeating the unrestricted fixed
  root pays 1 the value $-1$ instead of her attainable zero, while the
  same product at $(0,1)$ gives her $-1/2$ and fails optimality. Its
  one-player tests correctly distinguish equality from abnormality.
* Before exit there is exactly one public live history per date. Independent
  first-attempt laws implement these calendars and all unilateral replies
  by conditional hazards, with arbitrary legal assignments on unreachable
  histories. Truncating only the deviator's attempt at dates $\ge k$
  preserves exits before stage $k$. On the remaining event the stage
  payoff is zero and a negative modified payoff can cost at most
  $M\Pr(k\le D<\infty)$ in expectation. The exclusion of $D=\infty$
  is essential. This bound tends to zero in Cesàro average independently
  of the reply. Bounded convergence for each prescribed profile and a
  subsequence of terminal payoff vectors give a target before choosing
  the accuracy. The three errors in the deviation bound are terminal
  regret, the uniform remainder and prescribed-payoff convergence.

## Scope, overlap and strategic inputs

I checked the packet's local Lean paths with `git ls-files` and read the
relevant declarations statically. The definitions `quittingGame`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Models/Quitting/Game.lean`)
and `IsUniformEquilibriumPayoff`
(`UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean`)
agree with the stage timing and quantifiers of
`quittingUniformEquilibriumPayoffConjecture`
(`UniformEquilibrium/Quitting/Conjecture/Basic.lean`). The terminal bridge
agrees with `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
(`UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean`).
The minmax is `quittingPunishmentValue`
(`UniformEquilibrium/Quitting/Stationary/MinMax.lean`). The needed inequalities
match `quittingPunishmentValue_le_rootSuccessorPayoff_of_tail_ge`
(`UniformEquilibrium/Quitting/Bellman/Finite/PunishmentFloorForward.lean`)
and `quittingPunishmentValue_le_soloReward_of_abnormal`
(`UniformEquilibrium/Quitting/Classification/AbnormalSingletonFloor.lean`).

The declaration `Math.Topology.CriticalLevel.no_potential`
(`MathUE/Topology/CriticalLevelDegree.lean`) needs invariance only at
zeros. The uniform charge gap argument works for any strictly positive
margin bound, as required there. The endpoint convention of
`quittingFloorRobustChargedRelation`
(`UniformEquilibrium/Quitting/Projective/FloorRobustChargedRelation.lean`)
and the hypotheses of
`quittingFloorRobustChargedEdge_charge_add_smoothedCapacity_target_le_source`
and `contDiff_quittingFloorRobustSmoothedCapacity`
(`UniformEquilibrium/Quitting/Projective/FloorRobustCapacitySmoothing.lean`)
fit the proposed inner bound $M+1$, outer bound $M+2$ and inner tolerance
one quarter of the outer one.

The theorem `quittingGame_exists_uniformEquilibriumPayoff_fourPlayer`
(`UniformEquilibrium/Quitting/Classification/FourPlayer/Existence.lean`)
is restricted to four players. I also compared the current working-tree
`quittingGame_exists_uniformEquilibriumPayoff_of_all_normal`
(`UniformEquilibrium/Quitting/Classification/NormalPlayer/Existence.lean`),
which assumes every player is normal. This latter file was untracked at
inspection and is not a dependency of the packet. The accepted Fin4
reductions and table-specific existence packets I examined do not give
an arbitrary-player theorem with abnormal players. The new step removes
the all-normal premise through the restricted domain and the exclusion
of a uniquely persistent abnormal quitter. This resolves the full open
obligation in ordinary mathematics, so no separation of an individual
example from every special-case producer is being claimed or relied on.
There is no paper-specific theorem assumed in this derivation.

**Outstanding strategic inputs are empty.** The independent punishment
profiles come from separate approximate infima. The paths, blocks, limiting
vectors, behavioral calendars and fixed target are all produced. There is
no conditional exception to justify. No claim follows for arbitrary
stochastic games, exact terminal Nash existence, or a single profile valid
at every accuracy. A second independent review and the separate export
checks remain part of the conference gate.
