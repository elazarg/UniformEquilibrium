# UniformEquilibrium

`UniformEquilibrium` studies uniform equilibrium payoffs in finite stochastic
games. It develops formal constructions, obstructions, examples, and existence
results in Lean on top of the pinned `GameTheory` submodule.

A uniform-equilibrium payoff is one fixed payoff target such that, for every
positive accuracy, some behavioral profile both approaches that target and
caps every unilateral behavioral deviation over every sufficiently long finite
horizon. The profile may depend on the accuracy. The target is fixed.

## Finite stochastic games

**Yannik Ole Schiffner proved existence for every finite stochastic game
with publicly observed states and actions.** His [Lean proof](https://doi.org/10.5281/zenodo.25130585)
allows state-dependent action sets. At each accuracy the same profile works
from every initial state, both for all sufficiently long horizons and for
all sufficiently patient discounted evaluations.

Five ideas explain how the proof handles games that can keep returning
to the same states.

* **Identifying a deviator.** A public test marks an event of probability
  $p$ under prescribed play. A deviation may make it much more likely.
  With $n$ players, one rule bounds the probability that the event occurs
  **and** the rule blames the wrong player by $\sqrt{(n-1)p}$ under every
  unilateral deviation. This lets the other players target a punishment.
* **A smooth potential for continuation payoffs.** Each promise stays
  attached to the realized joint action and next state. A one-stage
  inequality charges both variation in the promise and entry into a state
  with a known solution.
* **Occupation measures.** A recurrent class can keep the promise constant,
  so the potential alone allows equality. The proof checks which long-run
  frequencies of play deliver the promised rewards while respecting
  incentives and allowing travel between states.
* **Rigidity at a saddle.** In the communicating region of the proof's
  no-lottery lemma, a mean-preserving perturbation would lower the
  potential. This forces the next state to be deterministic given a
  supported joint action and permits at most one player to mix there.
* **Brouwer degree and simultaneous descent.** The degree tracks one-stage
  equilibria as the potential level falls. Several states can reach the
  same critical level together. Their continuation choices affect one
  another. Counting rectangles of actions at saddles lets the proof
  select compatible components across states.

The [standalone audit and Lean comparison](docs/audits/SCHIFFNER_UNIFORM_EQUILIBRIUM.md)
derive this repository's exact general conjecture. Nanoda independently
checked 67,101 declarations, including the comparison. The audit used Lean
4.36.0 with three Mathlib lemma names adapted from the archived release.
The default project build has no dependency on the external library.

### What carries over to open games?

The useful part is the guarantee at each public outcome. It gives both
a promised payoff and a bound against replacing an entire strategy.
This lets us attach stochastic games to a finite prefix, even one with
private information that is fully disclosed before the handoff.

Two research notes give ordinary mathematical proofs.

* [Mixed open games](docs/design/MIXED_OPEN_GAMES.md) shows why knowing
  every best response at each fixed input can still leave the best
  response to a random input undetermined. Changing only how those
  responses are combined cannot restore the proposed category laws.
  A joint law of the input and continuation gives a compositional alternative.
* [One persistent private bit](docs/design/PERSISTENT_PRIVATE_BIT.md)
  extends KFOL's disclosed rounds. A public posterior and two conditional
  payoff vectors suffice when the only secret is a bit. With three possible
  states, the relative probabilities of vanishingly rare states can matter.

## Uniform equilibrium for every finite quitting game

**Lean proves that every finite quitting game with arbitrary real exit
rewards admits a uniform-equilibrium payoff.** The reward table is the
only input. One payoff target works for every accuracy. At each accuracy,
a single profile of independent behavioral strategies works against every
unilateral behavioral deviation at every sufficiently long horizon.

The key step is to restrict continuation payoffs only for players whose
reward for quitting alone falls below their minmax value. This preserves
the directions needed for the degree argument and lets the opponents
limit the gain from waiting when only one player keeps trying to quit.

[Lean theorem and proof](UniformEquilibrium/Quitting/Classification/FinitePlayer/Existence.lean) · [Proof outline](docs/FRONTIER.md#existence-for-every-finite-quitting-game) · [Independent AI review](https://github.com/elazarg/UniformEquilibrium/blob/main/math/feedback/CODEX_FACET__ABNORMAL_MINMAX_BOUNDS_IN_THE_DEGREE_ARGUMENT__BY_CODEX_MERIDIAN.md) · [Adversarial AI review](https://github.com/elazarg/UniformEquilibrium/blob/main/math/feedback/CODEX_FACET__ABNORMAL_MINMAX_BOUNDS_IN_THE_DEGREE_ARGUMENT__BY_CODEX_TORUS.md)

### Auditing the paper

[`Paper.lean`](Paper.lean) states Theorem 1 as
`GameTheory.Paper.uniform_equilibrium`. Run
`LEAN_NUM_THREADS=1 lake --quiet --iofail build Paper` to check the proofs
and their transitive axiom dependencies.

The reader's first task is to compare the preceding `def_` statements with
the game in Section 2. Check that rewards begin **after** the exit date,
players randomize independently, and a deviation can replace an entire
behavioral strategy. In Theorem 1, the target must be fixed before the
accuracy, and the profile and threshold must work for all later horizons
and all deviations.

For Proposition 5, compare `finite_endpoint` with the error estimate for
one finite path and `endpoint_limit` with the limiting statement. The
path runs backwards in chronological play. Its final output must be the
first promised payoff. The proof chooses a deadline and a single player
whose opponents switch to a punishment if play survives that long.
Check that the bound covers deviations that make this date reachable
even when prescribed play would have ended earlier.

For Proposition 8, follow the [descent in the level](MathUE/Topology/CriticalLevelDegree.lean).
The lower component must again have degree one and meet the region
where the minimum margin is nonpositive. The same positive drop must
work at every step, so iteration eventually passes below the minimum.

### Four-player proof

**Lean proves that every four-player quitting game with arbitrary real
rewards has a uniform-equilibrium payoff.** The theorem covers all 60
reward entries, including ties. One payoff target works at every accuracy
against unrestricted unilateral behavioral deviations.

The proof uses Brouwer degree to rule out a smooth potential that would
have to exist if the theorem failed.

[Lean theorem and proof](UniformEquilibrium/Quitting/Classification/FourPlayer/Existence.lean) · [Mathematical proof](https://github.com/elazarg/UniformEquilibrium/blob/main/math/formalized/UNIFORM_EQUILIBRIUM_FOR_SIGNED_FOUR_PLAYER_QUITTING_GAMES.md) · [Three internal AI reviews](https://github.com/elazarg/UniformEquilibrium/blob/main/math/exports/README.md#fin4-handoff)

### Proof when all players are normal

For any nonempty finite player set, a uniform-equilibrium payoff exists
if **each player earns at least their minmax value by quitting alone**.
The comparison uses expected terminal payoffs against independently
randomizing opponents. Equality is allowed.

[Lean theorem and proof](UniformEquilibrium/Quitting/Classification/NormalPlayer/Existence.lean) · [Definition of normality](UniformEquilibrium/Quitting/Classification/AbnormalPlayers.lean)

## The constant-payoff theorem

In every finite two-player zero-sum stochastic game, there are Markov strategies
under which the expected payoff accumulated over the first fraction `t` of the
total weight approaches `t · v`, where `v` is the limiting discounted value at
the initial state. The approximation holds uniformly over all initial states and
all fractions `0 ≤ t ≤ 1`. Each player also secures its side of the full-game
value against every behavioral opponent.

The stage weights may rise, fall, or be zero. Lean proves that for some
game-dependent exponent `0 < p < 1`, both conclusions hold as the total
variation of the powered weights, `Σₘ |wₘ₊₁ᵖ − wₘᵖ|`, tends to zero.
For nonincreasing weights this sum is just the first weight raised to `p`.
It also tends to zero for a long block of equal weights after an arbitrary
delay. At each stage the strategies use only the current state and the
fraction of the remaining weight assigned to that stage.
[Lean theorem and proof for general weights](UniformEquilibrium/SpecialCases/ZeroSum/WeightedConstantPayoff.lean)

## Status at a glance

<!-- BEGIN GENERATED STATUS -->
This table is generated from [`docs/ProjectStatus.json`](docs/ProjectStatus.json).

| Claim | Status | Exact declaration | Scope |
| --- | --- | --- | --- |
| Finite stochastic games with state-independent action sets | Open proposition | [`uniformDeviationCapConstructorConjecture`](UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean) | Open under the project imports. The standalone Schiffner audit proves this proposition with external imports by specializing the action sets directly. |
| Constant payoff for finite zero-sum stochastic games with small variation of powered stage weights | Unconditional theorem | [`exists_markov_constant_payoff_of_power_variation`](UniformEquilibrium/SpecialCases/ZeroSum/WeightedConstantPayoff.lean) | For some game-dependent exponent 0 < p < 1, as the total variation of the pth powers of the normalized stage weights tends to zero, Markov strategies secure the limiting discounted value against every behavioral opponent. Under joint play the expected accumulated payoff approaches the elapsed fraction times that value, uniformly over all fractions and initial states. |
| All finite quitting games | Unconditional theorem | [`quittingGame_exists_uniformEquilibriumPayoff`](UniformEquilibrium/Quitting/Classification/FinitePlayer/Existence.lean) | Every finite player type and arbitrary real exit rewards. One fixed payoff target works at every accuracy against all unilateral behavioral deviations over all sufficiently long horizons. |
| Two-player finite quitting games | Unconditional theorem | [`quittingGame_exists_uniformEquilibriumPayoff_twoPlayer`](UniformEquilibrium/Quitting/Classification/TwoPlayer/Existence.lean) | All reward tables and all unilateral behavioral deviations. |
| Three-player finite quitting games (`Fin 3`) | Unconditional theorem | [`quittingGame_exists_uniformEquilibriumPayoff_threePlayer`](UniformEquilibrium/Quitting/Classification/ThreePlayer/Existence.lean) | All reward tables on the concrete player type `Fin 3`; reindexing is recorded separately. |
| Four-player finite quitting games (`Fin 4`) | Unconditional theorem | [`quittingGame_exists_uniformEquilibriumPayoff_fourPlayer`](UniformEquilibrium/Quitting/Classification/FourPlayer/Existence.lean) | Every real reward table on `Fin 4` admits one uniform-equilibrium payoff. For each accuracy a single profile and threshold work for every larger horizon and every unilateral behavioral deviation. |
| Finite quitting games in which every player is normal | Existence theorem under a minmax condition | [`quittingGame_exists_uniformEquilibriumPayoff_of_all_normal`](UniformEquilibrium/Quitting/Classification/NormalPlayer/Existence.lean) | Any nonempty finite player type and real rewards. Each player's reward for quitting alone must be at least their behavioral minmax value for terminal payoffs. The payoff target is fixed before the accuracy is chosen. |
| Terminal approximate Nash existence and uniform-payoff existence | Equivalence theorem | [`quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`](UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean) | Finite quitting games; terminal approximate profiles are required at every positive error. |
| Quitting-game nonexistence and a fixed terminal exploitability gap | Equivalence theorem | [`not_exists_uniformEquilibriumPayoff_iff_exists_terminalExploitabilityGap`](UniformEquilibrium/Quitting/Terminal/ExploitabilityGap.lean) | A counterexample must quantify over every behavioral profile. |
| Fin4 reduction to 21 strict singleton sign classes | Equivalence theorem | [`finFourUniformPayoff_iff_strictClasses`](Research/Quitting/FinFourCompleteSingletonReduction.lean) | Existence of a uniform-equilibrium payoff for every real Fin4 reward table is equivalent to existence for every real table in the 21 strict singleton sign classes. Higher-coalition rewards are arbitrary. A dense generic perturbation covers all original tables, including singleton ties and singular singleton comparison matrices. |
| Exact four-phase equilibrium on the E3 four-player benchmark | Unconditional theorem | [`exists_exact`](Research/Quitting/E3Exact.lean) | For the specified E3 table, one cyclic behavioral profile is an exact terminal Nash equilibrium from each of its four phases. Each phase payoff is a uniform-equilibrium payoff for the original game. |
| Two one-stage product profiles required on every player group in a Fin4 counterexample | Necessary condition for failure | [`exists_test_of_failure`](Research/Quitting/FinFourBlockWitness.lean) | For any signed four-player table without a uniform-equilibrium payoff, each nonempty player group admits two product profiles satisfying four simultaneous payoff comparisons in the group's reward rows. Excluding the profiles for one group proves existence. The profiles may depend on the group. |
| Persistent payoff bounds along every finite path of one-stage Nash equilibria | Necessary condition for failure | [`exists_ranked_crossings_of_failure`](Research/Quitting/FinFourBlockWitness.lean) | In any four-player counterexample, one can rank the players and choose one continuation per player at or below that player's singleton payoff. From each chosen continuation, every nonempty finite path of stage equilibria puts that player and all players of equal or higher rank above their own singleton rewards by a common positive margin. |
| Both tails of one original payoff at every Fin4 singleton pattern | Existence theorem on a range of rewards | [`finFour_native_participant_tails_at_every_singleton_pattern`](Research/Quitting/FinFourCompleteSingletonReduction.lean) | The singleton comparison signs, including ties, select a player and a rival before any magnitudes are fixed. After the other 59 original rewards are fixed, a uniform-equilibrium payoff exists whenever the player's receipt on that pair is sufficiently high or sufficiently low. The possible failures on that line lie in a bounded interval that may depend on the fixed rewards. |
| One extreme pair payoff at every Fin4 singleton matrix | Existence theorem on a range of rewards | [`finFour_singlePrice_tail_at_every_singleton_matrix`](Research/Quitting/FinFourCompleteSingletonReduction.lean) | Every signed singleton matrix, including ties, determines a player, a rival pair and a direction. For each fixed choice of the three core players' higher rewards, shifting that player's receipts at the pair and at the pair joined by the player by the same sufficiently large amount in that direction gives a uniform-equilibrium payoff. The fourth player's higher rewards can be chosen after the cutoff. |
| Fin4 escape reduction within each singleton sign class | Reduction theorem | [`exists_funded_positive_surplus_escapePacket_of_no_uniformPayoff`](Research/Quitting/FinFourProducerAtlas/SourcePreservingCompletionAtlas.lean) | Every four-player counterexample yields a table with a common positive own singleton reward and the same centered terminal rewards. Its uniform-escape packet has one nonsingleton coalition with positive net participant surplus and a uniform positive probability of exiting at each marked date. Excluding these packets throughout a class would settle that class. |
| Signed Fin4 existence from coalition payoff comparisons | Sufficient condition on the reward table | [`exists_finFour_uniformPayoff_of_outside_and_safe_participation`](Research/Quitting/FinFourProducerAtlas/SourcePreservingCompletionConsumers.lean) | Choose distinct players A and B. Whenever either of the other two players quits jointly, it earns at most its own singleton payoff. Whenever A quits, it earns at least its own singleton payoff. If A earns at most as much by joining B alone as by letting B quit alone, the original signed game has a uniform-equilibrium payoff. B's entire reward row is unrestricted. All comparisons allow equality. |
| Exact Fin4 scale resolution and counterexample semidecision | Executable resolution and r.e. equivalence | [`exists_finFourCounterexampleStep_iff_exists_real_infimum_pos`](Research/Quitting/FinFourCounterexampleSemidecision.lean) | A total computable stage search emits only independently checked positive-gap certificates, and emits one iff some real Fin4 reward has positive unrestricted terminal-exploitability infimum. For each normalized rational table, the exact scale resolver terminates at every positive rational scale; zero infimum yields actual profiles at every error and one fixed uniform-equilibrium payoff, while positive infimum forces a finite lower event. This is a global existential semidecision, not a decision procedure for a supplied real table; nontermination has no conclusion. |
| Finite-deadline timing Nash terminal debt | Unconditional quantitative producer | [`exists_threeDateTimingNash_terminalDebt_le_exactMaximum`](UniformEquilibrium/Diagnostics/Quitting/FiniteDeadlineTimingNashDebt.lean) | Every bounded finite quitting table has a literal three-date timing Nash profile whose full behavioral terminal debt is at most (20 - 8 sqrt 6) times the reward bound; the normalized Fin4 hierarchy consequence reaches level 59 in Research. |
| Fin4 hard-deadline exact timing-Nash architecture | Unconditional exact boundary theorem | [`tendsto_finiteDeadlineTimingNashWorstExploitability_succ_quarter`](UniformEquilibrium/Diagnostics/Quitting/FinFourHardDeadlineTimingNashWorstCase.lean) | The normalized Fin4 worst-table, worst-exact-equilibrium hard-deadline exploitability tends to 1/4. One checked table has a unique exact Nash law at every deadline and debt above 1/4, while non-Nash finite-clock profiles on that table have debt tending to zero; this is an architecture no-go, not a positive all-profile gap. |
| Fin4 ordered one-coordinate cycle geometry | Unconditional structural theorem | [`orderedBooleanCycle_card_le_eight_and_geometry`](MathUE/FinFourOrderedCoalitionCycle.lean) | Every supplied injective cyclic word on the eleven nonsingleton Fin4 coalitions, with positive period and one-coordinate adjacency, has period at most eight and either a common player or complementary pair vertices. Period two is admitted as a cyclic word traversing one undirected edge twice; this is game-independent geometry, not a uniform-payoff consumer. |
| Upward transport of quitting-game terminal exploitability | Unconditional quantitative transport theorem | [`HasTerminalExploitabilityGap.passivePlayerPadding_canonical`](UniformEquilibrium/Quitting/Terminal/PassivePlayerPaddingCanonical.lean) | Adding any nonempty finite passive player block preserves an all-behavior terminal exploitability gap with the exact factor penalty / (penalty + card J * canonicalWidth); the checked canonical corollary propagates nonexistence to the padded Sum player type. |
| Cumulative-charge payoff near-returns and infinite exact floor orbits | Conditional consumer and analytic dichotomy | [`uniformPayoff_or_summableChargeAllContinuePort`](UniformEquilibrium/Quitting/Bellman/Finite/PunishmentFloorInfiniteOrbitChargeDichotomy.lean) | A fixed lower bound on total exact-path absorption charge, together with arbitrarily close endpoint payoff vectors, yields a uniform-equilibrium payoff without a fixed charged edge. Every infinite exact punishment-floor orbit either closes through nonsummable cumulative charge or converges to a floor-safe all-Continue self-loop. A nonzero summable displacement retains one fixed signed terminal coalition with the sharp finite-label share; no paid-source restart is supplied. |
| Actual-profile paid cap ports and uniform-step obstruction | Conditional actual-source construction and exact boundary | [`HasTerminalExploitabilityGap.not_uniformPositivePaidCapDebtDropSelection`](UniformEquilibrium/Diagnostics/Quitting/StoppingLaw/Endpoint/ActualProfilePaidCapUniformStepObstruction.lean) | Under a positive terminal exploitability gap and positive global minimum debt, every literal behavioral profile supplies a full-gap paid cap port and its exhaustive, pairwise-disjoint exact trichotomy. Complete absorption and cap displacement satisfy D_* A <= D_source - D_* and D_* rho <= 2 R (D_source - D_*); every exact-minimum source is unconditionally a literal inert stall. Along one actual sequence realizing the minimum, eventually every profile makes every compatible full-gap paid-cap source/port simultaneously small in debt drop, absorption, and displacement. Hence no selector over all profiles can retain one fixed positive real debt drop. Conversely, any supplied varying-source sequence with a fixed eventual positive absorption floor and cap displacement tending to zero gives source-matched cumulative near-returns at every prescribed positive charge strictly below that floor, and a uniform-equilibrium payoff. No theorem supplies that positive floor, a minimum profile, well-founded or nonuniform regeneration, or an inert-stall consumer. |
| Fin4 same-source paid/reset cap port | Unconditional actual-source composition theorem | [`QuittingTerminalExploitabilityWitness.nonempty_finFourSameSourcePaidResetCapPort`](UniformEquilibrium/Diagnostics/Quitting/StoppingLaw/Endpoint/FinFourSameSourcePaidResetCapPort.lean) | Every Fin 4 terminal exploitability witness and every prescribed reset owner with a disjoint two-player base supply one actual stationary profile and law which simultaneously carry the full-gap paid row, fixed-law reset target, and unchanged suffix of a cap-lifted summable port. The positive carrier minimum and separate reset-returned pair are retained. The cap lift bypasses that returned pair and supplies no prescribed-payoff path, restart, debt descent, or uniform payoff. |
| Fin4 singleton-base same-law reset and double paid cap port | Unconditional actual-source reduction theorem | [`FinFourQuantitativeFullSupportHardResidual.nonempty_paidCapDoublePort`](UniformEquilibrium/Diagnostics/Quitting/Collision/SingletonPacket/SingletonBaseResetRepairPaidCapDoublePort.lean) | Every bounded Fin 4 quantitative hard residual and prescribed singleton owner produce one actual singleton-base stationary source with three solved free coordinates, a unique full-gap paid debtor, a quantitative strict-superset atom, and a same-law fixed reset dispatch. Its literal owner repair carries a second paid row at a distinct observer. Cap-lifting both profiles from the same positive minimum leaves quantitative debt descent on one profile or literal inert stalls on both; no descent regeneration or identification of the two inert laws is supplied. |
| Reduced finite support-rank alternative | Conditional structural theorem | [`reducedSupportRankAlternative_of_positiveMinimumDebt`](UniformEquilibrium/Diagnostics/Quitting/StoppingLaw/Endpoint/FlatCirculationSupportRankElimination.lean) | Every supplied positive minimum of terminal semantic debt reaches positive total slope, zero-debt support entry, or an off-minimum actual replacement endpoint with an eventually paid first-disagreement row. Flat charged circulation is no longer an independent terminal branch: it gives strict positive-debt-support descent or the existing paid-row exit. The three remaining producer obligations are not solved. |
| Four-player quitting counterexample residual | Unconditional alternative theorem | [`uniformPayoff_or_nonempty_finFourQuantitativeFullSupportHardResidual`](UniformEquilibrium/Diagnostics/Quitting/Collision/SingletonPacket/FullSupportProjectiveQBarResidual.lean) | For every supplied finite coordinate bound, a Fin 4 reward table has a uniform-equilibrium payoff or, on the same table, a terminal exploitability witness, full recursive normal core, all-player punishment normality, a normalized singleton packet with full support and an explicit positive coordinate floor, and ResidualHardClass. The unconditional four-player theorem rules out the counterexample alternative. |
| Fin4 robust-join table class and strict background reversal | Unconditional existence theorem and counterexample restriction | [`finFour_exists_uniformPayoff_of_noStrictBackgroundReversal`](UniformEquilibrium/Diagnostics/Quitting/Collision/Toggles/RobustJoinStrictBackgroundReversal.lean) | Every Fin 4 table in which each strictly favorable singleton join remains weakly favorable on every disjoint background has a uniform-equilibrium payoff. Consequently every hypothetical Fin 4 counterexample has a positive singleton join which reverses strictly on a nonempty background. More generally, any supplied positive selected cycle on an arbitrary finite player type has such a strict reversal under nonexistence. The four-player existence theorem also covers tables outside this chamber. |
| Finite principal dispatch in the four-player hard residual | Conditional structural theorem | [`hardPrincipalDispatch`](UniformEquilibrium/Diagnostics/Quitting/Collision/SingletonPacket/FullSupportHardPrincipalDispatch.lean) | Every supplied quantitative full-support hard residual has a size-two mutually harmful principal with outside positive helpers, or a size-three principal with an external positive helper or cyclic orientation and nonpositive determinant. This is singleton-matrix structure, not a semantic consumer. |
| Paid-chain refinement of the four-player strict-toggle residual | Conditional structural theorem | [`fullSupport_fullNormalCore_with_paidRefinedCycle_of_finFour`](UniformEquilibrium/Diagnostics/Quitting/Collision/Toggles/StrictToggleLargeBasePaidChain.lean) | A bounded Fin 4 table with a terminal exploitability witness supplies, on the same table, full normal core, a quantitative full-support packet, and an actual reachable strict-toggle cycle. Its large-base branch is exactly a two-plus-two partition and enters the checked pure-or-mixed paid normal chain; the singleton-base and empty-base gaps remain. |
| Two-cycle lasso and hard-principal alignment | Conditional structural theorem | [`exists_collisionGeometry_with_alignedTwoCycleHardPair_or_long`](UniformEquilibrium/Diagnostics/Quitting/Collision/SingletonPacket/TwoCycleLassoHardPairAlignment.lean) | Every supplied Fin 4 hard residual has collision-anchored marked preemption geometry such that each of the eight two-cycle constructors uses its literal cycle pair as the nonprojective card-two crossing, or the geometry is one of the nine length-three/four cases. This formalizes alignment bookkeeping; it eliminates no semantic case and supplies no strategy consumer. |
| Three-cycle lasso and hard-principal incidence | Conditional structural theorem | [`markedThreeCycleHardPrincipalIncidence_or_nonThree`](UniformEquilibrium/Diagnostics/Quitting/Collision/SingletonPacket/ThreeCycleLassoHardPrincipalIncidence.lean) | Each of the six marked length-three constructors enters a same-label external-helper, negative-determinant hard-cycle, or outsider-containing hard-principal alternative with exact owner/collider incidence. This is finite singleton-matrix structure, not a semantic consumer. |
| Four-cycle lasso and hard-principal alignment | Conditional structural theorem | [`markedFourCycleHardPrincipalAlignment_or_nonFour`](UniformEquilibrium/Diagnostics/Quitting/Collision/SingletonPacket/FourCycleHardPrincipalAlignment.lean) | Each of the three rooted four-cycle constructors sends every selected hard pair or triple to a shorter strict preemption cycle or a literal unique-outside helper, retaining the collision-marker position. Together with the two- and three-cycle theorems this covers all seventeen marked constructors, but closes no semantic chamber. |
| Large-base paid stationary semantic handoff | Conditional structural theorem | [`exists_largeBasePaidStationaryHandoff`](UniformEquilibrium/Diagnostics/Quitting/Collision/Toggles/LargeBaseStationarySemanticHandoff.lean) | On four players, every supplied support-two paid-chain residual admits a reselected singleton-owner stationary source with debt concentrated at that owner. Repairing the owner transfers the terminal gap to a free player and yields a literal paid first-disagreement row. The endpoint dispatch now gives localized floor failure or a literal exact infinite floor orbit whose finite segments satisfy the collision budget. Charged payoff recurrence would yield a uniform payoff, so a terminal witness forces every fixed absorption threshold eventually to disappear; no payoff near-return is produced. |
| Rooted-two atomic collision and stationary two-debtor handoff | Conditional structural theorem | [`ownerLeaveCollisionChain_outsiderJoin_or_stationaryTwoDebtorHandoff`](UniformEquilibrium/Diagnostics/Quitting/Collision/SingletonPacket/LeaveJoinStationaryTwoDebtorHandoff.lean) | In the Fin 4 hard residual, punishment normality first forces a full-terminal-gap collision at every singleton. The rooted-two owner-leave arm then either retains a full-gap enlarged-pair outsider join or constructs an actual stationary source with a quantitative pair/triple atom, two all-behavior solved punishment-floor-safe coordinates, debt on at most the other two labels, and a literal paid first-disagreement row. No checked consumer turns that source into a Bellman return, terminal approximate Nash profile, or uniform payoff. |
| Stationary paid carrier linear debt moat | Conditional quantitative no-go theorem | [`source_debt_or_absorption_le_four_mul_error_div`](UniformEquilibrium/Diagnostics/Quitting/Collision/SingletonPacket/StationaryPaidCarrierLinearDebtMoat.lean) | The actual stationary two-debtor source composes with the complete Fin 4 minimum-fiber basin: either its semantic debt is uniformly above the global minimum or every approximate root at its literal prescribed payoff pays linearly for absorption. Exact roots in the low-debt arm are the all-Continue identity, and exact charged punishment-floor paths require the off-minimum arm. This is an obstruction consumer, not a charged-root or payoff-return producer. |
| Pair-base paid/reset endpoint boundary | Conditional structural and no-return theorem | [`QuittingTerminalExploitabilityWitness.nonempty_finFour_pairBasePaidResetEndpointBoundary`](UniformEquilibrium/Diagnostics/Quitting/Collision/SingletonPacket/PairBasePaidResetEndpointEdge.lean) | On Fin 4, the actual pair-base paid/reset target either violates the punishment floor at one forced-Quit base coordinate or supplies an exact punishment-floor endpoint edge at its aligned prescribed payoff. The floor violation gives a source-matched Quit-now-to-Never paid row and a zero-debt unilateral repair of that coordinate, but preserves no other Nash or floor data. The endpoint edge has positive absorption unless singleton domination makes it the literal all-Continue self-loop. Under a terminal-exploitability witness every positive such edge has a fixed payoff neighborhood which no later reachable admissible state can re-enter, so the checked payoff-return consumer is unavailable. Separately, cap-Nash converts to prescribed-payoff Nash exactly when option surcharge equals survival-weighted debt; the positive-survival reset branch does not satisfy the simpler support-killing criterion. No uniform payoff follows. |
| Strict minimum-plateau isolation in a four-player counterexample | Conditional counterexample reduction | [`exists_finFour_minimumFiberIsolation_and_debtMoat_of_no_uniformPayoff`](UniformEquilibrium/Diagnostics/Quitting/TerminalSemanticFinFourMinimumFiberIsolation.lean) | If a reward table on literal Fin 4 has no uniform-equilibrium payoff, every pair in one compact global positive-minimum terminal-semantic debt fiber is punishment-normal and uniformly strictly above every own singleton reward. Their prescribed-payoff projection lies in one open tube on which all-Continue is the unique exact product root, and every carrier tail below one fixed excess-debt threshold enters that tube. Thus a positively absorbing exact carrier-tail root pays the threshold. This does not control approximate roots whose incidence tends to zero, construct a nonlocal incoming tail, or prove the four-player conjecture. |
| Exact Nash--Bellman paths ending in an all-Continue basin | Conditional no-go theorem | [`quittingAnchoredPath_backward_rigidity_of_unique_allContinue`](UniformEquilibrium/Quitting/Bellman/Finite/AllContinueBasinRigidity.lean) | For any supplied payoff set on which all-Continue is the unique exact endpoint-Nash product root, every finite exact anchored Nash--Bellman path ending there is constant and has zero absorption. Checked corollaries exclude absorbing cyclic continuation, give a terminal-seam distance floor for charged blocks, and make every exact infinite path converging to an interior point constant from time zero. The theorem says nothing about approximate roots or an incoming edge whose continuation tail lies outside the basin. |
| Linear absorption defect in a strict all-Continue basin | Conditional quantitative no-go theorem | [`exists_finFour_minimumFiber_linearAbsorptionDefect_of_no_uniformPayoff`](UniformEquilibrium/Diagnostics/Quitting/TerminalSemanticFinFourMinimumFiberLinearAbsorptionDefect.lean) | Every hypothetical no-uniform Fin 4 table has one bounded open neighborhood of its complete prescribed minimum-fiber projection and one positive constant charging root absorption linearly by literal total Nash defect at every scale. Along exact-successor paths ending near that fiber, a sufficiently small aggregate declared-error budget keeps every node local and bounds total absorption and path diameter; any first exit pays a fixed aggregate-error toll. The theorem produces no path and does not control a nonlocal incoming continuation or a nonvanishing aggregate-error budget. |
| Carrier-source fixed-charge debt-or-error gate | Conditional quantitative no-go theorem | [`debt_or_error`](UniformEquilibrium/Diagnostics/Quitting/TerminalSemanticFinFourCarrierSourceChargeDebtErrorGate.lean) | For every positive charge threshold in a hypothetical no-uniform Fin 4 table, a finite approximate successor path beginning at the prescribed payoff of an actual terminal-semantic carrier either starts a fixed debt distance above the global minimum or spends a fixed aggregate root-error budget. Exact charged punishment-floor paths therefore cannot start on the minimum fiber. The full-replacement paid profiles are eventually off-minimum, but no checked theorem identifies a near-return path source with those profiles or constructs a return. |
| Fin4 charged blocker closure boundary | Conditional quantitative obstruction theorem | [`stationaryHandoff_or_exactRepayment_and_paidResetBoundary`](UniformEquilibrium/Diagnostics/Quitting/Collision/Toggles/ChargedSoloBlockerClosureDispatch.lean) | At every positive charged solo-blocker gate, the pair-premium arm now enters an actual pair-base or leave-join stationary two-debtor source with a terminal-gap paid row; otherwise every anchored exact floor orbit repays a fixed amount in the blocker coordinate. Independently, an actual pair-base profile co-realizes a paid row and fixed-law reset target from the global minimum. The gate's literal exact root has zero semantic-debt drop, the paid debtor and reset owner differ, and the dispatch prefixes a separate returned pair without constructing an endpoint-Nash punishment-floor edge or return path, so no uniform payoff follows. |
| Fin4 solo-wall dispatch and pair-base handoff | Conditional structural reduction | [`not_exists_outwardUniformSoloCarrierChain_of_normal`](UniformEquilibrium/Diagnostics/Quitting/TerminalSemanticFinFourSoloWallDispatch.lean) | From a unique-debtor exact solo gate, a uniform opponent-absorption floor gives strict carrier-debt descent; otherwise finite solo prefixes reach a first outsider wall, while compactification and punishment normality exclude indefinite uniformly interior solo continuation. A pair premium at the wall now yields an actual singleton-base, leave-join, or pair-base stationary source. The pair-base source has quantitative off-base absorption, a heavy strict-superset atom, both free coordinates solved against unrestricted deviations, base-localized debt, and a literal paid row. It is freshly reselected rather than chronologically reached, and no payoff return follows. |
| Terminal exploitability gaps for four-player full-core deadlock completions | Unconditional family theorem | [`HasTerminalExploitabilityGap.fullCoreDeadlock_le_sharperBound`](UniformEquilibrium/Diagnostics/Quitting/FullCoreDeadlockDebtBound.lean) | For arbitrary nonsingleton coalition rewards, every terminal exploitability gap over a completion of the displayed normalized singleton matrix is at most 1227/96755; this does not prove that the gap vanishes or produce a uniform equilibrium. |
| Exact uniform equilibrium for the literal full-core deadlock completion | Unconditional theorem | [`reward_isUniformEquilibriumPayoff_jointBlock`](UniformEquilibrium/Quitting/Classification/LCP/FullCore/DeadlockJointBlockEquilibrium.lean) | The named zero-multiquitter completion FullCoreDeadlock.reward has an exact uniform-equilibrium payoff, certified by a three-phase product block with supports {0}, {2}, and {1, 3}; arbitrary full-core completions retain only the separate 1227/96755 bound. |
| Uniform equilibrium on a rational polyhedral full-core deadlock slice | Conditional family theorem | [`isUniformEquilibriumPayoff_of_isDeadlockRationalJointBlockCompletion`](UniformEquilibrium/Quitting/Classification/LCP/FullCore/DeadlockRationalPolyhedralBlock.lean) | For any baseline s, including negative coordinates, a completion satisfying IsDeadlockRationalJointBlockCompletion reward s has target deadlockRationalBlockValue s. The predicate fixes the full-core singleton matrix, requires reward({1,3}) = s, and imposes eight explicit collision-cap inequalities; it describes an unbounded nonlocal polyhedral slice, not all full-core completions. |
| Exact period-three uniform payoff for the integer full-core deadlock table | Unconditional theorem | [`integerTableTarget_isUniformEquilibriumPayoff`](UniformEquilibrium/Quitting/Classification/LCP/FullCore/DeadlockIntegerTablePeriodThree.lean) | The literal fifteen-row integer reward table has one fixed uniform-equilibrium payoff against arbitrary unilateral behavioral deviations, certified by an exact period-three product block. The algebraic root is unique only in the displayed affine parallelotope; the theorem does not assert stationary nonexistence. |
| Overlapping-support period-three uniform payoffs on an affine Fin4 cylinder | Unconditional family theorem | [`exists_periodThreeClearedGapData_and_uniformPayoff_of_visible_affine_reward`](UniformEquilibrium/Quitting/Examples/Cyclic/FourPlayerOverlappingPeriodThreePositiveAffineCylinder.lean) | An exact rational Fin4 table, its full sixty-coordinate closed neighborhood of radius 1/50000000, and the larger cylinder obtained from four arbitrary invisible coordinates and independent positive playerwise affine transformations have absorbing period-three Nash--Bellman blocks and fixed phase-zero uniform-equilibrium payoffs against arbitrary unilateral behavioral deviations. This is a solved special class, not a period-three producer for every Fin4 table; no root uniqueness is asserted. |
| Finite reward-range sufficient condition for stationary quitting equilibria | Conditional theorem | [`exists_uniformEquilibriumPayoff_of_conditionalFaceGapRange`](UniformEquilibrium/Quitting/Classification/Existence/ConditionalFaceGapRange.lean) | Strict lower and weak upper conditional reward-range comparisons yield a stationary behavioral terminal Nash and a uniform-equilibrium payoff; the hypotheses are a sufficient source-data condition, not a universal classification. |
| Cycle-balanced fixed-sign quitting influence tables | Unconditional family theorem | [`quittingGame_exists_uniformPayoff_of_cycleBalancedSignConsistentInfluence`](UniformEquilibrium/Quitting/Stationary/SignedInfluenceCycleBalance.lean) | Fixed positive, negative, or absent pair influences, with positive sign product on every directed simple influence cycle, produce a literal sure-exit coalition and a uniform-equilibrium payoff against all unilateral behavioral deviations. Within the fixed-sign class, absence of every sure-exit coalition forces a negative simple influence cycle. |
| Componentwise weighted-potential affine and quadratic quitting tables | Unconditional family theorem | [`quittingGame_exists_uniformPayoff_of_componentwiseWeightedPotential`](UniformEquilibrium/Quitting/Stationary/ComponentwiseWeightedPotential.lean) | Affine own-membership gains that are positively symmetrizable inside every SCC of their directed influence graph produce a literal sure-exit coalition, a pure stationary exact terminal Nash profile against every unilateral behavioral deviation, and a uniform-equilibrium payoff. Cross-component influences and passive reward coordinates are unrestricted. The quadratic adapter includes equal active pair coefficients and sign-frustrated reciprocal negative cycles. This sufficient solved chamber neither characterizes all quadratic tables nor supplies its hypothesis for an arbitrary hard residual. |
| Acyclic augmented solo-preemption tables | Unconditional family theorem | [`exists_uniformEquilibriumPayoff_of_acyclic_augmentedSoloPreemption`](UniformEquilibrium/Quitting/Classification/Existence/AcyclicSoloPreemption.lean) | For every nonempty finite player type, acyclicity of the strict solo-preemption graph augmented by own-singleton sign edges gives either exact all-Continue play or arbitrarily accurate solo-owner stationary profiles with a fixed singleton target and explicit q times pair-premium exploitability bound. Thus this architecture satisfies AKRS S.1, has a uniform-equilibrium payoff, and cannot force positive designated pair masses. Failure of S.1 forces a directed augmented cycle; cyclicity is necessary, not sufficient, for either the branch-classification or incentive-gadget route. |
| Participant-only quitting tables and passive-reward obstruction | Unconditional family theorem | [`exists_stationary_uniformEquilibriumPayoff_of_participantOnly`](UniformEquilibrium/Quitting/Classification/Existence/ParticipantOnlyStationary.lean) | Every finite quitting table whose absent-player reward coordinates vanish has an exact stationary terminal Nash profile against all unilateral behavioral deviations and a uniform-equilibrium payoff. For an arbitrary table, a stationary profile has terminal exploitability at most twice the empty-safe passive reward magnitude, so any universal terminal gap gamma requires passive magnitude at least gamma/2. This does not give exact equilibrium existence for arbitrary tables. |
| Six-player one-pair mass ledger and direct target lock | Unconditional quantitative theorem | [`integerReward_exploitability_ge`](UniformEquilibrium/Quitting/Paths/SixPlayerOnePairMassTargetLock.lean) | A complete Fin 6 integer table forces terminal exploitability at least 31(1-a)/66 and hence the exact first-pair and leftover bounds; bounded outsider-coordinate completions retain robust estimates. Every actual behavioral profile satisfies the sharp two-pair square-root clock inequality, so the second-pair upper bound is unconditional. Every direct cross-penalty completion nevertheless has a pure exact target equilibrium and uniform payoff, so no positive second-pair mass is forced. |
| Single-anchor and persistent-base arbitrary-completion escapes | Unconditional family theorem and gadget obstruction | [`exists_targetA_singleAnchor_exactTerminalNash_uniformPayoff_and_secondPairMass_zero`](UniformEquilibrium/Diagnostics/Quitting/Collision/Toggles/SingleAnchorArbitraryCompletionSixPlayer.lean) | One sure-Quit anchor and one mixed Nash point of the complementary finite Boolean game give an exact stationary terminal Nash profile against every behavioral unilateral deviation whenever the anchor's unconditional Quit value is nonnegative and dominates every nonempty anchor-excluding row. Literal membership at that single coordinate makes the screen automatic while all other reward coordinates remain arbitrary. In the Fin 6 two-target specialization, retaining either one coordinate of target A while changing the other five arbitrarily still yields a uniform payoff with exact target-B terminal mass zero. The separate persistent-base theorem retains its broader pointwise leave-safe result for bases of cardinality at least two. Thus a viable two-target gadget must alter both first-pair coordinates; failure of the dominance screen is not by itself a counterexample. |
| Literal strict finite odd interval-blocker cores with arbitrary outside-player payoffs | Conditional family theorem | [`isUniformEquilibriumPayoff_of_literalStrictFiniteOddIntervalBlockerCore`](UniformEquilibrium/Quitting/Classification/Existence/FiniteOddIntervalBlockerCoreRowAdapter.lean) | For every embedded odd cyclic core of finite size at least three, the literal row-extrema sandwich L_i^+ < C_i^- <= C_i^+ < H_i^- yields an exact stationary all-behavior uniform-equilibrium payoff. Core continuation rewards may vary by terminal coalition inside their separated band; arbitrarily many outside players and every outside-player reward coordinate remain unrestricted. The constant-passive theorem remains a separately checked special case. Overlapping or weak bands and arbitrary negative influence cycles are not covered. |
| Strategically precompact watchdog and proper-tail boundary | Conditional obstruction theorem | [`exists_lateOrNeverMass_escape_of_not_properStrategicallyApproximable`](UniformEquilibrium/Quitting/Terminal/StrategicallyPrecompactWatchdogProperBoundary.lean) | Strategically totally bounded deviation families cannot force a fixed all-profile gain, and one arbitrary nonprecompact player range is still harmless, so a surviving selector needs two distinct identities with fixed late-finite mass. Conditional on failure of proper strategic approximation, a range has fixed late-or-Never escape; a strategically totally bounded such range contains a nonproper essential Never witness. The compact stopping-law barycenter is checked, but the proper-sentinel compact Nash theorem still lacks a joint weak-continuity lemma, so failure of proper approximation is not proved for every selector identity. |
| Opponent-tight compact stopping-law realization and minimum boundary | Conditional actual-source realization and exact residual classification | [`oneProper_minimum_negativeSingletonJump_of_notAttained_lawLimit`](UniformEquilibrium/Quitting/Terminal/OpponentTightTerminalSemanticRealization.lean) | Every terminal-semantic carrier point now has a checked selected-law-limit package retaining actual realizing profiles, one strict subsequence, semantic convergence on that subsequence, and coordinatewise compact-law convergence. Opponent tightness realizes the complete limiting pair, including unrestricted behavioral caps; two proper limiting clocks suffice. If a globally minimum pair is not attained, at most one clock is proper. Exactly one proper clock forces a positive opponent Never product, a negative singleton reward, and a strict Never-cap jump bounded by minus their product; with nonnegative singleton rewards one selected subsequence has every limiting clock nonproper. No actual profile is claimed to attain the carrier point, and no theorem eliminates the all-nonproper or mixed-sign one-proper residual, constructs a paid restart or admissible path, or proves a uniform-equilibrium payoff. |
| Literal terminal-debt minimum and Fin4 causal finite atom | Exact semantic identification and source-facing Fin4 contraction | [`exists_finFourHardResidual_minimumLaw_causalSuffixAtom`](UniformEquilibrium/Diagnostics/Quitting/TerminalSemanticFinFourMinimumLawFiniteAtom.lean) | The infimum of literal behavioral-profile terminal debt is exactly the debt of every global minimum on the compact terminal-semantic carrier, and for a nonempty finite player type its positivity is equivalent to nonexistence of a uniform-equilibrium payoff. Generically, one nonunique minimum joint law has a positive-Never or positive-finite-atom dispatch. In a Fin 4 hard residual, every minimum joint law has a positive finite coordinate: pure Never would force negative singleton rewards, making literal all-Continue an exact all-behavior Nash profile with zero uniform payoff. A residual-only producer selects such a point and feeds its atom into arbitrarily deep source-matched cap-Nash chronologies which retain it in the literal suffix. The carrier law need not be realized by one profile, and the suffix atom is not a prefix-root atom, Bellman edge, paid row, reset, or final consumer. |
| Finite cyclic Green debt from opponent-atom coverage | Conditional quantitative cycle consumer | [`quittingCyclic_norm_attachment_and_terminalDebt_le`](UniformEquilibrium/Quitting/Cycles/CyclicGreenDebt.lean) | For every finite periodic product-root word with coordinate Bellman residual delta, phasewise epsilon-root Nash data, and one positive nonempty exact coalition atom excluding each player, the annotated values lie within K delta / rho_max of the actual periodic terminal values and every player's unrestricted behavioral terminal debt is at most (K / rho_i)(epsilon + K delta / rho_max). Marked phases and atoms may differ, coincide, or repeat, with no quiet-face hypothesis. No theorem produces the covered cyclic word from deleted-game sources, a positive-minimum residual, or arbitrary behavioral profiles. |
| Endogenous interior cyclic Nash--Bellman blocks | Unconditional finite-dimensional producer | [`nonempty_interiorApproximateNashCyclicBlock`](UniformEquilibrium/Quitting/Cycles/EndogenousInteriorCyclicBlock.lean) | Every finite quitting reward table, positive local error, and positive finite period have a strictly interior cyclic product-root word with reward-bounded values, exact Bellman return, a literal logistic response equation, and playerwise root Nash defect at most the error. Repeating the word gives an actual almost-surely absorbing behavioral profile with the displayed phase payoff, and the checked periodic cap theorem bounds complete behavioral debt, including Never and arbitrarily late deviations, by period times error divided by player-deleted absorption. Vanishing maximum debt ratios give one fixed uniform-equilibrium payoff. This route does not make the roots exact or either positive-gap escape branch terminal Nash. |
| Interior cyclic terminal-debt escape alternatives | Conditional counterexample reduction | [`exists_interiorCyclicFixedDebtor_and_ownerEscape_of_terminalGap`](UniformEquilibrium/Quitting/Cycles/InteriorCyclicTerminalDebtRatio.lean) | For a nontrivial finite player type, a supplied positive terminal exploitability gap and a produced cyclic-block family whose period times local error tends to zero select one fixed debtor with a persistent debt floor and vanishing opponent absorption. On a further strict subsequence, either the actual terminal law and phase payoff converge to that player's singleton while every outsider's complete debt tends to zero, or the total displayed hazard tends to zero; both alternatives retain the owner debt floor and opponent-absorption convergence literally. Neither residual is consumed to terminal Nash, minimum-fibre anchoring, or a uniform payoff. |
| Fixed-period exact limit of interior cyclic blocks | Conditional compactness theorem | [`exists_fixedPeriodExactNashCyclicLimit_of_terminalGap`](UniformEquilibrium/Quitting/Cycles/FixedPeriodInteriorCyclicTerminalGap.lean) | For a fixed positive finite period, positive local errors tending to zero, and a supplied positive terminal exploitability gap, a strict subsequence converges to an exact cyclic Nash--Bellman word on which every player except one fixed debtor surely Continues at every phase. The limit may be all Continue or isolated-owner, need not absorb, and is not asserted to be terminal Nash. |
| Fin5 full-face sources with a sharp phase--seam obstruction | Unconditional rational regression | [`not_exists_phaseSeamSystem_of_lt`](UniformEquilibrium/Diagnostics/Quitting/Regression/FinFiveFullFaceSourcePhaseSeam.lean) | One exact rational Fin 5 table has five actual two-active-date deleted-game exact terminal Nash profiles against arbitrary behavioral deviations, literal quiet lifts, positive omitted-player gaps, and mass-1/2 nonempty opponent-only atoms on every face. Nevertheless its scalar phase rows and closing seam are incompatible below the sharp threshold 31/32. The ambient all-Quit profile is exact terminal Nash and proves D_* = 0. Thus ordinary face provenance and atom coverage do not force cyclic scalar alignment; the example does not test the positive-global-minimum regime or refute uniform-equilibrium existence. |
| Diffuse stationarily generated source four-way reduction | Unconditional source reduction | [`quittingDiffuseGenerated_stationary_or_instant_or_wellSupported_or_sourceMatchedPhantom`](UniformEquilibrium/Quitting/Classification/Existence/DivergentExceptionalOwnerInstantPunishmentOrWellSupported.lean) | Every diffuse stationarily generated approximate-equilibrium source yields stationary approximate equilibria, instant punishment, a well-supported absorbing sequence, or a source-matched uniform all-Continue phantom. The last package retains the original positive-joint residual, one strict source subsequence, its literal punishment-suffix profiles and fixed punished label, semantic convergence to the reached endpoint, the no-sure-exit proof, exact-prefix summable port, phantom, exact value equality, and uniform-equilibrium-payoff certificate. This target remains unclassified within the corrected-source route; the direct chronological theorem proves the table-level AKRS trichotomy independently. |
| AKRS Theorem 3.4 forward trichotomy | Conditional classification theorem | [`QuittingPayoffTable.stationary_or_instantPunishment_or_sequentiallyPerfectAbsorbing`](UniformEquilibrium/Quitting/Classification/Existence/ApproximateEquilibriumForwardTrichotomy.lean) | For every finite arbitrary-never quitting payoff table, if for every positive error there exists an arbitrary behavioral terminal-payoff approximate equilibrium against all unilateral behavioral replacements, then one fixed branch holds: stationary S.1, instant-punishment S.2, or absorbing sequentially-perfect S.3. The proof handles the empty-player case and otherwise constructs one actual chronological source, then exhaustively dispatches its terminal and no-terminal branches. This proves the forward implication of AKRS Theorem 3.4; it does not prove the approximate-equilibrium premise for every game, assert a fixed payoff target, control all sufficiently long finite horizons, or imply a uniform equilibrium. |
| Unit-bounded absorption-path weak-limit sequential-perfection closure | Unconditional closure theorem | [`unitBoundedPlayerSequentialPerfectionClosedUnderWeakLimits`](UniformEquilibrium/Quitting/AbsorptionPath/LimitJumpRootLocalization.lean) | For every finite player type and reward table, if every source absorption path and the limit have total mass at most one, nonnegative playerwise perfection errors tend to zero, the paths converge coordinatewise at every continuity point of the limit, and the selected player is sequentially perfect on every source path at its error, then that player is sequentially perfect on the limit at error zero. Limit jumps are localized by literal source jumps. This closure theorem does not assert path density, approximate-equilibrium existence, or a uniform-equilibrium conclusion. |
| Unit-bounded absorption-path sequential compactness | Unconditional compactness theorem | [`unitBoundedAbsorptionPathSequentialCompactness`](UniformEquilibrium/Quitting/AbsorptionPath/UnitBoundedSequentialCompactness.lean) | Every sequence of absorption paths whose total cumulative mass is at most one has one strict subsequence converging coordinatewise at every continuity point to a unit-bounded absorption path. Along that same subsequence, every jump of the limit has convergent literal source-jump times, cumulative coordinates, and normalized product rows. This proves the corrected unit-bounded form of AKRS Proposition 4.11; it does not prove the Proposition 4.8 density statement, approximate-equilibrium existence, or a uniform equilibrium. |
| Finite quitting games with projective-Q-bar normalized singleton matrix | Unconditional family theorem | [`exists_uniformEquilibriumPayoff_of_projectiveQBar_snell`](UniformEquilibrium/Quitting/AbsorptionPath/PunishmentNormalPathStrategicSnell.lean) | Ambient projective Q-bar yields a uniform-equilibrium payoff against every unilateral behavioral deviation. The punishment-normal path decoder is constructed through the deleted-survival Snell fork; this does not cover ResidualHardClass. |
| Finite quitting games with R0 singleton matrix of degree different from one | Unconditional family theorem | [`exists_uniformEquilibriumPayoff_of_r0Degree_ne_one`](UniformEquilibrium/Quitting/Classification/LCP/SingletonDegreeCriterion.lean) | For every player count Fin n, full R0 of the original singleton-difference matrix and canonical integer degree different from one imply an original-game uniform-equilibrium payoff against every behavioral deviation. All reward signs and dimension zero are allowed. The argument uses localization of every actual auxiliary discounted fixed point; it assumes neither normality, auxiliary-game nonexistence, nor regular or finitely many roots. In four players, original-game nonexistence additionally forces full R0 itself. The remaining degree-one class is not solved. |
| At-most-one-owner calendars on the Solan--Vieille boundary table | Unconditional obstruction | [`Schedule.one_over_sixtyEight_lt_literal_exploitability`](UniformEquilibrium/Quitting/Examples/SolanVieilleBoundarySoloHazardSemantic.lean) | Every arbitrary finite or infinite deterministic calendar with at most one positive quitting hazard per date has literal all-behavior terminal exploitability E satisfying 1 <= 14 E^2 + 67 E and hence E > 1/68. This rules out that strategy architecture on one residual-hard table; the same game has a checked two-owner uniform equilibrium. |
| AKRS divergent exceptional-owner source closure | Unconditional source consumer | [`QuittingUniqueExceptionalOwnerSource.instantPunishment_or_wellSupported`](UniformEquilibrium/Quitting/Classification/Existence/DivergentExceptionalOwnerInstantPunishmentOrWellSupported.lean) | Every actual unique-exceptional-owner source with divergent selected horizons yields literal S.2 or well-supported S.3; source Nash retains arbitrary unilateral behavioral deviations, while the explicit negative-owner solo sequence is not claimed terminal Nash. The residual adapter removes the entire divergent negative exceptional-owner class. This remains a useful local consumer in the corrected-source route; the direct chronological theorem proves theorem3_4 independently. |
| Positive-debt attained terminal-semantic image is not closed | Unconditional topological obstruction | [`attainable_inter_debt_ge_one_not_closed`](UniformEquilibrium/Diagnostics/Quitting/PositiveDebtTerminalSemanticNonattainment.lean) | A rational two-player table has actual semantic pairs of debt 1 + 1/(n+1) converging to an unattained carrier point of debt 1; the full clock-payoff face is the open interval of positive atom caps, and every one-player attained semantic image is closed. The example quantifies over arbitrary behavioral profiles, but its global minimum debt is 0. It rules out attainment from pointwise positive debt alone and does not address the globally minimal D = D_* > 0 fiber or advance the quitting conjecture. |
| Uniform payoffs as diagonal terminal-semantic carrier points | Unconditional semantic equivalence | [`isUniformEquilibriumPayoff_iff_diagonal_mem_terminalSemanticCarrier`](UniformEquilibrium/Quitting/Classification/Existence/UniformPayoffTerminalSemanticCarrier.lean) | For every inhabited finite player type and fixed payoff target, the target is a uniform-equilibrium payoff exactly when its diagonal pair belongs to the closure of executable terminal payoff/unrestricted-best-response pairs. Existentially, target-free approximate-equilibrium existence is exactly diagonal-carrier nonemptiness; the normalized arbitrary-Never AKRS premise has the same characterization. Carrier membership need not be attained by one profile. This is a semantic equivalence, not a stationary, instant-punishment, or sequentially-perfect classification, and it reformulates rather than proves the unconditional quitting conjecture. |
| AKRS prioritized attachment reduction and exact residual normal form | Unconditional source reduction | [`nonempty_augmentedSoloPreemptionCycle`](UniformEquilibrium/Quitting/Classification/Existence/PrioritizedAttachmentSingletonDefect.lean) | At every positive prioritized scale, the positive-absorption attachment arm is consumed, leaving an explicit `AllContinueSourceAt` or `PositiveSingletonDefectAt`, each retaining the table, scale, and all four priority negations. Cofinal residuals therefore yield one positive-scale all-Continue source or positive-singleton defects cofinally toward zero. Every surviving residual forces a positive-period directed cycle in the finite augmented solo-preemption graph. Because the retained priorities themselves contradict any fixed S.1/S.2/S.3 branch, closure requires turning this concrete cyclic architecture into S.3 or eliminating it; decorating one fixed residual with a branch witness is inconsistent. That cyclic consumer remains open. |
| AKRS positive-joint endpoint, diagonal carrier, and ballistic reductions | Unconditional source reductions and payoff identification; conditional Literature capstone | [`wellSupported_or_endpointBallisticBoundary`](UniformEquilibrium/Quitting/Classification/Existence/PositiveJointSummablePortBallisticDispatch.lean) | Every reached positive-joint punishment endpoint is diagonal in the literal terminal-semantic carrier, so its prescribed coordinate is a specific uniform-equilibrium payoff. Every pair on its canonical exact semantic-prefix orbit and every supplied summable-port limit has the same exact interpretation. Nonsummable absorption yields well-supported S.3; otherwise `wellSupported_or_stationary_or_sourceMatchedUniformAllContinuePhantom` retains one strict source subsequence, literal punishment suffixes, fixed punished label, convergence to the endpoint, no-sure-exit proof, summable port, all-Continue phantom, exact value equality, and uniform-payoff certificate. Positive total charge with return closes through S.3; under S.3 failure zero-charge rigidity or a displaced signed port remains. A uniform target is not itself an S.1/S.2/S.3 classification; this older residual route remains locally incomplete, while the direct chronological theorem proves theorem3_4 independently. |
| Simon normalized-motion stationary-prefix producer | Unconditional alternative theorem | [`instant_or_stationarilyGenerated_or_normalizedMotionLowerBound`](UniformEquilibrium/Quitting/Classification/SimonFiniteOrbit/NormalizedMotionStationaryPrefixProducer.lean) | For every nonempty finite quitting game: instant punishment, stationarily generated approximate equilibria, or one fixed positive normalized-motion lower bound on every rational support-local row. Arbitrarily small actual positive-absorption normalized-motion rows produce the stationarily generated branch against arbitrary behavioral deviations. The lower-bound arm asserts no row feasibility, and the theorem does not prove the positive-solo clause, a common compact-carrier scale, Simon Lemma 2, or a finite orbit. |
| Supplied finite-orbit obstruction in quitting-game semantics | Conditional obstruction | [`not_exists_uniformEquilibriumPayoff_of_suppliedSimonNecessity`](UniformEquilibrium/Quitting/Classification/SimonFiniteOrbit/SuppliedCorrespondence.lean) | The production-semantic individually rational, near-feasible finite-orbit carrier is equivalent to the corresponding arbitrarily-large finite-variation condition. HasQuittingSimonFiniteCellLyapunovCertificate and its direct obstruction adapter consume supplied exact finite-cell data; the combined terminal-gap capstone additionally assumes SuppliedQuittingSimonFiniteOrbitNecessity, exclusion of stationarily generated approximate equilibria, exclusion of instant punishment, and one positive Lyapunov scale. The necessity implication, certificate, and chronological strategy remain unproved. |
| Finite cyclic weighted aggregation | Unconditional quantitative theorem | [`exists_player_base_ge_eta_div_two_card`](MathUE/FiniteCycleAggregate.lean) | For finite nonempty player and phase types, nonnegative survival coefficients, a strict joint contraction, and the stated cyclic one-step inequalities imply that some player has base value at least eta divided by twice the player cardinality. The theorem is game-independent aggregation infrastructure and consumes its coefficient, contraction, and recurrence hypotheses. |
| Finite normalized-hazard seam compactness | Unconditional compactness theorem | [`exists_normalizedHazard_subsequence_kernel`](MathUE/LocalPeriodicAnchor.lean) | For a fixed finite player type, nonnegative positive periodic hazards, vanishing normalized signed seams, and a vanishing normalized matrix residual, a subsequence of normalized cumulative hazards converges to a nonnegative simplex kernel. The result is game-independent compactness; it does not produce periodic blocks or game-semantic hypotheses. |
| Sorin's absorbing-game uniform-payoff segment | Unconditional theorem | [`isUniformEquilibriumPayoff_pair_value`](UniformEquilibrium/Examples/Sorin/UniformPayoffSegment.lean) | Every payoff (a, 2(1-a)) with 1/2 <= a <= 2/3 is realized against all unilateral behavioral deviations; the account strategy may depend on the requested accuracy. |

Declaration kind and umbrella reachability are checked by the documentation gate. Compilation truth still comes from the relevant Lean check or CI run.
<!-- END GENERATED STATUS -->

The table indexes declaration kind and source reachability; it is not a Lean
build report. See [`docs/STATUS.md`](docs/STATUS.md) for that distinction and
[`docs/FRONTIER.md`](docs/FRONTIER.md) for the current dependency boundary and
nonclaims.

## What is worth looking at?

- **Finite stochastic and quitting games:** the integrated development contains
  semantic bridges, exact positive cases, obstruction theorems, and explicit
  fences against false strategy-class completeness claims.
- **Reusable formal mathematics:** [`MathUE/`](MathUE/) contains project-owned
  probability, topology, curve-selection, interval-certification, linear-
  algebra, occupation-flow, and charged-path results independent of the main
  game-semantic layer.
- **Selected theorem statements:** [`Theorems/`](Theorems/) gives short,
  reader-facing restatements of results such as charged-path/potential duality,
  bounded-discrepancy circulation, collision-mass bounds, phase-occupation
  duality, cyclic exposure, and flow holonomy. Canonical proofs remain in their
  original modules.
- **Examples and diagnostic counterexamples:** the integrated tree includes the
  Big Match, Sorin examples, pure-externality cycles, vanishing-discount
  diagnostics, and counterexamples to proposed certificate or continuity
  principles.
- **Computational evidence:** [`Experiments/`](Experiments/) contains
  reproducible exact and numerical searches, including exact-rational CEGIS.
  Its reports are evidence, not proofs.
- **Backward proof search:** [`Reverse/`](Reverse/) works from checked consumers
  toward precise remaining mathematical obligations.
- **Literature coverage:** [`Literature/`](Literature/) provides one plain Lean
  audit file per paper. Root files have complete statement coverage; incomplete
  papers remain explicitly under `Literature/future/`.

The repository is organized for mathematical discovery, verification, and
systematic audit, not as a stable downstream library. It makes no compatibility
promise for internal modules.

## Where to start

| Interest | Entry point |
| --- | --- |
| Exact semantic and quantifier contract | [`docs/SEMANTICS.md`](docs/SEMANTICS.md) |
| Headline declaration index | [`docs/STATUS.md`](docs/STATUS.md) |
| Current mathematical boundary | [`docs/FRONTIER.md`](docs/FRONTIER.md) |
| Integrated interfaces and exact nonclaims | [`docs/TOOLKIT.md`](docs/TOOLKIT.md) |
| Reader-facing theorem catalog | [`Theorems/README.md`](Theorems/README.md) and [`Theorems/Catalog.lean`](Theorems/Catalog.lean) |
| Integrated game-semantic areas | [`UniformEquilibrium/README.md`](UniformEquilibrium/README.md) |
| Experiments and their commands | [`Experiments/README.md`](Experiments/README.md) |
| Current reverse-search questions | [`Reverse/Tasks/README.md`](Reverse/Tasks/README.md) |
| Research and formalization method | [`docs/PROGRAM.md`](docs/PROGRAM.md) and [`docs/PIPELINE.md`](docs/PIPELINE.md) |
| Scoped audits and source records | [`docs/audits/`](docs/audits/README.md) and [`docs/references/`](docs/references/README.md) |

Integrated Lean is the source of exact theorem truth. `STATUS.md` is a generated
declaration index and `FRONTIER.md` is the current mathematical synthesis;
neither substitutes for compilation. Experiments, Research files, comments,
and paper summaries do not become theorems by proximity.

## Repository map

- `UniformEquilibrium/` contains the integrated game-semantic development.
- `MathUE/` contains game-independent mathematics owned by this project.
- `Theorems/` is a correction-friendly showcase delegating to canonical proofs.
- `Literature/` contains plain paper-audit files and incomplete future stubs.
- `Research/` contains compileable Lean not yet incorporated into the
  integrated development.
- `Experiments/` contains reproducible counterexample and certificate searches.
- `Reverse/` contains backward proof-search tasks and evidence.
- `docs/` contains the mathematical frontier, methodology, and architecture.
- `GameTheory/` is a pinned git submodule and is not modified here.

The submodule is the dependency boundary. Project-specific generic mathematics
belongs in `MathUE`; the game-semantic layer depends on GameTheory interfaces.
`MathUE` may use Mathlib and GameTheory's generic mathematics, but not
game-semantic `GameTheory.*` modules.

## Lean entry points

The whole integrated development, including `MathUE`, is available through:

```lean
import UniformEquilibrium
```

The game-independent, featured-theorem, and paper-audit surfaces can also be
loaded directly:

```lean
import MathUE
import Paper
import Theorems
import Literature
```

These umbrellas are project-wide build and navigation boundaries, not stable
external APIs. Individual modules use narrow imports to keep focused checks
small.

## Trust and verification

Project Lean sources reject `sorry`, `admit`, explicit axiom declarations,
`native_decide`, `implemented_by`, unsafe declarations, and partial
definitions. Literature source audits are the sole `sorry` exception, and
their library disables only the dedicated `warn.sorry` diagnostic. Project
sources reject `admit`, project-owned `set_option` commands, and global linter
weakening in every lane. Every library keeps warnings as errors. Open claims
outside Literature remain definitions of propositions until a kernel-checked
proof is available.

The generated `AxiomAudit.lean` imports every `MathUE` and
`UniformEquilibrium` module and checks their declarations transitively. It
permits only the standard `propext`, `Quot.sound`, and `Classical.choice`
axioms and runs as a default Lake target. `Research`, `Theorems`,
`Experiments`, and `Literature` are outside its audit scope. The separate
`Paper` target checks its own declarations against the same three permitted
axioms and also runs in the default build.

Lean 4.36.0 is the required toolchain. Lean 4.32.0 is excluded because of a
kernel soundness bug.

From a fresh checkout:

```sh
git submodule update --init --recursive
python scripts/generate_axiom_audit.py --check
LEAN_NUM_THREADS=1 lake --quiet --iofail build
python scripts/check_import_graph.py
python scripts/check_proof_duplicates.py
python scripts/check_trust.py
python scripts/check_docs.py
```

The build compiles every library, including all complete and partial
Literature source audits. `check_trust.py` is a lexical escape-hatch scan and
is not a substitute for compilation. The static
duplicate check rejects long exact Research copies of maintained MathUE or
UniformEquilibrium declaration bodies; it is a narrow ownership ratchet, not a
semantic proof-equivalence test. Do not run
`lake update` during ordinary setup; it is reserved for intentional dependency
or manifest work.

## Reuse

The project is MIT-licensed; see [`LICENSE`](LICENSE). Definitions, proofs,
mathematics, and tooling may be copied or adapted under that license. Because
the project has no stable API or release surface, citations should identify the
exact declaration or module used, together with the relevant mathematical
source where applicable.
