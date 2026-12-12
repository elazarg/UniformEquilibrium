/-
Copyright (c) 2026 GameTheory contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: GameTheory contributors.
-/

import UniformEquilibrium.Quitting.Root.InteriorCoalitionOdds
import UniformEquilibrium.Quitting.Terminal.RecipientScaledTerminalSemantics
import Research.Quitting.CausalTailEscapeMaxAbsorptionCore
import Research.Quitting.ExactPrefixAtomTransport
import UniformEquilibrium.Diagnostics.Quitting.TerminalSemanticAtomicBlockerResetAdapter
import UniformEquilibrium.Diagnostics.Quitting.TerminalSemanticPreemptedOwnerQuadraticMargin
import UniformEquilibrium.Quitting.Classification.LCP.ThreeCore.CapDebtBellmanReduction
import UniformEquilibrium.Quitting.Root.OpponentCoalitionPayoff
import Research.Quitting.FixedPairMinimumTailNormalizedReturn
import Research.Quitting.FinFourProducerAtlas.SourcePreservingCompletionAtlas
import Research.Quitting.FinFourProducerAtlas.ThreeRoleRegeneration

/-!
# Exact semantic consumers for source-preserving completion modes

Uniform escape feeds one literal retained tail to the maximal-absorption
same-tail return/undercharge theorem.  Minimum return feeds the stabilized
forced-pair rows to the source-independent decorated-family compactifier.

Both adapters retain their complete incoming packets.  In particular the
entrance, residual, source chronology, behavioral spines, semantic tails, and
outcome laws are not reconstructed from carrier membership.  Neither result
is a uniform-equilibrium theorem.
-/

noncomputable section

namespace GameTheory

open Filter _root_.Set _root_.Math.Probability Math.PMFProduct
open scoped Topology

variable {reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)}
variable {bound : ℝ}
variable {source : FinFourMinimumAtomProducer reward bound}
variable {entrance : FinFourSourcePreservingSingletonEntrance source}
variable {parent : FinFourSourcePreservingCofinalSingletonPacket entrance}

namespace FinFourUniformEscapePacket

/-- The literal post-date continuation profile behind one semantic tail. -/
def continuationProfile
    (packet : FinFourUniformEscapePacket parent) (rank : ℕ) :
    (quittingGame reward).BehaviorProfile :=
  quittingAllContinueProfileSpine reward (packet.stream.frame rank).targetProfile
    ((packet.stream.frame rank).stage + 1)

/-- The continuation profile denotes exactly the stored collision tail. -/
theorem semanticPair_continuationProfile_eq_tail
    (packet : FinFourUniformEscapePacket parent) (rank : ℕ) :
    quittingTerminalSemanticPair reward (packet.continuationProfile rank) =
      packet.stream.tail rank :=
  (packet.stream.tail_eq_framePostDateTail rank).symm

/-- Its complete terminal outcome law remains the literal reference law. -/
theorem continuationProfile_outcomeLaw_eq_reference
    (packet : FinFourUniformEscapePacket parent) (rank : ℕ) :
    quittingTerminalOutcomeMass reward (packet.continuationProfile rank) =
      quittingTerminalOutcomeMass reward
        (quittingAllContinueProfileSpine reward
          (packet.stream.frame rank).referenceProfile
            ((packet.stream.frame rank).stage + 1)) := by
  rw [continuationProfile, (packet.stream.frame rank).postDateSpine_eq_reference]

/-- Literal one-root profile representing a returned semantic prefix. -/
def returnedProfile
    (packet : FinFourUniformEscapePacket parent) (rank : ℕ)
    (root : Fin 4 → PMF Bool) : (quittingGame reward).BehaviorProfile :=
  quittingRootThenContinuationProfile reward root
    (packet.continuationProfile rank)

/-- The returned profile realizes the exact semantic prefix at the same tail. -/
theorem semanticPair_returnedProfile_eq_prefix
    (packet : FinFourUniformEscapePacket parent) (rank : ℕ)
    (root : Fin 4 → PMF Bool) :
    quittingTerminalSemanticPair reward (packet.returnedProfile rank root) =
      quittingTerminalSemanticPrefix reward root (packet.stream.tail rank) := by
  rw [returnedProfile, quittingTerminalSemanticPair_rootThenContinuation,
    packet.semanticPair_continuationProfile_eq_tail rank]

/-- The half-floor tolerance is positive and remains strictly below the
literal escape floor. -/
theorem halfFloor_pos_and_lt
    (packet : FinFourUniformEscapePacket parent) :
    0 < packet.floor / 2 ∧ packet.floor / 2 < packet.floor := by
  constructor <;> linarith [packet.floor_pos]

/-- Every retained literal tail reaches the maximal-absorption exact cap--Nash
dispatch at half the uniform escape floor.  The result is a same-tail return
selection or universal same-tail undercharge; it is not a reset compiler. -/
theorem exists_maximalCapNash_halfFloorDispatch
    (packet : FinFourUniformEscapePacket parent) (rank : ℕ) :
    ∃ root : Fin 4 → PMF Bool,
      IsεQuittingRootNash reward (packet.stream.tail rank).2 0 root ∧
      0 < quittingStationaryContinueMass root ∧
      (∀ other : Fin 4 → PMF Bool,
        IsεQuittingRootNash reward (packet.stream.tail rank).2 0 other →
          quittingRootAbsorptionMass other ≤
            quittingRootAbsorptionMass root) ∧
      (IsQuittingCapNashResetReturnSelection
          (reward := reward) source.point.1 (packet.stream.tail rank) root
            (packet.floor / 2) ∨
        ((∀ other : Fin 4 → PMF Bool,
            IsεQuittingRootNash reward (packet.stream.tail rank).2 0 other →
              ¬ IsQuittingCapNashResetReturnSelection
                (reward := reward) source.point.1
                  (packet.stream.tail rank) other (packet.floor / 2)) ∧
          quittingTerminalSemanticDebtSum (packet.stream.tail rank) *
                quittingRootAbsorptionMass root <
            (quittingTerminalSemanticDebtSum (packet.stream.tail rank) -
                quittingTerminalSemanticDebtSum source.point.1) -
                  packet.floor / 2 ∧
          (IsεQuittingRootNash reward (packet.stream.tail rank).2 0
              (quittingAllContinueRoot : Fin 4 → PMF Bool) ∨
            ∃ blocker : Fin 4,
              let eta := reward (quittingSingletonTerminal blocker) blocker -
                (packet.stream.tail rank).2 blocker
              0 < eta ∧
                eta / (eta + 2 * quittingRewardBound reward) ≤
                  quittingRootAbsorptionMass root ∧
                ¬ IsQuittingCapNashResetReturnSelection
                  (reward := reward) source.point.1
                    (packet.stream.tail rank) root (packet.floor / 2)))) := by
  apply exists_maximalCapNash_returnSelection_or_sameTailUndercharge
    reward source.point.1 (packet.stream.tail rank) (packet.floor / 2)
      (M := quittingRewardBound reward)
  · exact abs_reward_le_quittingRewardBound reward
  · exact source.minimum
  · exact source.minimumDebt_pos
  · have hfloor := packet.tailDebt_floor rank
    linarith [packet.floor_pos]
  · exact packet.stream.tail_mem rank

/-- A selected half-floor return has the advertised literal returned-profile
debt bound.  This does not add the reset-coordinate premise required by later
reset compilers. -/
theorem returnedProfile_debt_le_minimum_add_halfFloor
    (packet : FinFourUniformEscapePacket parent) (rank : ℕ)
    (root : Fin 4 → PMF Bool)
    (hnash : IsεQuittingRootNash reward (packet.stream.tail rank).2 0 root)
    (hreturn : IsQuittingCapNashResetReturnSelection
      (reward := reward) source.point.1 (packet.stream.tail rank) root
        (packet.floor / 2)) :
    quittingTerminalSemanticDebtSum
        (quittingTerminalSemanticPair reward
          (packet.returnedProfile rank root)) ≤
      quittingTerminalSemanticDebtSum source.point.1 + packet.floor / 2 := by
  rw [packet.semanticPair_returnedProfile_eq_prefix rank root]
  exact (capNashReturnSelection_iff_tailEscape_prefix_nearMinimum
    source.point.1 (packet.stream.tail rank) root (packet.floor / 2) hnash).1
      hreturn

end FinFourUniformEscapePacket

/-! ## The stabilized fixed-pair decorated family -/

namespace FinFourMinimumReturnPacket

/-- The fixed pair terminal determined by the stabilized singleton and forced
owners. -/
def normalizedTerminal
    (packet : FinFourMinimumReturnPacket parent) :
    {S : Finset (Fin 4) // S.Nonempty} :=
  ⟨{packet.stream.singletonOwner, packet.stream.forcedOwner}, by simp⟩

/-- Every actual row routes to the displayed stabilized pair. -/
theorem row_forcedTerminal_eq_normalizedTerminal
    (packet : FinFourMinimumReturnPacket parent) (rank : ℕ) :
    (packet.stream.row rank).packet.forcedAdapter.routedTerminal =
      packet.normalizedTerminal := by
  apply Subtype.ext
  rw [(packet.stream.row rank).packet.forcedTerminal_val,
    packet.stream.row_singletonOwner rank,
    packet.stream.row_forcedOwner rank]
  rfl

/-- The forced-pair tail is exactly the collision tail stored by the same
source-preserving row. -/
theorem forcedPairTail_eq_tail
    (packet : FinFourMinimumReturnPacket parent) (rank : ℕ) :
    quittingTerminalSemanticPair reward
        (quittingAllContinueProfileSpine reward
          (packet.stream.row rank).packet.forcedAdapter.targetProfile
            ((packet.stream.frame rank).stage + 1)) =
      packet.stream.tail rank := by
  rw [packet.stream.forcedPair_postDateTail_eq_reference rank,
    packet.stream.tail_eq_framePostDateTail rank,
    (packet.stream.frame rank).postDateSpine_eq_reference]

/-- Actual comparison/forced-pair rows with one fixed terminal and owner. -/
def normalizedDecoratedFamily
    (packet : FinFourMinimumReturnPacket parent) :
    QuittingMarkedPairDecoratedFamily reward where
  sourceProfile := fun rank ↦ (packet.stream.frame rank).pureSingletonProfile
  profile := fun rank ↦
    (packet.stream.row rank).packet.forcedAdapter.targetProfile
  mark := fun rank ↦ (packet.stream.frame rank).stage
  terminal := packet.normalizedTerminal
  markedOwner := packet.stream.forcedOwner
  gainMover := packet.stream.forcedOwner
  markedMass_pos := by
    intro rank
    rw [← packet.row_forcedTerminal_eq_normalizedTerminal rank]
    exact source.minimumSingletonClockResolution_pos.trans_le
      (packet.stream.row rank).packet.resolution_le_forcedPairStageMass
  actualGain_pos := by
    intro rank
    rw [← packet.stream.row_forcedOwner rank]
    change 0 < (packet.stream.row rank).packet.forcedOwnerGain
    exact (mul_pos source.minimumSingletonClockResolution_pos
      source.residual.witness.terminalGap_pos).trans_le
        (packet.stream.row rank).packet.resolution_mul_terminalGap_le_forcedOwnerGain
  markedOwnerDefect_eq_zero := by
    intro rank
    rw [← packet.stream.row_forcedOwner rank]
    exact (packet.stream.row rank).packet.forcedOwnerDefect_eq_zero

@[simp] theorem normalizedDecoratedFamily_sourceProfile
    (packet : FinFourMinimumReturnPacket parent) (rank : ℕ) :
    packet.normalizedDecoratedFamily.sourceProfile rank =
      (packet.stream.frame rank).pureSingletonProfile := rfl

@[simp] theorem normalizedDecoratedFamily_profile
    (packet : FinFourMinimumReturnPacket parent) (rank : ℕ) :
    packet.normalizedDecoratedFamily.profile rank =
      (packet.stream.row rank).packet.forcedAdapter.targetProfile := rfl

@[simp] theorem normalizedDecoratedFamily_mark
    (packet : FinFourMinimumReturnPacket parent) (rank : ℕ) :
    packet.normalizedDecoratedFamily.mark rank =
      (packet.stream.frame rank).stage := rfl

/-- The normalized row retains the complete literal reference spine. -/
theorem normalizedDecoratedFamily_postDateSpine_eq_reference
    (packet : FinFourMinimumReturnPacket parent) (rank : ℕ) :
    quittingAllContinueProfileSpine reward
        (packet.normalizedDecoratedFamily.profile rank)
          (packet.normalizedDecoratedFamily.mark rank + 1) =
      quittingAllContinueProfileSpine reward
        (packet.stream.frame rank).referenceProfile
          ((packet.stream.frame rank).stage + 1) :=
  packet.stream.forcedPair_postDateSpine_eq_reference rank

/-- The normalized row retains the complete literal reference outcome law. -/
theorem normalizedDecoratedFamily_postDateLaw_eq_reference
    (packet : FinFourMinimumReturnPacket parent) (rank : ℕ) :
    quittingTerminalOutcomeMass reward
        (quittingAllContinueProfileSpine reward
          (packet.normalizedDecoratedFamily.profile rank)
            (packet.normalizedDecoratedFamily.mark rank + 1)) =
      quittingTerminalOutcomeMass reward
        (quittingAllContinueProfileSpine reward
          (packet.stream.frame rank).referenceProfile
            ((packet.stream.frame rank).stage + 1)) := by
  rw [packet.normalizedDecoratedFamily_postDateSpine_eq_reference rank]

/-- The stabilized exact-tail packet supplies the generic minimum-tail
decorated-family contract without changing its literal continuation. -/
def minimumTailSource
    (packet : FinFourMinimumReturnPacket parent) :
    QuittingMarkedPairMinimumTailSource packet.normalizedDecoratedFamily
      source.point.1 where
  minimum_mem := source.semantic_mem
  minimum_global := source.minimum
  minimum_pos := source.minimumDebt_pos
  markedMassFloor := source.minimumSingletonClockResolution
  markedMassFloor_pos := source.minimumSingletonClockResolution_pos
  markedMass_floor := by
    intro rank
    change source.minimumSingletonClockResolution ≤
      quittingStageCoalitionMass reward
        (packet.stream.row rank).packet.forcedAdapter.targetProfile
          (packet.stream.frame rank).stage packet.normalizedTerminal
    rw [← packet.row_forcedTerminal_eq_normalizedTerminal rank]
    exact (packet.stream.row rank).packet.resolution_le_forcedPairStageMass
  actualGainFloor := source.minimumSingletonClockResolution *
    source.residual.witness.terminalGap
  actualGainFloor_pos := mul_pos source.minimumSingletonClockResolution_pos
    source.residual.witness.terminalGap_pos
  actualGain_floor := by
    intro rank
    change source.minimumSingletonClockResolution *
        source.residual.witness.terminalGap ≤
      quittingTerminalPayoff reward
          (packet.stream.row rank).packet.forcedAdapter.targetProfile
            packet.stream.forcedOwner -
        quittingTerminalPayoff reward
          (packet.stream.frame rank).pureSingletonProfile
            packet.stream.forcedOwner
    rw [← packet.stream.row_forcedOwner rank]
    exact (packet.stream.row rank).packet.resolution_mul_terminalGap_le_forcedOwnerGain
  tailDebt_tendsto := by
    have htail := packet.tailDebt_tendsto_minimum
    apply htail.congr'
    filter_upwards [] with rank
    exact congrArg quittingTerminalSemanticDebtSum
      (packet.forcedPairTail_eq_tail rank).symm

/-- The stabilized owners are distinct, so the normalized terminal is a
genuine pair. -/
theorem normalizedTerminal_card
    (packet : FinFourMinimumReturnPacket parent) :
    packet.normalizedTerminal.val.card = 2 := by
  rw [← packet.row_forcedTerminal_eq_normalizedTerminal 0]
  exact (packet.stream.row 0).packet.forcedTerminal_card

end FinFourMinimumReturnPacket

namespace QuittingMarkedPairMinimumReturnActualizer

variable {packet : FinFourMinimumReturnPacket parent}
variable {selection : QuittingMarkedPairMinimumTailSelection
  packet.minimumTailSource}
variable {point : QuittingMarkedPairDecoration (Fin 4)}

/-- The actual stabilized stream row behind one raw-prefix actualizer row. -/
def completionOriginRank
    (actualizer : QuittingMarkedPairMinimumReturnActualizer
      selection.selectedFamily source.point.1 selection.massDensity
        selection.gainDensity point) (rank : ℕ) : ℕ :=
  selection.subsequence (actualizer.originRank rank)

/-- The literal finite root word used by the actualized completion row. -/
def completionOriginRoots
    (actualizer : QuittingMarkedPairMinimumReturnActualizer
      selection.selectedFamily source.point.1 selection.massDensity
        selection.gainDensity point) (rank : ℕ) : List (Fin 4 → PMF Bool) :=
  actualizer.originRoots rank

/-- The actualized target is the displayed root word prefixed to the actual
forced-pair endpoint row. -/
theorem completion_profile_eq_literalRootStack
    (actualizer : QuittingMarkedPairMinimumReturnActualizer
      selection.selectedFamily source.point.1 selection.massDensity
        selection.gainDensity point) (rank : ℕ) :
    actualizer.profiles rank =
      quittingLiteralRootStackProfile reward
        (actualizer.completionOriginRoots rank)
        ((packet.stream.row
          (actualizer.completionOriginRank rank)).packet.forcedAdapter.targetProfile) := by
  rfl

/-- Arbitrary prefixing preserves the full behavioral tail of the exact
selected source-preserving reference row. -/
theorem completion_postDateSpine_eq_reference
    (actualizer : QuittingMarkedPairMinimumReturnActualizer
      selection.selectedFamily source.point.1 selection.massDensity
        selection.gainDensity point) (rank : ℕ) :
    quittingAllContinueProfileSpine reward (actualizer.profiles rank)
        (actualizer.mark rank + 1) =
      quittingAllContinueProfileSpine reward
        ((packet.stream.frame
          (actualizer.completionOriginRank rank)).referenceProfile)
        ((packet.stream.frame (actualizer.completionOriginRank rank)).stage +
          1) := by
  calc
    quittingAllContinueProfileSpine reward (actualizer.profiles rank)
          (actualizer.mark rank + 1) =
        quittingAllContinueProfileSpine reward
          (selection.selectedFamily.profile (actualizer.originRank rank))
          (selection.selectedFamily.mark (actualizer.originRank rank) + 1) :=
      selection.selectedFamily.descendant_postMarkSpine_eq
        (actualizer.originRank rank) (actualizer.originRoots rank)
    _ = _ := packet.normalizedDecoratedFamily_postDateSpine_eq_reference
      (actualizer.completionOriginRank rank)

end QuittingMarkedPairMinimumReturnActualizer

/-- Source-preserving exact-tail normalized result.  The generic compactified
point is retained, while the equality arm is upgraded to the checked Fin4
regeneration-or-ascent consumer. -/
structure FinFourMinimumReturnNormalizedThreeRoleOrStrictInert
    (packet : FinFourMinimumReturnPacket parent) where
  generic : QuittingMarkedPairMinimumTailNormalizedResult
    packet.minimumTailSource
  outcome :
    (∃ actualizer : QuittingMarkedPairMinimumReturnActualizer
        generic.selection.selectedFamily source.point.1
          generic.selection.massDensity generic.selection.gainDensity
            generic.point,
      generic.point.wholeDebt =
          quittingTerminalSemanticDebtSum source.point.1 ∧
        Nonempty (FinFourThreeRoleRegenerationOrAscent source
          actualizer.packet)) ∨
    (quittingTerminalSemanticDebtSum source.point.1 < generic.point.wholeDebt ∧
      ∀ root : Fin 4 → PMF Bool,
        IsεQuittingRootNash reward generic.point.whole.1.2 0 root ↔
          root = (quittingAllContinueRoot : Fin 4 → PMF Bool))

namespace FinFourMinimumReturnPacket

/-- Exact-tail minimum return reaches actual three-role endpoint-law
regeneration/ascent or the strict normalized inert obstruction. -/
theorem nonempty_normalizedThreeRole_or_strictInert
    (packet : FinFourMinimumReturnPacket parent) :
    Nonempty (FinFourMinimumReturnNormalizedThreeRoleOrStrictInert packet) := by
  obtain ⟨generic⟩ :=
    packet.minimumTailSource.nonempty_normalizedThreeRole_or_strictInert (by
      change 1 < packet.normalizedTerminal.val.card
      rw [packet.normalizedTerminal_card]
      norm_num)
  refine ⟨{ generic := generic, outcome := ?_ }⟩
  rcases generic.outcome with hreturn | hinert
  · left
    obtain ⟨actualizer, heq, mover, recipient, ⟨endpoint⟩⟩ := hreturn
    exact ⟨actualizer, heq,
      endpoint.nonempty_finFourRegenerationOrAscent⟩
  · exact Or.inr hinert

end FinFourMinimumReturnPacket

namespace FinFourMinimumReturnNormalizedThreeRoleOrStrictInert

/-- The outer monodromy-free entrance residual remains recoverable from the
stored packet.  Equality-arm regeneration preserves only the source's
underlying quantitative hard residual; it does not reconstruct this outer
residual or preserve the entrance chronology. -/
def residual
    {packet : FinFourMinimumReturnPacket parent}
    (_result : FinFourMinimumReturnNormalizedThreeRoleOrStrictInert packet) :
    FinFourProducerResidualWithoutMonodromy reward bound :=
  parent.residual

@[simp] theorem residual_eq_entrance
    {packet : FinFourMinimumReturnPacket parent}
    (result : FinFourMinimumReturnNormalizedThreeRoleOrStrictInert packet) :
    result.residual = entrance.toResidual := rfl

end FinFourMinimumReturnNormalizedThreeRoleOrStrictInert

/-! ## One-shot dependent completion consumer -/

/-- All literal rows of one escape packet carry the checked same-tail
half-floor dispatch. -/
structure FinFourUniformEscapeConsumed
    (packet : FinFourUniformEscapePacket parent) where
  dispatch : ∀ rank,
    ∃ root : Fin 4 → PMF Bool,
      IsεQuittingRootNash reward (packet.stream.tail rank).2 0 root ∧
      0 < quittingStationaryContinueMass root ∧
      (∀ other : Fin 4 → PMF Bool,
        IsεQuittingRootNash reward (packet.stream.tail rank).2 0 other →
          quittingRootAbsorptionMass other ≤
            quittingRootAbsorptionMass root) ∧
      (IsQuittingCapNashResetReturnSelection
          (reward := reward) source.point.1 (packet.stream.tail rank) root
            (packet.floor / 2) ∨
        ((∀ other : Fin 4 → PMF Bool,
            IsεQuittingRootNash reward (packet.stream.tail rank).2 0 other →
              ¬ IsQuittingCapNashResetReturnSelection
                (reward := reward) source.point.1
                  (packet.stream.tail rank) other (packet.floor / 2)) ∧
          quittingTerminalSemanticDebtSum (packet.stream.tail rank) *
                quittingRootAbsorptionMass root <
            (quittingTerminalSemanticDebtSum (packet.stream.tail rank) -
                quittingTerminalSemanticDebtSum source.point.1) -
                  packet.floor / 2 ∧
          (IsεQuittingRootNash reward (packet.stream.tail rank).2 0
              (quittingAllContinueRoot : Fin 4 → PMF Bool) ∨
            ∃ blocker : Fin 4,
              let eta := reward (quittingSingletonTerminal blocker) blocker -
                (packet.stream.tail rank).2 blocker
              0 < eta ∧
                eta / (eta + 2 * quittingRewardBound reward) ≤
                  quittingRootAbsorptionMass root ∧
                ¬ IsQuittingCapNashResetReturnSelection
                  (reward := reward) source.point.1
                    (packet.stream.tail rank) root (packet.floor / 2))))

namespace FinFourUniformEscapePacket

/-- Bundle the independently checked dispatch at every retained row. -/
theorem nonempty_consumed (packet : FinFourUniformEscapePacket parent) :
    Nonempty (FinFourUniformEscapeConsumed packet) :=
  ⟨⟨packet.exists_maximalCapNash_halfFloorDispatch⟩⟩

end FinFourUniformEscapePacket

/-- The consumed terminal outcome, still indexed by the exact entrance
residual selected before either semantic consumer runs. -/
inductive FinFourSourcePreservingConsumedOutcome
    (residual : FinFourProducerResidualWithoutMonodromy reward bound) : Type
  | uniformEscape
      {source : FinFourMinimumAtomProducer reward bound}
      {entrance : FinFourSourcePreservingSingletonEntrance source}
      (parent : FinFourSourcePreservingCofinalSingletonPacket entrance)
      (residual_eq : parent.residual = residual)
      (packet : FinFourUniformEscapePacket parent)
      (consumed : FinFourUniformEscapeConsumed packet)
  | minimumReturn
      {source : FinFourMinimumAtomProducer reward bound}
      {entrance : FinFourSourcePreservingSingletonEntrance source}
      (parent : FinFourSourcePreservingCofinalSingletonPacket entrance)
      (residual_eq : parent.residual = residual)
      (packet : FinFourMinimumReturnPacket parent)
      (consumed : FinFourMinimumReturnNormalizedThreeRoleOrStrictInert packet)

/-- Consume either structural terminal mode without changing its exact
residual index. -/
theorem FinFourSourcePreservingCompletionOutcome.nonempty_consumed
    {residual : FinFourProducerResidualWithoutMonodromy reward bound}
    (outcome : FinFourSourcePreservingCompletionOutcome residual) :
    Nonempty (FinFourSourcePreservingConsumedOutcome residual) := by
  cases outcome with
  | @uniformEscape source entrance parent hresidual packet =>
      obtain ⟨consumed⟩ := packet.nonempty_consumed
      exact ⟨.uniformEscape parent hresidual packet consumed⟩
  | @minimumReturn source entrance parent hresidual packet =>
      obtain ⟨consumed⟩ :=
        packet.nonempty_normalizedThreeRole_or_strictInert
      exact ⟨.minimumReturn parent hresidual packet consumed⟩

/-- Reward-level exhaustive composition: a uniform payoff already exists, or
the exact entrance residual reaches one of the two checked semantic consumers.
The second arm is not itself a uniform-equilibrium conclusion. -/
theorem uniformPayoff_or_sourcePreservingConsumedOutcome
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    {bound : ℝ} (hreward : ∀ terminal who, |reward terminal who| ≤ bound) :
    FinFourCompletionTerminal reward ∨
      ∃ residual : FinFourProducerResidualWithoutMonodromy reward bound,
        Nonempty (FinFourSourcePreservingConsumedOutcome residual) := by
  rcases uniformPayoff_or_sourcePreservingCompletionOutcome reward hreward with
      hterminal | houtcome
  · exact Or.inl hterminal
  · obtain ⟨residual, ⟨outcome⟩⟩ := houtcome
    exact Or.inr ⟨residual, outcome.nonempty_consumed⟩

/-- Changing one positive common singleton level to another charges precisely the actual
joint Never probability, once per player. -/
theorem quittingTerminalDebtSum_commonSingleton_reprice
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (p : (quittingGame reward).BehaviorProfile) :
    quittingTerminalDebtSum (quittingRewardAtCommonSingleton reward t) p =
      quittingTerminalDebtSum (quittingRewardAtCommonSingleton reward s) p +
        4 * (t - s) * quittingLiveMassLimit (quittingRewardAtCommonSingleton reward s) p := by
  let base := quittingRewardAtCommonSingleton reward s
  let new := quittingRewardAtCommonSingleton reward t
  have heq : new = quittingPlayerwiseAffineReward base (fun _ ↦ 1) (fun _ ↦ t - s) := by
    funext terminal i
    simp [new, base, quittingRewardAtCommonSingleton, quittingPlayerwiseAffineReward]
  have hcoord (i : Fin 4) : quittingTerminalDeviationDebt new p i =
      quittingTerminalDeviationDebt base p i + (t - s) * quittingLiveMassLimit base p := by
    unfold quittingTerminalDeviationDebt
    rw [quittingContinuationBestResponseValue_eq_finitePureReplyValue_of_solo_nonneg
      new p i (by simpa [new] using ht),
      quittingContinuationBestResponseValue_eq_finitePureReplyValue_of_solo_nonneg
        base p i (by simpa [base] using hs), heq,
      quittingFinitePureReplyValue_playerwiseAffine base (fun _ ↦ 1) (fun _ ↦ t - s) p i
        (by norm_num),
      quittingTerminalPayoff_playerwiseAffine base (fun _ ↦ 1) (fun _ ↦ t - s) p i]
    ring
  change (∑ i, quittingTerminalDeviationDebt new p i) = _
  simp_rw [hcoord]
  simp [Finset.sum_add_distrib, quittingTerminalDebtSum, base, mul_assoc]

private theorem commonSingleton_realize_debt_never
    (base : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (x : QuittingTerminalSemanticLawPoint (Fin 4))
    (hx : x ∈ quittingTerminalSemanticLawCarrier base) :
    ∃ ps : ℕ → (quittingGame base).BehaviorProfile,
      Tendsto (fun n ↦ quittingTerminalDebtSum base (ps n)) atTop
        (𝓝 (quittingTerminalSemanticDebtSum x.1)) ∧
      Tendsto (fun n ↦ quittingLiveMassLimit base (ps n)) atTop (𝓝 (x.2 none)) := by
  obtain ⟨ps, hps⟩ :=
    exists_behaviorProfile_sequence_joint_tendsto_of_mem_terminalSemanticLawCarrier base x hx
  refine ⟨ps, ?_, ?_⟩
  · simp only [quittingTerminalDebtSum_eq_terminalSemanticDebtSum]
    exact (continuous_quittingTerminalSemanticDebtSum.tendsto _).comp
      ((continuous_fst.tendsto x).comp hps)
  · exact (((continuous_apply none).comp continuous_snd).tendsto x).comp hps

/-- A failed four-player table admits a common positive singleton level at which the minimum
debt is positive and every physical profile pays a quadratic penalty in its Never mass. -/
theorem exists_commonSingleton_quadraticNeverFloor_of_no_uniformPayoff
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (hno : ¬∃ payoff : Payoff (Fin 4),
      (quittingGame reward).IsUniformEquilibriumPayoff none payoff) :
    ∃ t c v : ℝ, 0 < t ∧ 0 < c ∧ 0 < v ∧ v ≤ 1 ∧
      let new := quittingRewardAtCommonSingleton reward t
      0 < quittingTerminalDebtSumInf new ∧ ∀ p, quittingTerminalDebtSumInf new +
        c * (quittingLiveMassLimit new p - v)^2 ≤ quittingTerminalDebtSum new p := by
  obtain ⟨s, hs, hfailed, hpos⟩ :=
    exists_commonSingleton_positiveNever_minima_of_no_uniformPayoff reward hno
  let base := quittingRewardAtCommonSingleton reward s
  let m := quittingTerminalDebtSumInf base
  have hm : 0 < m :=
    quittingTerminalDebtSumInf_pos_iff_not_exists_uniformEquilibriumPayoff.mpr hfailed
  obtain ⟨q, hq, _, _, hqmin⟩ :=
    exists_minimum_terminalSemanticLawCarrier_of_not_uniformPayoff base hfailed
  have hqpos := hpos q hq hqmin
  let c := min s m / 8
  have hc : 0 < c := div_pos (lt_min hs hm) (by norm_num)
  have hcs : 8 * c ≤ s := by dsimp [c]; linarith [min_le_left s m]
  have hcm : 8 * c ≤ m := by dsimp [c]; linarith [min_le_right s m]
  let obj (z : QuittingTerminalSemanticLawPoint (Fin 4)) :=
    quittingTerminalSemanticDebtSum z.1 - c * (z.2 none)^2
  have hcont : Continuous obj := (continuous_quittingTerminalSemanticDebtSum.comp
    continuous_fst).sub (continuous_const.mul (((continuous_apply none).comp continuous_snd).pow 2))
  obtain ⟨x, hx, hmin⟩ := (quittingTerminalSemanticLawCarrier_isCompact base).exists_isMinOn
    ⟨q, hq⟩ hcont.continuousOn
  let v := x.2 none
  let D := quittingTerminalSemanticDebtSum x.1
  obtain ⟨profiles, hD, hw⟩ := commonSingleton_realize_debt_never base x hx
  change Tendsto _ atTop (𝓝 D) at hD
  change Tendsto _ atTop (𝓝 v) at hw
  have hmD : m ≤ D := ge_of_tendsto' hD (fun n ↦ quittingTerminalDebtSumInf_le (profiles n))
  have h0 : 0 ≤ v := ge_of_tendsto' hw (fun n ↦ quittingLiveMassLimit_nonneg base (profiles n))
  have h1 : v ≤ 1 := le_of_tendsto' hw (fun n ↦
    (quittingLiveMassLimit_le base (profiles n) 0).trans (quittingLiveMass_le_one base _ 0))
  have hv : 0 < v := by
    by_contra! hz
    have hv0 := le_antisymm hz h0
    have h := hmin hq
    change D - c * v^2 ≤ quittingTerminalSemanticDebtSum q.1 - c * (q.2 none)^2 at h
    rw [hv0, hqmin] at h
    change D - c * 0^2 ≤ m - c * (q.2 none)^2 at h
    nlinarith [mul_pos hc (sq_pos_of_pos hqpos)]
  let t := s - c * v / 2
  let new := quittingRewardAtCommonSingleton reward t
  have hcv : c * v ≤ c := mul_le_of_le_one_right hc.le h1
  have ht : 0 < t := by dsimp [t]; linarith
  have he (p : (quittingGame base).BehaviorProfile) : quittingTerminalDebtSum new p =
      quittingTerminalDebtSum base p - 2 * c * v * quittingLiveMassLimit base p := by
    rw [show quittingTerminalDebtSum new p = _ from
      quittingTerminalDebtSum_commonSingleton_reprice reward hs.le ht.le p]
    dsimp only [base, t]
    ring
  have hlower (p : (quittingGame base).BehaviorProfile) :
      D - 2 * c * v^2 + c * (quittingLiveMassLimit base p - v)^2 ≤
        quittingTerminalDebtSum new p := by
    have h := hmin (quittingTerminalSemanticLawPoint_mem_carrier base p)
    change D - c * v^2 ≤ quittingTerminalSemanticDebtSum (quittingTerminalSemanticPair base p) -
      c * (quittingLiveMassLimit base p)^2 at h
    rw [← quittingTerminalDebtSum_eq_terminalSemanticDebtSum] at h
    rw [he]
    linarith
  have hle : quittingTerminalDebtSumInf new ≤ D - 2 * c * v^2 := by
    have hlim := hD.sub (hw.const_mul (2 * c * v))
    have h := ge_of_tendsto' hlim (fun n ↦
      (quittingTerminalDebtSumInf_le (reward := new) (profiles n)).trans_eq (he (profiles n)))
    change quittingTerminalDebtSumInf new ≤ D - 2 * c * v * v at h
    linarith
  have hge : D - 2 * c * v^2 ≤ quittingTerminalDebtSumInf new := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨p, rfl⟩
    linarith [hlower p, mul_nonneg hc.le (sq_nonneg (quittingLiveMassLimit base p - v))]
  have hv2 : v^2 ≤ 1 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  refine ⟨t, c, v, ht, hc, hv, h1, ?_, ?_⟩
  · change 0 < quittingTerminalDebtSumInf new
    linarith [mul_le_of_le_one_right hc.le hv2]
  · intro p
    change quittingTerminalDebtSumInf new + c * (quittingLiveMassLimit new p - v)^2 ≤ _
    rw [quittingLiveMassLimit_congr_reward new base p]
    linarith [hlower p]

/-- On the very same repriced table, the escape constructor supplies a new marked source
and every pair of pooled physical cuts satisfies the quantitative cap estimate. -/
theorem exists_commonSingleton_escapePacket_and_cutModulus_of_no_uniformPayoff
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (hno : ¬∃ payoff : Payoff (Fin 4),
      (quittingGame reward).IsUniformEquilibriumPayoff none payoff) :
    ∃ t c v : ℝ, 0 < t ∧ 0 < c ∧ 0 < v ∧
      let new := quittingRewardAtCommonSingleton reward t
      let m := quittingTerminalDebtSumInf new
      0 < m ∧
        (∀ p, m + c * (quittingLiveMassLimit new p - v)^2 ≤ quittingTerminalDebtSum new p) ∧
        (∀ x y : QuittingPooledPhysicalCut new m,
          2 * c * v^2 * (y.never - x.never)^2 ≤ ∑ i, |y.cap i - x.cap i|) ∧
        ∃ (bound : ℝ) (source : FinFourMinimumAtomProducer new bound)
            (selected : FinFourSourcePreservingSelectedEntrance source)
            (parent : FinFourSourcePreservingCofinalSingletonPacket (.selected selected)),
          source.point.2 none = v ∧ 1 < source.atom.terminal.val.card ∧
            Nonempty (FinFourUniformEscapePacket parent) := by
  obtain ⟨t, c, v, ht, hc, hv, _, hm, floor⟩ :=
    exists_commonSingleton_quadraticNeverFloor_of_no_uniformPayoff reward hno
  let new := quittingRewardAtCommonSingleton reward t
  let m := quittingTerminalDebtSumInf new
  refine ⟨t, c, v, ht, hc, hv, hm, floor, fun x y ↦ x.never_modulus y hc hv floor, ?_⟩
  have hall (z : QuittingTerminalSemanticLawPoint (Fin 4))
      (hz : z ∈ quittingTerminalSemanticLawCarrier new)
      (hmin : quittingTerminalSemanticDebtSum z.1 = m) : z.2 none = v := by
    obtain ⟨ps, hD, hw⟩ := commonSingleton_realize_debt_never new z hz
    rw [hmin] at hD
    have h := le_of_tendsto_of_tendsto'
      (tendsto_const_nhds (x := m) |>.add (((hw.sub_const v).pow 2).const_mul c)) hD
      (fun n ↦ floor (ps n))
    have hzsq : (z.2 none - v)^2 ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith) hc
    nlinarith [sq_nonneg (z.2 none - v)]
  obtain ⟨z, hz, _, _, hmin⟩ := exists_minimum_terminalSemanticLawCarrier_of_debtSumInf_pos new hm
  obtain ⟨bound, _, hbound⟩ := exists_quittingRewardBound new
  have hfailed := quittingTerminalDebtSumInf_pos_iff_not_exists_uniformEquilibriumPayoff.mp hm
  obtain ⟨source, selected, parent, _, _, hcard, packet⟩ :=
    exists_finFourUniformEscapePacket_of_positiveNever_minimum new hbound hfailed z hz hmin
      (hall z hz hmin ▸ hv)
  exact ⟨bound, source, selected, parent, hall source.point source.point_mem source.debt_eq_inf,
    hcard, packet⟩

private theorem markedCut_rebuild_semantics
    (p : (quittingGame reward).BehaviorProfile) (start len : ℕ) :
    quittingTerminalSemanticPair reward (quittingLiteralRootStackProfile reward
      (List.ofFn fun k : Fin len ↦ quittingProfileLiveRoot reward p (start + k.val))
      (quittingAllContinueProfileSpine reward p (start + len))) =
        quittingTerminalSemanticPair reward (quittingAllContinueProfileSpine reward p start) := by
  induction len generalizing start with
  | zero => simp
  | succ len ih =>
    rw [List.ofFn_succ, quittingLiteralRootStackProfile_cons,
      quittingTerminalSemanticPair_rootThenContinuation]
    conv_rhs => rw [quittingTerminalSemanticPair_spine_eq_prefix]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
    congr 1
    convert ih (start + 1) using 1
    simp [Nat.add_assoc, Nat.add_comm 1]

private theorem exists_pooledCut_at_actual_dates
    (ps : ℕ → (quittingGame reward).BehaviorProfile) (date : ℕ → ℕ) {m : ℝ}
    (hD : Tendsto (fun n ↦ quittingTerminalDebtSum reward (ps n)) atTop (𝓝 m)) :
    ∃ (x : QuittingPooledPhysicalCut reward m) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ n, x.tail n = quittingAllContinueProfileSpine reward (ps (φ n)) (date (φ n))) ∧
      Tendsto (fun n ↦ quittingLiveMass reward (ps (φ n)) (date (φ n))) atTop (𝓝 x.reach) := by
  let tail n := quittingAllContinueProfileSpine reward (ps n) (date n)
  let roots n := List.ofFn fun k : Fin (date n) ↦ quittingProfileLiveRoot reward (ps n) (0 + k.val)
  let point (n : ℕ) : ℝ × QuittingTerminalSemanticLawPoint (Fin 4) :=
    (quittingLiveMass reward (ps n) (date n),
      quittingTerminalSemanticPair reward (tail n), quittingTerminalOutcomeMass reward (tail n))
  have hmem (n : ℕ) : point n ∈ Set.Icc (0 : ℝ) 1 ×ˢ quittingTerminalSemanticLawCarrier reward :=
    ⟨⟨quittingLiveMass_nonneg reward _ _, quittingLiveMass_le_one reward _ _⟩,
      quittingTerminalSemanticLawPoint_mem_carrier reward _⟩
  obtain ⟨z, _, φ, hφ, hlim⟩ :=
    (isCompact_Icc.prod (quittingTerminalSemanticLawCarrier_isCompact reward)).tendsto_subseq hmem
  have hr := (continuous_fst.tendsto z).comp hlim
  have hj := (continuous_snd.tendsto z).comp hlim
  have hsem := (continuous_fst.tendsto z.2).comp hj
  have hpay := (continuous_fst.tendsto z.2.1).comp hsem
  have hcap := (continuous_snd.tendsto z.2.1).comp hsem
  have hdebt (n : ℕ) : quittingTerminalDebtSum reward
      (quittingLiteralRootStackProfile reward (roots n) (tail n)) =
        quittingTerminalDebtSum reward (ps n) := by
    simp only [quittingTerminalDebtSum_eq_terminalSemanticDebtSum]
    have h := markedCut_rebuild_semantics (reward := reward) (ps n) 0 (date n)
    simpa [roots, tail, quittingAllContinueProfileSpine] using
      congrArg quittingTerminalSemanticDebtSum h
  have hreach (n : ℕ) : quittingLiteralRootStackJointSurvival (roots n) =
      quittingLiveMass reward (ps n) (date n) := by
    rw [quittingLiveMass_eq_jointSurvivalWeight_profileLiveRoot]
    exact quittingLiteralRootStackJointSurvival_ofFn _ _ _
  refine ⟨{
    roots := fun n ↦ roots (φ n)
    tail := fun n ↦ tail (φ n)
    reach := z.1
    never := z.2.2 none
    assigned := ∑ i, z.2.1.1 i
    cap := z.2.1.2
    reach_lim := by simpa only [hreach, Function.comp_def, point] using hr
    never_lim := (((continuous_apply none).comp continuous_snd).tendsto z.2).comp hj
    assigned_lim := tendsto_finsetSum Finset.univ
      (fun i _ ↦ ((continuous_apply i).tendsto _).comp hpay)
    cap_lim := fun i ↦ ((continuous_apply i).tendsto _).comp hcap
    debt_lim := by simpa only [hdebt, Function.comp_def] using hD.comp hφ.tendsto_atTop
    }, φ, hφ, fun _ ↦ rfl, hr⟩

/-- The funded reference gives an actual post-mark cap vector separated from every pooled
minimizing root cap. The cut uses the unedited behavioral spine immediately after the mark. -/
theorem FinFourUniformEscapePacket.exists_postmark_cut_separated_from_roots
    {selected : FinFourSourcePreservingSelectedEntrance source}
    {packet : FinFourSourcePreservingCofinalSingletonPacket (.selected selected)}
    (escape : FinFourUniformEscapePacket packet) {c v : ℝ} (hc : 0 < c) (hv : 0 < v)
    (floor : ∀ p, quittingTerminalDebtSumInf reward + c * (quittingLiveMassLimit reward p - v)^2 ≤
      quittingTerminalDebtSum reward p) :
    ∃ (y : QuittingPooledPhysicalCut reward (quittingTerminalDebtSumInf reward)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ n, y.tail n = quittingAllContinueProfileSpine reward
        (escape.stream.frame (φ n)).referenceProfile ((escape.stream.frame (φ n)).stage + 1)) ∧
      (∃ x : QuittingPooledPhysicalCut reward (quittingTerminalDebtSumInf reward),
        x.reach = 1 ∧ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
          ∀ n, x.tail n = (escape.stream.frame (φ (ψ n))).referenceProfile) ∧
      ∀ x : QuittingPooledPhysicalCut reward (quittingTerminalDebtSumInf reward), x.reach = 1 →
        2 * c * v^2 * (v * source.minimumSingletonClockResolution)^2 ≤
          ∑ i, |y.cap i - x.cap i| := by
  let ps (n : ℕ) := (escape.stream.frame n).referenceProfile
  let date (n : ℕ) := (escape.stream.frame n).stage + 1
  have hD := escape.stream.referenceDebt_tendsto
  rw [source.debt_eq_inf] at hD
  obtain ⟨y, φ, hφ, htail, hr⟩ := exists_pooledCut_at_actual_dates ps date hD
  obtain ⟨root, ψ, hψ, hroot, hreach⟩ := exists_pooledCut_at_actual_dates
    (fun n ↦ ps (φ n)) (fun _ ↦ 0) (hD.comp hφ.tendsto_atTop)
  have hr1 : root.reach = 1 := by
    apply tendsto_nhds_unique hreach
    simpa only [quittingLiveMass_zero] using (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop))
  refine ⟨y, φ, hφ, htail, ⟨root, hr1, ψ, hψ, hroot⟩, ?_⟩
  intro x hx
  have hpre := x.reach_mul_never hc floor
  rw [hx, one_mul] at hpre
  have hpost := y.reach_mul_never hc floor
  let mass := source.minimumSingletonClockResolution
  have hm : 0 < mass := source.minimumSingletonClockResolution_pos
  have hcut : y.reach ≤ 1 - mass := le_of_tendsto' hr fun n ↦
    FinFourStabilizedForcedPairStream.selected_postmark_reach_le (escape.stream.frame (φ n))
      _ (Nat.lt_succ_self _)
  have hw := ge_of_tendsto' y.never_lim (fun n ↦ quittingLiveMassLimit_nonneg reward _)
  have hwv : v ≤ y.never := hpost ▸ mul_le_of_le_one_left hw (by linarith)
  have hdiff : v * mass ≤ y.never - v := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hcut) hw, mul_nonneg (sub_nonneg.mpr hwv) hm.le]
  have hs := sq_le_sq' (by linarith [mul_pos hv hm]) hdiff
  have hmod := x.never_modulus y hc hv floor
  rw [hpre] at hmod
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans hmod

private def markMix (p a b : ℝ) : ℝ := p * a + (1 - p) * b

private theorem markMix_midpoint (p d a b : ℝ) :
    markMix (p + d) a b + markMix (p - d) a b = 2 * markMix p a b := by
  unfold markMix
  ring

private theorem markMax_midpoint (p a b u w : ℝ)
    (h : markMix p a b ≠ markMix p u w ∨ a - b = u - w) :
    ∀ᶠ d : ℝ in 𝓝 0,
      max (markMix (p + d) a b) (markMix (p + d) u w) +
        max (markMix (p - d) a b) (markMix (p - d) u w) =
          2 * max (markMix p a b) (markMix p u w) := by
  have sameSide (a b u w : ℝ) (hlt : markMix p a b < markMix p u w) :
      ∀ᶠ d : ℝ in 𝓝 0, markMix (p + d) a b < markMix (p + d) u w ∧
        markMix (p - d) a b < markMix (p - d) u w := by
    have cont (a b : ℝ) : Continuous (fun t ↦ markMix t a b) := by unfold markMix; fun_prop
    have he := (cont a b).continuousAt.eventually_lt (cont u w).continuousAt hlt
    have hp : Tendsto (fun d : ℝ ↦ p + d) (𝓝 0) (𝓝 p) := by
      simpa using (tendsto_const_nhds (x := p)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
    have hn : Tendsto (fun d : ℝ ↦ p - d) (𝓝 0) (𝓝 p) := by
      simpa using (tendsto_const_nhds (x := p)).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
    exact (hp.eventually he).and (hn.eventually he)
  rcases lt_trichotomy (markMix p a b) (markMix p u w) with hlt | heq | hgt
  · filter_upwards [sameSide a b u w hlt] with d hd
    simpa only [max_eq_right hlt.le, max_eq_right hd.1.le, max_eq_right hd.2.le] using
      markMix_midpoint p d u w
  · have hs := h.resolve_left (not_not.mpr heq)
    unfold markMix at heq
    have hb : b = w := by linear_combination heq - p * hs
    have ha : a = u := by linarith
    subst u
    subst w
    simp [markMix_midpoint]
  · filter_upwards [sameSide u w a b hgt] with d hd
    simpa only [max_eq_left hgt.le, max_eq_left hd.1.le, max_eq_left hd.2.le] using
      markMix_midpoint p d a b

private theorem markEndpoint_mix (root : Fin 4 → PMF Bool) (k i : Fin 4)
    (mu : PMF Bool) (tail : Payoff (Fin 4)) (action : Bool) :
    let offer (r : Fin 4 → PMF Bool) := quittingRootExpectedPayoff reward tail
      (Function.update r i (PMF.pure action)) i
    offer (Function.update root k mu) =
      markMix (mu true).toReal (offer (Function.update root k (PMF.pure true)))
        (offer (Function.update root k (PMF.pure false))) := by
  dsimp only
  by_cases h : k = i
  · subst i
    simp only [Function.update_idem]
    unfold markMix
    ring
  · simp_rw [Function.update_comm h]
    rw [quittingRootExpectedPayoff_updateCoordinate_eq_endpointMix reward tail _ k i mu,
      pmfBool_false_toReal]
    rfl

private theorem quadraticFloor_on_prefixedLaw
    {c v : ℝ} (floor : ∀ p, quittingTerminalDebtSumInf reward +
      c * (quittingLiveMassLimit reward p - v)^2 ≤ quittingTerminalDebtSum reward p)
    (child : QuittingTerminalSemanticLawPoint (Fin 4))
    (hchild : child ∈ quittingTerminalSemanticLawCarrier reward) (root : Fin 4 → PMF Bool) :
    quittingTerminalDebtSumInf reward + c * (quittingStationaryContinueMass root *
        child.2 none - v)^2 ≤
      quittingTerminalSemanticDebtSum (quittingTerminalSemanticPrefix reward root child.1) := by
  obtain ⟨ps, hD, hw⟩ := commonSingleton_realize_debt_never reward _
    (quittingTerminalSemanticLawPrefix_mem_carrier reward root child hchild)
  exact le_of_tendsto_of_tendsto'
    (tendsto_const_nhds.add (((hw.sub_const v).pow 2).const_mul c)) hD (fun n ↦ floor (ps n))

/-- At a minimum reached by prefixing a physical joint-carrier child with a product row,
each positive hazard forces a different player's immediate Quit and optimal Wait to tie.
The two offers have unequal slopes in that participant's hazard. -/
theorem exists_rival_tied_at_quadraticMinimum_root
    (child : QuittingTerminalSemanticLawPoint (Fin 4))
    (hchild : child ∈ quittingTerminalSemanticLawCarrier reward)
    (root : Fin 4 → PMF Bool) (k : Fin 4) (hk : 0 < (root k true).toReal)
    {c v : ℝ} (hc : 0 < c) (hv : 0 < v)
    (floor : ∀ p, quittingTerminalDebtSumInf reward + c * (quittingLiveMassLimit reward p - v)^2 ≤
      quittingTerminalDebtSum reward p)
    (hmin : quittingTerminalSemanticDebtSum (quittingTerminalSemanticPrefix reward root child.1) =
      quittingTerminalDebtSumInf reward) :
    let Q (r : Fin 4 → PMF Bool) (i : Fin 4) := quittingRootQuitPayoff reward child.1.1 r i
    let W (r : Fin 4 → PMF Bool) (i : Fin 4) := quittingRootContinuePayoff reward
      (Function.update child.1.1 i (child.1.2 i)) r i
    ∃ i ≠ k, Q root i = W root i ∧
      Q (Function.update root k (PMF.pure true)) i - Q (Function.update root k (PMF.pure false)) i ≠
      W (Function.update root k (PMF.pure true)) i -
        W (Function.update root k (PMF.pure false)) i := by
  intro Q W
  let r (a : Bool) := Function.update root k (PMF.pure a)
  let q := (root k true).toReal
  let R := quittingStationaryContinueMass (r false) * child.2 none
  let m := quittingTerminalDebtSumInf reward
  let mixQ (x : ℝ) (i : Fin 4) := markMix x (Q (r true) i) (Q (r false) i)
  let mixW (x : ℝ) (i : Fin 4) := markMix x (W (r true) i) (W (r false) i)
  let mixU (x : ℝ) (i : Fin 4) := markMix x
    (quittingRootSuccessorPayoff reward child.1.1 (r true) i)
    (quittingRootSuccessorPayoff reward child.1.1 (r false) i)
  let debt (x : ℝ) := ∑ i, (max (mixQ x i) (mixW x i) - mixU x i)
  have hQ (mu : PMF Bool) (i : Fin 4) : Q (Function.update root k mu) i =
      mixQ (mu true).toReal i := markEndpoint_mix root k i mu _ true
  have hW (mu : PMF Bool) (i : Fin 4) : W (Function.update root k mu) i =
      mixW (mu true).toReal i := markEndpoint_mix root k i mu _ false
  have hD (mu : PMF Bool) : quittingTerminalSemanticDebtSum
      (quittingTerminalSemanticPrefix reward (Function.update root k mu) child.1) =
        debt (mu true).toReal := by
    apply Finset.sum_congr rfl
    intro i _
    change max (Q _ i) (W _ i) - quittingRootExpectedPayoff reward _ _ i = _
    rw [hQ, hW, quittingRootExpectedPayoff_updateCoordinate_eq_endpointMix reward _ root k i mu,
      pmfBool_false_toReal]
    rfl
  have hbase : debt q = m := by
    simpa only [Function.update_eq_self] using (hD (root k)).symm.trans (by
      simpa only [Function.update_eq_self] using hmin)
  have hprice (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
      m + c * ((1 - x) * R - v)^2 ≤ debt x := by
    let mu := bernoulliBoolEquiv ⟨x, h0, h1⟩
    have he := quadraticFloor_on_prefixedLaw floor child hchild (Function.update root k mu)
    rw [hD, quittingStationaryContinueMass_eq_forcedContinue_mul_own _ k,
      Function.update_idem, Function.update_self] at he
    dsimp only [mu] at he
    simpa only [bernoulliBoolEquiv_apply_true_toReal, bernoulliBoolEquiv_apply_false_toReal,
      R, r, mul_left_comm, mul_assoc] using he
  have hq1 : q ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
  have h := hprice q hk.le hq1
  rw [hbase] at h
  have hzero : ((1 - q) * R - v)^2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hc
  have hprod : (1 - q) * R = v := by nlinarith [sq_nonneg ((1 - q) * R - v)]
  have hq : q < 1 := lt_of_le_of_ne hq1 (fun he ↦ by simp [he] at hprod; linarith)
  have hR : 0 < R := pos_of_mul_pos_right (hprod ▸ hv) (sub_nonneg.mpr hq.le)
  by_contra! hnone
  have hlocal (i : Fin 4) : ∀ᶠ d : ℝ in 𝓝 0,
      max (mixQ (q + d) i) (mixW (q + d) i) + max (mixQ (q - d) i) (mixW (q - d) i) =
        2 * max (mixQ q i) (mixW q i) := by
    apply markMax_midpoint
    by_cases hi : i = k
    · right
      subst i
      simp [Q, W, r, quittingRootQuitPayoff, quittingRootContinuePayoff]
    · by_cases ht : Q root i = W root i
      · exact Or.inr (hnone i hi ht)
      · left
        change mixQ q i ≠ mixW q i
        have ha := hQ (root k) i
        have hb := hW (root k) i
        rw [Function.update_eq_self] at ha hb
        exact fun h ↦ ht (ha.trans (h.trans hb.symm))
  have he : ∀ᶠ d : ℝ in 𝓝 0, ∀ i, max (mixQ (q+d) i) (mixW (q+d) i) +
      max (mixQ (q-d) i) (mixW (q-d) i) = 2 * max (mixQ q i) (mixW q i) :=
    Filter.eventually_all.mpr hlocal
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp he
  let d := min ε (min q (1-q)) / 2
  have hd : 0 < d := div_pos (lt_min hε (lt_min hk (by linarith))) (by norm_num)
  have hdε : d < ε := by dsimp [d]; linarith [min_le_left ε (min q (1-q))]
  have hdq : d ≤ q := by
    dsimp [d]; linarith [(min_le_right ε (min q (1-q))).trans (min_le_left q (1-q))]
  have hdone : d ≤ 1-q := by
    dsimp [d]; linarith [(min_le_right ε (min q (1-q))).trans (min_le_right q (1-q))]
  have hloc := hball (show d ∈ Metric.ball (0 : ℝ) ε by
    simpa [Real.dist_eq, abs_of_pos hd] using hdε)
  have hmid : debt (q+d) + debt (q-d) = 2 * debt q := by
    simp only [debt, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hh := hloc i
    have hu := markMix_midpoint q d (quittingRootSuccessorPayoff reward child.1.1 (r true) i)
      (quittingRootSuccessorPayoff reward child.1.1 (r false) i)
    dsimp only [mixU]
    linarith
  have hplus := hprice (q+d) (by linarith) (by linarith)
  have hminus := hprice (q-d) (by linarith) (by linarith)
  rw [hbase] at hmid
  have hp : (1 - (q+d)) * R - v = -(d*R) := by linarith only [hprod]
  have hn : (1 - (q-d)) * R - v = d*R := by linarith only [hprod]
  rw [hp, neg_sq] at hplus
  rw [hn] at hminus
  linarith only [hplus, hminus, hmid, mul_pos hc (sq_pos_of_pos (mul_pos hd hR))]

private theorem quit_gap_charge_le_defect (root : Fin 4 → PMF Bool)
    (child : QuittingTerminalSemanticPair (Fin 4)) (i : Fin 4) :
    (root i true).toReal * ((quittingTerminalSemanticPrefix reward root child).2 i -
      quittingRootQuitPayoff reward child.2 root i) ≤
        quittingRootCoordinateNashDefect reward child.2 root i := by
  have hcap := congrFun (congrArg Prod.fst (quittingTerminalCapDebtPrefix_projection
    reward child root)) i
  change (quittingTerminalSemanticPrefix reward root child).2 i =
    max (quittingRootQuitPayoff reward child.2 root i)
      (quittingRootContinuePayoff reward child.2 root i) at hcap
  rw [hcap, quittingRootCoordinateNashDefect, quittingRootSuccessorPayoff_eq_endpointMix,
    pmfBool_false_toReal]
  linarith [mul_nonneg (show 0 ≤ 1 - (root i true).toReal by
    rw [← pmfBool_false_toReal]; exact ENNReal.toReal_nonneg)
    (sub_nonneg.mpr (le_max_right (quittingRootQuitPayoff reward child.2 root i)
      (quittingRootContinuePayoff reward child.2 root i)))]

private theorem exists_small_gap_of_debt_ascent (root : Fin 4 → PMF Bool)
    (child : QuittingTerminalSemanticPair (Fin 4))
    (hreach : 0 < quittingStationaryContinueMass root)
    (h0 : 0 ≤ quittingTerminalSemanticDebtSum (quittingTerminalSemanticPrefix reward root child))
    (hascent : quittingTerminalSemanticDebtSum (quittingTerminalSemanticPrefix reward root child) <
      quittingTerminalSemanticDebtSum child) :
    ∃ i, (quittingTerminalSemanticPrefix reward root child).2 i -
      quittingRootQuitPayoff reward child.2 root i ≤
        quittingTerminalSemanticDebtSum (quittingTerminalSemanticPrefix reward root child) := by
  let D := quittingTerminalSemanticDebtSum (quittingTerminalSemanticPrefix reward root child)
  by_contra! h
  have hdef (i : Fin 4) : (root i true).toReal * D ≤
      quittingRootCoordinateNashDefect reward child.2 root i := by
    exact (mul_le_mul_of_nonneg_left (h i).le ENNReal.toReal_nonneg).trans
      (quit_gap_charge_le_defect root child i)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hdef i)
  rw [← Finset.sum_mul] at hs
  have hb := (mul_le_mul_of_nonneg_right (quittingRootAbsorptionMass_le_sum_quitProbability root)
    h0).trans hs
  change (1 - quittingStationaryContinueMass root) * D ≤
    quittingRootTotalNashDefect reward child.2 root at hb
  have he := quittingTerminalSemanticDebtSum_prefix_eq_continueMass_mul_add_capDefect
    reward child root
  change D = _ at he
  change D < _ at hascent
  nlinarith only [he, hb, mul_pos hreach (sub_pos.mpr hascent)]

private theorem active_premium_sum_pos_at_minimum
    (root : Fin 4 → PMF Bool) (child : QuittingTerminalSemanticPair (Fin 4))
    (hchild : child ∈ quittingTerminalSemanticCarrier reward)
    (hactive : ∃ i, 0 < (root i true).toReal)
    (hm : 0 < quittingTerminalDebtSumInf reward)
    (hmin : quittingTerminalSemanticDebtSum (quittingTerminalSemanticPrefix reward root child) =
      quittingTerminalDebtSumInf reward) :
    0 < ∑ i, (root i true).toReal * (quittingRootQuitPayoff reward child.1 root i -
      reward (quittingSingletonTerminal i) i) := by
  let parent := quittingTerminalSemanticPrefix reward root child
  let m := quittingTerminalSemanticDebtSum parent
  obtain ⟨p, _, _, opt, hinf⟩ := exists_minimum_terminalSemanticLawCarrier_of_debtSumInf_pos
    reward hm
  have hopt : ∀ z ∈ quittingTerminalSemanticCarrier reward, m ≤ quittingTerminalSemanticDebtSum z :=
    fun z hz ↦ (hmin.trans hinf.symm).le.trans (opt z hz)
  obtain ⟨M, hM, hB⟩ := exists_quittingRewardBound reward
  have hmp : 0 < m := by simpa only [m, parent, hmin] using hm
  have hmargin := positive_minimum_fourPlayer_allOwner_quadraticMargins reward parent
    (quittingTerminalSemanticPrefix_mem_carrier reward root child hchild) hopt (by simp)
    (M := M+1) (by linarith) (fun S j ↦ (hB S j).trans (by linarith)) hmp
  let prem (i : Fin 4) := (root i true).toReal * (quittingRootQuitPayoff reward child.1 root i -
    reward (quittingSingletonTerminal i) i)
  have hstrong (i : Fin 4) (hi : 0 < (root i true).toReal) :
      (root i true).toReal * m < prem i +
        quittingRootCoordinateNashDefect reward child.2 root i := by
    have hmarg := (hmargin i).1
    change m + m^2 / (8 * (M+1)) ≤ parent.2 i - _ at hmarg
    have hstrict : m < parent.2 i - reward (quittingSingletonTerminal i) i := by
      linarith [show 0 < m^2 / (8*(M+1)) by positivity]
    have h := mul_lt_mul_of_pos_left hstrict hi
    dsimp only [prem]
    rw [quittingRootQuitPayoff_continuation_invariant reward child.1 child.2 root i]
    have hcharge := quit_gap_charge_le_defect (reward := reward) root child i
    change (root i true).toReal * (parent.2 i - _) ≤ _ at hcharge
    linarith only [h, hcharge]
  have hweak (i : Fin 4) : (root i true).toReal * m ≤
      prem i +
        quittingRootCoordinateNashDefect reward child.2 root i := by
    rcases lt_or_eq_of_le (ENNReal.toReal_nonneg (a := root i true)) with hi | hi
    · exact (hstrong i hi).le
    · simp only [prem, ← hi, zero_mul, zero_add]
      exact quittingRootCoordinateNashDefect_nonneg _ _ _ _
  obtain ⟨k, hk⟩ := hactive
  have hs := Finset.sum_lt_sum (s := Finset.univ) (fun i _ ↦ hweak i)
    ⟨k, Finset.mem_univ _, hstrong k hk⟩
  rw [← Finset.sum_mul, Finset.sum_add_distrib] at hs
  have hu := (mul_le_mul_of_nonneg_right (quittingRootAbsorptionMass_le_sum_quitProbability root)
    hmp.le).trans_lt hs
  have he := quittingTerminalSemanticDebtSum_prefix_eq_continueMass_mul_add_capDefect
    reward child root
  change m = _ at he
  change (1 - quittingStationaryContinueMass root) * m <
    (∑ i, prem i) + quittingRootTotalNashDefect reward child.2 root at hu
  change 0 < ∑ i, prem i
  nlinarith only [he, hu, mul_le_mul_of_nonneg_left (hopt child hchild)
    (quittingStationaryContinueMass_nonneg root)]

/-- Primitive next roots and later caps of a physical child sequence have a common
subsequence. Positive limiting Never mass makes the limiting next product proper. -/
theorem exists_proper_successor_product_of_physical_child_limit
    (ps : ℕ → (quittingGame reward).BehaviorProfile)
    (child : QuittingTerminalSemanticLawPoint (Fin 4))
    (hlim : Tendsto (fun n ↦ (quittingTerminalSemanticPair reward (ps n),
      quittingTerminalOutcomeMass reward (ps n))) atTop (𝓝 child)) (hn : 0 < child.2 none) :
    ∃ (y : Fin 4 → PMF Bool) (grand : QuittingTerminalSemanticLawPoint (Fin 4)) (φ : ℕ → ℕ),
      StrictMono φ ∧ grand ∈ quittingTerminalSemanticLawCarrier reward ∧
      Tendsto (fun n ↦ quittingSimplexOfRoot (quittingProfileRoot reward (ps (φ n))))
        atTop (𝓝 (quittingSimplexOfRoot y)) ∧
      Tendsto (fun n ↦ let p := quittingProfileAllContinueContinuation reward (ps (φ n))
        (quittingTerminalSemanticPair reward p, quittingTerminalOutcomeMass reward p))
        atTop (𝓝 grand) ∧
      (∀ i, (y i true).toReal < 1) ∧ child.1 = quittingTerminalSemanticPrefix reward y grand.1 := by
  let row n := quittingProfileRoot reward (ps n)
  let tail n := quittingProfileAllContinueContinuation reward (ps n)
  let seq (n : ℕ) : QuittingRootSimplex (Fin 4) × QuittingTerminalSemanticLawPoint (Fin 4) :=
    (quittingSimplexOfRoot (row n),
      quittingTerminalSemanticPair reward (tail n), quittingTerminalOutcomeMass reward (tail n))
  have mem (n : ℕ) : seq n ∈ (Set.univ : Set (QuittingRootSimplex (Fin 4))) ×ˢ
      quittingTerminalSemanticLawCarrier reward :=
    ⟨Set.mem_univ _, quittingTerminalSemanticLawPoint_mem_carrier reward _⟩
  obtain ⟨z, hz, φ, hφ, hsub⟩ :=
    (isCompact_univ.prod (quittingTerminalSemanticLawCarrier_isCompact reward)).tendsto_subseq mem
  let y := quittingRootOfSimplex z.1
  have hr := (continuous_fst.tendsto z).comp hsub
  have hg := (continuous_snd.tendsto z).comp hsub
  have hpair := (continuous_fst.tendsto z.2).comp hg
  have hpre := (continuous_quittingTerminalSemanticPrefixSimplex reward).continuousAt.tendsto
    |>.comp (hr.prodMk_nhds hpair)
  have he : child.1 = quittingTerminalSemanticPrefix reward y z.2.1 := by
    apply tendsto_nhds_unique ((continuous_fst.tendsto child).comp (hlim.comp hφ.tendsto_atTop))
    simpa only [Function.comp_def, seq, row, tail, y, quittingTerminalSemanticPrefixSimplex,
      quittingRootOfSimplex_simplexOfRoot,
      ← quittingTerminalSemanticPair_eq_prefix_allContinueContinuation]
      using hpre
  have hnever := ((continuous_apply none).comp continuous_snd).continuousAt.tendsto
    |>.comp (hlim.comp hφ.tendsto_atTop)
  have hsurv := (continuous_quittingStationaryContinueMass_simplex.tendsto z.1).comp hr
  have lower : child.2 none ≤ quittingStationaryContinueMass y := by
    apply le_of_tendsto_of_tendsto hnever hsurv
    filter_upwards with n
    change quittingLiveMassLimit reward (ps (φ n)) ≤
      quittingStationaryContinueMass (quittingRootOfSimplex (quittingSimplexOfRoot (row (φ n))))
    rw [quittingRootOfSimplex_simplexOfRoot]
    apply (quittingLiveMassLimit_le reward (ps (φ n)) 1).trans_eq
    rw [quittingLiveMass_succ, quittingLiveMass_zero, one_mul,
      quittingJointContinueMass_eq_product,
      quittingStationaryContinueMass_eq_prod_continueProbability]
    apply Finset.prod_congr rfl
    intro i _
    rw [quittingLiveHist_zero]
    rfl
  refine ⟨y, z.2, φ, hφ, hz.2, ?_, hg, ?_, he⟩
  · simpa only [y, quittingSimplexOfRoot_rootOfSimplex, Function.comp_def, seq, row] using hr
  · intro i
    by_contra! h
    have hi := le_antisymm (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (y i) true)) h
    rw [quittingStationaryContinueMass_eq_forcedContinue_mul_own y i, pmfBool_false_toReal,
      hi, ENNReal.toReal_one, sub_self, mul_zero] at lower
    exact hn.not_ge lower

/-- Physical restart rows whose debts approach the positive global minimum and whose displayed
next restart has strictly higher debt admit a limiting rival with a positive centered Quit offer
equal to optimal Wait at the same row. Both the root and the joint child law are extracted
along one subsequence of these actual observations. -/
private theorem exists_tied_rival_and_positive_sum_with_child_never
    (ps : ℕ → (quittingGame reward).BehaviorProfile) (stage : ℕ → ℕ)
    {c v : ℝ} (hc : 0 < c) (hv : 0 < v)
    (hm : 0 < quittingTerminalDebtSumInf reward)
    (floor : ∀ p, quittingTerminalDebtSumInf reward + c * (quittingLiveMassLimit reward p - v)^2 ≤
      quittingTerminalDebtSum reward p)
    (hD : Tendsto (fun n ↦ quittingTerminalDebtSum reward
      (quittingAllContinueProfileSpine reward (ps n) (stage n))) atTop
        (𝓝 (quittingTerminalDebtSumInf reward)))
    (hascent : ∀ᶠ n in atTop, quittingTerminalDebtSum reward
      (quittingAllContinueProfileSpine reward (ps n) (stage n)) < quittingTerminalDebtSum reward
      (quittingAllContinueProfileSpine reward (ps n) (stage n + 1))) :
    ∃ (root : Fin 4 → PMF Bool) (child : QuittingTerminalSemanticLawPoint (Fin 4))
        (φ : ℕ → ℕ), StrictMono φ ∧ child ∈ quittingTerminalSemanticLawCarrier reward ∧
      Tendsto (fun n ↦ quittingSimplexOfRoot (quittingProfileLiveRoot reward
        (ps (φ n)) (stage (φ n)))) atTop (𝓝 (quittingSimplexOfRoot root)) ∧
      Tendsto (fun n ↦ let p := quittingAllContinueProfileSpine reward (ps (φ n)) (stage (φ n)+1)
        (quittingTerminalSemanticPair reward p, quittingTerminalOutcomeMass reward p)) atTop
          (𝓝 child) ∧
      0 < child.2 none ∧ (∀ i, (root i true).toReal < 1) ∧
      (0 < ∑ i, (root i true).toReal * (quittingRootQuitPayoff reward child.1.1 root i -
        reward (quittingSingletonTerminal i) i)) ∧
      ∀ k, 0 < (root k true).toReal → ∃ i ≠ k,
        reward (quittingSingletonTerminal i) i + quittingTerminalDebtSumInf reward ≤
          quittingRootQuitPayoff reward child.1.1 root i ∧
        quittingRootQuitPayoff reward child.1.1 root i = quittingRootContinuePayoff reward
          (Function.update child.1.1 i (child.1.2 i)) root i := by
  let row n := quittingProfileLiveRoot reward (ps n) (stage n)
  let tail n := quittingAllContinueProfileSpine reward (ps n) (stage n + 1)
  let data (n : ℕ) : QuittingRootSimplex (Fin 4) × QuittingTerminalSemanticLawPoint (Fin 4) :=
    (quittingSimplexOfRoot (row n),
      quittingTerminalSemanticPair reward (tail n), quittingTerminalOutcomeMass reward (tail n))
  have mem (n : ℕ) : data n ∈ (Set.univ : Set (QuittingRootSimplex (Fin 4))) ×ˢ
      quittingTerminalSemanticLawCarrier reward :=
    ⟨Set.mem_univ _, quittingTerminalSemanticLawPoint_mem_carrier reward _⟩
  obtain ⟨z, hz, φ, hφ, hlim⟩ :=
    (isCompact_univ.prod (quittingTerminalSemanticLawCarrier_isCompact reward)).tendsto_subseq mem
  let root := quittingRootOfSimplex z.1
  let parent := quittingTerminalSemanticPrefix reward root z.2.1
  have hr := (continuous_fst.tendsto z).comp hlim
  have hj := (continuous_snd.tendsto z).comp hlim
  have hp := (continuous_fst.tendsto z.2).comp hj
  have hprefix := (continuous_quittingTerminalSemanticPrefixSimplex reward).continuousAt.tendsto
    |>.comp (hr.prodMk_nhds hp)
  have hmin : quittingTerminalSemanticDebtSum parent = quittingTerminalDebtSumInf reward := by
    apply tendsto_nhds_unique _ (hD.comp hφ.tendsto_atTop)
    have hd := continuous_quittingTerminalSemanticDebtSum.continuousAt.tendsto.comp hprefix
    change Tendsto (fun n ↦ quittingTerminalSemanticDebtSum (quittingTerminalSemanticPrefix reward
      (quittingRootOfSimplex (quittingSimplexOfRoot (row (φ n))))
      (quittingTerminalSemanticPair reward (tail (φ n))))) _ _ at hd
    simp only [quittingRootOfSimplex_simplexOfRoot] at hd
    simpa only [Function.comp_def, row, tail, root, parent, quittingTerminalSemanticPrefixSimplex,
      quittingTerminalDebtSum_eq_terminalSemanticDebtSum,
      quittingTerminalSemanticPair_spine_eq_prefix reward _ (stage _)] using hd
  have hcarr := quittingTerminalSemanticPrefix_mem_carrier reward root z.2.1
    (terminalSemanticLawCarrier_fst_mem_carrier z.2 hz.2)
  obtain ⟨minPoint, _, _, optimal, hinf⟩ :=
    exists_minimum_terminalSemanticLawCarrier_of_debtSumInf_pos reward hm
  have proper : ∀ i, (root i true).toReal < 1 := by
    intro i
    have he := quadraticFloor_on_prefixedLaw floor z.2 hz.2 root
    change _ ≤ quittingTerminalSemanticDebtSum parent at he
    rw [hmin] at he
    have hzsq : (quittingStationaryContinueMass root * z.2.2 none - v)^2 ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith) hc
    by_contra! h
    have h1 : (root i true).toReal = 1 :=
      le_antisymm (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)) h
    rw [quittingStationaryContinueMass_eq_forcedContinue_mul_own root i,
      pmfBool_false_toReal, h1] at hzsq
    simp only [sub_self, mul_zero, zero_mul, zero_sub, neg_sq] at hzsq
    exact (sq_pos_of_pos hv).not_ge hzsq
  have hactive : ∃ k, 0 < (root k true).toReal := by
    by_contra! hzero
    have hblank : root = quittingAllContinueRoot := funext fun i ↦
      eq_pure_false_of_true_toReal_eq_zero _ (le_antisymm (hzero i) ENNReal.toReal_nonneg)
    have hsurv := (continuous_quittingStationaryContinueMass_simplex.tendsto z.1).comp hr
    change Tendsto (fun n ↦ quittingStationaryContinueMass
      (quittingRootOfSimplex (quittingSimplexOfRoot (row (φ n)))) ) _
        (𝓝 (quittingStationaryContinueMass root)) at hsurv
    simp only [quittingRootOfSimplex_simplexOfRoot, hblank,
      quittingStationaryContinueMass_allContinueRoot] at hsurv
    obtain ⟨M, hM, hB⟩ := exists_quittingRewardBound reward
    have hmarg := positive_minimum_fourPlayer_allOwner_quadraticMargins reward parent hcarr
      (fun cand h ↦ (hmin.trans hinf.symm).le.trans (optimal cand h)) (by simp)
      (M := M+1) (by linarith) (fun T i ↦ (hB T i).trans (by linarith)) (hmin ▸ hm)
    have hstrict (i : Fin 4) : ∀ᶠ n in atTop,
        quittingTerminalSemanticDebtSum (quittingTerminalSemanticPrefix reward (row (φ n))
          (quittingTerminalSemanticPair reward (tail (φ n)))) <
          (quittingTerminalSemanticPrefix reward (row (φ n))
            (quittingTerminalSemanticPair reward (tail (φ n)))).2 i -
              quittingRootQuitPayoff reward (quittingTerminalSemanticPair reward
                (tail (φ n))).2 (row (φ n)) i := by
      have hQ := (continuous_quittingRootQuitPayoff_simplex reward i).continuousAt.tendsto.comp
        (((continuous_snd.tendsto z.2.1).comp hp).prodMk_nhds hr)
      have hBlim := ((continuous_apply i).comp continuous_snd).continuousAt.tendsto.comp hprefix
      have hDlim := continuous_quittingTerminalSemanticDebtSum.continuousAt.tendsto.comp hprefix
      have hlt : quittingTerminalSemanticDebtSum parent <
          parent.2 i - quittingRootQuitPayoff reward z.2.1.2 root i := by
        rw [hblank, quittingRootQuitPayoff_allContinueRoot]
        have hh := (hmarg i).1
        have hhpos : 0 < (quittingTerminalSemanticDebtSum parent)^2 / (8*(M+1)) :=
          div_pos (sq_pos_of_pos (hmin ▸ hm)) (by linarith)
        linarith
      have hh := hDlim.eventually_lt (hBlim.sub hQ) hlt
      simpa only [Function.comp_def, data, quittingTerminalSemanticPrefixSimplex,
        quittingRootOfSimplex_simplexOfRoot] using hh
    have hall := Filter.eventually_all.mpr hstrict
    have hinc := hφ.tendsto_atTop.eventually hascent
    obtain ⟨n, hsur, hall, hinc⟩ :=
      ((hsurv.eventually (lt_mem_nhds zero_lt_one)).and (hall.and hinc)).exists
    simp only [quittingTerminalDebtSum_eq_terminalSemanticDebtSum] at hinc
    rw [quittingTerminalSemanticPair_spine_eq_prefix reward _ (stage (φ n))] at hinc
    have hnon := quittingTerminalDebtSumInf_le (reward := reward)
      (quittingAllContinueProfileSpine reward (ps (φ n)) (stage (φ n)))
    rw [quittingTerminalDebtSum_eq_terminalSemanticDebtSum,
      quittingTerminalSemanticPair_spine_eq_prefix reward _ (stage (φ n))] at hnon
    obtain ⟨i, hi⟩ := exists_small_gap_of_debt_ascent (row (φ n))
      (quittingTerminalSemanticPair reward (tail (φ n))) hsur (hm.le.trans hnon) hinc
    exact (hall i).not_ge hi
  have hpos := active_premium_sum_pos_at_minimum root z.2.1
    (terminalSemanticLawCarrier_fst_mem_carrier z.2 hz.2) hactive hm hmin
  have hn : 0 < z.2.2 none := by
    have he := quadraticFloor_on_prefixedLaw floor z.2 hz.2 root
    change _ ≤ quittingTerminalSemanticDebtSum parent at he
    rw [hmin] at he
    have hs : (quittingStationaryContinueMass root * z.2.2 none - v)^2 ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith) hc
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos (quittingStationaryContinueMass_nonneg root) h
    exact (sq_pos_of_neg (by linarith : quittingStationaryContinueMass root * z.2.2 none - v < 0)
      ).not_ge hs
  refine ⟨root, z.2, φ, hφ, hz.2, ?_, hj, hn, proper, hpos, ?_⟩
  · simpa only [root, quittingSimplexOfRoot_rootOfSimplex, Function.comp_def, data, row] using hr
  · intro k hk
    obtain ⟨i, hi, ht, _⟩ := exists_rival_tied_at_quadraticMinimum_root z.2 hz.2 root k hk
      hc hv floor hmin
    have hmarg := minimumTerminalSemantic_singletonMargin parent hcarr
      (fun cand h ↦ (hmin.trans hinf.symm).le.trans (optimal cand h)) (hmin ▸ hm) i
    refine ⟨i, hi, ?_, ht⟩
    dsimp only at ht
    change _ ≤ max _ _ - _ at hmarg
    rw [← ht, max_self, hmin] at hmarg
    linarith

/-- The funded row and all distinct tied rivals share one physical child. -/
theorem exists_tied_rival_and_positive_sum_of_nearMinimum_physical_rows
    (ps : ℕ → (quittingGame reward).BehaviorProfile) (stage : ℕ → ℕ)
    {c v : ℝ} (hc : 0 < c) (hv : 0 < v)
    (hm : 0 < quittingTerminalDebtSumInf reward)
    (floor : ∀ p, quittingTerminalDebtSumInf reward + c * (quittingLiveMassLimit reward p - v)^2 ≤
      quittingTerminalDebtSum reward p)
    (hD : Tendsto (fun n ↦ quittingTerminalDebtSum reward
      (quittingAllContinueProfileSpine reward (ps n) (stage n))) atTop
        (𝓝 (quittingTerminalDebtSumInf reward)))
    (hascent : ∀ᶠ n in atTop, quittingTerminalDebtSum reward
      (quittingAllContinueProfileSpine reward (ps n) (stage n)) < quittingTerminalDebtSum reward
      (quittingAllContinueProfileSpine reward (ps n) (stage n + 1))) :
    ∃ (root : Fin 4 → PMF Bool) (child : QuittingTerminalSemanticLawPoint (Fin 4))
        (φ : ℕ → ℕ), StrictMono φ ∧ child ∈ quittingTerminalSemanticLawCarrier reward ∧
      Tendsto (fun n ↦ quittingSimplexOfRoot (quittingProfileLiveRoot reward
        (ps (φ n)) (stage (φ n)))) atTop (𝓝 (quittingSimplexOfRoot root)) ∧
      Tendsto (fun n ↦ let p := quittingAllContinueProfileSpine reward (ps (φ n)) (stage (φ n)+1)
        (quittingTerminalSemanticPair reward p, quittingTerminalOutcomeMass reward p)) atTop
          (𝓝 child) ∧
      (∀ i, (root i true).toReal < 1) ∧
      (0 < ∑ i, (root i true).toReal * (quittingRootQuitPayoff reward child.1.1 root i -
        reward (quittingSingletonTerminal i) i)) ∧
      ∀ k, 0 < (root k true).toReal → ∃ i ≠ k,
        reward (quittingSingletonTerminal i) i + quittingTerminalDebtSumInf reward ≤
          quittingRootQuitPayoff reward child.1.1 root i ∧
        quittingRootQuitPayoff reward child.1.1 root i = quittingRootContinuePayoff reward
          (Function.update child.1.1 i (child.1.2 i)) root i := by
  obtain ⟨r, child, φ, hφ, hchild, hr, hj, _, hproper, hpos, ht⟩ :=
    exists_tied_rival_and_positive_sum_with_child_never ps stage hc hv hm floor hD hascent
  exact ⟨r, child, φ, hφ, hchild, hr, hj, hproper, hpos, ht⟩

/-- Physical restart rows whose debts approach the positive global minimum and whose displayed
next restart has strictly higher debt admit a limiting rival with a positive centered Quit offer
equal to optimal Wait at the same row. Both the root and the joint child law are extracted
along one subsequence of these actual observations. -/
theorem exists_tied_rival_of_nearMinimum_physical_rows
    (ps : ℕ → (quittingGame reward).BehaviorProfile) (stage : ℕ → ℕ)
    {c v : ℝ} (hc : 0 < c) (hv : 0 < v)
    (hm : 0 < quittingTerminalDebtSumInf reward)
    (floor : ∀ p, quittingTerminalDebtSumInf reward + c * (quittingLiveMassLimit reward p - v)^2 ≤
      quittingTerminalDebtSum reward p)
    (hD : Tendsto (fun n ↦ quittingTerminalDebtSum reward
      (quittingAllContinueProfileSpine reward (ps n) (stage n))) atTop
        (𝓝 (quittingTerminalDebtSumInf reward)))
    (hascent : ∀ᶠ n in atTop, quittingTerminalDebtSum reward
      (quittingAllContinueProfileSpine reward (ps n) (stage n)) < quittingTerminalDebtSum reward
      (quittingAllContinueProfileSpine reward (ps n) (stage n + 1))) :
    ∃ (root : Fin 4 → PMF Bool) (child : QuittingTerminalSemanticLawPoint (Fin 4))
        (φ : ℕ → ℕ), StrictMono φ ∧ child ∈ quittingTerminalSemanticLawCarrier reward ∧
      Tendsto (fun n ↦ quittingSimplexOfRoot (quittingProfileLiveRoot reward
        (ps (φ n)) (stage (φ n)))) atTop (𝓝 (quittingSimplexOfRoot root)) ∧
      Tendsto (fun n ↦ let p := quittingAllContinueProfileSpine reward (ps (φ n)) (stage (φ n)+1)
        (quittingTerminalSemanticPair reward p, quittingTerminalOutcomeMass reward p)) atTop
          (𝓝 child) ∧
      (∀ i, (root i true).toReal < 1) ∧
      (∃ k, 0 < (root k true).toReal ∧ reward (quittingSingletonTerminal k) k <
        quittingRootQuitPayoff reward child.1.1 root k) ∧
      ∀ k, 0 < (root k true).toReal → ∃ i ≠ k,
        reward (quittingSingletonTerminal i) i + quittingTerminalDebtSumInf reward ≤
          quittingRootQuitPayoff reward child.1.1 root i ∧
        quittingRootQuitPayoff reward child.1.1 root i = quittingRootContinuePayoff reward
          (Function.update child.1.1 i (child.1.2 i)) root i := by
  obtain ⟨root, child, φ, hφ, hchild, hr, hj, proper, hsum, rivals⟩ :=
    exists_tied_rival_and_positive_sum_of_nearMinimum_physical_rows
      ps stage hc hv hm floor hD hascent
  refine ⟨root, child, φ, hφ, hchild, hr, hj, proper, ?_, rivals⟩
  by_contra! hlow
  apply hsum.not_ge
  apply Finset.sum_nonpos
  intro i _
  rcases lt_or_eq_of_le (ENNReal.toReal_nonneg (a := root i true)) with hi | hi
  · exact mul_nonpos_of_nonneg_of_nonpos hi.le (sub_nonpos.mpr (hlow i hi))
  · simp [← hi]

private theorem first_debt_ascent (D : ℕ → ℝ) (endDate : ℕ) (h : D 0 < D endDate) :
    ∃ n, D n ≤ D 0 ∧ D n < D (n+1) := by
  classical
  let hex : ∃ n, D 0 < D n := ⟨endDate, h⟩
  have hf := Nat.find_spec hex
  cases he : Nat.find hex with
  | zero => rw [he] at hf; exact (lt_irrefl _ hf).elim
  | succ n =>
    have hn : ¬ D 0 < D n := Nat.find_min hex (by omega)
    exact ⟨n, le_of_not_gt hn, (le_of_not_gt hn).trans_lt (he ▸ hf)⟩

/-- Rising restart debts on the actual unedited reference supply a near-minimum physical
parent without requiring its date to coincide with the packet's selected mark. -/
private theorem FinFourUniformEscapePacket.exists_first_ascent_dates
    {packet : FinFourSourcePreservingCofinalSingletonPacket entrance}
    (escape : FinFourUniformEscapePacket packet) :
    ∃ date : ℕ → ℕ, let ps := fun n ↦ (escape.stream.frame n).referenceProfile
      Tendsto (fun n ↦ quittingTerminalDebtSum reward
        (quittingAllContinueProfileSpine reward (ps n) (date n))) atTop
        (𝓝 (quittingTerminalDebtSumInf reward)) ∧
      ∀ᶠ n in atTop, quittingTerminalDebtSum reward
        (quittingAllContinueProfileSpine reward (ps n) (date n)) < quittingTerminalDebtSum reward
        (quittingAllContinueProfileSpine reward (ps n) (date n + 1)) := by
  classical
  let ps n := (escape.stream.frame n).referenceProfile
  let D (n t : ℕ) :=
    quittingTerminalDebtSum reward (quittingAllContinueProfileSpine reward (ps n) t)
  let m := quittingTerminalDebtSumInf reward
  have hroot : Tendsto (fun n ↦ D n 0) atTop (𝓝 m) := by
    simpa only [source.debt_eq_inf, D, ps, m, quittingAllContinueProfileSpine] using
      escape.stream.referenceDebt_tendsto
  have htail (n : ℕ) : m + escape.floor ≤ D n ((escape.stream.frame n).stage+1) := by
    have he := escape.tailDebt_floor n
    rw [← escape.semanticPair_continuationProfile_eq_tail,
      ← quittingTerminalDebtSum_eq_terminalSemanticDebtSum, source.debt_eq_inf] at he
    simpa only [FinFourUniformEscapePacket.continuationProfile,
      FinFourSourcePreservingSingletonFrame.postDateSpine_eq_reference] using he
  have he : ∀ᶠ n in atTop, ∃ t, D n t ≤ D n 0 ∧ D n t < D n (t+1) := by
    filter_upwards [hroot.eventually_lt_const (lt_add_of_pos_right m escape.floor_pos)]
      with n hn
    exact first_debt_ascent (D n) _ (hn.trans_le (htail n))
  let date (n : ℕ) := if h : ∃ t, D n t ≤ D n 0 ∧ D n t < D n (t+1) then h.choose else 0
  have hs : ∀ᶠ n in atTop, D n (date n) ≤ D n 0 ∧ D n (date n) < D n (date n+1) := by
    filter_upwards [he] with n hn
    simpa only [date, dite_eq_left hn] using hn.choose_spec
  refine ⟨date, ?_, hs.mono (fun _ h ↦ h.2)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hroot
    (.of_forall (fun n ↦ quittingTerminalDebtSumInf_le (reward := reward) _))
    (hs.mono (fun _ h ↦ h.1))

/-- A child cap is at most any nonnegative coordinatewise upper bound on all terminal rewards,
including when the child is only a joint semantic-law limit. -/
private theorem child_cap_le_all_rewards_upper
    (child : QuittingTerminalSemanticLawPoint (Fin 4))
    (hchild : child ∈ quittingTerminalSemanticLawCarrier reward)
    (i : Fin 4) {U : ℝ} (hU : 0 ≤ U) (hB : ∀ S, reward S i ≤ U) : child.1.2 i ≤ U := by
  obtain ⟨ps, hps⟩ :=
    exists_behaviorProfile_sequence_joint_tendsto_of_mem_terminalSemanticLawCarrier
      reward child hchild
  have hcap := (((continuous_apply i).comp (continuous_snd.comp continuous_fst)).tendsto child).comp
    hps
  apply le_of_tendsto' hcap
  intro n
  change quittingContinuationBestResponseValue reward (ps n) i ≤ U
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨dev, rfl⟩
  let p := Function.update (ps n) i dev
  change quittingTerminalPayoff reward p i ≤ U
  unfold quittingTerminalPayoff
  calc
    _ ≤ ∑ S, quittingAbsorbedMassLimit reward p S * U := Finset.sum_le_sum
      (fun S _ ↦ mul_le_mul_of_nonneg_left (hB S) (quittingAbsorbedMassLimit_nonneg reward p S))
    _ ≤ U := by
      rw [← Finset.sum_mul]
      have he := quittingLiveMassLimit_add_sum_absorbedMassLimit reward p
      exact mul_le_of_le_one_left hU (by linarith [quittingLiveMassLimit_nonneg reward p])

private theorem child_cap_ge_participant_floor
    (child : QuittingTerminalSemanticLawPoint (Fin 4))
    (hchild : child ∈ quittingTerminalSemanticLawCarrier reward)
    (i : Fin 4) {L : ℝ} (hL : ∀ T, i ∈ T.val → L ≤ reward T i) : L ≤ child.1.2 i := by
  obtain ⟨ps, hps⟩ :=
    exists_behaviorProfile_sequence_joint_tendsto_of_mem_terminalSemanticLawCarrier reward child
      hchild
  have hcap := (((continuous_apply i).comp (continuous_snd.comp continuous_fst)).tendsto child).comp
    hps
  apply ge_of_tendsto' hcap
  intro n
  let root := quittingProfileLiveRoot reward (ps n) 0
  let tail := quittingTerminalSemanticPair reward (quittingAllContinueProfileSpine reward (ps n) 1)
  have hstep := quittingTerminalSemanticPair_spine_eq_prefix reward (ps n) 0
  change quittingTerminalSemanticPair reward (ps n) =
    quittingTerminalSemanticPrefix reward root tail at hstep
  change L ≤ (quittingTerminalSemanticPair reward (ps n)).2 i
  rw [hstep]
  change L ≤ max (quittingRootQuitPayoff reward tail.1 root i) _
  apply le_trans _ (le_max_left _ _)
  rw [quittingRootQuitPayoff_eq_sum_opponentCoalitionMass]
  calc
    L = ∑ S ∈ (Finset.univ.erase i).powerset, quittingOpponentCoalitionMass root i S * L := by
      rw [← Finset.sum_mul, quittingOpponentCoalitionMass_sum_powerset, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro S _
      simp only [quittingStageCoalitionPayoff, Finset.insert_nonempty, dite_true]
      exact mul_le_mul_of_nonneg_left (hL ⟨insert i S, Finset.insert_nonempty _ _⟩ (by simp))
        (quittingOpponentCoalitionMass_nonneg root i S)

/-- Immediate Quit provides the finite-reply security floor even with signed own rewards. -/
theorem participant_floor_le_finitePureReplyPunishmentValue
    (i : Fin 4) {L : ℝ} (hL : ∀ T, i ∈ T.val → L ≤ reward T i) :
    L ≤ quittingFinitePureReplyPunishmentValue reward i := by
  rw [quittingFinitePureReplyPunishmentValue_eq_min]
  refine le_min ?_ (hL (quittingSingletonTerminal i) (by simp [quittingSingletonTerminal]))
  let : Nonempty ((quittingGame reward).BehaviorProfile) := ⟨quittingAlwaysContinueProfile reward⟩
  apply le_ciInf
  intro p
  exact child_cap_ge_participant_floor _ (quittingTerminalSemanticLawPoint_mem_carrier reward p)
    i hL

private theorem finite_reply_minmax_le_child_cap (child : QuittingTerminalSemanticLawPoint (Fin 4))
    (hchild : child ∈ quittingTerminalSemanticLawCarrier reward) (i : Fin 4) :
    quittingFinitePureReplyPunishmentValue reward i ≤ child.1.2 i := by
  obtain ⟨ps, hps⟩ :=
    exists_behaviorProfile_sequence_joint_tendsto_of_mem_terminalSemanticLawCarrier reward child
      hchild
  apply ge_of_tendsto' ((((continuous_apply i).comp
    (continuous_snd.comp continuous_fst)).tendsto child).comp hps)
  intro n
  exact (quittingFinitePureReplyPunishmentValue_le_punishmentValue reward i).trans
    (quittingPunishmentValue_le reward i (ps n))

/-- The original singleton is a finite-reply security floor exactly when every independent
rival row of the centered game has a nonnegative immediate Quit offer or nonnegative passive
receipt on rival absorption. This tests the child floor using only the original table. -/
theorem singleton_le_finitePureReplyPunishmentValue_iff_centered_product_test
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)) (i : Fin 4) :
    reward (quittingSingletonTerminal i) i ≤ quittingFinitePureReplyPunishmentValue reward i ↔
      ∀ root : Fin 4 → PMF Bool, let native := quittingRewardAtCommonSingleton reward 0
        0 ≤ max (quittingStationaryFixedOpponentsQuitValue native root i)
          (quittingStationaryFixedOpponentsContinueReward native root i) := by
  let native := quittingRewardAtCommonSingleton reward 0
  let shift (j : Fin 4) := -reward (quittingSingletonTerminal j) j
  have hn : native = quittingPlayerwiseAffineReward reward 1 shift := by
    funext T j
    simp [native, quittingRewardAtCommonSingleton, quittingPlayerwiseAffineReward, shift,
      sub_eq_add_neg]
  have hf : quittingFinitePureReplyPunishmentValue native i =
      quittingFinitePureReplyPunishmentValue reward i - reward (quittingSingletonTerminal i) i := by
    rw [hn, quittingFinitePureReplyPunishmentValue_playerwiseAffine reward 1 shift i (by norm_num)]
    simp [shift, sub_eq_add_neg]
  rw [← sub_nonneg, ← hf, quittingFinitePureReplyPunishmentValue_eq_min, le_min_iff,
    quittingPunishmentValue_eq_stationaryPunishmentValue]
  have hsolo : quittingSoloReward native i i = 0 := quittingRewardAtCommonSingleton_own reward 0 i
  rw [hsolo, and_iff_left le_rfl]
  change 0 ≤ quittingStationaryPunishmentValue native i ↔ _
  have hrow (root : Fin 4 → PMF Bool) : 0 ≤ quittingStationaryUnilateralCap native root i ↔
      0 ≤ max (quittingStationaryFixedOpponentsQuitValue native root i)
        (quittingStationaryFixedOpponentsContinueReward native root i) := by
    rw [quittingStationaryUnilateralCap_eq_max_div, le_max_iff, le_max_iff]
    apply or_congr Iff.rfl
    rcases lt_or_eq_of_le (quittingStationaryFixedOpponentsContinueMass_le_one root i) with h | h
    · rw [le_div_iff₀ (sub_pos.mpr h), zero_mul]
    · rw [quittingStationaryFixedOpponentsContinueReward_eq_zero_of_mass_eq_one native h, zero_div]
  constructor
  · exact fun h root ↦ (hrow root).mp ((h.trans
      (quittingStationaryPunishmentValue_le native i root)))
  · exact fun h ↦ le_ciInf fun root ↦ (hrow root).mpr (h root)

/-- At one proper product of the failed table the expected aggregate participant premium is
positive. Every active owner has a distinct rival whose forced Quit offer exceeds its
singleton and lies between waiting at the finite-reply security floor and at the reward ceiling. -/
theorem exists_positive_premium_sum_and_distinct_reply_of_no_uniformPayoff
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (lower upper : Payoff (Fin 4))
    (hlb : ∀ i, lower i ≤ quittingFinitePureReplyPunishmentValue reward i)
    (hub : ∀ S i, reward S i ≤ upper i)
    (hno : ¬∃ payoff, (quittingGame reward).IsUniformEquilibriumPayoff none payoff) :
    ∃ root : Fin 4 → PMF Bool, (∀ i, (root i true).toReal < 1) ∧
      (0 < ∑ i, (root i true).toReal * (quittingRootQuitPayoff reward 0 root i -
        reward (quittingSingletonTerminal i) i)) ∧
      ∀ k, 0 < (root k true).toReal → ∃ i ≠ k,
        reward (quittingSingletonTerminal i) i < quittingRootQuitPayoff reward 0 root i ∧
        quittingRootContinuePayoff reward lower root i ≤ quittingRootQuitPayoff reward 0 root i ∧
        quittingRootQuitPayoff reward 0 root i ≤
          quittingRootContinuePayoff reward upper root i := by
  obtain ⟨t, c, v, ht, hc, hv, hm, floor, _, bound, src, selected, parent, _, _, ⟨escape⟩⟩ :=
    exists_commonSingleton_escapePacket_and_cutModulus_of_no_uniformPayoff reward hno
  let raised := quittingRewardAtCommonSingleton reward t
  let shift (i : Fin 4) := t - reward (quittingSingletonTerminal i) i
  let lowered := quittingPlayerwiseAffinePayoff (fun _ ↦ 1) shift lower
  let elevated := quittingPlayerwiseAffinePayoff (fun _ ↦ 1) shift upper
  have htable : raised = quittingPlayerwiseAffineReward reward (fun _ ↦ 1) shift := by
    funext S i
    dsimp [raised, quittingRewardAtCommonSingleton, quittingPlayerwiseAffineReward, shift]
    ring
  obtain ⟨date, hD, hinc⟩ := escape.exists_first_ascent_dates
  obtain ⟨root, child, _, _, hchild, _, _, proper, hapos, rivals⟩ :=
    exists_tied_rival_and_positive_sum_of_nearMinimum_physical_rows
      (fun n ↦ (escape.stream.frame n).referenceProfile) date hc hv hm floor hD hinc
  have hQ (i : Fin 4) : quittingRootQuitPayoff raised child.1.1 root i =
      quittingRootQuitPayoff reward 0 root i + shift i := by
    rw [quittingRootQuitPayoff_continuation_invariant raised child.1.1 elevated root i]
    change quittingRootSuccessorPayoff raised elevated
      (Function.update root i (PMF.pure true)) i = _
    rw [htable, quittingRootSuccessorPayoff_playerwiseAffine]
    change 1 * quittingRootQuitPayoff reward upper root i + shift i = _
    rw [quittingRootQuitPayoff_continuation_invariant reward upper 0 root i, one_mul]
  refine ⟨root, proper, ?_, ?_⟩
  · convert hapos using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hQ]
    simp only [quittingRewardAtCommonSingleton_own, shift]
    ring
  intro k hk
  obtain ⟨i, hik, margin, tie⟩ := rivals k hk
  have hW (pay : Payoff (Fin 4)) : quittingRootContinuePayoff raised
      (quittingPlayerwiseAffinePayoff (fun _ ↦ 1) shift pay) root i =
      quittingRootContinuePayoff reward pay root i + shift i := by
    change quittingRootSuccessorPayoff raised (quittingPlayerwiseAffinePayoff (fun _ ↦ 1) shift pay)
      (Function.update root i (PMF.pure false)) i = _
    rw [htable, quittingRootSuccessorPayoff_playerwiseAffine, one_mul]
    rfl
  have hchildCap : child.1.2 i ≤ elevated i := by
    apply child_cap_le_all_rewards_upper child hchild i
    · dsimp [elevated, quittingPlayerwiseAffinePayoff, shift]
      linarith [hub (quittingSingletonTerminal i) i]
    · intro S
      dsimp [raised, elevated, quittingRewardAtCommonSingleton,
        quittingPlayerwiseAffinePayoff, shift]
      linarith [hub S i]
  have hchildLower : lowered i ≤ child.1.2 i := by
    apply le_trans _ (finite_reply_minmax_le_child_cap child hchild i)
    change lowered i ≤ quittingFinitePureReplyPunishmentValue raised i
    rw [htable, quittingFinitePureReplyPunishmentValue_playerwiseAffine reward _ _ i (by norm_num)]
    exact add_le_add (mul_le_mul_of_nonneg_left (hlb i) zero_le_one) le_rfl
  have hwaitLow : quittingRootContinuePayoff raised lowered root i ≤ quittingRootContinuePayoff
      raised (Function.update child.1.1 i (child.1.2 i)) root i := by
    unfold quittingRootContinuePayoff
    rw [quittingRootExpectedPayoff_eq_absorbingContribution_add,
      quittingRootExpectedPayoff_eq_absorbingContribution_add, Function.update_self]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hchildLower
      (quittingStationaryContinueMass_nonneg _))
  have hwait : quittingRootContinuePayoff raised
      (Function.update child.1.1 i (child.1.2 i)) root i ≤
        quittingRootContinuePayoff raised elevated root i := by
    unfold quittingRootContinuePayoff
    rw [quittingRootExpectedPayoff_eq_absorbingContribution_add,
      quittingRootExpectedPayoff_eq_absorbingContribution_add, Function.update_self]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hchildCap
      (quittingStationaryContinueMass_nonneg _))
  change raised (quittingSingletonTerminal i) i + quittingTerminalDebtSumInf raised ≤
    quittingRootQuitPayoff raised child.1.1 root i at margin
  rw [hQ] at margin
  have hm' : 0 < quittingTerminalDebtSumInf raised := hm
  have hpos : reward (quittingSingletonTerminal i) i < quittingRootQuitPayoff reward 0 root i := by
    simp only [raised, quittingRewardAtCommonSingleton_own, shift] at margin
    linarith
  refine ⟨i, hik, hpos, ?_⟩
  change quittingRootQuitPayoff raised child.1.1 root i = _ at tie
  rw [hQ] at tie
  rw [hW upper] at hwait
  rw [hW lower] at hwaitLow
  exact ⟨by linarith, by linarith⟩

/-- A failed signed table has one proper product with positive weighted aggregate
participant premium. At that same product, every active owner has a distinct rival
with a positive forced Quit premium who can weakly prefer Quit to waiting at the
specified finite-reply security floor. The weights are fixed before selecting the product. -/
theorem exists_weighted_positive_premium_sum_and_distinct_reply_of_no_uniformPayoff
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (weights lower : Payoff (Fin 4)) (hw : ∀ i, 0 < weights i)
    (hlb : ∀ i, lower i ≤ quittingFinitePureReplyPunishmentValue reward i)
    (hno : ¬∃ payoff, (quittingGame reward).IsUniformEquilibriumPayoff none payoff) :
    ∃ root : Fin 4 → PMF Bool, (∀ i, (root i true).toReal < 1) ∧
      (0 < ∑ i, (root i true).toReal * (weights i *
        (quittingRootQuitPayoff reward 0 root i - reward (quittingSingletonTerminal i) i))) ∧
      ∀ k, 0 < (root k true).toReal → ∃ i ≠ k,
        reward (quittingSingletonTerminal i) i < quittingRootQuitPayoff reward 0 root i ∧
        quittingRootContinuePayoff reward lower root i ≤
          quittingRootQuitPayoff reward 0 root i := by
  classical
  let scaled := quittingPlayerwiseAffineReward reward weights 0
  let lo := quittingPlayerwiseAffinePayoff weights 0 lower
  obtain ⟨imin, _, hmin⟩ := Finset.univ.exists_min_image weights Finset.univ_nonempty
  obtain ⟨imax, _, hmax⟩ := Finset.univ.exists_max_image weights Finset.univ_nonempty
  have hbounds := quittingTerminalDebtSumInf_recipientScale_bounds reward weights hw
    (weights imin) (weights imax) (hw imin).le
    (fun i ↦ ⟨hmin i (Finset.mem_univ _), hmax i (Finset.mem_univ _)⟩)
  have hfailed := quittingTerminalDebtSumInf_pos_iff_not_exists_uniformEquilibriumPayoff.mp
    ((mul_pos (hw imin) (quittingTerminalDebtSumInf_pos_iff_not_exists_uniformEquilibriumPayoff.mpr
      hno)).trans_le hbounds.1)
  obtain ⟨M, _, hM⟩ := exists_quittingRewardBound scaled
  obtain ⟨root, hproper, hsum, hrival⟩ :=
    exists_positive_premium_sum_and_distinct_reply_of_no_uniformPayoff scaled lo (fun _ ↦ M)
      (fun i ↦ by
        rw [show quittingFinitePureReplyPunishmentValue scaled i = _ from
          quittingFinitePureReplyPunishmentValue_playerwiseAffine reward weights 0 i (hw i)]
        exact add_le_add (mul_le_mul_of_nonneg_left (hlb i) (hw i).le) le_rfl)
      (fun S i ↦ (le_abs_self _).trans (hM S i)) hfailed
  have hQ (i : Fin 4) : quittingRootQuitPayoff scaled 0 root i =
      weights i * quittingRootQuitPayoff reward 0 root i := by
    simp only [scaled, quittingRootQuitPayoff_playerwiseAffine, Pi.zero_apply, add_zero]
  have hW (i : Fin 4) : quittingRootContinuePayoff scaled lo root i =
      weights i * quittingRootContinuePayoff reward lower root i := by
    change quittingRootSuccessorPayoff (quittingPlayerwiseAffineReward reward weights 0)
      (quittingPlayerwiseAffinePayoff weights 0 lower)
      (Function.update root i (PMF.pure false)) i = _
    rw [quittingRootSuccessorPayoff_playerwiseAffine]
    simp [quittingRootContinuePayoff, quittingRootSuccessorPayoff]
  refine ⟨root, hproper, ?_, ?_⟩
  · simpa only [hQ, scaled, quittingPlayerwiseAffineReward, Pi.zero_apply, add_zero, mul_sub]
      using hsum
  · intro k hk
    obtain ⟨i, hik, hpositive, hlow, _⟩ := hrival k hk
    rw [hQ] at hpositive hlow
    rw [hW] at hlow
    change weights i * reward (quittingSingletonTerminal i) i + 0 < _ at hpositive
    rw [add_zero] at hpositive
    exact ⟨i, hik, (mul_lt_mul_iff_right₀ (hw i)).mp hpositive,
      (mul_le_mul_iff_right₀ (hw i)).mp hlow⟩

/-- The full unilateral Bellman cap of a product with specified subsequent caps. -/
def finFourProductReplyCap
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (root : Fin 4 → PMF Bool) (future : Payoff (Fin 4)) (i : Fin 4) : ℝ :=
  max (quittingRootQuitPayoff reward 0 root i) (quittingRootContinuePayoff reward future root i)

/-- A signed failed table admits two consecutive proper products at the same physical
source. Every distinct rival's equality uses one shared successor and one shared vector
of later caps. The weights are chosen before either product. -/
theorem exists_weighted_funded_two_products_of_no_uniformPayoff
    (weights upper : Payoff (Fin 4)) (hw : ∀ i, 0 < weights i)
    (hub : ∀ S i, reward S i ≤ upper i)
    (hno : ¬∃ payoff, (quittingGame reward).IsUniformEquilibriumPayoff none payoff) :
    ∃ (q y : Fin 4 → PMF Bool) (g : Payoff (Fin 4)),
      (∀ i, (q i true).toReal < 1 ∧ (y i true).toReal < 1) ∧
      (∀ i, quittingFinitePureReplyPunishmentValue reward i ≤ g i ∧ g i ≤ upper i) ∧
      (0 < ∑ i, (q i true).toReal * (weights i * (quittingRootQuitPayoff reward 0 q i -
        reward (quittingSingletonTerminal i) i))) ∧
      ∀ k, 0 < (q k true).toReal → ∃ i ≠ k,
        reward (quittingSingletonTerminal i) i < quittingRootQuitPayoff reward 0 q i ∧
        quittingRootQuitPayoff reward 0 q i =
          quittingRootContinuePayoff reward (finFourProductReplyCap reward y g) q i := by
  classical
  let scaled := quittingPlayerwiseAffineReward reward weights 0
  obtain ⟨imin, _, hmin⟩ := Finset.univ.exists_min_image weights Finset.univ_nonempty
  obtain ⟨imax, _, hmax⟩ := Finset.univ.exists_max_image weights Finset.univ_nonempty
  have hbounds := quittingTerminalDebtSumInf_recipientScale_bounds reward weights hw
    (weights imin) (weights imax) (hw imin).le
    (fun i ↦ ⟨hmin i (Finset.mem_univ _), hmax i (Finset.mem_univ _)⟩)
  have hfailed := quittingTerminalDebtSumInf_pos_iff_not_exists_uniformEquilibriumPayoff.mp
    ((mul_pos (hw imin) (quittingTerminalDebtSumInf_pos_iff_not_exists_uniformEquilibriumPayoff.mpr
      hno)).trans_le hbounds.1)
  obtain ⟨t, c, v, ht, hc, hv, hm, floor, _, bound, src, selected, parent, _, _, ⟨esc⟩⟩ :=
    exists_commonSingleton_escapePacket_and_cutModulus_of_no_uniformPayoff scaled hfailed
  let raised := quittingRewardAtCommonSingleton scaled t
  let shift (i : Fin 4) := t - weights i * reward (quittingSingletonTerminal i) i
  let aff := quittingPlayerwiseAffinePayoff weights shift
  have table : raised = quittingPlayerwiseAffineReward reward weights shift := by
    funext S i
    simp [raised, scaled, shift, quittingRewardAtCommonSingleton, quittingPlayerwiseAffineReward]
    ring
  have hQ (r : Fin 4 → PMF Bool) (pay : Payoff (Fin 4)) (i : Fin 4) :
      quittingRootQuitPayoff raised pay r i = weights i * quittingRootQuitPayoff reward 0 r i +
        shift i := by
    rw [quittingRootQuitPayoff_continuation_invariant raised pay 0, table,
      quittingRootQuitPayoff_playerwiseAffine]
  have hW (r : Fin 4 → PMF Bool) (f pay : Payoff (Fin 4)) (i : Fin 4)
      (h : f i = aff pay i) : quittingRootContinuePayoff raised f r i =
      weights i * quittingRootContinuePayoff reward pay r i + shift i := by
    unfold quittingRootContinuePayoff
    rw [quittingRootExpectedPayoff_continuation_congr raised f (aff pay) _ i h]
    change quittingRootSuccessorPayoff raised (aff pay) (Function.update r i (PMF.pure false)) i = _
    rw [table, quittingRootSuccessorPayoff_playerwiseAffine]
    rfl
  obtain ⟨date, hD, hinc⟩ := esc.exists_first_ascent_dates
  obtain ⟨q, child, φ, _, _, _, hchild, hn, hproper, hsum, rivals⟩ :=
    exists_tied_rival_and_positive_sum_with_child_never
      (fun n ↦ (esc.stream.frame n).referenceProfile) date hc hv hm floor hD hinc
  let ps n := quittingAllContinueProfileSpine raised (esc.stream.frame (φ n)).referenceProfile
    (date (φ n) + 1)
  obtain ⟨y, grand, _, _, hgrand, _, _, hy, he⟩ :=
    exists_proper_successor_product_of_physical_child_limit ps child hchild hn
  let g (i : Fin 4) := (grand.1.2 i - shift i) / weights i
  have hg (i) : aff g i = grand.1.2 i := by
    dsimp [aff, g, quittingPlayerwiseAffinePayoff]
    field_simp [(hw i).ne']
    ring
  have hcval (i) : child.1.2 i = aff (finFourProductReplyCap reward y g) i := by
    rw [he]
    change max _ _ = _
    rw [hQ, hW y _ g i (by rw [Function.update_self, hg])]
    change _ = weights i * max _ _ + shift i
    rw [mul_max_of_nonneg _ _ (hw i).le, max_add_add_right]
  refine ⟨q, y, g, fun i ↦ ⟨hproper i, hy i⟩, ?_, ?_, ?_⟩
  · intro i
    have hlo := finite_reply_minmax_le_child_cap grand hgrand i
    change quittingFinitePureReplyPunishmentValue raised i ≤ _ at hlo
    rw [table, quittingFinitePureReplyPunishmentValue_playerwiseAffine reward weights shift i
      (hw i), ← hg i] at hlo
    have hhi : grand.1.2 i ≤ aff upper i := by
      apply child_cap_le_all_rewards_upper grand hgrand i
      · dsimp [aff, shift, quittingPlayerwiseAffinePayoff]
        linarith only [ht, mul_le_mul_of_nonneg_left
          (hub (quittingSingletonTerminal i) i) (hw i).le]
      · intro S
        rw [table]
        exact add_le_add (mul_le_mul_of_nonneg_left (hub S i) (hw i).le) le_rfl
    rw [← hg i] at hhi
    exact ⟨(mul_le_mul_iff_right₀ (hw i)).mp (le_of_add_le_add_right hlo),
      (mul_le_mul_iff_right₀ (hw i)).mp (le_of_add_le_add_right hhi)⟩
  · convert hsum using 1
    apply Finset.sum_congr rfl
    intro i _
    change _ = _ * (quittingRootQuitPayoff raised _ q i - raised _ i)
    rw [hQ]
    simp only [raised, quittingRewardAtCommonSingleton_own, shift]
    ring
  · intro k hk
    obtain ⟨i, hik, hmarg, htie⟩ := rivals k hk
    change raised (quittingSingletonTerminal i) i + quittingTerminalDebtSumInf raised ≤
      quittingRootQuitPayoff raised child.1.1 q i at hmarg
    rw [hQ] at hmarg
    have hpos : weights i * reward (quittingSingletonTerminal i) i <
        weights i * quittingRootQuitPayoff reward 0 q i := by
      rw [show raised (quittingSingletonTerminal i) i = t from
        quittingRewardAtCommonSingleton_own scaled t i] at hmarg
      dsimp only [shift] at hmarg
      have hmp : 0 < quittingTerminalDebtSumInf raised := hm
      linarith only [hmarg, hmp]
    refine ⟨i, hik, (mul_lt_mul_iff_right₀ (hw i)).mp hpos, ?_⟩
    change quittingRootQuitPayoff raised _ q i = quittingRootContinuePayoff raised _ q i at htie
    rw [hQ, hW q _ (finFourProductReplyCap reward y g) i
      (by rw [Function.update_self, hcval])] at htie
    exact mul_left_cancel₀ (hw i).ne' (add_right_cancel htie)

/-- Infeasibility of the two-product interval test gives an original uniform payoff.
At any funded first product a single successor must meet all distinct rivals' tests. -/
theorem exists_finFour_uniformPayoff_of_two_product_rival_exclusion
    (weights lower upper : Payoff (Fin 4)) (hw : ∀ i, 0 < weights i)
    (hlb : ∀ i, lower i ≤ quittingFinitePureReplyPunishmentValue reward i)
    (hub : ∀ S i, reward S i ≤ upper i)
    (exclude : ∀ q y : Fin 4 → PMF Bool,
      (∀ i, (q i true).toReal < 1 ∧ (y i true).toReal < 1) →
      (0 < ∑ i, (q i true).toReal * (weights i * (quittingRootQuitPayoff reward 0 q i -
        reward (quittingSingletonTerminal i) i))) →
      ∃ k, 0 < (q k true).toReal ∧ ∀ i ≠ k,
        quittingRootQuitPayoff reward 0 q i ≤ reward (quittingSingletonTerminal i) i ∨
        quittingRootQuitPayoff reward 0 q i <
          quittingRootContinuePayoff reward (finFourProductReplyCap reward y lower) q i ∨
        quittingRootContinuePayoff reward (finFourProductReplyCap reward y upper) q i <
          quittingRootQuitPayoff reward 0 q i) :
    ∃ payoff, (quittingGame reward).IsUniformEquilibriumPayoff none payoff := by
  by_contra hno
  obtain ⟨q, y, g, proper, hg, paid, rivals⟩ :=
    exists_weighted_funded_two_products_of_no_uniformPayoff weights upper hw hub hno
  obtain ⟨k, hk, rejected⟩ := exclude q y proper paid
  obtain ⟨i, hik, hpos, he⟩ := rivals k hk
  have mono (r : Fin 4 → PMF Bool) (f f' : Payoff (Fin 4)) (h : f i ≤ f' i) :
      quittingRootContinuePayoff reward f r i ≤ quittingRootContinuePayoff reward f' r i := by
    unfold quittingRootContinuePayoff
    rw [quittingRootExpectedPayoff_eq_absorbingContribution_add,
      quittingRootExpectedPayoff_eq_absorbingContribution_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (quittingStationaryContinueMass_nonneg _))
  have step (f f' : Payoff (Fin 4)) (h : f i ≤ f' i) :
      finFourProductReplyCap reward y f i ≤ finFourProductReplyCap reward y f' i :=
    max_le_max le_rfl (mono y _ _ h)
  rcases rejected i hik with h | h | h
  · exact hpos.not_ge h
  · rw [he] at h
    exact h.not_ge (mono q _ _ (step _ _ ((hlb i).trans (hg i).1)))
  · rw [he] at h
    exact h.not_ge (mono q _ _ (step _ _ (hg i).2))

/-- Aggregate participant premium in unnormalized product odds. Singleton terms vanish. -/
def finFourParticipantPremiumOdds
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (weights odds : Payoff (Fin 4)) : ℝ :=
  ∑ T : {S : Finset (Fin 4) // S.Nonempty}, (∏ j ∈ T.val, odds j) *
    ∑ i ∈ T.val, weights i * (reward T i - reward (quittingSingletonTerminal i) i)

/-- Numerator of the centered immediate Quit offer against the other three clocks. -/
def finFourQuitPremiumOdds
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (odds : Payoff (Fin 4)) (i : Fin 4) : ℝ :=
  ∑ S : Finset (Fin 4), (∏ j ∈ S, odds j) * (if i ∈ S then 0 else
    reward ⟨insert i S, Finset.insert_nonempty _ _⟩ i - reward (quittingSingletonTerminal i) i)

/-- Numerator of the gain from joining a nonempty rival coalition. The empty atom
contributes zero because the displayed continuation is the own singleton. -/
def finFourJoiningIncrementOdds
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (odds : Payoff (Fin 4)) (i : Fin 4) : ℝ :=
  ∑ S : Finset (Fin 4), (∏ j ∈ S, odds j) * (if i ∈ S then 0 else
    quittingEndpointInsertionToggle reward (fun j ↦ reward (quittingSingletonTerminal j) j) i S)

private theorem full_coalition_odds_factor (root : Fin 4 → PMF Bool)
    (hcont : ∀ i, 0 < (root i false).toReal) (g : Finset (Fin 4) → ℝ) :
    (∑ S, quittingRootCoalitionMass root S * g S) = quittingStationaryContinueMass root *
      ∑ S : Finset (Fin 4), (∏ j ∈ S, quittingRootOdds root j) * g S := by
  simp_rw [quittingRootCoalitionMass_eq_continueMass_mul_prod_odds root hcont, mul_assoc]
  rw [Finset.mul_sum]

private theorem participant_premium_odds_factor (root : Fin 4 → PMF Bool)
    (hcont : ∀ i, 0 < (root i false).toReal) (weights : Payoff (Fin 4)) :
    (∑ i, (root i true).toReal * (weights i * (quittingRootQuitPayoff reward 0 root i -
      reward (quittingSingletonTerminal i) i))) =
      quittingStationaryContinueMass root *
        finFourParticipantPremiumOdds reward weights (quittingRootOdds root) := by
  classical
  simp_rw [mul_left_comm (root _ true).toReal (weights _),
    quittingQuitProbability_mul_quitPremium_eq_sum_terminalPremium, Finset.mul_sum,
    Finset.sum_filter]
  rw [Finset.sum_comm, finFourParticipantPremiumOdds, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [quittingRootCoalitionMass_eq_continueMass_mul_prod_odds root hcont, ← mul_assoc,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A failed signed table supplies finite nonnegative odds with a positive weighted
participant sum. Every positive coordinate has a distinct rival with a positive centered
Quit numerator and a joining numerator at least its centered finite-reply security value. -/
theorem exists_weighted_funded_odds_and_distinct_security_reply_of_no_uniformPayoff
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (weights : Payoff (Fin 4)) (hw : ∀ i, 0 < weights i)
    (hno : ¬∃ payoff, (quittingGame reward).IsUniformEquilibriumPayoff none payoff) :
    ∃ odds : Payoff (Fin 4), (∀ i, 0 ≤ odds i) ∧ 0 < finFourParticipantPremiumOdds reward
        weights odds ∧ ∀ k, 0 < odds k → ∃ i ≠ k, 0 < finFourQuitPremiumOdds reward odds i ∧
          quittingFinitePureReplyPunishmentValue reward i - reward (quittingSingletonTerminal i) i ≤
            finFourJoiningIncrementOdds reward odds i := by
  let floor := quittingFinitePureReplyPunishmentValue reward
  obtain ⟨root, proper, hsum, rivals⟩ :=
    exists_weighted_positive_premium_sum_and_distinct_reply_of_no_uniformPayoff
      reward weights floor hw (fun _ ↦ le_rfl) hno
  have hcont (i : Fin 4) : 0 < (root i false).toReal := by
    rw [pmfBool_false_toReal]
    exact sub_pos.mpr (proper i)
  have hC := quittingStationaryContinueMass_pos_of_continue_pos root hcont
  rw [participant_premium_odds_factor root hcont] at hsum
  refine ⟨quittingRootOdds root, fun i ↦ div_nonneg ENNReal.toReal_nonneg (hcont i).le,
    pos_of_mul_pos_right hsum hC.le, ?_⟩
  intro k hk
  have hactive : 0 < (root k true).toReal := (div_pos_iff_of_pos_right (hcont k)).mp hk
  obtain ⟨i, hik, hp, hlow⟩ := rivals k hactive
  have hquit := quittingContinueProbability_mul_quitPremium_eq_fullCoalitionSum reward 0 root i
  rw [full_coalition_odds_factor root hcont] at hquit
  change _ = quittingStationaryContinueMass root *
    finFourQuitPremiumOdds reward (quittingRootOdds root) i at hquit
  have hqpos := mul_pos (hcont i) (sub_pos.mpr hp)
  rw [hquit] at hqpos
  refine ⟨i, hik, pos_of_mul_pos_right hqpos hC.le, ?_⟩
  let solo (j : Fin 4) := reward (quittingSingletonTerminal j) j
  have hj := quittingContinueProbability_mul_endpointDifference_eq_fullCoalitionSum
    reward solo root i
  rw [full_coalition_odds_factor root hcont] at hj
  change _ = quittingStationaryContinueMass root *
    finFourJoiningIncrementOdds reward (quittingRootOdds root) i at hj
  have hW : quittingRootContinuePayoff reward floor root i -
      quittingRootContinuePayoff reward solo root i =
      quittingStationaryContinueMass (Function.update root i (PMF.pure false)) *
        (floor i - solo i) := by
    unfold quittingRootContinuePayoff
    rw [quittingRootExpectedPayoff_eq_absorbingContribution_add,
      quittingRootExpectedPayoff_eq_absorbingContribution_add]
    ring
  have hQ := quittingRootQuitPayoff_continuation_invariant reward 0 solo root i
  rw [hQ] at hlow
  have hD : quittingStationaryContinueMass (Function.update root i (PMF.pure false)) *
      (floor i - solo i) ≤ quittingRootEndpointDifference reward solo root i := by
    unfold quittingRootEndpointDifference
    linarith
  have h := mul_le_mul_of_nonneg_left hD (hcont i).le
  rw [hj, ← mul_assoc, mul_comm (root i false).toReal,
    ← quittingStationaryContinueMass_eq_forcedContinue_mul_own] at h
  exact (mul_le_mul_iff_right₀ hC).mp h

/-- A table-only sufficient condition for signed four-player uniform payoff. On each
positive-aggregate odds product one active owner can rule out every distinct rival by
its forced premium or its joining comparison at the supplied finite-reply lower bound. -/
theorem exists_finFour_uniformPayoff_of_funded_odds_rival_exclusion
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (weights lower : Payoff (Fin 4)) (hw : ∀ i, 0 < weights i)
    (hlow : ∀ i, lower i ≤ quittingFinitePureReplyPunishmentValue reward i)
    (hexclude : ∀ odds : Payoff (Fin 4), (∀ i, 0 ≤ odds i) →
      0 < finFourParticipantPremiumOdds reward weights odds →
      ∃ k, 0 < odds k ∧ ∀ i ≠ k, finFourQuitPremiumOdds reward odds i ≤ 0 ∨
        finFourJoiningIncrementOdds reward odds i <
          lower i - reward (quittingSingletonTerminal i) i) :
    ∃ payoff : Payoff (Fin 4), (quittingGame reward).IsUniformEquilibriumPayoff none payoff := by
  by_contra hno
  obtain ⟨odds, hnonneg, hpaid, rivals⟩ :=
    exists_weighted_funded_odds_and_distinct_security_reply_of_no_uniformPayoff
      reward weights hw hno
  obtain ⟨k, hk, hnone⟩ := hexclude odds hnonneg hpaid
  obtain ⟨i, hik, hquit, hjoin⟩ := rivals k hk
  rcases hnone i hik with h | h
  · exact hquit.not_ge h
  · exact h.not_ge ((sub_le_sub_right (hlow i) _).trans hjoin)

private theorem finFour_mul_joining_odds (odds : Payoff (Fin 4)) (a : Fin 4) :
    odds a * finFourJoiningIncrementOdds reward odds a =
      ∑ T : {S : Finset (Fin 4) // S.Nonempty}, (∏ j ∈ T.val, odds j) *
        (if a ∈ T.val then quittingEndpointInsertionToggle reward
          (fun j ↦ reward (quittingSingletonTerminal j) j) a (T.val.erase a) else 0) := by
  classical
  rw [finFourJoiningIncrementOdds, Finset.mul_sum]
  refine Finset.sum_bij_ne_zero (fun S _ _ ↦
    (⟨insert a S, Finset.insert_nonempty _ _⟩ : {S : Finset (Fin 4) // S.Nonempty}))
    (fun _ _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro S _ hs U _ hu h
    have ha : a ∉ S := fun hm ↦ hs (by simp [hm])
    have hb : a ∉ U := fun hm ↦ hu (by simp [hm])
    simpa [Finset.erase_insert ha, Finset.erase_insert hb] using
      congrArg (fun T : {S : Finset (Fin 4) // S.Nonempty} ↦ T.val.erase a) h
  · intro T _ ht
    have ha : a ∈ T.val := by
      by_contra h
      exact ht (by simp [h])
    refine ⟨T.val.erase a, Finset.mem_univ _, ?_, Subtype.ext (Finset.insert_erase ha)⟩
    simpa [ha, ← Finset.prod_erase_mul T.val odds ha, mul_left_comm, mul_comm, mul_assoc]
      using ht
  · intro S _ hs
    have ha : a ∉ S := fun hm ↦ hs (by simp [hm])
    simp [ha, Finset.prod_insert, mul_assoc]

/-- Finite coalition coefficients certify the funded-row exclusion. A charge for the
safe owner's joining gain offsets each coalition's weighted participation premium. -/
theorem exists_finFour_uniformPayoff_of_coalition_joining_charge
    (weights : Payoff (Fin 4)) (a b : Fin 4) (charge : ℝ)
    (hw : ∀ i, 0 < weights i) (hc : 0 ≤ charge)
    (floor : reward (quittingSingletonTerminal a) a ≤
      quittingFinitePureReplyPunishmentValue reward a)
    (outside : ∀ i, i ≠ a → i ≠ b → ∀ T, i ∈ T.val →
      reward T i ≤ reward (quittingSingletonTerminal i) i)
    (fund : ∀ T, b ∉ T.val → (∑ i ∈ T.val, weights i *
      (reward T i - reward (quittingSingletonTerminal i) i)) ≤ 0)
    (balance : ∀ T, (∑ i ∈ T.val, weights i *
      (reward T i - reward (quittingSingletonTerminal i) i)) + charge *
      (if a ∈ T.val then quittingEndpointInsertionToggle reward
        (fun j ↦ reward (quittingSingletonTerminal j) j) a (T.val.erase a) else 0) ≤ 0) :
    ∃ payoff : Payoff (Fin 4), (quittingGame reward).IsUniformEquilibriumPayoff none payoff := by
  classical
  by_contra hno
  obtain ⟨x, hx, hpaid, rivals⟩ :=
    exists_weighted_funded_odds_and_distinct_security_reply_of_no_uniformPayoff
      reward weights hw hno
  have hb : 0 < x b := by
    by_contra! h
    have hz := le_antisymm h (hx b)
    apply hpaid.not_ge
    apply Finset.sum_nonpos
    intro T _
    by_cases hm : b ∈ T.val
    · simp [Finset.prod_eq_zero hm hz]
    · exact mul_nonpos_of_nonneg_of_nonpos (Finset.prod_nonneg fun j _ ↦ hx j) (fund T hm)
  obtain ⟨i, hib, hq, hd⟩ := rivals b hb
  by_cases hia : i = a
  · subst i
    have hD : 0 ≤ finFourJoiningIncrementOdds reward x a := (sub_nonneg.mpr floor).trans hd
    have hsum : finFourParticipantPremiumOdds reward weights x +
        charge * (x a * finFourJoiningIncrementOdds reward x a) ≤ 0 := by
      rw [finFour_mul_joining_odds, finFourParticipantPremiumOdds, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_nonpos
      intro T _
      rw [mul_left_comm charge, ← mul_add]
      exact mul_nonpos_of_nonneg_of_nonpos (Finset.prod_nonneg fun j _ ↦ hx j) (balance T)
    linarith only [hsum, hpaid, mul_nonneg hc (mul_nonneg (hx a) hD)]
  · apply hq.not_ge
    apply Finset.sum_nonpos
    intro S _
    apply mul_nonpos_of_nonneg_of_nonpos (Finset.prod_nonneg fun j _ ↦ hx j)
    split
    · rfl
    · exact sub_nonpos.mpr (outside i hia hib _ (Finset.mem_insert_self i S))

/-- Two strictly losing outside participants, a secure core owner and a negative gain
from joining the core mate suffice on the original signed table. -/
theorem exists_finFour_uniformPayoff_of_strict_outside_participation_and_negative_mate_join
    (a b : Fin 4) (hab : a ≠ b)
    (floor : reward (quittingSingletonTerminal a) a ≤
      quittingFinitePureReplyPunishmentValue reward a)
    (hjoin : quittingEndpointInsertionToggle reward
      (fun j ↦ reward (quittingSingletonTerminal j) j) a {b} < 0)
    (outside : ∀ i, i ≠ a → i ≠ b → ∀ T, i ∈ T.val → 2 ≤ T.val.card →
      reward T i < reward (quittingSingletonTerminal i) i) :
    ∃ payoff : Payoff (Fin 4), (quittingGame reward).IsUniformEquilibriumPayoff none payoff := by
  classical
  let pair : {S : Finset (Fin 4) // S.Nonempty} := ⟨{a,b}, by simp⟩
  let z (T : {S : Finset (Fin 4) // S.Nonempty}) (i : Fin 4) :=
    reward T i - reward (quittingSingletonTerminal i) i
  let cost (T : {S : Finset (Fin 4) // S.Nonempty}) :=
    if a ∈ T.val then quittingEndpointInsertionToggle reward
      (fun j ↦ reward (quittingSingletonTerminal j) j) a (T.val.erase a) else 0
  let total (T : {S : Finset (Fin 4) // S.Nonempty}) := ∑ i ∈ T.val, z T i
  let loss (T : {S : Finset (Fin 4) // S.Nonempty}) :=
    ∑ i ∈ T.val, if i = a ∨ i = b then 0 else z T i
  have hpair : cost pair < 0 := by simpa [cost, pair, Finset.erase_insert, hab] using hjoin
  let c := max 0 (total pair / -cost pair)
  have hc : 0 ≤ c := le_max_left ..
  have hpaid : total pair + c * cost pair ≤ 0 := by
    have h := (div_le_iff₀ (neg_pos.mpr hpair)).mp (le_max_right 0 (total pair / -cost pair))
    dsimp only [c]
    linarith
  let price (T : {S : Finset (Fin 4) // S.Nonempty}) :=
    max 0 (max (total T) (total T + c * cost T) / -loss T)
  let L := ∑ T, price T
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ le_max_left ..
  let w (i : Fin 4) := 1 + (if i = a ∨ i = b then 0 else L)
  have hw (i) : 0 < w i := by dsimp [w]; split <;> linarith
  have sum (T : {S : Finset (Fin 4) // S.Nonempty}) :
      ∑ i ∈ T.val, w i * z T i = total T + L * loss T := by
    simp only [total, loss, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i = a ∨ i = b <;> simp [h, w, add_mul]
  have single (T : {S : Finset (Fin 4) // S.Nonempty}) (h : ¬ 2 ≤ T.val.card) :
      ∃ j, T = quittingSingletonTerminal j := by
    have hn := Finset.card_pos.mpr T.property
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show T.val.card = 1 by omega)
    exact ⟨j, Subtype.ext hj⟩
  have both (T : {S : Finset (Fin 4) // S.Nonempty}) :
      (b ∉ T.val → total T + L * loss T ≤ 0) ∧
      total T + L * loss T + c * cost T ≤ 0 := by
    by_cases hcard : 2 ≤ T.val.card
    · by_cases ho : ∃ i ∈ T.val, i ≠ a ∧ i ≠ b
      · obtain ⟨j, hj, hja, hjb⟩ := ho
        have hneg : loss T < 0 := by
          apply Finset.sum_neg'
          · intro i hi
            split_ifs with h
            · rfl
            · exact (sub_neg.mpr (outside i (fun e ↦ h (Or.inl e))
                (fun e ↦ h (Or.inr e)) T hi hcard)).le
          · exact ⟨j, hj, by simpa [hja, hjb, z] using
                (sub_neg.mpr (outside j hja hjb T hj hcard))⟩
        have hh : price T ≤ L :=
          Finset.single_le_sum (f := price) (fun _ _ ↦ le_max_left ..) (Finset.mem_univ T)
        have hp := (div_le_iff₀ (neg_pos.mpr hneg)).mp ((le_max_right _ _).trans hh)
        have ht := (le_max_left (total T) (total T + c * cost T)).trans hp
        have ht' := (le_max_right (total T) (total T + c * cost T)).trans hp
        constructor <;> intros <;> linarith
      · have sub : T.val ⊆ {a,b} := by
          intro j hj
          by_contra h
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          exact ho ⟨j, hj, fun e ↦ h (Or.inl e), fun e ↦ h (Or.inr e)⟩
        have he : T = pair := Subtype.ext (Finset.eq_of_subset_of_card_le sub
          (by simpa [pair, hab] using hcard))
        subst T
        simpa [pair, loss, hab] using hpaid
    · obtain ⟨j, rfl⟩ := single T hcard
      by_cases he : j = a
      · subst j
        simp [total, loss, cost, quittingSingletonTerminal, z, quittingEndpointInsertionToggle,
          quittingStageCoalitionPayoff]
      · simp [total, loss, cost, quittingSingletonTerminal, z, Ne.symm he]
  apply exists_finFour_uniformPayoff_of_coalition_joining_charge w a b c hw hc floor
  · intro i hia hib T hi
    by_cases h : 2 ≤ T.val.card
    · exact (outside i hia hib T hi h).le
    · obtain ⟨j, rfl⟩ := single T h
      obtain rfl : i = j := Finset.mem_singleton.mp hi
      rfl
  · intro T hb
    exact (sum T).trans_le ((both T).1 hb)
  · intro T
    change (∑ i ∈ T.val, w i * z T i) + c * cost T ≤ 0
    rw [sum]
    exact (both T).2

/-- A finite reward-array specialization. The core owner can secure its singleton at
any child by immediate Quit against every rival coalition. -/
theorem exists_finFour_uniformPayoff_of_strict_outside_and_safe_participation
    (a b : Fin 4) (hab : a ≠ b)
    (safe : ∀ T, a ∈ T.val → reward (quittingSingletonTerminal a) a ≤ reward T a)
    (mate : reward ⟨{a,b}, by simp⟩ a < reward (quittingSingletonTerminal b) a)
    (outside : ∀ i, i ≠ a → i ≠ b → ∀ T, i ∈ T.val → 2 ≤ T.val.card →
      reward T i < reward (quittingSingletonTerminal i) i) :
    ∃ payoff : Payoff (Fin 4), (quittingGame reward).IsUniformEquilibriumPayoff none payoff := by
  apply exists_finFour_uniformPayoff_of_strict_outside_participation_and_negative_mate_join
    a b hab (participant_floor_le_finitePureReplyPunishmentValue a safe) _ outside
  simpa [quittingEndpointInsertionToggle, quittingStageCoalitionPayoff, quittingSingletonTerminal]
    using sub_neg.mpr mate

/-- Weak outside losses and a weak mate-join comparison suffice by coordinatewise
reward closure. All inequalities refer to entries of the original signed table. -/
theorem exists_finFour_uniformPayoff_of_outside_and_safe_participation
    (a b : Fin 4) (hab : a ≠ b)
    (safe : ∀ T, a ∈ T.val → reward (quittingSingletonTerminal a) a ≤ reward T a)
    (mate : reward ⟨{a,b}, by simp⟩ a ≤ reward (quittingSingletonTerminal b) a)
    (outside : ∀ i, i ≠ a → i ≠ b → ∀ T, i ∈ T.val → 2 ≤ T.val.card →
      reward T i ≤ reward (quittingSingletonTerminal i) i) :
    ∃ payoff : Payoff (Fin 4), (quittingGame reward).IsUniformEquilibriumPayoff none payoff := by
  classical
  apply exists_uniformEquilibriumPayoff_of_arbitrarily_close_reward_tables reward
  intro δ hδ
  let r (T : {S : Finset (Fin 4) // S.Nonempty}) (i : Fin 4) :=
    if i = a ∧ T.val = {b} then reward T i + δ
    else if i ≠ a ∧ i ≠ b ∧ i ∈ T.val ∧ 2 ≤ T.val.card then reward T i - δ else reward T i
  refine ⟨r, ?_, exists_finFour_uniformPayoff_of_strict_outside_and_safe_participation
    a b hab ?_ ?_ ?_⟩
  · intro T i
    dsimp only [r]
    split_ifs <;> simp [abs_of_pos hδ, hδ.le]
  · intro T ha
    have hne : T.val ≠ {b} := fun h ↦ hab (Finset.mem_singleton.mp (h ▸ ha))
    simpa [r, quittingSingletonTerminal, hab, hne] using safe T ha
  · simpa [r, quittingSingletonTerminal, hab] using lt_of_le_of_lt mate
      (lt_add_of_pos_right _ hδ)
  · intro i hia hib T hi hcard
    simpa [r, hia, hib, hi, hcard, quittingSingletonTerminal] using
      (sub_lt_self (reward T i) hδ).trans_le (outside i hia hib T hi hcard)

/-- A rectangle of rival outcomes guarantees the singleton floor even when immediate
Quit and passive continuation each have a negative entry. The identities of the three
rivals specify the two opposite pairs of outcomes on this fixed four-player cube. -/
theorem singleton_le_finitePureReplyPunishmentValue_of_product_rectangle
    (α β : ℝ) (hsize : α * β ≤ 4)
    (quit : ∀ S ⊆ (Finset.univ.erase (0 : Fin 4)),
      (if S = {1} then 1 else 0) + (if S = {2,3} then 1 else 0) -
        (if S = {1,2} then α else 0) ≤
      reward ⟨insert 0 S, Finset.insert_nonempty _ _⟩ 0 -
        reward (quittingSingletonTerminal 0) 0)
    (wait : ∀ S ⊆ (Finset.univ.erase (0 : Fin 4)), ∀ hS : S.Nonempty,
      (if S = {1} then 1 else 0) + (if S = {2,3} then 1 else 0) -
        (if S = {3} then β else 0) ≤ reward ⟨S,hS⟩ 0 - reward (quittingSingletonTerminal 0) 0) :
    reward (quittingSingletonTerminal 0) 0 ≤ quittingFinitePureReplyPunishmentValue reward 0 := by
  classical
  apply (singleton_le_finitePureReplyPunishmentValue_iff_centered_product_test reward 0).2
  intro root
  let native := quittingRewardAtCommonSingleton reward 0
  let A := (Finset.univ.erase (0 : Fin 4)).powerset
  let m := quittingOpponentCoalitionMass root (0 : Fin 4)
  have hm (S) : 0 ≤ m S := quittingOpponentCoalitionMass_nonneg _ _ _
  have heq : m {1} * m {2,3} = m {1,2} * m {3} := by
    dsimp only [m, quittingOpponentCoalitionMass]
    rw [show (Finset.univ.erase (0 : Fin 4)) \ {1} = {2,3} by decide,
      show (Finset.univ.erase (0 : Fin 4)) \ {2,3} = {1} by decide,
      show (Finset.univ.erase (0 : Fin 4)) \ {1,2} = {3} by decide,
      show (Finset.univ.erase (0 : Fin 4)) \ {3} = {1,2} by decide]
    simp only [Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))), Finset.prod_singleton]
    ring
  have eval (neg : Finset (Fin 4)) (h : neg ∈ A) (v : ℝ) :
      (∑ S ∈ A, m S * ((if S = {1} then 1 else 0) + (if S = {2,3} then 1 else 0) -
        (if S = neg then v else 0))) = m {1} + m {2,3} - v * m neg := by
    simp only [mul_sub, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq', h, ite_true,
      show ({1} : Finset (Fin 4)) ∈ A by decide, show ({2,3} : Finset (Fin 4)) ∈ A by decide]
    ring
  have hq : m {1} + m {2,3} - α * m {1,2} ≤ quittingRootQuitPayoff native 0 root 0 := by
    rw [← eval {1,2} (by decide) α, quittingRootQuitPayoff_eq_sum_opponentCoalitionMass]
    apply Finset.sum_le_sum
    intro S hS
    apply mul_le_mul_of_nonneg_left _ (hm S)
    simpa [native, quittingStageCoalitionPayoff, quittingRewardAtCommonSingleton] using
      quit S (Finset.mem_powerset.mp hS)
  have hw : m {1} + m {2,3} - β * m {3} ≤ quittingRootContinuePayoff native 0 root 0 := by
    rw [← eval {3} (by decide) β, quittingRootContinuePayoff_eq_sum_opponentCoalitionMass]
    apply Finset.sum_le_sum
    intro S hS
    apply mul_le_mul_of_nonneg_left _ (hm S)
    by_cases hne : S.Nonempty
    · simpa [native, quittingStageCoalitionPayoff, hne, quittingRewardAtCommonSingleton] using
        wait S (Finset.mem_powerset.mp hS) hne
    · have hz := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [hz, quittingStageCoalitionPayoff, show (∅ : Finset (Fin 4)) ≠ {2,3} by decide]
  unfold quittingRootQuitPayoff at hq
  unfold quittingRootContinuePayoff at hw
  rw [quittingRootExpectedPayoff_eq_absorbingContribution_add] at hq hw
  simp only [Pi.zero_apply, mul_zero, add_zero] at hq hw
  change 0 ≤ max (quittingStationaryFixedOpponentsQuitValue native root 0)
    (quittingStationaryFixedOpponentsContinueReward native root 0)
  by_contra! hn
  have hn := max_lt_iff.mp hn
  have h1 : m {1} + m {2,3} < α * m {1,2} := by linarith only [hq.trans_lt hn.1]
  have h2 : m {1} + m {2,3} < β * m {3} := by linarith only [hw.trans_lt hn.2]
  have hnn := add_nonneg (hm {1}) (hm {2,3})
  have hp := (mul_le_mul_of_nonneg_left h2.le hnn).trans_lt
    (mul_lt_mul_of_pos_right h1 (hnn.trans_lt h2))
  have hs := mul_le_mul_of_nonneg_right hsize (mul_nonneg (hm {1,2}) (hm {3}))
  rw [← heq] at hs
  nlinarith only [hp, hs, sq_nonneg (m {1} - m {2,3}),
    show α * m {1,2} * (β * m {3}) = (α * β) * (m {1} * m {2,3}) by rw [heq]; ring]

/-- Total participating premium from owners outside the specified pair. -/
def finFourOutsideParticipantPremium
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (a b : Fin 4) (T : {S : Finset (Fin 4) // S.Nonempty}) : ℝ :=
  ∑ i ∈ T.val, if i = a ∨ i = b then 0 else
    reward T i - reward (quittingSingletonTerminal i) i

/-- One choice of positive weights suppresses every mixed-coalition monomial
on every funded product. This choice uses only the reward table and the requested bound. -/
theorem exists_weights_for_small_mixed_odds
    (a b : Fin 4) (hab : a ≠ b) (K : ℝ) (hK : 0 ≤ K)
    (mixed : ∀ T, (a ∈ T.val ∨ b ∈ T.val) → (∃ i ∈ T.val, i ≠ a ∧ i ≠ b) →
      finFourOutsideParticipantPremium reward a b T < 0)
    (outside : ∀ T, a ∉ T.val → b ∉ T.val → finFourOutsideParticipantPremium reward a b T ≤ 0) :
    ∃ w : Payoff (Fin 4), (∀ i, 0 < w i) ∧ ∀ x : Payoff (Fin 4), (∀ i, 0 ≤ x i) →
      0 < finFourParticipantPremiumOdds reward w x → 0 < x a * x b ∧
      ∀ T : Finset (Fin 4), (a ∈ T ∨ b ∈ T) → (∃ i ∈ T, i ≠ a ∧ i ≠ b) →
        K * (∏ j ∈ T, x j) < x a * x b := by
  classical
  let pair : {S : Finset (Fin 4) // S.Nonempty} := ⟨{a,b}, by simp⟩
  let loss := finFourOutsideParticipantPremium reward a b
  let z (T : {S : Finset (Fin 4) // S.Nonempty}) (i : Fin 4) :=
    reward T i - reward (quittingSingletonTerminal i) i
  let total (T : {S : Finset (Fin 4) // S.Nonempty}) := ∑ i ∈ T.val, z T i
  let P := |total pair| + 1
  have hP : 0 < P := by dsimp [P]; positivity
  let price (T : {S : Finset (Fin 4) // S.Nonempty}) :=
    max 0 ((total T + K * P) / -loss T)
  let L := ∑ T, price T
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ le_max_left ..
  let w (i : Fin 4) := 1 + if i = a ∨ i = b then 0 else L
  have hw (i) : 0 < w i := by dsimp [w]; split <;> linarith
  let coeff (T : {S : Finset (Fin 4) // S.Nonempty}) := ∑ i ∈ T.val, w i * z T i
  have eqn (T) : coeff T = total T + L * loss T := by
    simp only [coeff, total, loss, finFourOutsideParticipantPremium,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i = a ∨ i = b <;> simp [h, w, add_mul, z]
  have hstrong (T) (h1 : a ∈ T.val ∨ b ∈ T.val) (h2 : ∃ i ∈ T.val, i ≠ a ∧ i ≠ b) :
      coeff T ≤ -(K * P) := by
    have hn : loss T < 0 := mixed T h1 h2
    have h : price T ≤ L :=
      Finset.single_le_sum (f := price) (fun _ _ ↦ le_max_left ..) (Finset.mem_univ T)
    have hh := (div_le_iff₀ (neg_pos.mpr hn)).mp ((le_max_right _ _).trans h)
    rw [eqn]
    linarith
  have hother (T) (hne : T ≠ pair) : coeff T ≤ 0 := by
    by_cases hcore : a ∈ T.val ∨ b ∈ T.val
    · by_cases ho : ∃ i ∈ T.val, i ≠ a ∧ i ≠ b
      · exact (hstrong T hcore ho).trans (neg_nonpos.mpr (mul_nonneg hK hP.le))
      · have sub : T.val ⊆ pair.val := by
          intro i hi
          by_contra hm
          simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hm
          exact ho ⟨i, hi, fun e ↦ hm (Or.inl e), fun e ↦ hm (Or.inr e)⟩
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨sub, fun e ↦ hne (Subtype.ext e)⟩)
        have hsize : T.val.card < 2 := by simpa [pair, hab] using hlt
        have hn := Finset.card_pos.mpr T.property
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (show T.val.card = 1 by omega)
        obtain rfl : T = quittingSingletonTerminal i := Subtype.ext hi
        simp [coeff, z, quittingSingletonTerminal]
    · have hn := outside T (fun h ↦ hcore (Or.inl h)) (fun h ↦ hcore (Or.inr h))
      have ht : total T = loss T := by
        apply Finset.sum_congr rfl
        intro i hi
        have h : ¬ (i = a ∨ i = b) := by
          rintro (rfl | rfl) <;> simp_all
        simp [h, z]
      rw [eqn, ht]
      exact add_nonpos hn (mul_nonpos_of_nonneg_of_nonpos hL hn)
  refine ⟨w, hw, ?_⟩
  intro x hx hfund
  let m (T : {S : Finset (Fin 4) // S.Nonempty}) := ∏ j ∈ T.val, x j
  let term (T : {S : Finset (Fin 4) // S.Nonempty}) := m T * coeff T
  change 0 < ∑ T, term T at hfund
  have hm (T) : 0 ≤ m T := Finset.prod_nonneg fun j _ ↦ hx j
  have hp : term pair ≤ (x a * x b) * P := by
    have he : m pair = x a * x b := by simp [m, pair, hab]
    have hn : loss pair = 0 := by simp [loss, finFourOutsideParticipantPremium, pair, hab]
    dsimp only [term]
    rw [eqn, hn, mul_zero, add_zero, he]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hx a) (hx b))
    exact (le_abs_self _).trans (by dsimp [P]; linarith)
  let rest := (Finset.univ : Finset {S : Finset (Fin 4) // S.Nonempty}).erase pair
  have hn (T) (hT : T ∈ rest) : term T ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hm _) (hother _ (Finset.mem_erase.mp hT).1)
  rw [← Finset.add_sum_erase _ term (Finset.mem_univ pair)] at hfund
  have hrest : ∑ T ∈ rest, term T ≤ 0 := Finset.sum_nonpos hn
  change 0 < term pair + ∑ T ∈ rest, term T at hfund
  have habx : 0 < x a * x b := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h hP.le]
  refine ⟨habx, ?_⟩
  intro S hc ho
  have hs : S.Nonempty := hc.elim (fun h ↦ ⟨a,h⟩) (fun h ↦ ⟨b,h⟩)
  let T : {S : Finset (Fin 4) // S.Nonempty} := ⟨S,hs⟩
  have hne : T ≠ pair := by
    intro h
    obtain ⟨i, hi, hia, hib⟩ := ho
    change i ∈ T.val at hi
    rw [h] at hi
    simp [pair, hia, hib] at hi
  have hmem : T ∈ rest := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  have hsum : ∑ U ∈ rest, term U ≤ term T := by
    rw [← Finset.add_sum_erase _ term hmem]
    exact add_le_of_nonpos_right (Finset.sum_nonpos fun U hU ↦ hn U (Finset.mem_erase.mp hU).2)
  have ht := mul_le_mul_of_nonneg_left (hstrong T hc ho) (hm T)
  change m T * coeff T ≤ _ at ht
  change K * m T < _
  apply lt_of_mul_lt_mul_right (a := P) _ hP.le
  dsimp only [term] at ht hsum hfund hp
  linarith only [hfund, hp, hsum, ht, show m T * -(K * P) = -(K * m T * P) by ring]

/-- On a failed signed table with jointly losing outsiders, a single funded product can
make every mixed coalition arbitrarily small relative to joint participation of the core.
The distinct security rival tests still hold at that very product. -/
theorem exists_small_mixed_odds_and_distinct_security_reply_of_no_uniformPayoff
    (a b : Fin 4) (hab : a ≠ b) (K : ℝ) (hK : 0 ≤ K)
    (mixed : ∀ T, (a ∈ T.val ∨ b ∈ T.val) → (∃ i ∈ T.val, i ≠ a ∧ i ≠ b) →
      finFourOutsideParticipantPremium reward a b T < 0)
    (outside : ∀ T, a ∉ T.val → b ∉ T.val → finFourOutsideParticipantPremium reward a b T ≤ 0)
    (hno : ¬∃ payoff, (quittingGame reward).IsUniformEquilibriumPayoff none payoff) :
    ∃ x : Payoff (Fin 4), (∀ i, 0 ≤ x i) ∧ 0 < x a * x b ∧
      (∀ T : Finset (Fin 4), (a ∈ T ∨ b ∈ T) → (∃ i ∈ T, i ≠ a ∧ i ≠ b) →
        K * (∏ j ∈ T, x j) < x a * x b) ∧
      ∀ k, 0 < x k → ∃ i ≠ k, 0 < finFourQuitPremiumOdds reward x i ∧
        quittingFinitePureReplyPunishmentValue reward i - reward (quittingSingletonTerminal i) i ≤
          finFourJoiningIncrementOdds reward x i := by
  obtain ⟨w, hw, bound⟩ := exists_weights_for_small_mixed_odds a b hab K hK mixed outside
  obtain ⟨x, hx, paid, rivals⟩ :=
    exists_weighted_funded_odds_and_distinct_security_reply_of_no_uniformPayoff reward w hw hno
  obtain ⟨hpair, small⟩ := bound x hx paid
  exact ⟨x, hx, hpair, small, rivals⟩

/-- A sufficiently small mixed budget identifies the mate as the only possible
positive-offer rival and preserves the sign of the owner's joining comparison. -/
private theorem exists_scale_for_signed_mate_comparison
    (a b : Fin 4) (hab : a ≠ b) (sign : ℝ)
    (join : sign * (reward ⟨{a,b}, by simp⟩ a - reward (quittingSingletonTerminal b) a) < 0)
    (mixed : ∀ T, (a ∈ T.val ∨ b ∈ T.val) → (∃ i ∈ T.val, i ≠ a ∧ i ≠ b) →
      finFourOutsideParticipantPremium reward a b T < 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Payoff (Fin 4), (∀ i, 0 ≤ x i) → 0 < x a * x b →
      (∀ T : Finset (Fin 4), (a ∈ T ∨ b ∈ T) → (∃ i ∈ T, i ≠ a ∧ i ≠ b) →
        K * (∏ j ∈ T, x j) < x a * x b) →
      ∀ i, i ≠ b → 0 < finFourQuitPremiumOdds reward x i →
        i = a ∧ sign * finFourJoiningIncrementOdds reward x a < 0 := by
  classical
  let q (i : Fin 4) (S : Finset (Fin 4)) : ℝ := if i ∈ S then 0 else
    reward ⟨insert i S, Finset.insert_nonempty _ _⟩ i - reward (quittingSingletonTerminal i) i
  let j (S : Finset (Fin 4)) : ℝ := sign * (if a ∈ S then 0 else
    quittingEndpointInsertionToggle reward (fun k ↦ reward (quittingSingletonTerminal k) k) a S)
  have only (i : Fin 4) (hia : i ≠ a) (hib : i ≠ b) (S : Finset (Fin 4))
      (hs : S.Nonempty) (hsub : S ⊆ {a,b}) : q i S < 0 := by
    have hi : i ∉ S := fun h ↦ by simpa [hia, hib] using hsub h
    let T : {T : Finset (Fin 4) // T.Nonempty} := ⟨insert i S, Finset.insert_nonempty _ _⟩
    obtain ⟨k, hk⟩ := hs
    have hc : a ∈ T.val ∨ b ∈ T.val := by
      rcases Finset.mem_insert.mp (hsub hk) with h | h
      · exact Or.inl (Finset.mem_insert_of_mem (h ▸ hk))
      · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton.mp h ▸ hk))
    have hn := mixed T hc ⟨i, Finset.mem_insert_self _ _, hia, hib⟩
    rw [finFourOutsideParticipantPremium, Finset.sum_eq_single i] at hn
    · simpa [q, hi, hia, hib, T] using hn
    · intro k hk hki
      have hks : k ∈ S := (Finset.mem_insert.mp hk).resolve_left hki
      have hm : k = a ∨ k = b := by simpa using hsub hks
      simp [hm]
    · simp [T]
  let margin (i : Fin 4) := min (-q i {b}) (-q i {a,b})
  have hmargin (i) (hia : i ≠ a) (hib : i ≠ b) : 0 < margin i := by
    exact lt_min (neg_pos.mpr (only i hia hib _ (by simp) (by simp)))
      (neg_pos.mpr (only i hia hib _ (by simp) (by simp)))
  have hjb : j {b} < 0 := by
    simpa [j, hab, quittingEndpointInsertionToggle, quittingStageCoalitionPayoff,
      quittingSingletonTerminal] using join
  let jo (S : Finset (Fin 4)) := j S / -j {b}
  let qo (i : Fin 4) (S : Finset (Fin 4)) := q i S / margin i
  let B := (∑ S, |jo S|) + ∑ i, ∑ S, |qo i S|
  have hB : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have jB (S) : jo S ≤ B := by
    apply (le_abs_self _).trans
    exact (Finset.single_le_sum (f := fun U ↦ |jo U|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ S)).trans (le_add_of_nonneg_right
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have qB (i S) : qo i S ≤ B := by
    apply (le_abs_self _).trans
    apply (Finset.single_le_sum (f := fun U ↦ |qo i U|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ S)).trans
    apply (Finset.single_le_sum (f := fun k ↦ ∑ U, |qo k U|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  refine ⟨32 * B, by positivity, ?_⟩
  intro x hx hpair small i hib hQ
  let m (S : Finset (Fin 4)) := ∏ k ∈ S, x k
  let t := x a * x b / 32
  have ht : 0 < t := div_pos hpair (by norm_num)
  have hm (S) : 0 ≤ m S := Finset.prod_nonneg fun k _ ↦ hx k
  have hinsert (S) (ho : ∃ i ∈ S, i ≠ a ∧ i ≠ b) :
      m (insert a S) * B ≤ t := by
    have H := small (insert a S) (Or.inl (Finset.mem_insert_self _ _))
      (by obtain ⟨i, hi, hz⟩ := ho; exact ⟨i, Finset.mem_insert_of_mem hi, hz⟩)
    change 32 * B * m (insert a S) < _ at H
    dsimp only [t]
    linarith only [H, show 32 * B * m (insert a S) = 32 * (m (insert a S) * B) by ring]
  have fair (S : Finset (Fin 4)) (h : ¬∃ i ∈ S, i ≠ a ∧ i ≠ b) : S ⊆ {a,b} := by
    intro i hi
    by_contra hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    exact h ⟨i, hi, fun e ↦ hn (Or.inl e), fun e ↦ hn (Or.inr e)⟩
  by_cases hia : i = a
  · subst i
    refine ⟨rfl, ?_⟩
    by_contra! hn
    have hsum : 0 ≤ ∑ S, x a * m S * jo S := by
      simp only [jo, ← mul_div_assoc, ← Finset.sum_div, mul_assoc, ← Finset.mul_sum]
      apply div_nonneg (mul_nonneg (hx a) _) (neg_pos.mpr hjb).le
      unfold finFourJoiningIncrementOdds at hn
      rw [Finset.mul_sum] at hn
      convert hn using 1
      apply Finset.sum_congr rfl
      intro S _
      dsimp only [m, j]
      ring
    have bound (S : Finset (Fin 4)) : x a * m S * jo S ≤ t +
        if S = {b} then -(x a * x b) else 0 := by
      by_cases he : S = {b}
      · subst S
        have hzero : j {b} ≠ 0 := ne_of_lt hjb
        simp [m, jo, hzero, ht.le]
      · simp only [ite_eq_right he, add_zero]
        by_cases hp : 0 < jo S
        · have ha : a ∉ S := by
            intro ha
            simp [jo, j, ha] at hp
          have ho : ∃ i ∈ S, i ≠ a ∧ i ≠ b := by
            by_contra h
            have hs : S ⊆ {b} := fun k hk ↦ by
              rcases Finset.mem_insert.mp (fair S h hk) with h | h
              · exact False.elim (ha (h ▸ hk))
              · exact h
            have empty : S = ∅ := (Finset.subset_singleton_iff.mp hs).resolve_right he
            subst S
            simp [jo, j, quittingEndpointInsertionToggle, quittingStageCoalitionPayoff,
              quittingSingletonTerminal] at hp
          have eqn : x a * m S = m (insert a S) := by simp [m, Finset.prod_insert ha]
          rw [eqn]
          exact (mul_le_mul_of_nonneg_left (jB S) (hm _)).trans (hinsert S ho)
        · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hx a) (hm _))
            (le_of_not_gt hp)).trans ht.le
    have hs := Finset.sum_le_sum (s := Finset.univ) fun S _ ↦ bound S
    rw [Finset.sum_add_distrib] at hs
    simp only [Finset.sum_const, Finset.card_univ, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at hs
    have card : Fintype.card (Finset (Fin 4)) = 16 := by decide
    rw [card] at hs
    norm_num only [t, nsmul_eq_mul, Nat.cast_ofNat] at hs
    linarith only [hsum, hs, hpair]
  · exfalso
    let p := x a / (1 + x a)
    have hden : 0 < 1 + x a := by linarith [hx a]
    have hp : 0 ≤ p := div_nonneg (hx a) hden.le
    have hp1 : p ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hpa : p ≤ x a := (div_le_iff₀ hden).mpr (by nlinarith only [sq_nonneg (x a)])
    have pm (S) : p * m S ≤ m (insert a S) := by
      by_cases ha : a ∈ S
      · simpa [Finset.insert_eq_of_mem ha] using mul_le_of_le_one_left (hm S) hp1
      · simpa [m, Finset.prod_insert ha] using mul_le_mul_of_nonneg_right hpa (hm S)
    have hmarg := hmargin i hia hib
    have hsum : 0 ≤ ∑ S, p * m S * qo i S := by
      simp only [qo, ← mul_div_assoc, ← Finset.sum_div, mul_assoc, ← Finset.mul_sum]
      exact div_nonneg (mul_nonneg hp hQ.le) hmarg.le
    have hbase (S) (hS : S = {b} ∨ S = {a,b}) : qo i S ≤ -1 := by
      apply (div_le_iff₀ hmarg).mpr
      rcases hS with rfl | rfl
      · linarith only [min_le_left (-q i {b}) (-q i {a,b})]
      · linarith only [min_le_right (-q i {b}) (-q i {a,b})]
    have hne : ({a,b} : Finset (Fin 4)) ≠ {b} := by
      intro h
      have hz : a ∈ ({b} : Finset (Fin 4)) := h ▸ Finset.mem_insert_self _ _
      exact hab (Finset.mem_singleton.mp hz)
    have bound (S : Finset (Fin 4)) : p * m S * qo i S ≤ t +
        (if S = {b} then -(p * x b) else 0) +
        (if S = {a,b} then -(p * (x a * x b)) else 0) := by
      have hpm := mul_nonneg hp (hm S)
      by_cases hs : S = {b}
      · subst S
        have H := mul_le_mul_of_nonneg_left (hbase _ (Or.inl rfl)) hpm
        simp [m, hne.symm] at H ⊢
        linarith
      by_cases he : S = {a,b}
      · subst S
        have H := mul_le_mul_of_nonneg_left (hbase _ (Or.inr rfl)) hpm
        simp [m, hab, hne] at H ⊢
        linarith
      simp only [ite_eq_right hs, ite_eq_right he, add_zero]
      by_cases hpos : 0 < qo i S
      · have ho : ∃ k ∈ S, k ≠ a ∧ k ≠ b := by
          by_contra h
          by_cases hem : S.Nonempty
          · exact (div_neg_of_neg_of_pos (only i hia hib _ hem (fair S h)) hmarg).not_gt hpos
          · have hz := Finset.not_nonempty_iff_eq_empty.mp hem
            simp [qo, q, hz, quittingSingletonTerminal] at hpos
        exact (mul_le_mul_of_nonneg_left (qB i S) hpm).trans
          ((mul_le_mul_of_nonneg_right (pm S) hB).trans (hinsert S ho))
      · exact (mul_nonpos_of_nonneg_of_nonpos hpm (le_of_not_gt hpos)).trans ht.le
    have hs := Finset.sum_le_sum (s := Finset.univ) fun S _ ↦ bound S
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hs
    have card : Fintype.card (Finset (Fin 4)) = 16 := by decide
    rw [card] at hs
    have eqn : p * x b + p * (x a * x b) = x a * x b := by
      dsimp [p]
      field_simp
    norm_num only [t, nsmul_eq_mul, Nat.cast_ofNat] at hs
    linarith only [hsum, hs, hpair, eqn]

/-- A negative immediate offer requires nearly certain joint participation of two
outside players. A second recipient then has a nonpositive centered Bellman cap on the
same product, uniformly over every continuation within its reward ceiling. -/
theorem finFour_same_child_opposite_caps_of_coalition_bounds
    (ε η β M : ℝ) (hε : 0 ≤ ε) (hη : 0 < η) (hβ : 0 < β) (hM : 0 ≤ M)
    (price : 2 * ε * (M + β) ≤ η * β)
    (first : ∀ S ⊆ Finset.univ.erase (0 : Fin 4),
      reward (quittingSingletonTerminal 0) 0 +
        (if S = {2} then η else 0) + (if S = {3} then η else 0) -
        (if S = {2,3} then ε else 0) ≤ reward ⟨insert 0 S, Finset.insert_nonempty _ _⟩ 0)
    (second : ∀ T, reward T 1 ≤ reward (quittingSingletonTerminal 1) 1 + M -
      (if 2 ∈ T.val ∧ 3 ∈ T.val then M + β else 0))
    (y : Fin 4 → PMF Bool) (future : Payoff (Fin 4))
    (hf : future 1 ≤ reward (quittingSingletonTerminal 1) 1 + M) :
    reward (quittingSingletonTerminal 0) 0 ≤ quittingRootQuitPayoff reward 0 y 0 ∨
      finFourProductReplyCap reward y future 1 ≤ reward (quittingSingletonTerminal 1) 1 := by
  classical
  let s (i : Fin 4) := reward (quittingSingletonTerminal i) i
  let m := quittingOpponentCoalitionMass y
  let x (i : Fin 4) := (y i true).toReal
  let A (i : Fin 4) := (Finset.univ.erase i).powerset
  have hm (i S) : 0 ≤ m i S := quittingOpponentCoalitionMass_nonneg _ _ _
  have hx (i) : 0 ≤ x i := ENNReal.toReal_nonneg
  have hx1 (i) : x i ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
  have total (i) : ∑ S ∈ A i, m i S = 1 := quittingOpponentCoalitionMass_sum_powerset y i
  have hlow : s 0 + η * (m 0 {2} + m 0 {3}) - ε * m 0 {2,3} ≤
      quittingRootQuitPayoff reward 0 y 0 := by
    rw [quittingRootQuitPayoff_eq_sum_opponentCoalitionMass]
    have H := Finset.sum_le_sum (s := A 0) fun S hS ↦ mul_le_mul_of_nonneg_left
      (first S (Finset.mem_powerset.mp hS)) (hm 0 S)
    simp only [mul_sub, mul_add, mul_ite, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq', show ({2} : Finset (Fin 4)) ∈ A 0 by decide,
      show ({3} : Finset (Fin 4)) ∈ A 0 by decide, show ({2,3} : Finset (Fin 4)) ∈ A 0 by decide,
      ite_true, ← Finset.sum_mul, total, one_mul] at H
    change _ ≤ ∑ S ∈ A 0, m 0 S * reward ⟨insert 0 S, Finset.insert_nonempty _ _⟩ 0
    dsimp only [s]
    linarith only [H]
  by_cases hq : s 0 ≤ quittingRootQuitPayoff reward 0 y 0
  · exact Or.inl hq
  right
  have unf (S : Finset (Fin 4)) (i : Fin 4) : m i S =
      (∏ j ∈ S, x j) * ∏ j ∈ Finset.univ.erase i \ S, (1-x j) := by
    simp [m, x, quittingOpponentCoalitionMass, pmfBool_false_toReal]
  have hprice : (1-x 1) * (η * (x 2 * (1-x 3) + x 3 * (1-x 2))) <
      (1-x 1) * (ε * (x 2 * x 3)) := by
    have H := hlow.trans_lt (lt_of_not_ge hq)
    rw [unf {2}, unf {3}, unf {2,3},
      show (Finset.univ.erase (0 : Fin 4)) \ {2} = {1,3} by decide,
      show (Finset.univ.erase (0 : Fin 4)) \ {3} = {1,2} by decide,
      show (Finset.univ.erase (0 : Fin 4)) \ {2,3} = {1} by decide] at H
    simp only [Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset _)),
      Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({3} : Finset _)),
      Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset _)),
      Finset.prod_singleton] at H
    nlinarith only [H]
  have H := lt_of_mul_lt_mul_left hprice (sub_nonneg.mpr (hx1 1))
  have h23 := mul_nonneg (hx 2) (sub_nonneg.mpr (hx1 3))
  have h32 := mul_nonneg (hx 3) (sub_nonneg.mpr (hx1 2))
  have hz : 0 < ε * (x 2 * x 3) := (mul_nonneg hη.le (add_nonneg h23 h32)).trans_lt H
  have hxx := pos_of_mul_pos_right hz hε
  have hp2 := pos_of_mul_pos_left hxx (hx 3)
  have hp3 := pos_of_mul_pos_right hxx (hx 2)
  have hgap (i j : Fin 4) (hxi : 0 < x i)
      (hb : η * (x i * (1-x j)) < ε * (x i * x j)) : η * (1-x j) ≤ ε := by
    have h := (mul_lt_mul_iff_right₀ hxi).mp (show x i * (η * (1-x j)) < x i * (ε * x j)
      by nlinarith only [hb])
    exact h.le.trans (mul_le_of_le_one_right hε (hx1 j))
  have h2 := hgap 3 2 hp3 (by nlinarith only [H, mul_nonneg hη.le h23])
  have h3 := hgap 2 3 hp2 (by nlinarith only [H, mul_nonneg hη.le h32])
  have hmiss : η * (1-x 2*x 3) ≤ 2*ε := by
    nlinarith only [h2, h3, mul_nonneg hη.le
      (mul_nonneg (sub_nonneg.mpr (hx1 2)) (sub_nonneg.mpr (hx1 3)))]
  have hcost : (M+β)*(1-x 2*x 3) ≤ β := by
    apply le_of_mul_le_mul_left (a := η) _ hη
    nlinarith only [mul_le_mul_of_nonneg_right hmiss (add_nonneg hM hβ.le), price]
  let cap (S : Finset (Fin 4)) := s 1 + M -
    ((if S = {2,3} then M+β else 0) + if S = {0,2,3} then M+β else 0)
  have hcap (S : Finset (Fin 4)) (hS : S ∈ A 1) :
      cap S = s 1 + M - (if 2 ∈ S ∧ 3 ∈ S then M+β else 0) := by
    have hcases : ∀ S ∈ A 1, 2 ∈ S ∧ 3 ∈ S ↔ S = {2,3} ∨ S = {0,2,3} := by decide
    dsimp [cap]
    simp only [hcases S hS]
    by_cases a : S = {2,3} <;> by_cases b : S = {0,2,3} <;> simp [a,b] <;> grind
  have joint : m 1 {2,3} + m 1 {0,2,3} = x 2 * x 3 := by
    rw [unf, unf, show (Finset.univ.erase (1 : Fin 4)) \ {2,3} = {0} by decide,
      show (Finset.univ.erase (1 : Fin 4)) \ {0,2,3} = ∅ by decide]
    simp only [Finset.prod_singleton, Finset.prod_empty, mul_one,
      Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset _)),
      Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({2,3} : Finset _))]
    ring
  have sum : ∑ S ∈ A 1, m 1 S * cap S ≤ s 1 := by
    simp only [cap, mul_sub, mul_add, mul_ite, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq', show ({2,3} : Finset (Fin 4)) ∈ A 1 by decide,
      show ({0,2,3} : Finset (Fin 4)) ∈ A 1 by decide, ite_true, ← Finset.sum_mul, total, one_mul]
    nlinarith only [hcost, congrArg (fun r ↦ r*(M+β)) joint]
  apply max_le
  · rw [quittingRootQuitPayoff_eq_sum_opponentCoalitionMass]
    apply le_trans _ sum
    apply Finset.sum_le_sum
    intro S hS
    apply mul_le_mul_of_nonneg_left _ (hm 1 S)
    rw [hcap S hS]
    simpa [quittingStageCoalitionPayoff, s] using
      second ⟨insert 1 S, Finset.insert_nonempty _ _⟩
  · rw [quittingRootContinuePayoff_eq_sum_opponentCoalitionMass]
    apply le_trans _ sum
    apply Finset.sum_le_sum
    intro S hS
    apply mul_le_mul_of_nonneg_left _ (hm 1 S)
    rw [hcap S hS]
    by_cases hne : S.Nonempty
    · simpa [quittingStageCoalitionPayoff, hne, s] using second ⟨S,hne⟩
    · have hz := Finset.not_nonempty_iff_eq_empty.mp hne
      simpa [hz, quittingStageCoalitionPayoff, s] using hf

private theorem positive_odds_and_joining_eq_of_tied_cap
    (q : Fin 4 → PMF Bool) (proper : ∀ i, (q i true).toReal < 1)
    (cap : Payoff (Fin 4)) (i : Fin 4)
    (positive : reward (quittingSingletonTerminal i) i < quittingRootQuitPayoff reward 0 q i)
    (tie : quittingRootQuitPayoff reward 0 q i = quittingRootContinuePayoff reward cap q i) :
    0 < finFourQuitPremiumOdds reward (quittingRootOdds q) i ∧
      finFourJoiningIncrementOdds reward (quittingRootOdds q) i =
        cap i - reward (quittingSingletonTerminal i) i := by
  have hcont (i : Fin 4) : 0 < (q i false).toReal := by
    rw [pmfBool_false_toReal]
    exact sub_pos.mpr (proper i)
  have hC := quittingStationaryContinueMass_pos_of_continue_pos q hcont
  have hquit := quittingContinueProbability_mul_quitPremium_eq_fullCoalitionSum reward 0 q i
  rw [full_coalition_odds_factor q hcont] at hquit
  change _ = quittingStationaryContinueMass q *
    finFourQuitPremiumOdds reward (quittingRootOdds q) i at hquit
  have hqpos := mul_pos (hcont i) (sub_pos.mpr positive)
  rw [hquit] at hqpos
  refine ⟨pos_of_mul_pos_right hqpos hC.le, ?_⟩
  let solo (j : Fin 4) := reward (quittingSingletonTerminal j) j
  have hj := quittingContinueProbability_mul_endpointDifference_eq_fullCoalitionSum reward solo q i
  rw [full_coalition_odds_factor q hcont] at hj
  change _ = quittingStationaryContinueMass q *
    finFourJoiningIncrementOdds reward (quittingRootOdds q) i at hj
  have hW : quittingRootEndpointDifference reward solo q i =
      quittingStationaryContinueMass (Function.update q i (PMF.pure false)) *
        (cap i - solo i) := by
    unfold quittingRootEndpointDifference
    rw [quittingRootQuitPayoff_continuation_invariant reward solo 0, tie]
    unfold quittingRootContinuePayoff
    rw [quittingRootExpectedPayoff_eq_absorbingContribution_add,
      quittingRootExpectedPayoff_eq_absorbingContribution_add]
    ring
  rw [hW, ← mul_assoc, mul_comm (q i false).toReal,
    ← quittingStationaryContinueMass_eq_forcedContinue_mul_own] at hj
  exact (mul_left_cancel₀ hC.ne' hj).symm

/-- Opposite mate joins under a joint outsider loss force opposite cap signs at the
same physical successor. Raw participation bounds exclude these signs and give a
uniform payoff on the original signed array. -/
theorem exists_finFour_uniformPayoff_of_opposite_joins_and_common_child_bounds
    (ε η β M : ℝ) (hε : 0 ≤ ε) (hη : 0 < η) (hβ : 0 < β) (hM : 0 ≤ M)
    (price : 2 * ε * (M + β) ≤ η * β)
    (mate₀ : reward ⟨{0,1}, by simp⟩ 0 < reward (quittingSingletonTerminal 1) 0)
    (mate₁ : reward (quittingSingletonTerminal 0) 1 < reward ⟨{1,0}, by simp⟩ 1)
    (mixed : ∀ T, (0 ∈ T.val ∨ 1 ∈ T.val) → (∃ i ∈ T.val, i ≠ 0 ∧ i ≠ 1) →
      finFourOutsideParticipantPremium reward 0 1 T < 0)
    (outside : ∀ T, 0 ∉ T.val → 1 ∉ T.val → finFourOutsideParticipantPremium reward 0 1 T ≤ 0)
    (first : ∀ S ⊆ Finset.univ.erase (0 : Fin 4),
      reward (quittingSingletonTerminal 0) 0 +
        (if S = {2} then η else 0) + (if S = {3} then η else 0) -
        (if S = {2,3} then ε else 0) ≤ reward ⟨insert 0 S, Finset.insert_nonempty _ _⟩ 0)
    (second : ∀ T, reward T 1 ≤ reward (quittingSingletonTerminal 1) 1 + M -
      (if 2 ∈ T.val ∧ 3 ∈ T.val then M + β else 0)) :
    ∃ payoff, (quittingGame reward).IsUniformEquilibriumPayoff none payoff := by
  classical
  by_contra hno
  obtain ⟨K₀, hK₀, f₀⟩ := exists_scale_for_signed_mate_comparison 0 1 (by decide) 1
    (by simpa using sub_neg.mpr mate₀) mixed
  have swap (T : {S : Finset (Fin 4) // S.Nonempty}) :
      finFourOutsideParticipantPremium reward 1 0 T =
        finFourOutsideParticipantPremium reward 0 1 T := by
    simp only [finFourOutsideParticipantPremium, or_comm]
  obtain ⟨K₁, hK₁, f₁⟩ := exists_scale_for_signed_mate_comparison 1 0 (by decide) (-1)
    (by linarith only [mate₁]) (fun T hc ho ↦ by
      rw [swap]
      obtain ⟨i, hi, hi1, hi0⟩ := ho
      exact mixed T hc.symm ⟨i, hi, hi0, hi1⟩)
  obtain ⟨w, hw, bound⟩ := exists_weights_for_small_mixed_odds 0 1 (by decide)
    (max K₀ K₁) (hK₀.trans (le_max_left ..)) mixed outside
  obtain ⟨B, _, hB⟩ := exists_quittingRewardBound reward
  let upper := Function.update (fun _ : Fin 4 ↦ B) 1 (reward (quittingSingletonTerminal 1) 1 + M)
  have hub (T i) : reward T i ≤ upper i := by
    by_cases h : i = 1
    · subst i
      rw [show upper 1 = _ from Function.update_self ..]
      have hh := second T
      split_ifs at hh <;> linarith
    · simpa [upper, h] using (le_abs_self _).trans (hB T i)
  obtain ⟨q, y, g, proper, hg, paid, rivals⟩ :=
    exists_weighted_funded_two_products_of_no_uniformPayoff w upper hw hub hno
  have hcont (i : Fin 4) : 0 < (q i false).toReal := by
    rw [pmfBool_false_toReal]
    exact sub_pos.mpr (proper i).1
  let x := quittingRootOdds q
  have hx (i : Fin 4) : 0 ≤ x i := div_nonneg ENNReal.toReal_nonneg (hcont i).le
  rw [participant_premium_odds_factor q hcont] at paid
  obtain ⟨hpair, small⟩ := bound x hx (pos_of_mul_pos_right paid
    (quittingStationaryContinueMass_nonneg _))
  let cap := finFourProductReplyCap reward y g
  have fromMate (k : Fin 4) (hk : 0 < x k) :
      ∃ i ≠ k, 0 < finFourQuitPremiumOdds reward x i ∧
        finFourJoiningIncrementOdds reward x i =
          cap i - reward (quittingSingletonTerminal i) i := by
    obtain ⟨i, hik, hp, htie⟩ := rivals k ((div_pos_iff_of_pos_right (hcont k)).mp hk)
    exact ⟨i, hik, positive_odds_and_joining_eq_of_tied_cap q (fun j ↦ (proper j).1)
      cap i hp htie⟩
  obtain ⟨i, hi, hq, he⟩ := fromMate 1 (pos_of_mul_pos_right hpair (hx 0))
  obtain ⟨rfl, hneg⟩ := f₀ x hx hpair (fun T hc ho ↦
    (mul_le_mul_of_nonneg_right (le_max_left ..) (Finset.prod_nonneg fun j _ ↦ hx j)).trans_lt
      (small T hc ho)) i hi hq
  rw [one_mul, he] at hneg
  obtain ⟨i, hi, hq, he⟩ := fromMate 0 (pos_of_mul_pos_left hpair (hx 1))
  have hswap : 0 < x 1 * x 0 := by simpa [mul_comm] using hpair
  obtain ⟨rfl, hpos⟩ := f₁ x hx hswap (fun T hc ho ↦ by
    rw [mul_comm (x 1)]
    obtain ⟨j, hj, hj1, hj0⟩ := ho
    exact (mul_le_mul_of_nonneg_right (le_max_right ..) (Finset.prod_nonneg fun j _ ↦ hx j)
      ).trans_lt (small T hc.symm ⟨j, hj, hj0, hj1⟩)) i hi hq
  rw [neg_one_mul, he] at hpos
  have hh := finFour_same_child_opposite_caps_of_coalition_bounds ε η β M hε hη hβ hM price
    first second y g ((hg 1).2.trans_eq (Function.update_self ..))
  rcases hh with h | h
  · have h₀ : quittingRootQuitPayoff reward 0 y 0 ≤ cap 0 := le_max_left ..
    linarith only [hneg, h, h₀]
  · change cap 1 ≤ _ at h
    linarith only [hpos, h]

/-- The two outsiders may individually gain on shared coalitions. Only their joint
participating premium is charged. A secure owner with a negative mate join excludes
every funded product and gives the original signed game a uniform-equilibrium payoff. -/
theorem exists_finFour_uniformPayoff_of_joint_outside_loss_and_secure_mate
    (a b : Fin 4) (hab : a ≠ b)
    (floor : reward (quittingSingletonTerminal a) a ≤
      quittingFinitePureReplyPunishmentValue reward a)
    (mate : reward ⟨{a,b}, by simp⟩ a < reward (quittingSingletonTerminal b) a)
    (mixed : ∀ T, (a ∈ T.val ∨ b ∈ T.val) → (∃ i ∈ T.val, i ≠ a ∧ i ≠ b) →
      finFourOutsideParticipantPremium reward a b T < 0)
    (outside : ∀ T, a ∉ T.val → b ∉ T.val → finFourOutsideParticipantPremium reward a b T ≤ 0) :
    ∃ payoff : Payoff (Fin 4), (quittingGame reward).IsUniformEquilibriumPayoff none payoff := by
  by_contra hno
  obtain ⟨K, hK, force⟩ := exists_scale_for_signed_mate_comparison a b hab 1
    (by simpa using sub_neg.mpr mate) mixed
  obtain ⟨x, hx, hp, hs, rivals⟩ :=
    exists_small_mixed_odds_and_distinct_security_reply_of_no_uniformPayoff a b hab K hK
      mixed outside hno
  obtain ⟨i, hib, hq, hd⟩ := rivals b (pos_of_mul_pos_right hp (hx a))
  obtain ⟨rfl, hj⟩ := force x hx hp hs i hib hq
  rw [one_mul] at hj
  exact hj.not_ge ((sub_nonneg.mpr floor).trans hd)

/-- A failed signed game has a proper product row with a positive centered offer for an active
player. Every active player on that row has a distinct rival whose positive centered Quit offer
is bounded above by waiting with the supplied terminal reward ceilings. -/
theorem exists_active_offer_and_distinct_reply_of_no_uniformPayoff
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (upper : Payoff (Fin 4)) (hub : ∀ S i, reward S i ≤ upper i)
    (hno : ¬∃ payoff, (quittingGame reward).IsUniformEquilibriumPayoff none payoff) :
    ∃ root : Fin 4 → PMF Bool, (∀ i, (root i true).toReal < 1) ∧
      (∃ k, 0 < (root k true).toReal ∧ reward (quittingSingletonTerminal k) k <
        quittingRootQuitPayoff reward 0 root k) ∧
      ∀ k, 0 < (root k true).toReal → ∃ i ≠ k,
        reward (quittingSingletonTerminal i) i < quittingRootQuitPayoff reward 0 root i ∧
        quittingRootQuitPayoff reward 0 root i ≤
          quittingRootContinuePayoff reward upper root i := by
  obtain ⟨root, proper, hsum, rivals⟩ :=
    exists_positive_premium_sum_and_distinct_reply_of_no_uniformPayoff reward
      (quittingFinitePureReplyPunishmentValue reward) upper (fun _ ↦ le_rfl) hub hno
  refine ⟨root, proper, ?_, ?_⟩
  · by_contra! hlow
    apply hsum.not_ge
    apply Finset.sum_nonpos
    intro i _
    rcases lt_or_eq_of_le (ENNReal.toReal_nonneg (a := root i true)) with hi | hi
    · exact mul_nonpos_of_nonneg_of_nonpos hi.le (sub_nonpos.mpr (hlow i hi))
    · simp [← hi]
  · intro k hk
    obtain ⟨i, hik, hpos, _, hle⟩ := rivals k hk
    exact ⟨i, hik, hpos, hle⟩

/-- A raw four-player product test. At every nonblank proper product row, an offer strictly
above the recipient's singleton must strictly beat waiting even with the supplied upper
bound on every terminal reward as continuation. Then the signed game has a uniform payoff. -/
theorem exists_uniformPayoff_of_positiveQuit_beats_wait_upper
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (upper : Payoff (Fin 4)) (hub : ∀ S i, reward S i ≤ upper i)
    (test : ∀ root : Fin 4 → PMF Bool, (∀ i, (root i true).toReal < 1) →
      (∃ k, 0 < (root k true).toReal) → ∀ i,
        reward (quittingSingletonTerminal i) i < quittingRootQuitPayoff reward 0 root i →
        quittingRootContinuePayoff reward upper root i < quittingRootQuitPayoff reward 0 root i) :
    ∃ payoff, (quittingGame reward).IsUniformEquilibriumPayoff none payoff := by
  by_contra hno
  obtain ⟨root, proper, ⟨k, hk, _⟩, rivals⟩ :=
    exists_active_offer_and_distinct_reply_of_no_uniformPayoff reward upper hub hno
  obtain ⟨i, _, hpos, hwait⟩ := rivals k hk
  exact (test root proper ⟨k, hk⟩ i hpos).not_ge hwait

/-- Testing three recipients suffices when the fourth player participates.
On its zero-hazard face require every active tested player to receive at most its own singleton
from immediate Quit. The fourth recipient's absorbing rewards are unrestricted. -/
theorem exists_uniformPayoff_of_three_positiveQuit_tests
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)) (o : Fin 4)
    (upper : Payoff (Fin 4)) (hub : ∀ S i, i ≠ o → reward S i ≤ upper i)
    (test : ∀ root : Fin 4 → PMF Bool, (∀ i, (root i true).toReal < 1) →
      0 < (root o true).toReal → ∀ i ≠ o,
        reward (quittingSingletonTerminal i) i < quittingRootQuitPayoff reward 0 root i →
        quittingRootContinuePayoff reward upper root i < quittingRootQuitPayoff reward 0 root i)
    (face : ∀ root : Fin 4 → PMF Bool, (∀ i, (root i true).toReal < 1) →
      (root o true).toReal = 0 → ∀ k ≠ o, 0 < (root k true).toReal →
        quittingRootQuitPayoff reward 0 root k ≤ reward (quittingSingletonTerminal k) k) :
    ∃ payoff, (quittingGame reward).IsUniformEquilibriumPayoff none payoff := by
  by_contra hno
  let bound := Function.update upper o (quittingRewardBound reward)
  have hbound (S) (i : Fin 4) : reward S i ≤ bound i := by
    by_cases hi : i = o
    · subst i
      simpa only [bound, Function.update_self] using
        (le_abs_self _).trans (abs_reward_le_quittingRewardBound reward S o)
    · simpa only [bound, Function.update_of_ne hi] using hub S i hi
  obtain ⟨root, proper, ⟨k, hk, hpos⟩, rivals⟩ :=
    exists_active_offer_and_distinct_reply_of_no_uniformPayoff reward bound hbound hno
  rcases lt_or_eq_of_le (ENNReal.toReal_nonneg (a := root o true)) with ho | ho
  · obtain ⟨i, hi, hpositive, hwait⟩ := rivals o ho
    have heq : quittingRootContinuePayoff reward bound root i =
        quittingRootContinuePayoff reward upper root i := by
      apply quittingRootExpectedPayoff_continuation_congr
      simp [bound, hi]
    rw [heq] at hwait
    exact (test root proper ho i hi hpositive).not_ge hwait
  · have hkne : k ≠ o := fun h ↦ (h ▸ hk).ne' ho.symm
    exact hpos.not_ge (face root proper ho.symm k hkne hk)

private theorem opponentMass_empty_mul_designated (root : Fin 4 → PMF Bool) (i j : Fin 4)
    (T : Finset (Fin 4)) (hT : T ⊆ Finset.univ.erase i) (hj : j ∈ T) :
    quittingOpponentCoalitionMass root i ∅ * quittingOpponentCoalitionMass root i T =
      quittingOpponentCoalitionMass root i {j} *
        quittingOpponentCoalitionMass root i (T.erase j) := by
  let A := Finset.univ.erase i
  let B := A \ T
  have hAj : j ∈ A := hT hj
  have hjB : j ∉ B := fun h ↦ (Finset.mem_sdiff.mp h).2 hj
  have hdis : Disjoint (T.erase j) B := Finset.disjoint_left.mpr fun k hk hb ↦
    (Finset.mem_sdiff.mp hb).2 (Finset.mem_of_mem_erase hk)
  have hA : A = insert j (T.erase j ∪ B) := by
    ext k
    have hsub : k ∈ T → k ∈ A := fun hk ↦ hT hk
    simp only [B, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
    grind
  have hone : A \ {j} = T.erase j ∪ B := by
    ext k
    have hsub : k ∈ T → k ∈ A := fun hk ↦ hT hk
    simp only [B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    grind
  have hrest : A \ T.erase j = insert j B := by
    ext k
    have hsub : k ∈ T → k ∈ A := fun hk ↦ hT hk
    simp only [B, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
    grind
  have hjunion : j ∉ T.erase j ∪ B := by simp [hjB]
  unfold quittingOpponentCoalitionMass
  change (∏ k ∈ (∅ : Finset (Fin 4)), _) * (∏ k ∈ A \ ∅, _) *
    ((∏ k ∈ T, _) * (∏ k ∈ B, _)) = _
  simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty, Finset.prod_singleton]
  change (∏ k ∈ A, _) * ((∏ k ∈ T, _) * (∏ k ∈ B, _)) =
    (_ * (∏ k ∈ A \ {j}, _)) * ((∏ k ∈ T.erase j, _) * (∏ k ∈ A \ T.erase j, _))
  rw [hone, hrest, Finset.prod_insert hjB, hA, Finset.prod_insert hjunion,
    Finset.prod_union hdis, ← Finset.mul_prod_erase T (fun k ↦ (root k true).toReal) hj]
  ring

/-- A designated rival cohort of at least two players supports the sole participation premium.
The size bounds compare this premium with the wrong-cohort loss and the passive loss.
A positive Quit offer then beats Wait at the upper reward, and requires every designated
rival to have positive hazard. -/
private theorem designated_premium_product_test
    (root : Fin 4 → PMF Bool) (i : Fin 4) (T : Finset (Fin 4))
    (hT : T ⊆ Finset.univ.erase i) (hcard : 2 ≤ T.card) (upper : Payoff (Fin 4))
    (δ κ β : ℝ) (hκ : 0 < κ) (hsmall : δ ≤ κ)
    (hub : ∀ S, reward S i ≤ upper i)
    (hscale : 2 * (upper i - reward (quittingSingletonTerminal i) i) * δ ≤ κ * β)
    (hgood : reward ⟨insert i T, Finset.insert_nonempty _ _⟩ i ≤
      reward (quittingSingletonTerminal i) i + δ)
    (hbad : ∀ S ⊆ Finset.univ.erase i, S.Nonempty → S ≠ T →
      reward ⟨insert i S, Finset.insert_nonempty _ _⟩ i ≤
        reward (quittingSingletonTerminal i) i - κ)
    (hpass : ∀ hn : T.Nonempty, reward ⟨T, hn⟩ i ≤ reward (quittingSingletonTerminal i) i - β)
    (hpos : reward (quittingSingletonTerminal i) i < quittingRootQuitPayoff reward 0 root i) :
    quittingRootContinuePayoff reward upper root i < quittingRootQuitPayoff reward 0 root i ∧
      ∀ j ∈ T, 0 < (root j true).toReal := by
  classical
  let P := quittingOpponentCoalitionMass root i
  let A := (Finset.univ.erase i).powerset
  let wrong := (A.erase T).erase ∅
  let E := ∑ S ∈ wrong, P S
  let s := reward (quittingSingletonTerminal i) i
  let M := upper i - s
  have hM : 0 ≤ M := sub_nonneg.mpr (hub _)
  have hn : T.Nonempty := Finset.card_pos.mp (by omega)
  have hTA : T ∈ A := Finset.mem_powerset.mpr hT
  have hempty : (∅ : Finset (Fin 4)) ∈ A.erase T :=
    Finset.mem_erase.mpr ⟨hn.ne_empty.symm, by simp [A]⟩
  have split (f : Finset (Fin 4) → ℝ) :
      ∑ S ∈ A, f S = f T + f ∅ + ∑ S ∈ wrong, f S := by
    dsimp only [wrong]
    rw [add_assoc, Finset.add_sum_erase _ _ hempty, Finset.add_sum_erase _ _ hTA]
  have total : P T + P ∅ + E = 1 := (split P).symm.trans
    (quittingOpponentCoalitionMass_sum_powerset root i)
  have hPn (S) : 0 ≤ P S := quittingOpponentCoalitionMass_nonneg _ _ _
  have hEn : 0 ≤ E := Finset.sum_nonneg fun S _ ↦ hPn S
  have hwrong (S) (hS : S ∈ wrong) : S ⊆ Finset.univ.erase i ∧ S.Nonempty ∧ S ≠ T := by
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hS
    obtain ⟨h3, h4⟩ := Finset.mem_erase.mp h2
    exact ⟨Finset.mem_powerset.mp h4, Finset.nonempty_iff_ne_empty.mpr h1, h3⟩
  have hq : quittingRootQuitPayoff reward 0 root i ≤
      P T * (s+δ) + P ∅ * s + E * (s-κ) := by
    rw [quittingRootQuitPayoff_eq_sum_opponentCoalitionMass]
    change (∑ S ∈ A, P S * quittingStageCoalitionPayoff reward 0 (insert i S) i) ≤ _
    rw [split]
    simp only [quittingStageCoalitionPayoff, Finset.insert_nonempty, dite_true,
      E, Finset.sum_mul]
    apply add_le_add
    · exact add_le_add (mul_le_mul_of_nonneg_left hgood (hPn T)) le_rfl
    · exact Finset.sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left
        (hbad S (hwrong S hS).1 (hwrong S hS).2.1 (hwrong S hS).2.2) (hPn S)
  have hbudget : κ * E < δ * P T := by
    change s < _ at hpos
    nlinarith only [hpos.trans_le hq, congrArg (fun x ↦ s * x) total]
  have hPT : 0 < P T := by
    by_contra! h
    have hzero := le_antisymm h (hPn T)
    rw [hzero, mul_zero] at hbudget
    exact (mul_nonneg hκ.le hEn).not_gt hbudget
  have hpositive (j : Fin 4) (hj : j ∈ T) : 0 < (root j true).toReal := by
    by_contra! h
    have hzero := le_antisymm h ENNReal.toReal_nonneg
    dsimp [P, quittingOpponentCoalitionMass] at hPT
    rw [Finset.prod_eq_zero hj hzero, zero_mul] at hPT
    exact (lt_irrefl _ hPT)
  refine ⟨?_, hpositive⟩
  obtain ⟨j, hj⟩ := (show T.Nonempty from hn)
  have hmem (S : Finset (Fin 4)) (ha : S ⊆ Finset.univ.erase i) (hb : S ≠ ∅) (hc : S ≠ T) :
      P S ≤ E := Finset.single_le_sum (fun k _ ↦ hPn k)
        (Finset.mem_erase.mpr ⟨hb, Finset.mem_erase.mpr ⟨hc, Finset.mem_powerset.mpr ha⟩⟩)
  have hone : P {j} ≤ E := hmem _ (Finset.singleton_subset_iff.mpr (hT hj)) (by simp)
    (fun h ↦ by rw [← h] at hcard; simp at hcard)
  have hrest : P (T.erase j) ≤ E := hmem _ ((Finset.erase_subset _ _).trans hT)
    (fun h ↦ by have hsize := Finset.card_erase_of_mem hj; rw [h] at hsize; simp at hsize; omega)
    (Finset.erase_ssubset hj).ne
  have hEP : E ≤ P T := le_of_mul_le_mul_left
    (hbudget.le.trans (mul_le_mul_of_nonneg_right hsmall hPT.le)) hκ
  have hzero : P ∅ ≤ E := by
    apply le_of_mul_le_mul_right _ hPT
    calc
      P ∅ * P T = _ := opponentMass_empty_mul_designated root i j T hT hj
      _ ≤ E * E := mul_le_mul hone hrest (hPn _) hEn
      _ ≤ E * P T := mul_le_mul_of_nonneg_left hEP hEn
  have hw : quittingRootContinuePayoff reward upper root i ≤
      P T * (s-β) + (P ∅ + E) * upper i := by
    rw [quittingRootContinuePayoff_eq_sum_opponentCoalitionMass]
    change (∑ S ∈ A, P S * quittingStageCoalitionPayoff reward upper S i) ≤ _
    rw [split, add_mul, add_assoc]
    simp only [quittingStageCoalitionPayoff, hn, dite_true, Finset.not_nonempty_empty,
      dite_false, E, Finset.sum_mul]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (hpass hn) (hPn T)
    · refine add_le_add le_rfl (Finset.sum_le_sum fun S hS ↦ ?_)
      apply mul_le_mul_of_nonneg_left _ (hPn S)
      rw [dite_eq_left (hwrong S hS).2.1]
      exact hub _
  have hprice : (P ∅ + E) * M ≤ P T * β := by
    apply le_of_mul_le_mul_left _ hκ
    calc
      κ * ((P ∅ + E) * M) ≤ κ * ((E + E) * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hM) hκ.le
      _ = (2*M) * (κ*E) := by ring
      _ ≤ (2*M) * (δ * P T) := mul_le_mul_of_nonneg_left hbudget.le (by positivity)
      _ = (2*M*δ) * P T := by ring
      _ ≤ (κ*β) * P T := mul_le_mul_of_nonneg_right hscale hPT.le
      _ = _ := by ring
  apply lt_of_le_of_lt _ hpos
  change _ ≤ s
  dsimp only [M] at hprice
  nlinarith only [hw, hprice, congrArg (fun x ↦ x * s) total]

/-- Finite reward inequalities suffice for the three controlled recipients. In each such row,
the designated rival cohort contains the unrestricted player and at least one more rival.
Its joining premium is at most δ, all other nonempty joining premiums are at most −κ, and
its passive premium is at most −β. The threshold allows arbitrary signed own singletons. -/
theorem exists_uniformPayoff_of_three_designated_premiums
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)) (o : Fin 4)
    (upper : Payoff (Fin 4)) (hub : ∀ S i, i ≠ o → reward S i ≤ upper i)
    (rows : ∀ i ≠ o, ∃ (T : {S : Finset (Fin 4) // S.Nonempty}) (δ κ β : ℝ),
      T.val ⊆ Finset.univ.erase i ∧ o ∈ T.val ∧ 2 ≤ T.val.card ∧ 0 < κ ∧ 0 < β ∧ δ ≤ κ ∧
      2 * (upper i - reward (quittingSingletonTerminal i) i) * δ ≤ κ * β ∧
      reward ⟨insert i T.val, Finset.insert_nonempty _ _⟩ i ≤
        reward (quittingSingletonTerminal i) i + δ ∧
      (∀ S ⊆ Finset.univ.erase i, S.Nonempty → S ≠ T.val →
        reward ⟨insert i S, Finset.insert_nonempty _ _⟩ i ≤
          reward (quittingSingletonTerminal i) i - κ) ∧
      reward T i ≤ reward (quittingSingletonTerminal i) i - β) :
    ∃ payoff, (quittingGame reward).IsUniformEquilibriumPayoff none payoff := by
  have hrow (root : Fin 4 → PMF Bool) (i : Fin 4) (hi : i ≠ o)
      (hpos : reward (quittingSingletonTerminal i) i < quittingRootQuitPayoff reward 0 root i) :
      quittingRootContinuePayoff reward upper root i < quittingRootQuitPayoff reward 0 root i ∧
        0 < (root o true).toReal := by
    obtain ⟨T, δ, κ, β, hT, ho, hc, hκ, _, hsmall, hscale, hg, hb, hp⟩ := rows i hi
    obtain ⟨hwait, hactive⟩ := designated_premium_product_test root i T.val hT hc upper δ κ β
      hκ hsmall (fun S ↦ hub S i hi) hscale hg hb (fun _ ↦ hp) hpos
    exact ⟨hwait, hactive o ho⟩
  apply exists_uniformPayoff_of_three_positiveQuit_tests reward o upper hub
  · exact fun root _ _ i hi hpos ↦ (hrow root i hi hpos).1
  · intro root _ ho i hi _
    by_contra! hpos
    exact (hrow root i hi hpos).2.ne' ho

end GameTheory
