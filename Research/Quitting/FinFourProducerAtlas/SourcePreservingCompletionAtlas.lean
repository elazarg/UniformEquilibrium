/-
Copyright (c) 2026 GameTheory contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: GameTheory contributors.
-/

import UniformEquilibrium.Quitting.Classification.Existence.SupportwisePremiumUniformPayoff
import UniformEquilibrium.Diagnostics.Quitting.StoppingLaw.CommonPrefixTerminalLawStability
import Research.Quitting.FinFourProducerAtlas.SamePointMinimumAtomProducerRegeneration
import UniformEquilibrium.Quitting.Punishment.FiniteReplyPrefixCompletion
import UniformEquilibrium.Quitting.Cycles.ConditionedDiffuseUniform
import UniformEquilibrium.Diagnostics.Quitting.FinFourSinglePivotNormalization
import UniformEquilibrium.Diagnostics.Quitting.TerminalSemanticWorstSumRewardSource
import MathUE.Topology.FiniteLabelSubsequence
import Research.Quitting.FinFourProducerAtlas.SourcePreservingForcedPair

/-!
# Source-preserving completion atlas for Fin4 quitting games

The monodromy-free entrance first produces one cofinal stream of singleton
frames on one fixed minimum-law source.  The neutral frame compiler attaches
an actual forced pair, paid endpoint, and collision residual to every frame.
One simultaneous finite-label extraction fixes the singleton owner, forced
owner, payer, and payer action.  The nonnegative excess of the literal
post-date tail over the source minimum then has the priority alternative:
either it is uniformly positive on a strict subsequence, or it tends to zero.

The two resulting terminal modes retain the exact entrance, parent stream,
source chronology, full post-date behavioral spine, semantic tail, and outcome
law.  Their self-steps only delete the first row.  They are structural
capstones, not uniform-equilibrium consumers.
-/

noncomputable section

namespace GameTheory

open Filter

variable {reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)}
variable {bound : ℝ}
variable {source : FinFourMinimumAtomProducer reward bound}
variable {entrance : FinFourSourcePreservingSingletonEntrance source}

/-! ## Elementary sequence selection -/

/-- Priority classification of a nonnegative real sequence.  The first arm
extracts one uniformly positive subsequence.  If no positive threshold occurs
frequently, the original sequence tends to zero.  No converse exclusivity is
asserted for a sequence satisfying the first arm. -/
private theorem positive_subsequence_or_tendsto_zero
    (value : ℕ → ℝ) (hnonneg : ∀ rank, 0 ≤ value rank) :
    (∃ floor : ℝ, 0 < floor ∧ ∃ subsequence : ℕ → ℕ,
      StrictMono subsequence ∧
        ∀ rank, floor ≤ value (subsequence rank)) ∨
      Tendsto value atTop (nhds 0) := by
  by_cases hfrequent : ∃ floor : ℝ, 0 < floor ∧
      ∃ᶠ rank in atTop, floor ≤ value rank
  · obtain ⟨floor, hfloor, hfloorFrequently⟩ := hfrequent
    obtain ⟨subsequence, hsubsequence, hfloorSubsequence⟩ :=
      extraction_of_frequently_atTop hfloorFrequently
    exact Or.inl
      ⟨floor, hfloor, subsequence, hsubsequence, hfloorSubsequence⟩
  · right
    rw [Metric.tendsto_atTop]
    intro epsilon hepsilon
    have hnotFrequently : ¬ ∃ᶠ rank in atTop,
        epsilon ≤ value rank := by
      intro hbad
      exact hfrequent ⟨epsilon, hepsilon, hbad⟩
    rw [not_frequently, eventually_atTop] at hnotFrequently
    obtain ⟨cutoff, hcutoff⟩ := hnotFrequently
    exact ⟨cutoff, fun rank hrank ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg rank)]
      exact lt_of_not_ge (hcutoff rank hrank)⟩

/-! ## Framewise forced-pair stream -/

/-- Countable framewise choice of the actual paid row and its collision
residual.  Every row remains dependently indexed by the literal parent frame.
-/
structure FinFourSourcePreservingForcedPairStream
    (parent : FinFourSourcePreservingCofinalSingletonPacket entrance) where
  row : ∀ rank,
    FinFourSourcePreservingForcedPairPacket.ResidualCapstone
      (parent.frame rank)

namespace FinFourSourcePreservingForcedPairStream

variable {parent : FinFourSourcePreservingCofinalSingletonPacket entrance}

/-- The finite label stabilized by the completion atlas. -/
abbrev Label := Fin 4 × Fin 4 × Fin 4 × Bool

/-- Singleton owner, forced owner, payer, and payer endpoint action. -/
def label (stream : FinFourSourcePreservingForcedPairStream parent)
    (rank : ℕ) : Label :=
  ((stream.row rank).packet.singletonOwner,
    (stream.row rank).packet.forcedOwner,
    (stream.row rank).packet.payer,
    (stream.row rank).packet.payerAdapter.action)

/-- Every cofinal frame stream admits all forced-pair rows simultaneously. -/
theorem nonempty
    (parent : FinFourSourcePreservingCofinalSingletonPacket entrance) :
    Nonempty (FinFourSourcePreservingForcedPairStream parent) := by
  let row := fun rank ↦ Classical.choice
    ((parent.frame rank).nonempty_forcedPairResidualCapstone)
  exact ⟨⟨row⟩⟩

end FinFourSourcePreservingForcedPairStream

/-! ## One finite-label-stabilized stream -/

/-- A child of one source stream on which all four discrete row labels are
fixed.  The strict embedding is stored, so every child object remains a
literal parent object. -/
structure FinFourStabilizedForcedPairStream
    (parent : FinFourSourcePreservingCofinalSingletonPacket entrance) where
  stream : FinFourSourcePreservingForcedPairStream parent
  embedding : ℕ → ℕ
  embedding_strictMono : StrictMono embedding
  fixedLabel : FinFourSourcePreservingForcedPairStream.Label
  label_eq_fixed : ∀ rank, stream.label (embedding rank) = fixedLabel

namespace FinFourStabilizedForcedPairStream

variable {parent : FinFourSourcePreservingCofinalSingletonPacket entrance}

/-- The literal selected parent frame. -/
def frame (stream : FinFourStabilizedForcedPairStream parent) (rank : ℕ) :
    FinFourSourcePreservingSingletonFrame entrance :=
  parent.frame (stream.embedding rank)

/-- The actual paid row and residual at the selected parent index. -/
def row (stream : FinFourStabilizedForcedPairStream parent) (rank : ℕ) :
    FinFourSourcePreservingForcedPairPacket.ResidualCapstone
      (stream.frame rank) :=
  stream.stream.row (stream.embedding rank)

/-- The fixed singleton owner. -/
def singletonOwner
    (stream : FinFourStabilizedForcedPairStream parent) : Fin 4 :=
  stream.fixedLabel.1

/-- The fixed table-selected forced owner. -/
def forcedOwner
    (stream : FinFourStabilizedForcedPairStream parent) : Fin 4 :=
  stream.fixedLabel.2.1

/-- The fixed positive-defect payer. -/
def payer (stream : FinFourStabilizedForcedPairStream parent) : Fin 4 :=
  stream.fixedLabel.2.2.1

/-- The fixed payer endpoint action. -/
def payerAction
    (stream : FinFourStabilizedForcedPairStream parent) : Bool :=
  stream.fixedLabel.2.2.2

/-- Every selected row has the fixed singleton owner. -/
theorem row_singletonOwner
    (stream : FinFourStabilizedForcedPairStream parent) (rank : ℕ) :
    (stream.row rank).packet.singletonOwner = stream.singletonOwner := by
  exact congrArg Prod.fst (stream.label_eq_fixed rank)

/-- Every selected row has the fixed forced owner. -/
theorem row_forcedOwner
    (stream : FinFourStabilizedForcedPairStream parent) (rank : ℕ) :
    (stream.row rank).packet.forcedOwner = stream.forcedOwner := by
  exact congrArg (fun label ↦ label.2.1) (stream.label_eq_fixed rank)

/-- Every selected row has the fixed payer. -/
theorem row_payer
    (stream : FinFourStabilizedForcedPairStream parent) (rank : ℕ) :
    (stream.row rank).packet.payer = stream.payer := by
  exact congrArg (fun label ↦ label.2.2.1) (stream.label_eq_fixed rank)

/-- Every selected row has the fixed payer action. -/
theorem row_payerAction
    (stream : FinFourStabilizedForcedPairStream parent) (rank : ℕ) :
    (stream.row rank).packet.payerAdapter.action = stream.payerAction := by
  exact congrArg (fun label ↦ label.2.2.2) (stream.label_eq_fixed rank)

/-- The exact semantic tail selected by the row's collision residual. -/
def tail (stream : FinFourStabilizedForcedPairStream parent) (rank : ℕ) :
    QuittingTerminalSemanticPair (Fin 4) :=
  (stream.row rank).collision.cluster

/-- The residual cluster is the same frame's literal post-date tail. -/
theorem tail_eq_framePostDateTail
    (stream : FinFourStabilizedForcedPairStream parent) (rank : ℕ) :
    stream.tail rank = quittingTerminalSemanticPair reward
      (quittingAllContinueProfileSpine reward
        (stream.frame rank).targetProfile ((stream.frame rank).stage + 1)) :=
  (stream.row rank).cluster_eq_framePostDateTail

/-- The forced-pair target keeps the frame's full post-date behavioral spine. -/
theorem forcedPair_postDateSpine_eq_reference
    (stream : FinFourStabilizedForcedPairStream parent) (rank : ℕ) :
    quittingAllContinueProfileSpine reward
        (stream.row rank).packet.forcedAdapter.targetProfile
          ((stream.frame rank).stage + 1) =
      quittingAllContinueProfileSpine reward
        (stream.frame rank).referenceProfile
          ((stream.frame rank).stage + 1) :=
  (stream.row rank).packet.forcedPair_postDateSpine_eq_reference

/-- The paid target keeps the frame's full post-date behavioral spine. -/
theorem payerTarget_postDateSpine_eq_reference
    (stream : FinFourStabilizedForcedPairStream parent) (rank : ℕ) :
    quittingAllContinueProfileSpine reward
        (stream.row rank).packet.payerAdapter.targetProfile
          ((stream.frame rank).stage + 1) =
      quittingAllContinueProfileSpine reward
        (stream.frame rank).referenceProfile
          ((stream.frame rank).stage + 1) :=
  (stream.row rank).packet.payerTarget_postDateSpine_eq_reference

/-- The forced-pair semantic tail is the literal reference semantic tail. -/
theorem forcedPair_postDateTail_eq_reference
    (stream : FinFourStabilizedForcedPairStream parent) (rank : ℕ) :
    quittingTerminalSemanticPair reward
        (quittingAllContinueProfileSpine reward
          (stream.row rank).packet.forcedAdapter.targetProfile
            ((stream.frame rank).stage + 1)) =
      quittingTerminalSemanticPair reward
        (quittingAllContinueProfileSpine reward
          (stream.frame rank).referenceProfile
            ((stream.frame rank).stage + 1)) :=
  (stream.row rank).packet.forcedPair_postDateTail_eq_reference

/-- The paid semantic tail is the literal reference semantic tail. -/
theorem payerTarget_postDateTail_eq_reference
    (stream : FinFourStabilizedForcedPairStream parent) (rank : ℕ) :
    quittingTerminalSemanticPair reward
        (quittingAllContinueProfileSpine reward
          (stream.row rank).packet.payerAdapter.targetProfile
            ((stream.frame rank).stage + 1)) =
      quittingTerminalSemanticPair reward
        (quittingAllContinueProfileSpine reward
          (stream.frame rank).referenceProfile
            ((stream.frame rank).stage + 1)) :=
  (stream.row rank).packet.payerTarget_postDateTail_eq_reference

/-- The forced-pair post-date full outcome law is the reference law. -/
theorem forcedPair_postDateLaw_eq_reference
    (stream : FinFourStabilizedForcedPairStream parent) (rank : ℕ) :
    quittingTerminalOutcomeMass reward
        (quittingAllContinueProfileSpine reward
          (stream.row rank).packet.forcedAdapter.targetProfile
            ((stream.frame rank).stage + 1)) =
      quittingTerminalOutcomeMass reward
        (quittingAllContinueProfileSpine reward
          (stream.frame rank).referenceProfile
            ((stream.frame rank).stage + 1)) :=
  (stream.row rank).packet.forcedPair_postDateLaw_eq_reference

/-- The paid post-date full outcome law is the reference law. -/
theorem payerTarget_postDateLaw_eq_reference
    (stream : FinFourStabilizedForcedPairStream parent) (rank : ℕ) :
    quittingTerminalOutcomeMass reward
        (quittingAllContinueProfileSpine reward
          (stream.row rank).packet.payerAdapter.targetProfile
            ((stream.frame rank).stage + 1)) =
      quittingTerminalOutcomeMass reward
        (quittingAllContinueProfileSpine reward
          (stream.frame rank).referenceProfile
            ((stream.frame rank).stage + 1)) :=
  (stream.row rank).packet.payerTarget_postDateLaw_eq_reference

/-- The selected tail is an actual point of the semantic carrier. -/
theorem tail_mem
    (stream : FinFourStabilizedForcedPairStream parent) (rank : ℕ) :
    stream.tail rank ∈ quittingTerminalSemanticCarrier reward :=
  (stream.row rank).collision.cluster_mem

/-- Nonnegative excess of the actual tail debt over the source minimum. -/
def excess (stream : FinFourStabilizedForcedPairStream parent) (rank : ℕ) : ℝ :=
  quittingTerminalSemanticDebtSum (stream.tail rank) -
    quittingTerminalSemanticDebtSum source.point.1

/-- Global minimality makes every displayed excess nonnegative. -/
theorem excess_nonneg
    (stream : FinFourStabilizedForcedPairStream parent) (rank : ℕ) :
    0 ≤ stream.excess rank := by
  exact sub_nonneg.mpr (source.minimum (stream.tail rank) (stream.tail_mem rank))

/-- Source ranks remain strictly increasing after label stabilization. -/
theorem sourceRank_strictMono
    (stream : FinFourStabilizedForcedPairStream parent) :
    StrictMono (fun rank ↦ (stream.frame rank).sourceRank) :=
  parent.sourceRank_strictMono.comp stream.embedding_strictMono

/-- Stabilized source ranks remain cofinal. -/
theorem sourceRank_tendsto_atTop
    (stream : FinFourStabilizedForcedPairStream parent) :
    Tendsto (fun rank ↦ (stream.frame rank).sourceRank) atTop atTop :=
  stream.sourceRank_strictMono.tendsto_atTop

/-- The retained suffix semantic pair and full outcome law still converge to
the one fixed source point. -/
theorem suffixLaw_tendsto
    (stream : FinFourStabilizedForcedPairStream parent) :
    Tendsto (fun rank ↦
      (quittingTerminalSemanticPair reward (stream.frame rank).suffixProfile,
        quittingTerminalOutcomeMass reward
          (stream.frame rank).suffixProfile)) atTop (nhds source.point) := by
  exact parent.suffixLaw_tendsto.comp stream.embedding_strictMono.tendsto_atTop

/-- Literal prefixed-source debt still converges to the fixed minimum. -/
theorem referenceDebt_tendsto
    (stream : FinFourStabilizedForcedPairStream parent) :
    Tendsto (fun rank ↦ quittingTerminalDebtSum reward
      (stream.frame rank).referenceProfile) atTop
        (nhds (quittingTerminalSemanticDebtSum source.point.1)) := by
  exact parent.referenceDebt_tendsto.comp
    stream.embedding_strictMono.tendsto_atTop

/-- The complete law of the actual unedited reference profiles converges to the law
of the selected minimum, including its probability of perpetual play. -/
theorem referenceLaw_tendsto
    (stream : FinFourStabilizedForcedPairStream parent) :
    Tendsto (fun rank ↦ quittingTerminalOutcomeMass reward
      (stream.frame rank).referenceProfile) atTop (nhds source.point.2) := by
  have hprefix := stream.referenceDebt_tendsto
  simp only [FinFourSourcePreservingSingletonFrame.referenceProfile_eq_literalRootStack,
    source.debt_eq_inf] at hprefix
  have hproduct :=
    QuittingNonsingletonMinimumLawTransfer.tendsto_capNashStackContinueProduct_one
      reward source.point (fun rank ↦ (stream.frame rank).suffixProfile)
      (fun rank ↦ (stream.frame rank).rootStack) source.point_mem source.minimum
      source.minimumDebt_pos stream.suffixLaw_tendsto
      (fun rank ↦ (stream.frame rank).rootStack_nash) hprefix
  simp only [FinFourSourcePreservingSingletonFrame.referenceProfile_eq_literalRootStack]
  apply tendsto_quittingTerminalOutcomeMass_literalRootStack_of_joint
  · simpa only [quittingCapNashStackContinueProduct_eq_literalRootStackJointSurvival] using
      hproduct
  · exact (continuous_snd.tendsto source.point).comp stream.suffixLaw_tendsto

/-- Every finite restart on the unedited reference has a common reach floor, for
all sufficiently large ranks and any floor strictly below the minimum law's Never mass. -/
theorem eventually_referenceReach_gt
    (stream : FinFourStabilizedForcedPairStream parent)
    {floor : ℝ} (hfloor : floor < source.point.2 none) :
    ∀ᶠ rank in atTop, ∀ stage : ℕ,
      floor < quittingLiveMass reward (stream.frame rank).referenceProfile stage := by
  have hnever := ((continuous_apply none).tendsto source.point.2).comp
    stream.referenceLaw_tendsto
  filter_upwards [hnever.eventually (lt_mem_nhds hfloor)] with rank hrank
  intro stage
  exact lt_of_lt_of_le hrank
    (quittingLiveMassLimit_le reward (stream.frame rank).referenceProfile stage)

/-- Reindex a stabilized stream through a further strict embedding. -/
def reindex (stream : FinFourStabilizedForcedPairStream parent)
    (subsequence : ℕ → ℕ) (hsubsequence : StrictMono subsequence) :
    FinFourStabilizedForcedPairStream parent where
  stream := stream.stream
  embedding := stream.embedding ∘ subsequence
  embedding_strictMono := stream.embedding_strictMono.comp hsubsequence
  fixedLabel := stream.fixedLabel
  label_eq_fixed := fun rank ↦ stream.label_eq_fixed (subsequence rank)

/-- Every parent stream admits a simultaneous finite-label stabilization. -/
theorem nonempty
    (parent : FinFourSourcePreservingCofinalSingletonPacket entrance) :
    Nonempty (FinFourStabilizedForcedPairStream parent) := by
  obtain ⟨forced⟩ := FinFourSourcePreservingForcedPairStream.nonempty parent
  obtain ⟨fixed, embedding, hembedding, hfixed⟩ :=
    Math.exists_fixed_label_on_strictMono_subsequence forced.label
  exact ⟨{
    stream := forced
    embedding := embedding
    embedding_strictMono := hembedding
    fixedLabel := fixed
    label_eq_fixed := hfixed
  }⟩

end FinFourStabilizedForcedPairStream

/-! ## The exact-tail priority modes -/

/-- A source-attached stabilized stream whose literal continuation tails stay
uniformly above the source minimum. -/
structure FinFourUniformEscapePacket
    (parent : FinFourSourcePreservingCofinalSingletonPacket entrance) where
  stream : FinFourStabilizedForcedPairStream parent
  floor : ℝ
  floor_pos : 0 < floor
  excess_floor : ∀ rank, floor ≤ stream.excess rank

/-- A source-attached stabilized stream whose literal continuation-tail debt
returns to the source minimum.  Strictly off-minimum tails are allowed. -/
structure FinFourMinimumReturnPacket
    (parent : FinFourSourcePreservingCofinalSingletonPacket entrance) where
  stream : FinFourStabilizedForcedPairStream parent
  excess_tendsto_zero : Tendsto stream.excess atTop (nhds 0)

namespace FinFourUniformEscapePacket

variable {parent : FinFourSourcePreservingCofinalSingletonPacket entrance}

/-- Advertised debt form of the uniform tail-excess floor. -/
theorem tailDebt_floor
    (packet : FinFourUniformEscapePacket parent) (rank : ℕ) :
    quittingTerminalSemanticDebtSum source.point.1 + packet.floor ≤
      quittingTerminalSemanticDebtSum (packet.stream.tail rank) := by
  have hfloor := packet.excess_floor rank
  unfold FinFourStabilizedForcedPairStream.excess at hfloor
  linarith

end FinFourUniformEscapePacket

namespace FinFourMinimumReturnPacket

variable {parent : FinFourSourcePreservingCofinalSingletonPacket entrance}

/-- Advertised minimum-return form of the vanishing excess. -/
theorem tailDebt_tendsto_minimum
    (packet : FinFourMinimumReturnPacket parent) :
    Tendsto (fun rank ↦ quittingTerminalSemanticDebtSum
      (packet.stream.tail rank)) atTop
        (nhds (quittingTerminalSemanticDebtSum source.point.1)) := by
  have hadd := packet.excess_tendsto_zero.add_const
    (quittingTerminalSemanticDebtSum source.point.1)
  simpa only [FinFourStabilizedForcedPairStream.excess, sub_add_cancel,
    zero_add] using hadd

end FinFourMinimumReturnPacket

namespace FinFourStabilizedForcedPairStream

variable {parent : FinFourSourcePreservingCofinalSingletonPacket entrance}

private theorem never_eq_reach_mul_restart
    (profile : (quittingGame reward).BehaviorProfile) (stage : ℕ) :
    quittingLiveMassLimit reward profile = quittingLiveMass reward profile stage *
      quittingLiveMassLimit reward (quittingAllContinueProfileSpine reward profile stage) := by
  let roots := quittingProfileLiveRoot reward profile
  have hroots : quittingProfileLiveRoot reward
      (quittingAllContinueProfileSpine reward profile stage) =
      quittingRootSequenceSuffix roots stage :=
    funext (quittingProfileLiveRoot_allContinueSpine reward profile stage)
  rw [← quittingJointSurvivalLimit_profileLiveRoot,
    quittingLiveMass_eq_jointSurvivalWeight_profileLiveRoot,
    ← quittingJointSurvivalLimit_profileLiveRoot, hroots, quittingJointSurvivalLimit_suffix]
  simpa [roots] using quittingJointSurvivalLimit_eq_prefix_mul_tail roots 0 stage

/-- The unedited reference loses at least the funded marked mass before each later cut. -/
theorem selected_postmark_reach_le
    {selected : FinFourSourcePreservingSelectedEntrance source}
    (frame : FinFourSourcePreservingSingletonFrame (.selected selected))
    (stage : ℕ) (hlater : frame.stage < stage) :
    quittingLiveMass reward frame.referenceProfile stage ≤
      1 - source.minimumSingletonClockResolution := by
  classical
  have hmark : source.minimumSingletonClockResolution ≤
      quittingStageCoalitionMass reward frame.referenceProfile frame.stage
        source.atom.terminal := by
    cases frame with
    | selectedScreening entrance rank endpoint => exact endpoint.lambda_le_sourceStageMass
  let profile := frame.referenceProfile
  let time := frame.stage
  have htotal := quittingLiveMass_add_sum_absorbedMass reward profile (time + 1)
  have hsum := Finset.single_le_sum (f := quittingAbsorbedMass reward profile (time + 1))
    (fun terminal _ ↦ quittingAbsorbedMass_nonneg_terminalMoment reward profile _ terminal)
    (Finset.mem_univ source.atom.terminal)
  rw [quittingAbsorbedMass_succ_eq_add_stageCoalitionMass] at hsum
  have hprev := quittingAbsorbedMass_nonneg_terminalMoment reward profile time source.atom.terminal
  have hlive := quittingLiveMass_antitone reward profile (show time + 1 ≤ stage from hlater)
  change source.minimumSingletonClockResolution ≤
    quittingStageCoalitionMass reward profile time source.atom.terminal at hmark
  change quittingLiveMass reward profile stage ≤ _
  linarith

/-- On a selected screening entrance of a positive maximum-Never minimum, the
original marked coalition forces a common positive debt excess at every later actual restart. -/
theorem eventually_postmark_debtGap_of_maximumNever
    {selected : FinFourSourcePreservingSelectedEntrance source}
    {packet : FinFourSourcePreservingCofinalSingletonPacket (.selected selected)}
    (stream : FinFourStabilizedForcedPairStream packet)
    (hpositive : 0 < source.point.2 none)
    (hmax : ∀ point ∈ quittingTerminalSemanticLawCarrier reward,
      quittingTerminalSemanticDebtSum point.1 = quittingTerminalDebtSumInf reward →
        point.2 none ≤ source.point.2 none) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ᶠ rank in atTop, ∀ stage, (stream.frame rank).stage < stage →
      quittingTerminalDebtSumInf reward + gap ≤ quittingTerminalDebtSum reward
        (quittingAllContinueProfileSpine reward (stream.frame rank).referenceProfile stage) := by
  let v := source.point.2 none
  let mass := source.minimumSingletonClockResolution
  have hm : 0 < mass := source.minimumSingletonClockResolution_pos
  have hv : 0 < v := hpositive
  have hdelta : 0 < v * mass / 2 := by positivity
  obtain ⟨gap, hgap, hseparate⟩ := source.exists_debtGap_of_maximumNever hmax
    (show source.point.2 none < v + v * mass / 2 from lt_add_of_pos_right _ hdelta)
  refine ⟨gap, hgap, ?_⟩
  have hnever := ((continuous_apply none).tendsto source.point.2).comp stream.referenceLaw_tendsto
  filter_upwards [hnever.eventually (lt_mem_nhds (show v - v * mass / 2 < v by linarith))]
    with rank hrank
  intro stage hlater
  let profile := (stream.frame rank).referenceProfile
  let tail := quittingAllContinueProfileSpine reward profile stage
  apply hseparate _ (quittingTerminalSemanticLawPoint_mem_carrier reward tail)
  change v + v * mass / 2 ≤ quittingLiveMassLimit reward tail
  by_contra! hsmall
  have hreach := selected_postmark_reach_le (stream.frame rank) stage hlater
  change quittingLiveMass reward profile stage ≤ 1 - mass at hreach
  have hproduct := mul_le_mul hreach hsmall.le (quittingLiveMassLimit_nonneg reward tail)
    ((quittingLiveMass_nonneg reward profile stage).trans hreach)
  change v - v * mass / 2 < quittingLiveMassLimit reward profile at hrank
  rw [never_eq_reach_mul_restart profile stage] at hrank
  change v - v * mass / 2 < quittingLiveMass reward profile stage *
    quittingLiveMassLimit reward tail at hrank
  nlinarith [mul_nonneg hdelta.le hm.le]

/-- A finite shift of this same selected stream furnishes an actual uniform-escape packet. -/
theorem nonempty_uniformEscape_of_maximumNever
    {selected : FinFourSourcePreservingSelectedEntrance source}
    {packet : FinFourSourcePreservingCofinalSingletonPacket (.selected selected)}
    (stream : FinFourStabilizedForcedPairStream packet)
    (hpositive : 0 < source.point.2 none)
    (hmax : ∀ point ∈ quittingTerminalSemanticLawCarrier reward,
      quittingTerminalSemanticDebtSum point.1 = quittingTerminalDebtSumInf reward →
        point.2 none ≤ source.point.2 none) : Nonempty (FinFourUniformEscapePacket packet) := by
  obtain ⟨gap, hgap, hevent⟩ := stream.eventually_postmark_debtGap_of_maximumNever hpositive hmax
  obtain ⟨start, hstart⟩ := eventually_atTop.mp hevent
  refine ⟨⟨stream.reindex (fun rank ↦ start + rank) (fun _ _ h ↦ Nat.add_lt_add_left h start),
    gap, hgap, ?_⟩⟩
  intro rank
  let idx := start + rank
  change gap ≤ quittingTerminalSemanticDebtSum (stream.tail idx) -
    quittingTerminalSemanticDebtSum source.point.1
  rw [stream.tail_eq_framePostDateTail, (stream.frame idx).postDateSpine_eq_reference,
    source.debt_eq_inf]
  have h := hstart idx (by dsimp [idx]; omega) ((stream.frame idx).stage + 1) (by omega)
  rw [quittingTerminalDebtSum_eq_terminalSemanticDebtSum] at h
  exact le_sub_iff_add_le.mpr ((add_comm _ _).trans_le h)

/-- Exhaustive priority dispatch of one stabilized stream. -/
theorem uniformEscape_or_minimumReturn
    (stream : FinFourStabilizedForcedPairStream parent) :
    Nonempty (FinFourUniformEscapePacket parent) ∨
      Nonempty (FinFourMinimumReturnPacket parent) := by
  rcases positive_subsequence_or_tendsto_zero stream.excess
      stream.excess_nonneg with hescape | hreturn
  · obtain ⟨floor, hfloor, subsequence, hsubsequence, hexcess⟩ := hescape
    let child := stream.reindex subsequence hsubsequence
    let packet : FinFourUniformEscapePacket parent := {
      stream := child
      floor := floor
      floor_pos := hfloor
      excess_floor := by
        intro rank
        exact hexcess rank
    }
    exact Or.inl ⟨packet⟩
  · exact Or.inr ⟨⟨stream, hreturn⟩⟩

end FinFourStabilizedForcedPairStream

/-- A maximizing minimum law with positive Never and positive mass on a named nonsingleton
coalition produces a uniform-escape packet on the original counterexample table. The
returned source retains both the supplied joint point and the named coalition. -/
theorem exists_finFourUniformEscapePacket_of_maximumNever_nonsingleton
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    {bound : ℝ} (hreward : ∀ terminal who, |reward terminal who| ≤ bound)
    (hno : ¬∃ payoff : Payoff (Fin 4),
      (quittingGame reward).IsUniformEquilibriumPayoff none payoff)
    (point : QuittingTerminalSemanticLawPoint (Fin 4))
    (hpoint : point ∈ quittingTerminalSemanticLawCarrier reward)
    (hminimum : quittingTerminalSemanticDebtSum point.1 = quittingTerminalDebtSumInf reward)
    (hmax : ∀ candidate ∈ quittingTerminalSemanticLawCarrier reward,
      quittingTerminalSemanticDebtSum candidate.1 = quittingTerminalDebtSumInf reward →
        candidate.2 none ≤ point.2 none)
    (hnever : 0 < point.2 none) (terminal : {S : Finset (Fin 4) // S.Nonempty})
    (hcollision : 1 < terminal.val.card) (hmass : 0 < point.2 (some terminal)) :
    ∃ (source : FinFourMinimumAtomProducer reward bound)
        (selected : FinFourSourcePreservingSelectedEntrance source)
        (parent : FinFourSourcePreservingCofinalSingletonPacket (.selected selected)),
      source.point = point ∧ source.atom.terminal = terminal ∧
        Nonempty (FinFourUniformEscapePacket parent) := by
  obtain ⟨residual⟩ := nonempty_finFourQuantitativeFullSupportHardResidual_of_no_uniformPayoff
    reward hreward hno
  obtain ⟨base⟩ := FinFourMinimumAtomProducer.nonempty_of_hardResidual reward bound residual
  let source := base.regeneratedAtLawPoint point terminal hpoint
    (hminimum.trans base.debt_eq_inf.symm) hmass
  have hselected : Nonempty (FinFourSourcePreservingSelectedEntrance source) := by
    rcases source.nonempty_tailEscape_or_lowTailRow hcollision with escape | low
    · obtain ⟨witness⟩ := escape
      exact ⟨.tailEscape witness⟩
    · obtain ⟨row⟩ := low
      rcases row.nonempty_singleton_leaf with purified | singleton
      · obtain ⟨witness⟩ := purified
        exact ⟨.purifiedSingleton witness⟩
      · obtain ⟨witness⟩ := singleton
        exact ⟨.terminalSingleton witness⟩
  obtain ⟨selected⟩ := hselected
  obtain ⟨parent⟩ := nonempty_cofinalSingletonPacket_of_selectedEntrance selected
  obtain ⟨stream⟩ := FinFourStabilizedForcedPairStream.nonempty parent
  exact ⟨source, selected, parent, rfl, rfl,
    stream.nonempty_uniformEscape_of_maximumNever hnever hmax⟩

/-- On a counterexample table with a positive-Never minimum, the maximizing source can
name a coalition of positive net participant surplus. That very coalition is paid on the
unedited reference at every mark of its uniform-escape packet. -/
theorem exists_funded_positive_surplus_escapePacket_of_positiveNever_minimum
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    {bound : ℝ} (hreward : ∀ terminal who, |reward terminal who| ≤ bound)
    (hno : ¬∃ payoff : Payoff (Fin 4),
      (quittingGame reward).IsUniformEquilibriumPayoff none payoff)
    (point : QuittingTerminalSemanticLawPoint (Fin 4))
    (hpoint : point ∈ quittingTerminalSemanticLawCarrier reward)
    (hminimum : quittingTerminalSemanticDebtSum point.1 = quittingTerminalDebtSumInf reward)
    (hnever : 0 < point.2 none) :
    ∃ (source : FinFourMinimumAtomProducer reward bound)
        (selected : FinFourSourcePreservingSelectedEntrance source)
        (parent : FinFourSourcePreservingCofinalSingletonPacket (.selected selected))
        (packet : FinFourUniformEscapePacket parent),
      point.2 none ≤ source.point.2 none ∧
        (∀ candidate ∈ quittingTerminalSemanticLawCarrier reward,
          quittingTerminalSemanticDebtSum candidate.1 = quittingTerminalDebtSumInf reward →
            candidate.2 none ≤ source.point.2 none) ∧
        1 < source.atom.terminal.val.card ∧
        0 < quittingNetParticipantSurplus reward source.atom.terminal ∧
        ∀ rank, source.minimumSingletonClockResolution ≤
          quittingStageCoalitionMass reward (packet.stream.frame rank).referenceProfile
            (packet.stream.frame rank).stage source.atom.terminal := by
  obtain ⟨residual⟩ := nonempty_finFourQuantitativeFullSupportHardResidual_of_no_uniformPayoff
    reward hreward hno
  obtain ⟨winner, _, hmax⟩ := FinFourMinimumAtomProducer.exists_maximumNever_of_hardResidual
    reward bound residual
  have hle := hmax point hpoint hminimum
  obtain ⟨c, hc, hselect⟩ := exists_funded_positive_surplus_of_finFour_minimumLaw reward hno
  obtain ⟨terminal, hcard, hmass, hsur⟩ := hselect winner.point winner.point_mem winner.debt_eq_inf
  obtain ⟨source, selected, parent, hp, ht, ⟨packet⟩⟩ :=
    exists_finFourUniformEscapePacket_of_maximumNever_nonsingleton reward hreward hno
      winner.point winner.point_mem winner.debt_eq_inf hmax (hnever.trans_le hle)
      terminal hcard (hc.trans_le hmass)
  refine ⟨source, selected, parent, packet, hp ▸ hle, hp ▸ hmax, ht ▸ hcard,
    ht ▸ (hc.trans_le hsur), ?_⟩
  intro rank
  cases packet.stream.frame rank with
  | selectedScreening entrance n endpoint => exact endpoint.lambda_le_sourceStageMass

/-- A bounded original four-player counterexample admits a uniform-escape packet
as soon as any one of its compact minimum laws assigns positive mass to Never. -/
theorem exists_finFourUniformEscapePacket_of_positiveNever_minimum
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    {bound : ℝ} (hreward : ∀ terminal who, |reward terminal who| ≤ bound)
    (hno : ¬∃ payoff : Payoff (Fin 4),
      (quittingGame reward).IsUniformEquilibriumPayoff none payoff)
    (point : QuittingTerminalSemanticLawPoint (Fin 4))
    (hpoint : point ∈ quittingTerminalSemanticLawCarrier reward)
    (hminimum : quittingTerminalSemanticDebtSum point.1 = quittingTerminalDebtSumInf reward)
    (hnever : 0 < point.2 none) :
    ∃ (source : FinFourMinimumAtomProducer reward bound)
        (selected : FinFourSourcePreservingSelectedEntrance source)
        (parent : FinFourSourcePreservingCofinalSingletonPacket (.selected selected)),
      point.2 none ≤ source.point.2 none ∧
        (∀ candidate ∈ quittingTerminalSemanticLawCarrier reward,
          quittingTerminalSemanticDebtSum candidate.1 = quittingTerminalDebtSumInf reward →
            candidate.2 none ≤ source.point.2 none) ∧
        1 < source.atom.terminal.val.card ∧ Nonempty (FinFourUniformEscapePacket parent) := by
  obtain ⟨source, selected, parent, packet, hle, hmax, hcard, _, _⟩ :=
    exists_funded_positive_surplus_escapePacket_of_positiveNever_minimum reward hreward hno
      point hpoint hminimum hnever
  exact ⟨source, selected, parent, hle, hmax, hcard, ⟨packet⟩⟩

/-- Translate each recipient's absorbing rewards so that its own singleton equals
the displayed common level. Perpetual play still pays zero. -/
def quittingRewardAtCommonSingleton
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)) (level : ℝ) :
    {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4) :=
  fun terminal who ↦ reward terminal who - reward (quittingSingletonTerminal who) who + level

@[simp] theorem quittingRewardAtCommonSingleton_own
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)) (level : ℝ) (who : Fin 4) :
    quittingRewardAtCommonSingleton reward level (quittingSingletonTerminal who) who = level := by
  simp [quittingRewardAtCommonSingleton]

/-- All terminal reward differences for one fixed recipient are preserved exactly. -/
theorem quittingRewardAtCommonSingleton_sub
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)) (level : ℝ)
    (first second : {S : Finset (Fin 4) // S.Nonempty}) (who : Fin 4) :
    quittingRewardAtCommonSingleton reward level first who -
      quittingRewardAtCommonSingleton reward level second who =
      reward first who - reward second who := by
  unfold quittingRewardAtCommonSingleton
  ring

/-- In particular, the singleton comparison matrix keeps every entry in its original units. -/
theorem quittingSingletonMatrix_atCommonSingleton
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)) (level : ℝ) :
    QuittingLCPClassification.quittingSingletonMatrix
        (quittingRewardAtCommonSingleton reward level) =
      QuittingLCPClassification.quittingSingletonMatrix reward := by
  funext i j
  exact quittingRewardAtCommonSingleton_sub reward level _ _ i

private theorem debtSum_affine_singlePivot
    (base : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)) (pivot : Fin 4)
    (hcanonical : IsSinglePivotSingletonTable base pivot) {scale level : ℝ}
    (ha : 0 < scale) (ht : 0 < level) (profile : (quittingGame base).BehaviorProfile) :
    let raised := quittingPlayerwiseAffineReward base (fun _ ↦ scale)
      (fun who ↦ level - scale * base (quittingSingletonTerminal who) who)
    quittingTerminalDebtSum raised profile = scale * quittingTerminalDebtSum base profile +
      (4 * level - scale) * quittingLiveMassLimit raised profile := by
  intro raised
  let shift : Payoff (Fin 4) := fun who ↦ level - scale * base (quittingSingletonTerminal who) who
  have hcoordinate (who : Fin 4) :
      quittingTerminalDeviationDebt raised profile who =
        scale * quittingTerminalDeviationDebt base profile who +
          shift who * quittingLiveMassLimit base profile := by
    have hold : 0 ≤ base (quittingSingletonTerminal who) who := by
      rw [hcanonical who]
      split <;> norm_num
    have hnew : raised (quittingSingletonTerminal who) who = level := by
      dsimp [raised, quittingPlayerwiseAffineReward]
      ring
    unfold quittingTerminalDeviationDebt
    rw [quittingContinuationBestResponseValue_eq_finitePureReplyValue_of_solo_nonneg
        raised profile who (hnew ▸ ht.le),
      quittingContinuationBestResponseValue_eq_finitePureReplyValue_of_solo_nonneg
        base profile who hold]
    change quittingFinitePureReplyValue (quittingPlayerwiseAffineReward base _ shift) profile who -
      quittingTerminalPayoff (quittingPlayerwiseAffineReward base _ shift) profile who = _
    rw [quittingFinitePureReplyValue_playerwiseAffine base _ shift profile who ha,
      quittingTerminalPayoff_playerwiseAffine]
    ring
  have hshift : ∑ who, shift who = 4 * level - scale := by
    have own (who : Fin 4) := hcanonical who
    simp [shift, own, Finset.sum_sub_distrib]
  unfold quittingTerminalDebtSum
  simp_rw [hcoordinate]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hshift,
    quittingLiveMassLimit_congr_reward base raised profile]

/-- Any failed four-player table has an explicit common positive singleton level for
which the translated table still fails and every minimum joint law has positive Never mass. -/
theorem exists_commonSingleton_positiveNever_minima_of_no_uniformPayoff
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (hno : ¬∃ payoff : Payoff (Fin 4),
      (quittingGame reward).IsUniformEquilibriumPayoff none payoff) :
    ∃ level : ℝ, 0 < level ∧
      let raised := quittingRewardAtCommonSingleton reward level
      (¬∃ payoff : Payoff (Fin 4), (quittingGame raised).IsUniformEquilibriumPayoff none payoff) ∧
      ∀ point ∈ quittingTerminalSemanticLawCarrier raised,
        quittingTerminalSemanticDebtSum point.1 = quittingTerminalDebtSumInf raised →
        0 < point.2 none := by
  obtain ⟨M, _, hM⟩ := exists_quittingRewardBound reward
  obtain ⟨normal⟩ := nonempty_finFourSinglePivotNormalization_of_no_uniformPayoff reward hM hno
  let a := reward (quittingSingletonTerminal normal.pivot) normal.pivot
  let base := quittingSinglePivotNormalizedReward reward normal.pivot
  let m := quittingTerminalDebtSumInf base
  have ha : 0 < a := normal.pivot_pos
  have hm : 0 < m := quittingTerminalDebtSumInf_pos_iff_not_exists_uniformEquilibriumPayoff.mpr
    normal.no_uniformPayoff
  let t := a * m / 8
  have ht : 0 < t := by positivity
  let raised := quittingRewardAtCommonSingleton reward t
  have heq : raised = quittingPlayerwiseAffineReward base (fun _ ↦ a)
      (fun who ↦ t - a * base (quittingSingletonTerminal who) who) := by
    funext terminal who
    simp only [raised, quittingRewardAtCommonSingleton, quittingPlayerwiseAffineReward, base,
      quittingSinglePivotNormalizedReward]
    change _ = a * ((_ - _) / a) + (t - a * ((_ - _) / a))
    field_simp [ha.ne']
    ring
  have hbudget (p : (quittingGame raised).BehaviorProfile) :
      a * m ≤ quittingTerminalDebtSum raised p + a * quittingLiveMassLimit raised p := by
    have he := debtSum_affine_singlePivot base normal.pivot normal.canonical ha ht p
    change quittingTerminalDebtSum (quittingPlayerwiseAffineReward base _ _) p = _ at he
    rw [← heq] at he
    have hl := mul_le_mul_of_nonneg_left (quittingTerminalDebtSumInf_le (reward := base) p) ha.le
    change a * m ≤ _ at hl
    nlinarith [mul_nonneg ht.le (quittingLiveMassLimit_nonneg raised p)]
  have hcylinder (p : (quittingGame raised).BehaviorProfile) :
      4 * t * quittingLiveMassLimit raised p ≤ quittingTerminalDebtSum raised p := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun who _ ↦
      quittingLiveMassLimit_mul_singleton_le_terminalDebt raised p who
    simpa [raised, quittingTerminalDebtSum, mul_comm, mul_left_comm, mul_assoc] using h
  have hfloor : 4 * t * (a * m) / (a + 4 * t) ≤ quittingTerminalDebtSumInf raised := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨p, rfl⟩
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left (hbudget p) (show 0 ≤ 4 * t by positivity),
      mul_le_mul_of_nonneg_left (hcylinder p) ha.le]
  have hpos := (show 0 < 4 * t * (a * m) / (a + 4 * t) by positivity).trans_le hfloor
  refine ⟨t, ht, quittingTerminalDebtSumInf_pos_iff_not_exists_uniformEquilibriumPayoff.mp hpos, ?_⟩
  intro point hpoint hminimum
  obtain ⟨profiles, hp⟩ :=
    exists_behaviorProfile_sequence_joint_tendsto_of_mem_terminalSemanticLawCarrier
      raised point hpoint
  have hD : Tendsto (fun n ↦ quittingTerminalDebtSum raised (profiles n)) atTop
      (nhds (quittingTerminalSemanticDebtSum point.1)) := by
    simp only [quittingTerminalDebtSum_eq_terminalSemanticDebtSum]
    exact continuous_quittingTerminalSemanticDebtSum.tendsto _ |>.comp
      (continuous_fst.tendsto point |>.comp hp)
  have hnever : Tendsto (fun n ↦ quittingLiveMassLimit raised (profiles n)) atTop
      (nhds (point.2 none)) :=
    (((continuous_apply none).comp continuous_snd).tendsto point).comp hp
  have hlimit := ge_of_tendsto' (hD.add (hnever.const_mul a)) (fun n ↦ hbudget (profiles n))
  have hupper := quittingTerminalDebtSumInf_le (quittingAlwaysContinueProfile raised)
  rw [quittingTerminalDebtSum_quittingAlwaysContinueProfile_eq] at hupper
  simp only [raised, quittingRewardAtCommonSingleton_own, max_eq_right ht.le, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hupper
  rw [hminimum] at hlimit
  by_contra! hneg
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos ha.le hneg
  dsimp only [t] at hupper
  nlinarith [mul_pos ha hm]

/-- Product-low premiums suffice for a signed four-player table, with unrestricted
singleton rewards. A failed original table would yield a failed positive-singleton table
satisfying the same product-low test. -/
theorem exists_finFour_uniformPayoff_of_productLowPremium
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (hlow : HasProductLowQuittingPremium reward) :
    ∃ payoff : Payoff (Fin 4), (quittingGame reward).IsUniformEquilibriumPayoff none payoff := by
  by_contra hno
  obtain ⟨level, ht, hfailed, _⟩ :=
    exists_commonSingleton_positiveNever_minima_of_no_uniformPayoff reward hno
  apply hfailed
  apply exists_uniformEquilibriumPayoff_of_productLowPremium
  · intro i
    simpa only [quittingRewardAtCommonSingleton_own] using ht.le
  · let shift (i : Fin 4) := level - reward (quittingSingletonTerminal i) i
    have htable : quittingRewardAtCommonSingleton reward level =
        quittingPlayerwiseAffineReward reward 1 shift := by
      funext S i
      dsimp [quittingRewardAtCommonSingleton, quittingPlayerwiseAffineReward, shift]
      ring
    rw [htable]
    exact hasProductLowQuittingPremium_playerwiseAffine reward 1 shift (fun _ ↦ zero_le_one) hlow

/-- The finite supportwise balance certificates may use different weights on different
supports even when the original four singleton rewards have arbitrary signs. -/
theorem exists_finFour_uniformPayoff_of_supportwiseBalance
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (hbalanced : IsSupportwiseBalancedQuittingPremiumTable reward) :
    ∃ payoff : Payoff (Fin 4), (quittingGame reward).IsUniformEquilibriumPayoff none payoff :=
  exists_finFour_uniformPayoff_of_productLowPremium reward
    (hasProductLowQuittingPremium_of_supportwiseBalance reward hbalanced)

/-- Some common-singleton counterexample has a uniform-escape packet whose named
coalition has strictly positive net participant surplus and is funded on the unedited
reference at every retained mark. -/
theorem exists_funded_positive_surplus_escapePacket_of_no_uniformPayoff
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (hno : ¬∃ payoff : Payoff (Fin 4),
      (quittingGame reward).IsUniformEquilibriumPayoff none payoff) :
    ∃ level : ℝ, 0 < level ∧
      let raised := quittingRewardAtCommonSingleton reward level
      ∃ (bound : ℝ) (source : FinFourMinimumAtomProducer raised bound)
          (selected : FinFourSourcePreservingSelectedEntrance source)
          (parent : FinFourSourcePreservingCofinalSingletonPacket (.selected selected))
          (packet : FinFourUniformEscapePacket parent),
        0 < source.point.2 none ∧ 1 < source.atom.terminal.val.card ∧
        0 < quittingNetParticipantSurplus raised source.atom.terminal ∧
        ∀ rank, source.minimumSingletonClockResolution ≤
          quittingStageCoalitionMass raised (packet.stream.frame rank).referenceProfile
            (packet.stream.frame rank).stage source.atom.terminal := by
  obtain ⟨level, ht, hfailed, hnever⟩ :=
    exists_commonSingleton_positiveNever_minima_of_no_uniformPayoff reward hno
  let raised := quittingRewardAtCommonSingleton reward level
  obtain ⟨point, hpoint, _, _, hmin⟩ :=
    exists_minimum_terminalSemanticLawCarrier_of_not_uniformPayoff raised hfailed
  have hpos := hnever point hpoint hmin
  obtain ⟨bound, _, hbound⟩ := exists_quittingRewardBound raised
  obtain ⟨source, selected, parent, packet, hle, _, hcard, hsur, hmarks⟩ :=
    exists_funded_positive_surplus_escapePacket_of_positiveNever_minimum raised hbound hfailed
      point hpoint hmin hpos
  exact ⟨level, ht, bound, source, selected, parent, packet, hpos.trans_le hle, hcard, hsur, hmarks⟩

/-- A four-player counterexample produces a failed table with the same centered rewards
and a positive common singleton, carrying an actual source-preserving uniform-escape packet. -/
theorem exists_finFourUniformEscapePacket_atCommonSingleton_of_no_uniformPayoff
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (hno : ¬∃ payoff : Payoff (Fin 4),
      (quittingGame reward).IsUniformEquilibriumPayoff none payoff) :
    ∃ level : ℝ, 0 < level ∧
      let raised := quittingRewardAtCommonSingleton reward level
      ∃ (bound : ℝ) (source : FinFourMinimumAtomProducer raised bound)
          (selected : FinFourSourcePreservingSelectedEntrance source)
          (parent : FinFourSourcePreservingCofinalSingletonPacket (.selected selected)),
        0 < source.point.2 none ∧ 1 < source.atom.terminal.val.card ∧
          Nonempty (FinFourUniformEscapePacket parent) := by
  obtain ⟨t, ht, bound, source, selected, parent, packet, hnever, hcard, _, _⟩ :=
    exists_funded_positive_surplus_escapePacket_of_no_uniformPayoff reward hno
  exact ⟨t, ht, bound, source, selected, parent, hnever, hcard, ⟨packet⟩⟩

namespace FinFourSourcePreservingCofinalSingletonPacket

/-- Every source-preserving cofinal singleton packet reaches one exact-tail
terminal completion mode. -/
theorem nonempty_uniformEscape_or_minimumReturn
    (parent : FinFourSourcePreservingCofinalSingletonPacket entrance) :
    Nonempty (FinFourUniformEscapePacket parent) ∨
      Nonempty (FinFourMinimumReturnPacket parent) := by
  obtain ⟨stream⟩ := FinFourStabilizedForcedPairStream.nonempty parent
  exact stream.uniformEscape_or_minimumReturn

end FinFourSourcePreservingCofinalSingletonPacket

/-! ## Literal self-shifts -/

private def completionTailEmbedding (rank : ℕ) : ℕ := rank + 1

private theorem completionTailEmbedding_strictMono :
    StrictMono completionTailEmbedding := by
  intro first second hlt
  exact Nat.add_lt_add_right hlt 1

namespace FinFourUniformEscapePacket

variable {parent : FinFourSourcePreservingCofinalSingletonPacket entrance}

/-- Delete the first retained row, changing no source object or fixed label. -/
def drop (packet : FinFourUniformEscapePacket parent) :
    FinFourUniformEscapePacket parent where
  stream := packet.stream.reindex completionTailEmbedding
    completionTailEmbedding_strictMono
  floor := packet.floor
  floor_pos := packet.floor_pos
  excess_floor := fun rank ↦ packet.excess_floor (rank + 1)

/-- Row `rank` of `drop` is literally row `rank + 1` of its parent packet. -/
theorem drop_row (packet : FinFourUniformEscapePacket parent) (rank : ℕ) :
    packet.drop.stream.row rank = packet.stream.row (rank + 1) := rfl

/-- The dropped frame is literally the next parent frame. -/
theorem drop_frame (packet : FinFourUniformEscapePacket parent) (rank : ℕ) :
    packet.drop.stream.frame rank = packet.stream.frame (rank + 1) := rfl

/-- Dropping changes no stabilized label. -/
theorem drop_fixedLabel (packet : FinFourUniformEscapePacket parent) :
    packet.drop.stream.fixedLabel = packet.stream.fixedLabel := rfl

/-- The deterministic iterated self-shift. -/
def iterateDrop (packet : FinFourUniformEscapePacket parent) :
    ℕ → FinFourUniformEscapePacket parent
  | 0 => packet
  | rank + 1 => (iterateDrop packet rank).drop

/-- The iterated self-shift starts at the supplied packet. -/
theorem iterateDrop_zero (packet : FinFourUniformEscapePacket parent) :
    packet.iterateDrop 0 = packet := rfl

/-- Every later packet is the literal drop of its predecessor. -/
theorem iterateDrop_succ
    (packet : FinFourUniformEscapePacket parent) (rank : ℕ) :
    packet.iterateDrop (rank + 1) = (packet.iterateDrop rank).drop := rfl

end FinFourUniformEscapePacket

namespace FinFourMinimumReturnPacket

variable {parent : FinFourSourcePreservingCofinalSingletonPacket entrance}

/-- Delete the first retained row, preserving the minimum-return limit. -/
def drop (packet : FinFourMinimumReturnPacket parent) :
    FinFourMinimumReturnPacket parent where
  stream := packet.stream.reindex completionTailEmbedding
    completionTailEmbedding_strictMono
  excess_tendsto_zero := by
    exact packet.excess_tendsto_zero.comp
      completionTailEmbedding_strictMono.tendsto_atTop

/-- Row `rank` of `drop` is literally row `rank + 1` of its parent packet. -/
theorem drop_row (packet : FinFourMinimumReturnPacket parent) (rank : ℕ) :
    packet.drop.stream.row rank = packet.stream.row (rank + 1) := rfl

/-- The dropped frame is literally the next parent frame. -/
theorem drop_frame (packet : FinFourMinimumReturnPacket parent) (rank : ℕ) :
    packet.drop.stream.frame rank = packet.stream.frame (rank + 1) := rfl

/-- Dropping changes no stabilized label. -/
theorem drop_fixedLabel (packet : FinFourMinimumReturnPacket parent) :
    packet.drop.stream.fixedLabel = packet.stream.fixedLabel := rfl

/-- The deterministic iterated self-shift. -/
def iterateDrop (packet : FinFourMinimumReturnPacket parent) :
    ℕ → FinFourMinimumReturnPacket parent
  | 0 => packet
  | rank + 1 => (iterateDrop packet rank).drop

/-- The iterated self-shift starts at the supplied packet. -/
theorem iterateDrop_zero (packet : FinFourMinimumReturnPacket parent) :
    packet.iterateDrop 0 = packet := rfl

/-- Every later packet is the literal drop of its predecessor. -/
theorem iterateDrop_succ
    (packet : FinFourMinimumReturnPacket parent) (rank : ℕ) :
    packet.iterateDrop (rank + 1) = (packet.iterateDrop rank).drop := rfl

end FinFourMinimumReturnPacket

/-! ## Literal terminal-mode trajectories -/

/-- A literal infinite uniform-escape self-shift trajectory. -/
structure FinFourUniformEscapeTrajectory
    (parent : FinFourSourcePreservingCofinalSingletonPacket entrance) where
  initial : FinFourUniformEscapePacket parent
  packet : ℕ → FinFourUniformEscapePacket parent
  packet_zero : packet 0 = initial
  packet_succ : ∀ rank, packet (rank + 1) = (packet rank).drop

/-- A literal infinite minimum-return self-shift trajectory. -/
structure FinFourMinimumReturnTrajectory
    (parent : FinFourSourcePreservingCofinalSingletonPacket entrance) where
  initial : FinFourMinimumReturnPacket parent
  packet : ℕ → FinFourMinimumReturnPacket parent
  packet_zero : packet 0 = initial
  packet_succ : ∀ rank, packet (rank + 1) = (packet rank).drop

namespace FinFourUniformEscapePacket

variable {parent : FinFourSourcePreservingCofinalSingletonPacket entrance}

/-- The canonical literal trajectory generated by repeated `drop`. -/
def trajectory (packet : FinFourUniformEscapePacket parent) :
    FinFourUniformEscapeTrajectory parent where
  initial := packet
  packet := packet.iterateDrop
  packet_zero := packet.iterateDrop_zero
  packet_succ := packet.iterateDrop_succ

end FinFourUniformEscapePacket

namespace FinFourMinimumReturnPacket

variable {parent : FinFourSourcePreservingCofinalSingletonPacket entrance}

/-- The canonical literal trajectory generated by repeated `drop`. -/
def trajectory (packet : FinFourMinimumReturnPacket parent) :
    FinFourMinimumReturnTrajectory parent where
  initial := packet
  packet := packet.iterateDrop
  packet_zero := packet.iterateDrop_zero
  packet_succ := packet.iterateDrop_succ

end FinFourMinimumReturnPacket

/-! ## Declared completion graph -/

/-- The three regular modes of the source-preserving atlas. -/
inductive FinFourCompletionMode
  | cofinalSingleton
  | uniformEscape
  | minimumReturn
  deriving DecidableEq

instance : Fintype FinFourCompletionMode :=
  Fintype.ofList [.cofinalSingleton, .uniformEscape, .minimumReturn] (by
    intro mode
    cases mode <;> simp)

namespace FinFourCompletionMode

/-- The exact regular-edge table of the declared atlas. -/
def RegularEdge : FinFourCompletionMode → FinFourCompletionMode → Prop
  | .cofinalSingleton, .uniformEscape => True
  | .cofinalSingleton, .minimumReturn => True
  | .uniformEscape, .uniformEscape => True
  | .minimumReturn, .minimumReturn => True
  | _, _ => False

/-- The atlas has no rank-exit transition. -/
def RankExit (_source _target : FinFourCompletionMode) : Prop := False

/-- Explicit reachability table used to audit the graph closure. -/
def ExplicitReachable : FinFourCompletionMode → FinFourCompletionMode → Prop
  | .cofinalSingleton, _ => True
  | .uniformEscape, .uniformEscape => True
  | .minimumReturn, .minimumReturn => True
  | _, _ => False

/-- Actual reflexive--transitive reachability of the declared regular edge. -/
def Reachable : FinFourCompletionMode → FinFourCompletionMode → Prop :=
  Relation.ReflTransGen RegularEdge

/-- The displayed truth table is exactly the reflexive--transitive closure of
the regular-edge relation. -/
theorem reachable_iff_explicit
    (first second : FinFourCompletionMode) :
    Reachable first second ↔ ExplicitReachable first second := by
  constructor
  · intro hreach
    induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl =>
        cases second <;> simp [ExplicitReachable]
    | @head first middle hedge _ ih =>
        cases first <;> cases middle <;> cases second <;>
          simp [RegularEdge, ExplicitReachable] at hedge ih ⊢
  · intro hexplicit
    cases first <;> cases second
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simp [RegularEdge])
    · exact Relation.ReflTransGen.single (by simp [RegularEdge])
    · simp [ExplicitReachable] at hexplicit
    · exact Relation.ReflTransGen.refl
    · simp [ExplicitReachable] at hexplicit
    · simp [ExplicitReachable] at hexplicit
    · simp [ExplicitReachable] at hexplicit
    · exact Relation.ReflTransGen.refl

/-- Mutual reachability is the declared SCC equivalence. -/
def SameComponent (first second : FinFourCompletionMode) : Prop :=
  Reachable first second ∧ Reachable second first

/-- Every strongly connected component is a singleton. -/
theorem sameComponent_iff_eq (first second : FinFourCompletionMode) :
    SameComponent first second ↔ first = second := by
  rw [SameComponent, reachable_iff_explicit, reachable_iff_explicit]
  cases first <;> cases second <;> simp [ExplicitReachable]

/-- A mode is terminal when every one-step target can return to it. -/
def IsTerminal (mode : FinFourCompletionMode) : Prop :=
  ∀ target, RegularEdge mode target → Reachable target mode

/-- The two exact-tail modes, and only those modes, are terminal SCCs. -/
theorem isTerminal_iff (mode : FinFourCompletionMode) :
    IsTerminal mode ↔ mode = .uniformEscape ∨ mode = .minimumReturn := by
  cases mode with
  | cofinalSingleton =>
      constructor
      · intro hterminal
        have hreturn := hterminal .uniformEscape (by simp [RegularEdge])
        rw [reachable_iff_explicit] at hreturn
        simp [ExplicitReachable] at hreturn
      · simp
  | uniformEscape =>
      constructor
      · exact fun _ ↦ Or.inl rfl
      · intro _ target hedge
        cases target <;> simp [RegularEdge] at hedge
        exact Relation.ReflTransGen.refl
  | minimumReturn =>
      constructor
      · exact fun _ ↦ Or.inr rfl
      · intro _ target hedge
        cases target <;> simp [RegularEdge] at hedge
        exact Relation.ReflTransGen.refl

/-- Literal enumeration of all nine possible regular mode pairs. -/
theorem regularEdge_iff (first second : FinFourCompletionMode) :
    RegularEdge first second ↔
      (first = .cofinalSingleton ∧ second = .uniformEscape) ∨
      (first = .cofinalSingleton ∧ second = .minimumReturn) ∨
      (first = .uniformEscape ∧ second = .uniformEscape) ∨
      (first = .minimumReturn ∧ second = .minimumReturn) := by
  cases first <;> cases second <;> simp [RegularEdge]

end FinFourCompletionMode

/-! ## Reward-level coverage and realizability -/

/-- The actual terminal predicate of the completion atlas. -/
def FinFourCompletionTerminal
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)) : Prop :=
  ∃ payoff : Payoff (Fin 4),
    (quittingGame reward).IsUniformEquilibriumPayoff none payoff

/-- The source-preserving branch outcome, dependently indexed by the exact
monodromy-free residual from which its parent stream was constructed. -/
inductive FinFourSourcePreservingCompletionOutcome
    {reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)}
    {bound : ℝ}
    (residual : FinFourProducerResidualWithoutMonodromy reward bound) : Type
  | uniformEscape
      {source : FinFourMinimumAtomProducer reward bound}
      {entrance : FinFourSourcePreservingSingletonEntrance source}
      (parent : FinFourSourcePreservingCofinalSingletonPacket entrance)
      (residual_eq : parent.residual = residual)
      (packet : FinFourUniformEscapePacket parent)
  | minimumReturn
      {source : FinFourMinimumAtomProducer reward bound}
      {entrance : FinFourSourcePreservingSingletonEntrance source}
      (parent : FinFourSourcePreservingCofinalSingletonPacket entrance)
      (residual_eq : parent.residual = residual)
      (packet : FinFourMinimumReturnPacket parent)

/-- The strongest reward-level coverage theorem: its second arm retains the
literal entrance residual as a dependent index. -/
theorem uniformPayoff_or_sourcePreservingCompletionOutcome
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    {bound : ℝ} (hreward : ∀ terminal who, |reward terminal who| ≤ bound) :
    FinFourCompletionTerminal reward ∨
      ∃ residual : FinFourProducerResidualWithoutMonodromy reward bound,
        Nonempty (FinFourSourcePreservingCompletionOutcome residual) := by
  rcases uniformPayoff_or_exists_sourcePreservingCofinalSingletonPacket
      reward hreward with hterminal | hpacket
  · exact Or.inl hterminal
  · obtain ⟨residual, source, entrance, parent, hresidual⟩ := hpacket
    rcases parent.nonempty_uniformEscape_or_minimumReturn with
        hescape | hreturn
    · obtain ⟨packet⟩ := hescape
      exact Or.inr ⟨residual,
        ⟨FinFourSourcePreservingCompletionOutcome.uniformEscape
          parent hresidual packet⟩⟩
    · obtain ⟨packet⟩ := hreturn
      exact Or.inr ⟨residual,
        ⟨FinFourSourcePreservingCompletionOutcome.minimumReturn
          parent hresidual packet⟩⟩

/-- Existence of one source-attached uniform-escape trajectory, retaining its
exact entrance residual and every literal self-shift. -/
def FinFourUniformEscapeRealizable
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)) : Prop :=
  ∃ (bound : ℝ)
      (residual : FinFourProducerResidualWithoutMonodromy reward bound)
      (source : FinFourMinimumAtomProducer reward bound)
      (entrance : FinFourSourcePreservingSingletonEntrance source)
      (parent : FinFourSourcePreservingCofinalSingletonPacket entrance),
    parent.residual = residual ∧
      Nonempty (FinFourUniformEscapeTrajectory parent)

/-- Existence of one source-attached minimum-return trajectory, retaining its
exact entrance residual and every literal self-shift. -/
def FinFourMinimumReturnRealizable
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)) : Prop :=
  ∃ (bound : ℝ)
      (residual : FinFourProducerResidualWithoutMonodromy reward bound)
      (source : FinFourMinimumAtomProducer reward bound)
      (entrance : FinFourSourcePreservingSingletonEntrance source)
      (parent : FinFourSourcePreservingCofinalSingletonPacket entrance),
    parent.residual = residual ∧
      Nonempty (FinFourMinimumReturnTrajectory parent)

/-- Bounded Fin4 rewards either already admit a uniform-equilibrium payoff or
enter one of the two exact-tail terminal components on the same source and
entrance produced by the monodromy-free atlas. -/
theorem uniformPayoff_or_sourcePreservingUniformEscape_or_minimumReturn
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    {bound : ℝ} (hreward : ∀ terminal who, |reward terminal who| ≤ bound) :
    FinFourCompletionTerminal reward ∨
      FinFourUniformEscapeRealizable reward ∨
        FinFourMinimumReturnRealizable reward := by
  rcases uniformPayoff_or_sourcePreservingCompletionOutcome reward hreward with
      hterminal | houtcome
  · exact Or.inl hterminal
  · obtain ⟨residual, ⟨outcome⟩⟩ := houtcome
    cases outcome with
    | @uniformEscape source entrance parent hresidual packet =>
        exact Or.inr (Or.inl ⟨bound, residual, source, entrance, parent,
          hresidual, ⟨packet.trajectory⟩⟩)
    | @minimumReturn source entrance parent hresidual packet =>
        exact Or.inr (Or.inr ⟨bound, residual, source, entrance, parent,
          hresidual, ⟨packet.trajectory⟩⟩)

/-- Counterexample-facing form: without a terminal payoff, the same exhaustive
construction reaches one of the two structural capstones. -/
theorem sourcePreservingUniformEscape_or_minimumReturn_of_no_uniformPayoff
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    {bound : ℝ} (hreward : ∀ terminal who, |reward terminal who| ≤ bound)
    (hno : ¬ FinFourCompletionTerminal reward) :
    FinFourUniformEscapeRealizable reward ∨
      FinFourMinimumReturnRealizable reward := by
  exact (uniformPayoff_or_sourcePreservingUniformEscape_or_minimumReturn
    reward hreward).resolve_left hno

/-- The still-open semantic consumer for the uniform-escape terminal mode. -/
def FinFourUniformEscapeCapstone : Prop :=
  ∀ (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)),
    FinFourUniformEscapeRealizable reward → FinFourCompletionTerminal reward

/-- The still-open semantic consumer for the minimum-return terminal mode. -/
def FinFourMinimumReturnCapstone : Prop :=
  ∀ (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)),
    FinFourMinimumReturnRealizable reward → FinFourCompletionTerminal reward

/-- If both explicitly open capstones are supplied, the bounded Fin4 theorem
follows.  This is conditional and does not prove either premise. -/
theorem finFourCompletion_of_capstones
    (hescape : FinFourUniformEscapeCapstone)
    (hreturn : FinFourMinimumReturnCapstone)
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    {bound : ℝ} (hreward : ∀ terminal who, |reward terminal who| ≤ bound) :
    FinFourCompletionTerminal reward := by
  rcases uniformPayoff_or_sourcePreservingUniformEscape_or_minimumReturn
      reward hreward with hterminal | hescapeOrReturn
  · exact hterminal
  · rcases hescapeOrReturn with hpacket | hpacket
    · exact hescape reward hpacket
    · exact hreturn reward hpacket

end GameTheory
