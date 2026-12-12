import UniformEquilibrium.Quitting.Classification.AbnormalPlayers
import UniformEquilibrium.Quitting.Root.BoundedEndpoint
import Mathlib.Analysis.Convex.Basic

/-! # Restricted continuation payoffs for finite quitting games -/

noncomputable section

namespace GameTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι) (B : ℝ)

/-- Only abnormal players have a punishment floor on continuation payoffs. -/
def quittingRestrictedBox : Set (Payoff ι) :=
  {v | (∀ i, |v i| ≤ B) ∧
    ∀ i, IsQuittingAbnormalPlayer reward i → quittingPunishmentValue reward i ≤ v i}

/-- Descent by the absorption probability for every exact Nash root on the restricted box. -/
def IsQuittingRestrictedExactRootPotential (H : Payoff ι → ℝ) : Prop :=
  ∀ v, v ∈ quittingRestrictedBox reward B → ∀ root,
    IsεQuittingRootNash reward v 0 root →
      H (quittingRootSuccessorPayoff reward v root) + quittingRootAbsorptionMass root ≤ H v

open Classical in
theorem quittingRestrictedBox_eq_Icc :
    quittingRestrictedBox reward B =
      Set.Icc (fun i => if IsQuittingAbnormalPlayer reward i then
        max (-B) (quittingPunishmentValue reward i) else -B) (fun _ => B) := by
  ext v
  change ((∀ i, |v i| ≤ B) ∧ _) ↔ (_ ≤ v ∧ v ≤ _)
  constructor
  · rintro ⟨hv, hf⟩
    refine ⟨fun i => ?_, fun i => (abs_le.mp (hv i)).2⟩
    dsimp
    split
    · exact max_le (abs_le.mp (hv i)).1 (hf i ‹_›)
    · exact (abs_le.mp (hv i)).1
  · rintro ⟨hl, hu⟩
    have h (i : ι) := hl i
    constructor
    · intro i
      specialize h i
      dsimp at h
      split at h
      · exact abs_le.mpr ⟨(le_max_left _ _).trans h, hu i⟩
      · exact abs_le.mpr ⟨h, hu i⟩
    · intro i hi
      specialize h i
      dsimp at h
      rw [ite_eq_left hi] at h
      exact (le_max_right _ _).trans h

theorem isCompact_quittingRestrictedBox : IsCompact (quittingRestrictedBox reward B) := by
  rw [quittingRestrictedBox_eq_Icc]
  exact isCompact_Icc

theorem convex_quittingRestrictedBox : Convex ℝ (quittingRestrictedBox reward B) := by
  rw [quittingRestrictedBox_eq_Icc]
  exact convex_Icc _ _

end GameTheory
