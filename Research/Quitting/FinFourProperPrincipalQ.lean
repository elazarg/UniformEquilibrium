/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import UniformEquilibrium.Quitting.AbsorptionPath.PunishmentNormalPathStrategicSnell
import UniformEquilibrium.Quitting.Classification.LCP.QuittingRewardAdapter

/-! # Principal complementarity tests on original Fin4 tables -/

noncomputable section

namespace GameTheory.FinFourProperPrincipalQ

open QuittingLCPClassification Math.LinearProgramming

/-- A nonnegative column with zero diagonal gives projective Q on a principal. -/
theorem principal_projectiveQ_of_nonnegative_column (M : Matrix (Fin 4) (Fin 4) ℝ)
    (S : Finset (Fin 4)) {j : Fin 4} (hj : j ∈ S) (diagonal : M j j = 0)
    (nonnegative : ∀ i ∈ S, 0 ≤ M i j) : IsProjectiveQMatrix (principalMatrix M S) := by
  apply (isProjectiveQMatrix_iff_standard_or_homogeneous _).mpr
  right
  exact singletonLCPFeasible_of_diag_eq_zero (⟨j, hj⟩ : {i // i ∈ S}) diagonal
    (fun i => nonnegative i i.property)

/-- Full standard Q and projective Q on every proper nonempty principal
give an original uniform payoff by the ambient Q-bar theorem. -/
theorem exists_uniformPayoff_of_properPrincipalProjectiveQ
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (full : IsStandardQMatrix (quittingSingletonMatrix reward))
    (proper : ∀ S : Finset (Fin 4), S.Nonempty → S ≠ Finset.univ →
      IsProjectiveQMatrix (principalMatrix (quittingSingletonMatrix reward) S)) :
    ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target := by
  have equality : normalizedSoloMatrix reward = quittingSingletonMatrix reward := by
    funext i j
    exact normalized_singletonMatrix_eq_quittingSingletonMatrix reward i j
  apply exists_uniformEquilibriumPayoff_of_projectiveQBar_snell reward
  rw [equality]
  intro S hS
  by_cases whole : S = Finset.univ
  · subst S
    let e : Fin 4 ≃ ↥(Finset.univ : Finset (Fin 4)) :=
      ⟨fun i => ⟨i, Finset.mem_univ i⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
    exact (isProjectiveQMatrix_iff_standard_or_homogeneous _).mpr
      (Or.inl (isStandardQMatrix_reindexMatrix e _ full))
  · exact proper S hS whole

end GameTheory.FinFourProperPrincipalQ
