/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import Research.Quitting.FinFourExceptionalSingletonOrbit
import Research.Quitting.FinFourHamiltonianLabelNormalization
import Research.Quitting.FinFourHamiltonianTriple
import Research.Quitting.FinFourNegativeChordCycle

/-! # Reduction of the original Fin4 question to the strict singleton census -/

noncomputable section

namespace GameTheory

open QuittingLCPClassification FinFourSingletonSignCensus FinFourPositiveAxisDegree
open FinFourNonnegativeReciprocalPattern FinFourHamiltonianColumnOrbit

private abbrev Reward := {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)

/-- A generic Fin4 counterexample must have one of the 21 canonical strict
singleton sign patterns. All four sign screens consume actual reward tables. -/
theorem finFourSingletonSign_mem_strictClasses_of_generic_noUniform (reward : Reward)
    (generic : IsFinFourGenericSingletonMatrix (quittingSingletonMatrix reward))
    (none : ¬ ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target) :
    canonicalCode (finFourSingletonSignPattern reward) ∈ strictClasses := by
  have hpair := exists_reciprocal_negative_of_generic_noUniform_of_hamiltonian reward generic none
    (fun r g h => (HamiltonianTable.of_ordered_signs r g.1 h).exists_uniformPayoff_of_generic g)
  have encoded : ∃ i j, i ≠ j ∧ finFourSingletonSignPattern reward i j = false ∧
      finFourSingletonSignPattern reward j i = false := by
    obtain ⟨i, j, hij, hji⟩ := hpair
    have ne : i ≠ j := by
      intro eq
      subst j
      simp [quittingSingletonMatrix] at hij
    exact ⟨i, j, ne, by simp [finFourSingletonSignPattern, hij.not_gt],
      by simp [finFourSingletonSignPattern, hji.not_gt]⟩
  obtain ⟨pos, pivot, x, xp, image⟩ :=
    det_pos_and_exists_positive_axis_of_generic_noUniform reward generic encoded none
  have hcycle :=
    FinFourNegativeChordCycle.excludesNegativeChordCycle_of_det_pos_noUniform
      reward generic.1 pos none
  have exceptional : canonicalCode (finFourSingletonSignPattern reward) ≠ exceptionalCode := by
    intro code
    exact none (FinFourExceptionalSingletonOrbit.exists_uniformPayoff_of_exceptionalCode
      reward generic.1 code pos pivot x xp image)
  exact finFourSingletonSign_mem_strictClasses_of_noUniform_of_positive_axis
    reward generic.1 none hpair hcycle pos pivot x xp image exceptional

/-- Solving all reward completions in the 21 strict sign classes suffices
for all four-player quitting games, including ties and singular matrices. -/
theorem finFourUniformPayoff_iff_strictClasses :
    (∀ reward : Reward, ∃ target,
      (quittingGame reward).IsUniformEquilibriumPayoff none target) ↔
    ∀ reward : Reward, (∀ i j, i ≠ j → quittingSingletonMatrix reward i j ≠ 0) →
      canonicalCode (finFourSingletonSignPattern reward) ∈ strictClasses →
      ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target := by
  constructor
  · exact fun all reward _ _ => all reward
  · intro restricted
    apply finFourUniformPayoff_iff_genericSingletonMatrix.mpr
    intro reward generic
    by_contra none
    exact none (restricted reward generic.1
      (finFourSingletonSign_mem_strictClasses_of_generic_noUniform reward generic none))

end GameTheory
