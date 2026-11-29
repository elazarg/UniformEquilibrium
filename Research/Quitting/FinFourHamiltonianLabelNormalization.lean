/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import Research.Quitting.FinFourHamiltonianAxis
import Research.Quitting.FinFourNonnegativeReciprocalPattern

/-! # Literal row normalization of the two forward Hamiltonian patterns -/

noncomputable section

namespace GameTheory.FinFourHamiltonianColumnOrbit

open FinFourNonnegativeReciprocalPattern FinFourSingletonSignCensus
open QuittingLCPClassification

private abbrev Reward := {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)

/-- Either literal forward sign table supplies all row scales and all cycle
coefficients from the original payoffs. -/
def HamiltonianTable.of_ordered_signs (reward : Reward)
    (strict : ∀ i j, i ≠ j → quittingSingletonMatrix reward i j ≠ 0)
    (signs :
      (∀ i j, positive (finFourSingletonSignPattern reward) i j = (chordRows i).val.testBit j.val) ∨
      (∀ i j, positive (finFourSingletonSignPattern reward) i j =
        (tournamentRows i).val.testBit j.val)) : HamiltonianTable reward := by
  let G := quittingSingletonMatrix reward
  have diagonal (i : Fin 4) : G i i = 0 := by simp [G, quittingSingletonMatrix]
  have value (i j : Fin 4) (val : Bool) (hv : (chordRows i).val.testBit j.val = val)
      (hw : (tournamentRows i).val.testBit j.val = val) :
      positive (finFourSingletonSignPattern reward) i j = val := by
    rcases signs with hc | ht
    · exact (hc i j).trans hv
    · exact (ht i j).trans hw
  have pos (i j : Fin 4) (ne : i ≠ j) (hv : (chordRows i).val.testBit j.val = true)
      (hw : (tournamentRows i).val.testBit j.val = true) : 0 < G i j := by
    simpa [positive, ne, finFourSingletonSignPattern, G] using value i j true hv hw
  have neg (i j : Fin 4) (ne : i ≠ j) (hv : (chordRows i).val.testBit j.val = false)
      (hw : (tournamentRows i).val.testBit j.val = false) : G i j < 0 := by
    have nonpositive : G i j ≤ 0 := by
      simpa [positive, ne, finFourSingletonSignPattern, G] using value i j false hv hw
    exact lt_of_le_of_ne nonpositive (strict i j ne)
  let scale : Fin 4 → ℝ := ![-G 0 3, -G 1 0, -G 2 1, -G 3 2]
  have scalePos (i : Fin 4) : 0 < scale i := by
    fin_cases i
    · exact neg_pos.mpr (neg 0 3 (by decide) (by decide) (by decide))
    · exact neg_pos.mpr (neg 1 0 (by decide) (by decide) (by decide))
    · exact neg_pos.mpr (neg 2 1 (by decide) (by decide) (by decide))
    · exact neg_pos.mpr (neg 3 2 (by decide) (by decide) (by decide))
  let p : HamiltonianCoefficients := {
    a := G 0 1 / scale 0
    b := G 1 2 / scale 1
    c := G 2 3 / scale 2
    d := G 3 0 / scale 3
    e := G 0 2 / scale 0
    f := -G 2 0 / scale 2
    g := G 1 3 / scale 1
    h := -G 3 1 / scale 3 }
  refine ⟨p, scale, scalePos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change G = Matrix.diagonal scale * p.matrix
    ext i j
    rw [Matrix.diagonal_mul]
    have h03 := strict 0 3 (by decide)
    have h10 := strict 1 0 (by decide)
    have h21 := strict 2 1 (by decide)
    have h32 := strict 3 2 (by decide)
    fin_cases i <;> fin_cases j <;>
      norm_num [HamiltonianCoefficients.matrix, hamiltonianMatrix, p, diagonal, scale] <;>
      field_simp [show G 0 3 ≠ 0 from h03, show G 1 0 ≠ 0 from h10,
        show G 2 1 ≠ 0 from h21, show G 3 2 ≠ 0 from h32]
  · exact div_pos (pos 0 1 (by decide) (by decide) (by decide)) (scalePos 0)
  · exact div_pos (pos 1 2 (by decide) (by decide) (by decide)) (scalePos 1)
  · exact div_pos (pos 2 3 (by decide) (by decide) (by decide)) (scalePos 2)
  · exact div_pos (pos 3 0 (by decide) (by decide) (by decide)) (scalePos 3)
  · exact div_pos (pos 0 2 (by decide) (by decide) (by decide)) (scalePos 0)
  · exact div_pos (pos 1 3 (by decide) (by decide) (by decide)) (scalePos 1)
  · exact div_pos (neg_pos.mpr (neg 3 1 (by decide) (by decide) (by decide))) (scalePos 3)

end GameTheory.FinFourHamiltonianColumnOrbit
