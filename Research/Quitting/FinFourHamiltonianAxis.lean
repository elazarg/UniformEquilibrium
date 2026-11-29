/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import Research.Quitting.FinFourGenericAxisCoverage
import Research.Quitting.FinFourHamiltonianColumnOrbit
import Research.Quitting.FinFourGenericSingletonDensity
import Research.Quitting.FinFourStrictSingletonReduction

/-! # Forced positive axes of the two labeled Hamiltonian patterns -/

noncomputable section

namespace GameTheory.FinFourHamiltonianColumnOrbit

open QuittingLCPClassification FinFourPositiveAxisDegree Math.LinearProgramming Matrix

private abbrev Reward := {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)

structure HamiltonianTable (reward : Reward) where
  coeff : HamiltonianCoefficients
  scale : Fin 4 → ℝ
  scale_pos : ∀ i, 0 < scale i
  matrix_eq : quittingSingletonMatrix reward = Matrix.diagonal scale * coeff.matrix
  a_pos : 0 < coeff.a
  b_pos : 0 < coeff.b
  c_pos : 0 < coeff.c
  d_pos : 0 < coeff.d
  e_pos : 0 < coeff.e
  g_pos : 0 < coeff.g
  h_pos : 0 < coeff.h

namespace HamiltonianTable

variable {reward : Reward} (data : HamiltonianTable reward)

def deltaOne : ℝ := data.coeff.a * data.coeff.d * data.coeff.g - data.coeff.h

def deltaTwo : ℝ := data.coeff.c * data.coeff.d * data.coeff.e - data.coeff.f

private theorem axisEquation {pivot : Fin 4} {x : Fin 4 → ℝ}
    (root : IsStandardLCPSolution (quittingSingletonMatrix reward) (-axis pivot) x)
    {i : Fin 4} (positive : 0 < x i) :
    data.coeff.matrix.mulVec (data.scale pivot • x) i = axis pivot i := by
  have actual := mulVec_axis_at_pos (quittingSingletonMatrix reward) root positive
  rw [data.matrix_eq, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal] at actual
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  by_cases same : i = pivot
  · simpa only [same] using actual
  · have imageZero : data.coeff.matrix.mulVec x i = 0 := by
      rw [show axis pivot i = 0 by simp [axis, same]] at actual
      exact (mul_eq_zero.mp actual).resolve_left (data.scale_pos i).ne'
    simp [imageZero, axis, same]

private theorem axis_pos_of_forced (pivot : Fin 4)
    (generic : IsFinFourGenericSingletonMatrix (quittingSingletonMatrix reward))
    (none : ¬ ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target)
    (forced : ∀ (o : Fin 4) (z : Fin 4 → ℝ), pivot ≠ o → z o = 0 →
      (∀ i, i ≠ o → 0 < z i) →
      (∀ i, i ≠ o → data.coeff.matrix.mulVec z i = axis pivot i) → False) :
    0 < data.coeff.matrix.det ∧ ∀ i, 0 < data.coeff.matrix.adjugate i pivot := by
  obtain ⟨strict, detNonzero, adjugateNonzero⟩ := generic
  obtain ⟨_, r0, degree⟩ := finFourSingletonMatrix_standardQ_r0Degree_of_noUniform reward none
  let M := quittingSingletonMatrix reward
  have diagonal (i : Fin 4) : M i i = 0 := by simp [M, quittingSingletonMatrix]
  obtain ⟨x, root, activeDet⟩ := exists_axis_root_active_det_pos_of_generic_r0Degree_one
    diagonal strict detNonzero adjugateNonzero r0 degree pivot
  let z := data.scale pivot • x
  have full : ∀ i, 0 < x i := by
    rcases axis_root_support M diagonal strict r0 root with full | ⟨o, support⟩
    · exact full
    · have different : pivot ≠ o :=
        (support pivot).mp (axis_root_pivot_pos M r0 root)
      have omitted : x o = 0 := by
        apply le_antisymm _ (root.weight_nonneg o)
        exact le_of_not_gt (fun pos => (support o).mp pos rfl)
      exact False.elim (forced o z different (by simp [z, omitted])
        (fun i hi => mul_pos (data.scale_pos pivot) ((support i).mpr hi))
        (fun i hi => data.axisEquation root ((support i).mpr hi)))
  have detM : 0 < M.det := by rwa [full_root_active_det M full] at activeDet
  have det : 0 < data.coeff.matrix.det := by
    change 0 < (quittingSingletonMatrix reward).det at detM
    rw [data.matrix_eq, Matrix.det_mul, Matrix.det_diagonal] at detM
    exact pos_of_mul_pos_right detM
      (Finset.prod_nonneg (fun i _ => (data.scale_pos i).le))
  have action : data.coeff.matrix.mulVec z = axis pivot :=
    funext fun i => data.axisEquation root (full i)
  have cramer := cramer_mulVec_eq_det_smul data.coeff.matrix z
  rw [action, Matrix.cramer_eq_adjugate_mulVec] at cramer
  refine ⟨det, fun i => ?_⟩
  have eq := congrFun cramer i
  simp only [axis, Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
    Pi.smul_apply, smul_eq_mul] at eq
  rw [eq]
  exact mul_pos det (mul_pos (data.scale_pos pivot) (full i))

private theorem forced_at_one (badOne : data.deltaOne < 0)
    (o : Fin 4) (z : Fin 4 → ℝ) (different : (1 : Fin 4) ≠ o) (omitted : z o = 0)
    (positive : ∀ i, i ≠ o → 0 < z i)
    (image : ∀ i, i ≠ o → data.coeff.matrix.mulVec z i = axis 1 i) :
    False := by
  fin_cases o
  · change z 0 = 0 at omitted
    have row := image 3 (by decide)
    norm_num [HamiltonianCoefficients.matrix, hamiltonianMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, axis, omitted] at row
    have weighted := mul_pos data.h_pos (positive 1 (by decide))
    linarith only [row, weighted, positive 2 (by decide)]
  · exact different rfl
  · change z 2 = 0 at omitted
    have row0 := image 0 (by decide)
    have row1 := image 1 (by decide)
    have row3 := image 3 (by decide)
    norm_num [HamiltonianCoefficients.matrix, hamiltonianMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, axis, omitted] at row0 row1 row3
    have relation : data.deltaOne * z 1 = data.coeff.d := by
      unfold deltaOne
      linear_combination data.coeff.d * row1 + row3 + data.coeff.d * data.coeff.g * row0
    have sign := mul_neg_of_neg_of_pos badOne (positive 1 (by decide))
    rw [relation] at sign
    exact data.d_pos.not_gt sign
  · change z 3 = 0 at omitted
    have row := image 0 (by decide)
    norm_num [HamiltonianCoefficients.matrix, hamiltonianMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, axis, omitted] at row
    have term1 := mul_pos data.a_pos (positive 1 (by decide))
    have term2 := mul_pos data.e_pos (positive 2 (by decide))
    linarith only [row, term1, term2]

private theorem forced_at_two (fPositive : 0 < data.coeff.f) (badTwo : data.deltaTwo < 0)
    (o : Fin 4) (z : Fin 4 → ℝ) (different : (2 : Fin 4) ≠ o) (omitted : z o = 0)
    (positive : ∀ i, i ≠ o → 0 < z i)
    (image : ∀ i, i ≠ o → data.coeff.matrix.mulVec z i = axis 2 i) :
    False := by
  fin_cases o
  · change z 0 = 0 at omitted
    have row := image 3 (by decide)
    norm_num [HamiltonianCoefficients.matrix, hamiltonianMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, axis, omitted] at row
    have weighted := mul_pos data.h_pos (positive 1 (by decide))
    linarith only [row, weighted, positive 2 (by decide)]
  · change z 1 = 0 at omitted
    have row0 := image 0 (by decide)
    have row2 := image 2 (by decide)
    have row3 := image 3 (by decide)
    norm_num [HamiltonianCoefficients.matrix, hamiltonianMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, axis, omitted] at row0 row2 row3
    have relation : data.deltaTwo * z 2 = data.coeff.d := by
      unfold deltaTwo
      linear_combination data.coeff.d * row2 + data.coeff.f * row3 +
        data.coeff.d * data.coeff.c * row0
    have sign := mul_neg_of_neg_of_pos badTwo (positive 2 (by decide))
    rw [relation] at sign
    exact data.d_pos.not_gt sign
  · exact different rfl
  · change z 3 = 0 at omitted
    have row := image 2 (by decide)
    norm_num [HamiltonianCoefficients.matrix, hamiltonianMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, axis, omitted] at row
    have term1 := mul_pos fPositive (positive 0 (by decide))
    linarith only [row, term1, positive 1 (by decide)]

theorem adjugate_one_eq :
    data.coeff.matrix.adjugate 0 1 = 1 - data.coeff.lowerRight ∧
    data.coeff.matrix.adjugate 1 1 = data.deltaTwo ∧
    data.coeff.matrix.adjugate 2 1 = data.coeff.d + data.coeff.h * data.coeff.f -
      data.coeff.a * data.coeff.c * data.coeff.d ∧
    data.coeff.matrix.adjugate 3 1 = data.coeff.e * (data.coeff.d + data.coeff.h * data.coeff.f) -
      data.coeff.a * data.coeff.f := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three,
      Matrix.submatrix_apply, HamiltonianCoefficients.matrix, hamiltonianMatrix,
      Fin.succAbove, HamiltonianCoefficients.lowerRight, deltaTwo] <;> ring

theorem adjugate_two_eq :
    data.coeff.matrix.adjugate 0 2 = data.coeff.upperRight ∧
    data.coeff.matrix.adjugate 1 2 =
      1 - data.coeff.d * (data.coeff.b + data.coeff.g * data.coeff.e) ∧
    data.coeff.matrix.adjugate 2 2 = data.deltaOne := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three,
      Matrix.submatrix_apply, HamiltonianCoefficients.matrix, hamiltonianMatrix,
      Fin.succAbove, HamiltonianCoefficients.upperRight, deltaOne] <;> ring

theorem positive_axis_one_of_bad_deltaOne
    (generic : IsFinFourGenericSingletonMatrix (quittingSingletonMatrix reward))
    (none : ¬ ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target)
    (badOne : data.deltaOne < 0) :
    0 < data.coeff.matrix.det ∧ 0 < data.deltaTwo ∧ data.coeff.lowerRight < 1 ∧
      data.coeff.a * data.coeff.c * data.coeff.d < data.coeff.d + data.coeff.h * data.coeff.f ∧
      0 < data.coeff.lowerLeft := by
  obtain ⟨det, adj⟩ := data.axis_pos_of_forced 1 generic none (data.forced_at_one badOne)
  obtain ⟨c0, c1, c2, c3⟩ := data.adjugate_one_eq
  refine ⟨det, c1 ▸ adj 1, sub_pos.mp (c0 ▸ adj 0), sub_pos.mp (c2 ▸ adj 2), ?_⟩
  exact mul_pos data.c_pos (c3 ▸ adj 3)

theorem positive_axis_two_of_bad_deltaTwo
    (generic : IsFinFourGenericSingletonMatrix (quittingSingletonMatrix reward))
    (none : ¬ ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target)
    (fPositive : 0 < data.coeff.f) (badTwo : data.deltaTwo < 0) :
    0 < data.coeff.matrix.det ∧ 0 < data.deltaOne ∧ 0 < data.coeff.upperRight ∧
      data.coeff.d * (data.coeff.b + data.coeff.g * data.coeff.e) < 1 := by
  obtain ⟨det, adj⟩ := data.axis_pos_of_forced 2 generic none
    (data.forced_at_two fPositive badTwo)
  obtain ⟨c0, c1, c2⟩ := data.adjugate_two_eq
  exact ⟨det, c2 ▸ adj 2, c0 ▸ adj 0, sub_pos.mp (c1 ▸ adj 1)⟩

end HamiltonianTable
end GameTheory.FinFourHamiltonianColumnOrbit
