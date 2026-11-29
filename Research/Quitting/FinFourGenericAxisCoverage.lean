/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import Research.Quitting.FinFourPositiveAxisDegree

/-! # Positive-index triple coverage of the coordinate axes -/

noncomputable section

namespace GameTheory.FinFourPositiveAxisDegree

open Math.LinearProgramming Matrix

variable {matrix : Matrix Player Player ℝ}

private theorem cramer_axis_ne_zero (pivot coordinate : Player)
    (adjugateNonzero : ∀ i j, matrix.adjugate i j ≠ 0) :
    matrix.cramer (axis pivot) coordinate ≠ 0 := by
  rw [Matrix.cramer_eq_adjugate_mulVec]
  simpa only [axis, Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
    using adjugateNonzero coordinate pivot

private theorem proper_axis_regular_of_generic
    (adjugateNonzero : ∀ i j, matrix.adjugate i j ≠ 0)
    {pivot omitted : Player} {point : Player → ℝ}
    (root : IsStandardLCPSolution matrix (-axis pivot) point)
    (support : ∀ i, 0 < point i ↔ i ≠ omitted) :
    0 < lcpResidual matrix (-axis pivot) point omitted ∧
      (principalTriple matrix omitted).det ≠ 0 := by
  have balance := proper_axis_root_cramer_balance matrix root support
  have nonzero : lcpResidual matrix (-axis pivot) point omitted *
      (principalTriple matrix omitted).det ≠ 0 := by
    intro zero
    rw [zero, add_zero] at balance
    exact cramer_axis_ne_zero pivot omitted adjugateNonzero balance
  have slackNonzero : lcpResidual matrix (-axis pivot) point omitted ≠ 0 :=
    fun zero => nonzero (by simp [zero])
  have tripleNonzero : (principalTriple matrix omitted).det ≠ 0 :=
    fun zero => nonzero (by simp [zero])
  exact ⟨lt_of_le_of_ne (root.residual_nonneg omitted) slackNonzero.symm, tripleNonzero⟩

/-- A positive-index triple root at a literal coordinate axis with positive
outside slack. The displayed weight is a full ambient LCP root. -/
structure PositiveTripleAxisRoot (M : Matrix Player Player ℝ) (pivot omitted : Player) where
  point : Player → ℝ
  support : ∀ i, 0 < point i ↔ i ≠ omitted
  solution : IsStandardLCPSolution M (-axis pivot) point
  positive_det : 0 < (principalTriple M omitted).det
  positive_slack : 0 < lcpResidual M (-axis pivot) point omitted

namespace PositiveTripleAxisRoot

variable {pivot omitted : Player} (root : PositiveTripleAxisRoot matrix pivot omitted)

include root in
theorem pivot_ne_of_r0 (r0 : IsR0Matrix matrix) : pivot ≠ omitted :=
  (PositiveTripleAxisRoot.support root pivot).mp (axis_root_pivot_pos matrix r0 root.solution)

theorem point_omitted : root.point omitted = 0 :=
  le_antisymm (le_of_not_gt (fun hp => (root.support omitted).mp hp rfl))
    (root.solution.weight_nonneg omitted)

theorem child_action :
    (principalTriple matrix omitted).mulVec (fun i => root.point i) =
      (fun i : {j : Player // j ≠ omitted} => axis pivot i) := by
  have extension : extendTriple omitted (fun i => root.point i) = root.point := by
    funext i
    by_cases unequal : i ≠ omitted
    · simp [extendTriple, unequal]
    · have same : i = omitted := not_ne_iff.mp unequal
      simp [extendTriple, same, root.point_omitted]
  funext i
  rw [← mulVec_extendTriple_at_ne matrix, extension]
  exact mulVec_axis_at_pos matrix root.solution ((root.support i).mpr i.property)

include root in
theorem child_cramer_pos (i : {j : Player // j ≠ omitted}) :
    0 < (principalTriple matrix omitted).cramer (fun j => axis pivot j) i := by
  rw [← root.child_action, cramer_mulVec_eq_det_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_pos root.positive_det ((root.support i).mpr i.property)

theorem outside_action_pos (different : pivot ≠ omitted) :
    0 < matrix.mulVec root.point omitted := by
  have positive := root.positive_slack
  simpa [lcpResidual_eq_add_mulVec, axis, Ne.symm different] using positive

end PositiveTripleAxisRoot

/-- At a literal coordinate axis, any generic degree-one matrix has a
complementary root with positive active determinant. -/
theorem exists_axis_root_active_det_pos_of_generic_r0Degree_one
    (diagonal : ∀ i, matrix i i = 0)
    (offDiagonal : ∀ i j, i ≠ j → matrix i j ≠ 0) (detNonzero : matrix.det ≠ 0)
    (adjugateNonzero : ∀ i j, matrix.adjugate i j ≠ 0)
    (r0 : IsR0Matrix matrix) (degree : r0Degree matrix r0 = 1) (pivot : Player) :
    ∃ x, IsStandardLCPSolution matrix (-axis pivot) x ∧
      0 < (matrix.toSquareBlockProp (fun i => 0 < x i)).det := by
  classical
  have strictComplementarity (x : Player → ℝ)
      (root : IsStandardLCPSolution matrix (-axis pivot) x) (i : Player) (zero : x i = 0) :
      0 < lcpResidual matrix (-axis pivot) x i := by
    rcases axis_root_support matrix diagonal offDiagonal r0 root with full | ⟨omitted, supp⟩
    · exact False.elim ((full i).ne' zero)
    · have same : i = omitted := by
        by_contra different
        exact ((supp i).mpr different).ne' zero
      subst i
      exact (proper_axis_regular_of_generic adjugateNonzero root supp).1
  have activeNonzero (x : Player → ℝ) (root : IsStandardLCPSolution matrix (-axis pivot) x) :
      (matrix.toSquareBlockProp (fun i => 0 < x i)).det ≠ 0 := by
    rcases axis_root_support matrix diagonal offDiagonal r0 root with full | ⟨omitted, supp⟩
    · rw [full_root_active_det matrix full]
      exact detNonzero
    · rw [Matrix.equiv_block_det matrix (fun i => (supp i).symm)]
      exact (proper_axis_regular_of_generic adjugateNonzero root supp).2
  obtain ⟨roots, memRoots, signedSum⟩ := exists_finset_r0Degree_eq_sum_sign_det
    matrix r0 (-axis pivot) strictComplementarity activeNonzero
  have existsPositive : ∃ x ∈ roots, 0 < (matrix.toSquareBlockProp (fun i => 0 < x i)).det := by
    by_contra none
    push Not at none
    have nonpos : (∑ x ∈ roots,
        (SignType.sign (matrix.toSquareBlockProp (fun i => 0 < x i)).det : ℤ)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro x mem
      have negative := lt_of_le_of_ne (none x mem) (activeNonzero x ((memRoots x).mp mem))
      simp [sign_neg negative]
    rw [degree] at signedSum
    linarith
  obtain ⟨x, mem, positive⟩ := existsPositive
  exact ⟨x, (memRoots x).mp mem, positive⟩

/-- Absence of a full positive-index root at one literal coordinate axis
forces a positive-index proper triple with strict outside slack. -/
theorem exists_positiveTripleAxisRoot_of_no_positive_full_axis_at
    (diagonal : ∀ i, matrix i i = 0)
    (offDiagonal : ∀ i j, i ≠ j → matrix i j ≠ 0) (detNonzero : matrix.det ≠ 0)
    (adjugateNonzero : ∀ i j, matrix.adjugate i j ≠ 0)
    (r0 : IsR0Matrix matrix) (degree : r0Degree matrix r0 = 1) (pivot : Player)
    (noFull : ¬ (0 < matrix.det ∧ ∃ x, (∀ i, 0 < x i) ∧ matrix.mulVec x = axis pivot)) :
    ∃ omitted, Nonempty (PositiveTripleAxisRoot matrix pivot omitted) := by
  obtain ⟨x, root, positive⟩ := exists_axis_root_active_det_pos_of_generic_r0Degree_one
    diagonal offDiagonal detNonzero adjugateNonzero r0 degree pivot
  rcases axis_root_support matrix diagonal offDiagonal r0 root with full | ⟨omitted, supp⟩
  · rw [full_root_active_det matrix full] at positive
    exact False.elim (noFull ⟨positive, x, full,
      funext fun i => mulVec_axis_at_pos matrix root (full i)⟩)
  · rw [Matrix.equiv_block_det matrix (fun i => (supp i).symm)] at positive
    exact ⟨omitted, ⟨⟨x, supp, root, positive,
      (proper_axis_regular_of_generic adjugateNonzero root supp).1⟩⟩⟩

/-- A missing positive-index full axis forces positive-index triple coverage
at every literal coordinate axis. -/
theorem exists_positiveTripleAxisRoot_of_no_positive_full_axis
    (diagonal : ∀ i, matrix i i = 0)
    (offDiagonal : ∀ i j, i ≠ j → matrix i j ≠ 0) (detNonzero : matrix.det ≠ 0)
    (adjugateNonzero : ∀ i j, matrix.adjugate i j ≠ 0)
    (r0 : IsR0Matrix matrix) (degree : r0Degree matrix r0 = 1)
    (noFull : ¬ (0 < matrix.det ∧ ∃ pivot x, (∀ i, 0 < x i) ∧
      matrix.mulVec x = axis pivot))
    (pivot : Player) :
    ∃ omitted, Nonempty (PositiveTripleAxisRoot matrix pivot omitted) := by
  apply exists_positiveTripleAxisRoot_of_no_positive_full_axis_at
    diagonal offDiagonal detNonzero adjugateNonzero r0 degree pivot
  rintro ⟨positive, x, full, action⟩
  exact noFull ⟨positive, pivot, x, full, action⟩

end GameTheory.FinFourPositiveAxisDegree
