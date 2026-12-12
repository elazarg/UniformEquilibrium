/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import Research.Quitting.E3Preconditioner

/-! # Supremum-norm bounds for the rational E3 preconditioner -/

noncomputable section

namespace GameTheory.E3PeriodicSupport

open PeriodicSupport

abbrev VectorSpace := Coord active → ℝ
abbrev Operator := VectorSpace →L[ℝ] VectorSpace

def basis (j : Fin 29) : VectorSpace := fun c => if chart j = c then 1 else 0

theorem op_le (A : Operator) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ i, ∑ j, |A (basis j) (chart i)| ≤ M) : ‖A‖ ≤ M := by
  refine A.opNorm_le_bound hM fun x => ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hM (norm_nonneg _))]
  intro c
  obtain ⟨i, rfl⟩ := chart.surjective c
  have hx : A x = ∑ j, x (chart j) • A (basis j) := by
    exact (A.toLinearMap.pi_apply_eq_sum_univ x).trans
      (chart.sum_comp (fun c => x c • A (fun k => if c = k then 1 else 0))).symm
  rw [hx, Finset.sum_apply, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h i) (norm_nonneg x))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x (chart j)) (abs_nonneg _)

def op (A : Fin 29 → Fin 29 → ℤ) : Operator :=
  ContinuousLinearMap.pi fun c => ∑ j, ((A (chart.symm c) j : ℝ) / 4096) •
    (ContinuousLinearMap.proj (chart j) : VectorSpace →L[ℝ] ℝ)

theorem op_apply (A : Fin 29 → Fin 29 → ℤ) (x : VectorSpace) (i : Fin 29) :
    op A x (chart i) = ∑ j, (A i j : ℝ) / 4096 * x (chart j) := by
  simp [op]

theorem op_basis (A : Fin 29 → Fin 29 → ℤ) (j i : Fin 29) :
    op A (basis j) (chart i) = (A i j : ℝ) / 4096 := by
  simp [op_apply, basis]

private theorem sumInt_eq (f : Fin 29 → ℤ) : sumInt f = ∑ i, f i := by
  rw [sumInt, ← List.ofFn_eq_map, List.sum_ofFn]

theorem op_inverse_bound : ‖op inverseData‖ ≤ 35 := by
  refine op_le _ _ (by norm_num) fun i => ?_
  simp only [op_basis, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4096), ← Finset.sum_div]
  rw [div_le_iff₀ (by norm_num)]
  have h := inverse_bound i
  rw [sumInt_eq] at h
  exact_mod_cast h

theorem estimate_entry (i j : Fin 29) :
    (1 - (op inverseData).comp (op linearData) : Operator) (basis j) (chart i) =
      (estimated i j : ℝ) / 4096^2 := by
  simp only [sub_apply, one_apply_eq_self, Pi.sub_apply,
    ContinuousLinearMap.comp_apply, op_apply inverseData, op_basis, estimated, sumInt_eq]
  push_cast
  rw [sub_div, Finset.sum_div]
  congr 1
  · simp [basis, eq_comm]; split <;> norm_num
  · apply Finset.sum_congr rfl
    intros
    ring

theorem op_estimate_bound : ‖(1 - (op inverseData).comp (op linearData) : Operator)‖ ≤
    1 / 10 := by
  refine op_le _ _ (by norm_num) fun i => ?_
  simp only [estimate_entry, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4096^2),
    ← Finset.sum_div]
  have h := estimate_bound i
  rw [sumInt_eq] at h
  rw [div_le_div_iff₀ (by norm_num) (by norm_num), one_mul]
  exact_mod_cast h

end GameTheory.E3PeriodicSupport
