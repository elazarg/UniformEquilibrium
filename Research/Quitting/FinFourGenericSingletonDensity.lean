/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import MathUE.LinearAlgebra.UniformNonsingularity
import Mathlib.LinearAlgebra.Matrix.Adjugate
import UniformEquilibrium.Quitting.Classification.LCP.QuittingRewardAdapter
import UniformEquilibrium.Quitting.Terminal.TerminalExploitabilityRewardRobustness

/-! # Generic singleton comparisons in four-player quitting games -/

noncomputable section

namespace GameTheory

open QuittingLCPClassification
open Math.LinearAlgebra

/-- Every off-diagonal comparison, the full determinant, and every entry of
the adjugate is nonzero. -/
def IsFinFourGenericSingletonMatrix (A : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  (∀ i j, i ≠ j → A i j ≠ 0) ∧ A.det ≠ 0 ∧ ∀ i j, A.adjugate i j ≠ 0

private abbrev direction : Matrix (Fin 4) (Fin 4) ℝ := offDiagonalOnes (Fin 4)

private theorem direction_adjugate_ne_zero (i j : Fin 4) : direction.adjugate i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [direction, offDiagonalOnes, Matrix.adjugate_fin_succ_eq_det_submatrix,
      Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]

private def interpolation (A : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 4) (Fin 4) (Polynomial ℝ) :=
  fun i j ↦ Polynomial.C (A i j) + Polynomial.X * Polynomial.C (direction i j - A i j)

private theorem interpolation_eval (A : Matrix (Fin 4) (Fin 4) ℝ) (t : ℝ) :
    (Polynomial.evalRingHom t).mapMatrix (interpolation A) = A + t • (direction - A) := by
  ext i j
  simp [RingHom.mapMatrix_apply, interpolation, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply]

private theorem interpolation_eval_one (A : Matrix (Fin 4) (Fin 4) ℝ) :
    (Polynomial.evalRingHom 1).mapMatrix (interpolation A) = direction := by
  rw [interpolation_eval, one_smul]
  abel

/-- Strict comparisons, full nonsingularity, and nonvanishing cofactors can
be obtained simultaneously by arbitrarily small perturbations of a hollow matrix. -/
theorem exists_finFourGenericSingletonMatrix_close
    (A : Matrix (Fin 4) (Fin 4) ℝ) (hdiag : ∀ i, A i i = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : Matrix (Fin 4) (Fin 4) ℝ, (∀ i, B i i = 0) ∧
      IsFinFourGenericSingletonMatrix B ∧ ∀ i j, |B i j - A i j| < δ := by
  classical
  let P := interpolation A
  let p : (Option ({ij : Fin 4 × Fin 4 // ij.1 ≠ ij.2} ⊕ (Fin 4 × Fin 4))) →
      Polynomial ℝ
    | none => P.det
    | some (.inl ij) => P ij.1.1 ij.1.2
    | some (.inr ij) => P.adjugate ij.1 ij.2
  have hp : ∀ k, p k ≠ 0 := by
    intro k h
    have h₁ := congrArg (Polynomial.evalRingHom (1 : ℝ)) h
    rw [map_zero] at h₁
    rcases k with _ | (ij | ij)
    · change (Polynomial.evalRingHom 1) P.det = 0 at h₁
      rw [RingHom.map_det, interpolation_eval_one] at h₁
      exact offDiagonalOnes_det_ne_zero (by decide : 2 ≤ Fintype.card (Fin 4)) h₁
    · change ((Polynomial.evalRingHom 1).mapMatrix P) ij.1.1 ij.1.2 = 0 at h₁
      rw [interpolation_eval_one] at h₁
      simp [direction, offDiagonalOnes, ij.2] at h₁
    · change ((Polynomial.evalRingHom 1).mapMatrix P.adjugate) ij.1 ij.2 = 0 at h₁
      rw [RingHom.map_adjugate, interpolation_eval_one] at h₁
      exact direction_adjugate_ne_zero _ _ h₁
  let C := 1 + ∑ ij : Fin 4 × Fin 4, |direction ij.1 ij.2 - A ij.1 ij.2|
  have hC : 0 < C := by
    dsimp [C]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  obtain ⟨t, ht, hbound, havoid⟩ :=
    exists_pos_lt_forall_polynomial_eval_ne_zero p hp (div_pos hδ hC)
  let B := A + t • (direction - A)
  have heval : (Polynomial.evalRingHom t).mapMatrix P = B := interpolation_eval A t
  refine ⟨B, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    simp [B, hdiag, direction, offDiagonalOnes]
  · intro i j hij
    have h := havoid (some (.inl ⟨(i, j), hij⟩))
    change ((Polynomial.evalRingHom t).mapMatrix P) i j ≠ 0 at h
    rwa [heval] at h
  · have h := havoid none
    change (Polynomial.evalRingHom t) P.det ≠ 0 at h
    rwa [RingHom.map_det, heval] at h
  · intro i j
    have h := havoid (some (.inr (i, j)))
    change ((Polynomial.evalRingHom t).mapMatrix P.adjugate) i j ≠ 0 at h
    rwa [RingHom.map_adjugate, heval] at h
  · intro i j
    have hentry : |direction i j - A i j| ≤ C := by
      dsimp [C]
      exact (Finset.single_le_sum (f := fun ij : Fin 4 × Fin 4 ↦
        |direction ij.1 ij.2 - A ij.1 ij.2|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ (i, j))).trans (le_add_of_nonneg_left zero_le_one)
    simp only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      add_sub_cancel_left, abs_mul, abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left hentry ht.le).trans_lt ((lt_div_iff₀ hC).mp hbound)

private abbrev Terminal := {S : Finset (Fin 4) // S.Nonempty}

private def replaceComparisons (reward : Terminal → Payoff (Fin 4))
    (B : Matrix (Fin 4) (Fin 4) ℝ) : Terminal → Payoff (Fin 4) :=
  fun S i ↦ if S.1.card = 1 then reward S i + ∑ j ∈ S.1,
    (B i j - quittingSingletonMatrix reward i j) else reward S i

/-- Generic singleton comparison matrices occur arbitrarily close to every
reward table, with the own-singleton and nonsingleton rewards unchanged. -/
theorem exists_finFourGenericSingletonReward_close
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ nearby : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4),
      IsFinFourGenericSingletonMatrix (quittingSingletonMatrix nearby) ∧
      (∀ S i, |nearby S i - reward S i| < δ) ∧
      (∀ i, nearby (quittingSingletonTerminal i) i = reward (quittingSingletonTerminal i) i) ∧
      ∀ S i, S.1.card ≠ 1 → nearby S i = reward S i := by
  obtain ⟨B, hdiag, hgeneric, hnear⟩ :=
    exists_finFourGenericSingletonMatrix_close (quittingSingletonMatrix reward)
      (fun i ↦ sub_self (reward (quittingSingletonTerminal i) i)) hδ
  let nearby := replaceComparisons reward B
  have hs (i j : Fin 4) :
      nearby (quittingSingletonTerminal j) i =
        reward (quittingSingletonTerminal j) i + (B i j - quittingSingletonMatrix reward i j) := by
    simp [nearby, replaceComparisons, quittingSingletonTerminal]
  have hown (i : Fin 4) :
      nearby (quittingSingletonTerminal i) i = reward (quittingSingletonTerminal i) i := by
    rw [hs, hdiag]
    simp [quittingSingletonMatrix]
  have hmatrix : quittingSingletonMatrix nearby = B := by
    ext i j
    change nearby (quittingSingletonTerminal j) i - nearby (quittingSingletonTerminal i) i = _
    rw [hs, hown]
    change reward (quittingSingletonTerminal j) i +
      (B i j - (reward (quittingSingletonTerminal j) i -
        reward (quittingSingletonTerminal i) i)) - reward (quittingSingletonTerminal i) i = _
    ring
  have hother (S : Terminal) (i : Fin 4) (hS : S.1.card ≠ 1) :
      nearby S i = reward S i := by
    simp [nearby, replaceComparisons, hS]
  refine ⟨nearby, by simpa only [hmatrix] using hgeneric, ?_, hown, hother⟩
  intro S i
  by_cases hS : S.1.card = 1
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hS
    have hreplace : S = quittingSingletonTerminal j := Subtype.ext hj
    rw [hreplace, hs, add_sub_cancel_left]
    exact hnear i j
  · rw [hother S i hS, sub_self, abs_zero]
    exact hδ

/-- Existence for generic singleton comparisons suffices for all Fin4 reward tables. -/
theorem finFourUniformPayoff_iff_genericSingletonMatrix :
    (∀ reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4),
      ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target) ↔
    ∀ reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4),
      IsFinFourGenericSingletonMatrix (quittingSingletonMatrix reward) →
      ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target := by
  constructor
  · exact fun h reward _ ↦ h reward
  · intro h reward
    apply exists_uniformEquilibriumPayoff_of_arbitrarily_close_reward_tables
    intro δ hδ
    obtain ⟨nearby, hgeneric, hnear, -⟩ := exists_finFourGenericSingletonReward_close reward hδ
    exact ⟨nearby, fun S i ↦ (hnear S i).le, h nearby hgeneric⟩

end GameTheory
