/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import Mathlib.Data.Fintype.Powerset
import Research.Quitting.FinFourHamiltonianAxis
import Research.Quitting.FinFourProperPrincipalQ
import UniformEquilibrium.Quitting.Classification.LCP.ThreeCore.StrictInversePassiveRowCycle

/-! # The two cyclic proper principals of a Hamiltonian table -/

noncomputable section

namespace GameTheory.FinFourHamiltonianColumnOrbit

open QuittingLCPClassification QuittingLCPClassification.ThreeByThreeZeroDiagonalQ
open FinFourPositiveAxisDegree FinFourProperPrincipalQ Math.LinearProgramming Matrix

private abbrev Reward := {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)

private structure TripleChart (p : HamiltonianCoefficients) (o : Fin 4) where
  label : Fin 3 ≃ {i : Fin 4 // i ≠ o}
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  d_pos : 0 < d
  e_pos : 0 < e
  f_pos : 0 < f
  entries : ∀ i j, p.matrix (label i) (label j) = directedCycleMatrix a b c d e f i j

namespace HamiltonianTable

variable {reward : Reward} (data : HamiltonianTable reward)

private def chartOne : TripleChart data.coeff 2 := by
  let label := labelTriple (omitted := (2 : Fin 4)) ⟨0, by decide⟩ ⟨3, by decide⟩
    ⟨1, by decide⟩ (by decide) (by decide) (by decide)
  refine ⟨label, 1, data.coeff.a, data.coeff.d, data.coeff.h, 1, data.coeff.g,
    one_pos, data.a_pos, data.d_pos, data.h_pos, one_pos, data.g_pos, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [label, HamiltonianCoefficients.matrix, hamiltonianMatrix, directedCycleMatrix]

private def chartTwo (fpos : 0 < data.coeff.f) : TripleChart data.coeff 1 := by
  let label := labelTriple (omitted := (1 : Fin 4)) ⟨0, by decide⟩ ⟨3, by decide⟩
    ⟨2, by decide⟩ (by decide) (by decide) (by decide)
  refine ⟨label, 1, data.coeff.e, data.coeff.d, 1, data.coeff.f, data.coeff.c,
    one_pos, data.e_pos, data.d_pos, one_pos, fpos, data.c_pos, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [label, HamiltonianCoefficients.matrix, hamiltonianMatrix, directedCycleMatrix]

private theorem chart_one_gap :
    cycleGap data.chartOne.a data.chartOne.b data.chartOne.c data.chartOne.d
      data.chartOne.e data.chartOne.f = data.deltaOne := by
  simp [chartOne, cycleGap, deltaOne]

private theorem chart_two_gap (fpos : 0 < data.coeff.f) :
    cycleGap (data.chartTwo fpos).a (data.chartTwo fpos).b (data.chartTwo fpos).c
      (data.chartTwo fpos).d (data.chartTwo fpos).e (data.chartTwo fpos).f = data.deltaTwo := by
  simp [chartTwo, cycleGap, deltaTwo]
  ring

private theorem chart_projective {o : Fin 4} (chart : TripleChart data.coeff o)
    (gap : 0 < cycleGap chart.a chart.b chart.c chart.d chart.e chart.f) :
    IsProjectiveQMatrix (principalMatrix (quittingSingletonMatrix reward)
      (Finset.univ.erase o)) := by
  let S : Finset (Fin 4) := Finset.univ.erase o
  let e : {i : Fin 4 // i ≠ o} ≃ ↥S :=
    Equiv.subtypeEquivRight (fun i => by simp [S])
  let label := chart.label.trans e
  let scaled := (fun i j : Fin 3 =>
    data.scale (chart.label i) * directedCycleMatrix chart.a chart.b chart.c chart.d
      chart.e chart.f i j)
  have standard : IsStandardQMatrix scaled := by
    have basic := (directedCycleMatrix_standardQ_iff chart.a_pos chart.b_pos chart.c_pos
      chart.d_pos chart.e_pos chart.f_pos).mpr gap
    simpa only [mul_one, scaled] using isStandardQMatrix_posDiagonalScale
      (fun i => data.scale (chart.label i)) (fun _ => 1)
      (fun i => data.scale_pos (chart.label i)) (fun _ => one_pos) basic
  have eq : principalMatrix (quittingSingletonMatrix reward) S =
      reindexMatrix label scaled := by
    funext i j
    obtain ⟨k, rfl⟩ := label.surjective i
    obtain ⟨l, rfl⟩ := label.surjective j
    simp only [principalMatrix, reindexMatrix, Equiv.symm_apply_apply, data.matrix_eq,
      Matrix.diagonal_mul, scaled]
    exact congrArg (fun x => data.scale (chart.label k) * x) (chart.entries k l)
  apply (isProjectiveQMatrix_iff_standard_or_homogeneous _).mpr
  left
  rw [eq]
  exact isStandardQMatrix_reindexMatrix label _ standard

private def allowedPositive (fneg : Bool) : Fin 4 → Fin 4 → Bool :=
  ![![false, true, true, false], ![false, false, true, true],
    ![fneg, false, false, true], ![true, false, false, false]]

private theorem proper_cases (fneg : Bool) (S : Finset (Fin 4))
    (nonempty : S.Nonempty) (proper : S ≠ Finset.univ) :
    S = Finset.univ.erase 2 ∨ (fneg = false ∧ S = Finset.univ.erase 1) ∨
      ∃ j ∈ S, ∀ i ∈ S, i = j ∨ allowedPositive fneg i j = true := by
  revert fneg S
  decide +kernel

private theorem positive_entry (fneg : Bool)
    (fcase : fneg = true → data.coeff.f < 0) (i j : Fin 4)
    (positive : allowedPositive fneg i j = true) :
    0 < quittingSingletonMatrix reward i j := by
  rw [data.matrix_eq, Matrix.diagonal_mul]
  apply mul_pos (data.scale_pos i)
  fin_cases i <;> fin_cases j <;>
    simp [allowedPositive, HamiltonianCoefficients.matrix, hamiltonianMatrix] at positive ⊢
  · exact data.a_pos
  · exact data.e_pos
  · exact data.b_pos
  · exact data.g_pos
  · exact fcase positive
  · exact data.c_pos
  · exact data.d_pos

/-- Two good cyclic principals, or the sole cyclic principal in the
one-positive-chord chamber, supply an original projective-Q-bar payoff. -/
theorem exists_uniformPayoff_of_hamiltonian_projectiveQ
    (full : IsStandardQMatrix (quittingSingletonMatrix reward))
    (dOne : 0 < data.deltaOne)
    (second : data.coeff.f < 0 ∨ (0 < data.coeff.f ∧ 0 < data.deltaTwo)) :
    ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target := by
  let fneg : Bool := decide (data.coeff.f < 0)
  apply exists_uniformPayoff_of_properPrincipalProjectiveQ reward full
  intro S nonempty proper
  rcases proper_cases fneg S nonempty proper with one | ⟨sign, two⟩ | ⟨j, hj, column⟩
  · subst S
    exact data.chart_projective data.chartOne (by simpa only [data.chart_one_gap] using dOne)
  · subst S
    have positive : 0 < data.coeff.f := by
      rcases second with neg | ⟨pos, _⟩
      · simp [fneg, neg] at sign
      · exact pos
    have twoPos : 0 < data.deltaTwo := by
      rcases second with neg | ⟨_, pos⟩
      · exact (neg.not_gt positive).elim
      · exact pos
    exact data.chart_projective (data.chartTwo positive)
      (by simpa only [data.chart_two_gap positive] using twoPos)
  · apply principal_projectiveQ_of_nonnegative_column _ S hj (by simp [quittingSingletonMatrix])
    intro i hi
    rcases column i hi with rfl | positive
    · simp [quittingSingletonMatrix]
    · exact (data.positive_entry fneg (by simp [fneg]) i j positive).le

private theorem chart_passive {o : Fin 4} (chart : TripleChart data.coeff o)
    (gap : 0 < cycleGap chart.a chart.b chart.c chart.d chart.e chart.f)
    (weight : Fin 3 → ℝ) (nonneg : ∀ i, 0 ≤ weight i)
    (factorization : ∀ j, (weight ᵥ* directedCycleMatrix chart.a chart.b chart.c chart.d
        chart.e chart.f) j = data.coeff.matrix o (chart.label j)) :
    ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target := by
  let deleted := quittingDeleteReward reward (· = o)
  let reward3 := quittingRewardReindex chart.label.symm deleted
  let row (i : Fin 3) := data.scale (chart.label i)
  have rowPos (i : Fin 3) : 0 < row i := data.scale_pos (chart.label i)
  let a := row 0 * chart.a
  let b := row 0 * chart.b
  let c := row 1 * chart.c
  let d := row 1 * chart.d
  let e := row 2 * chart.e
  let f := row 2 * chart.f
  have matrix3 : normalizedSoloMatrix reward3 = directedCycleMatrix a b c d e f := by
    have solo (i j : Fin 3) :
        quittingSoloReward reward3 i j =
          quittingSoloReward reward (chart.label i) (chart.label j) :=
      calc
        _ = quittingSoloReward deleted (chart.label i) (chart.label j) := by
          simp [reward3, quittingSoloReward, quittingCoalitionEquiv]
        _ = _ := quittingDeleteReward_singletonTerminal _ _ _ _
    funext i j
    rw [normalizedSoloMatrix_eq_soloReward_sub, solo, solo]
    change quittingSingletonMatrix reward (chart.label i) (chart.label j) = _
    rw [data.matrix_eq, Matrix.diagonal_mul, chart.entries]
    fin_cases i <;> fin_cases j <;>
      simp [a, b, c, d, e, f, row, directedCycleMatrix, mul_neg]
  have scaledGap : 0 < cycleGap a b c d e f := by
    have eq : cycleGap a b c d e f = row 0 * row 1 * row 2 *
        cycleGap chart.a chart.b chart.c chart.d chart.e chart.f := by
      unfold cycleGap a b c d e f
      ring
    rw [eq]
    exact mul_pos (mul_pos (mul_pos (rowPos 0) (rowPos 1)) (rowPos 2)) gap
  let cycle := rightSingletonCycle_of_directedSoloMatrix reward3 a b c d e f
    (mul_pos (rowPos 0) chart.a_pos) (mul_pos (rowPos 0) chart.b_pos)
    (mul_pos (rowPos 1) chart.c_pos) (mul_pos (rowPos 1) chart.d_pos)
    (mul_pos (rowPos 2) chart.e_pos) (mul_pos (rowPos 2) chart.f_pos) scaledGap matrix3
  let certificate := RightSingletonCycle.toBalancedCertificate_reindex
    deleted chart.label.symm cycle
  have factors : PassiveSingletonRowFactorization reward (· = o) := by
    refine ⟨fun outside inside => data.scale outside * weight (chart.label.symm inside) /
      data.scale inside, ?_, ?_⟩
    · intro _ inside _
      exact div_nonneg (mul_nonneg (data.scale_pos _).le (nonneg _))
        (data.scale_pos inside).le
    · intro outside outside_eq owner
      change outside = o at outside_eq
      subst outside
      have deletedSolo (x y : {i : Fin 4 // i ≠ o}) :
          quittingSoloReward deleted x y = quittingSoloReward reward x.1 y.1 :=
        quittingDeleteReward_singletonTerminal _ _ _ _
      obtain ⟨j, rfl⟩ := chart.label.surjective owner
      rw [← chart.label.sum_comp]
      simp only [show quittingDeleteReward reward (· = o) = deleted from rfl,
        chart.label.symm_apply_apply, deletedSolo]
      change quittingSingletonMatrix reward o (chart.label j) = ∑ i : Fin 3,
        (data.scale o * weight i / data.scale (chart.label i)) *
          quittingSingletonMatrix reward (chart.label i) (chart.label j)
      simp only [data.matrix_eq, Matrix.diagonal_mul, chart.entries]
      rw [← factorization, Matrix.vecMul, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      field_simp [(data.scale_pos (chart.label i)).ne']
  let ambient := factors.certificate certificate
  exact ⟨ambient.coarse 0, ambient.isUniformEquilibriumPayoff⟩

private theorem passive_one (fpos : 0 < data.coeff.f) (gap : 0 < data.deltaOne)
    (n0Nonneg : 0 ≤ data.coeff.c * data.coeff.h -
      data.coeff.d * data.coeff.g - data.coeff.f * data.coeff.g * data.coeff.h) :
    ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target := by
  let p := data.coeff
  let n0 := p.c * p.h - p.d * p.g - p.f * p.g * p.h
  let n1 := p.a * p.c * p.d - p.d - p.f * p.h
  let n3 := p.a * p.c - p.a * p.f * p.g - 1
  have n3Pos : 0 < n3 := by
    apply pos_of_mul_pos_right _ data.h_pos.le
    have eq : p.h * n3 = p.a * n0 + data.deltaOne := by
      dsimp [p, n3, n0, deltaOne]
      ring
    rw [eq]
    exact add_pos_of_nonneg_of_pos (mul_nonneg data.a_pos.le n0Nonneg) gap
  have n1Pos : 0 < n1 := by
    apply pos_of_mul_pos_right _ data.h_pos.le
    have eq : p.h * n1 = p.a * p.d * n0 + (p.d + p.h * p.f) * data.deltaOne := by
      dsimp [p, n1, n0, deltaOne]
      ring
    rw [eq]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_pos data.a_pos data.d_pos).le n0Nonneg)
      (mul_pos (add_pos data.d_pos (mul_pos data.h_pos fpos)) gap)
  let weights (i : Fin 3) : ℝ := (![n0, n3, n1] : Fin 3 → ℝ) i / data.deltaOne
  refine data.chart_passive data.chartOne (by simpa only [data.chart_one_gap] using gap)
    weights ?_ ?_
  · intro i
    apply div_nonneg _ gap.le
    fin_cases i
    · exact n0Nonneg
    · exact n3Pos.le
    · exact n1Pos.le
  · intro j
    fin_cases j <;> norm_num [weights, chartOne, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      directedCycleMatrix, HamiltonianCoefficients.matrix, hamiltonianMatrix] <;>
      field_simp [gap.ne'] <;> dsimp [n0, n1, n3, p, deltaOne] <;> ring

private theorem passive_two (fpos : 0 < data.coeff.f) (gap : 0 < data.deltaTwo)
    (m3Nonneg : 0 ≤ data.coeff.b * data.coeff.f - data.coeff.c * data.coeff.e +
      data.coeff.e * data.coeff.f * data.coeff.g) :
    ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target := by
  let p := data.coeff
  let m0 := p.b * p.c * p.d - p.c + p.f * p.g
  let m2 := p.b * p.d + p.d * p.e * p.g - 1
  let m3 := p.b * p.f - p.c * p.e + p.e * p.f * p.g
  have m2Pos : 0 < m2 := by
    apply pos_of_mul_pos_right _ fpos.le
    have eq : p.f * m2 = p.d * m3 + data.deltaTwo := by
      dsimp [p, m2, m3, deltaTwo]
      ring
    rw [eq]
    exact add_pos_of_nonneg_of_pos (mul_nonneg data.d_pos.le m3Nonneg) gap
  have m0Pos : 0 < m0 := by
    by_cases room : p.c ≤ p.f * p.g
    · have hp := mul_pos (mul_pos data.b_pos data.c_pos) data.d_pos
      dsimp [m0]
      linarith only [room, hp]
    · apply pos_of_mul_pos_right _ fpos.le
      have eq : p.f * m0 = p.c * p.d * m3 + data.deltaTwo * (p.c - p.f * p.g) := by
        dsimp [p, m0, m3, deltaTwo]
        ring
      rw [eq]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_pos data.c_pos data.d_pos).le m3Nonneg)
        (mul_pos gap (sub_pos.mpr (lt_of_not_ge room)))
  let weights (i : Fin 3) : ℝ := (![m0, m3, m2] : Fin 3 → ℝ) i / data.deltaTwo
  refine data.chart_passive (data.chartTwo fpos)
    (by simpa only [data.chart_two_gap fpos] using gap) weights ?_ ?_
  · intro i
    apply div_nonneg _ gap.le
    fin_cases i
    · exact m0Pos.le
    · exact m3Nonneg
    · exact m2Pos.le
  · intro j
    fin_cases j <;> norm_num [weights, chartTwo, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      directedCycleMatrix, HamiltonianCoefficients.matrix, hamiltonianMatrix] <;>
      field_simp [gap.ne'] <;> dsimp [m0, m2, m3, p, deltaTwo] <;> ring

private theorem normalized_gaps_nonzero
    (generic : IsFinFourGenericSingletonMatrix (quittingSingletonMatrix reward)) :
    data.deltaOne ≠ 0 ∧ data.deltaTwo ≠ 0 := by
  have first : (quittingSingletonMatrix reward).adjugate 2 2 =
      data.scale 0 * data.scale 1 * data.scale 3 * data.deltaOne := by
    rw [data.matrix_eq]
    norm_num [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three,
      Matrix.submatrix_apply, Matrix.diagonal_mul, HamiltonianCoefficients.matrix,
      hamiltonianMatrix, Fin.succAbove, deltaOne]
    ring
  have second : (quittingSingletonMatrix reward).adjugate 1 1 =
      data.scale 0 * data.scale 2 * data.scale 3 * data.deltaTwo := by
    rw [data.matrix_eq]
    norm_num [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three,
      Matrix.submatrix_apply, Matrix.diagonal_mul, HamiltonianCoefficients.matrix,
      hamiltonianMatrix, Fin.succAbove, deltaTwo]
    ring
  exact ⟨fun zero => generic.2.2 2 2 (by simp [first, zero]),
    fun zero => generic.2.2 1 1 (by simp [second, zero])⟩

private theorem compileRatio (det : 0 < data.coeff.matrix.det)
    (witness : ∃ r : ℝ, 0 < r ∧ data.coeff.f < r ∧ r < data.coeff.f + data.coeff.d / data.coeff.h ∧
      data.coeff.upperLeft + data.coeff.upperRight * r = data.coeff.large ∧
      data.coeff.lowerLeft + data.coeff.lowerRight * r = data.coeff.large * r) :
    ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target := by
  obtain ⟨r, positive, lower, upper, first, second⟩ := witness
  exact exists_uniformPayoff_of_hamiltonian_ratio reward data.coeff data.scale data.scale_pos
    data.matrix_eq data.a_pos data.b_pos data.d_pos data.e_pos data.h_pos det
    r positive lower upper first second

/-- The generic reciprocal-nonnegative Hamiltonian table has a uniform
payoff, for either sign of the distinguished nonzero opposite comparison. -/
theorem exists_uniformPayoff_of_generic (data : HamiltonianTable reward)
    (generic : IsFinFourGenericSingletonMatrix (quittingSingletonMatrix reward)) :
    ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target := by
  by_contra none
  have fNonzero : data.coeff.f ≠ 0 := by
    intro zero
    apply generic.1 2 0 (by decide)
    rw [data.matrix_eq, Matrix.diagonal_mul]
    simp [HamiltonianCoefficients.matrix, hamiltonianMatrix, zero]
  have full := (finFourSingletonMatrix_standardQ_r0Degree_of_noUniform reward none).1
  obtain ⟨oneNe, twoNe⟩ := data.normalized_gaps_nonzero generic
  rcases lt_or_gt_of_ne oneNe with badOne | goodOne
  · obtain ⟨det, goodTwo, small, room, entry⟩ :=
      data.positive_axis_one_of_bad_deltaOne generic none badOne
    apply none
    apply data.compileRatio det
    apply data.coeff.exists_expanding_ratio_of_axis_one
      data.a_pos data.c_pos data.d_pos data.h_pos det small room entry
    rcases lt_or_gt_of_ne fNonzero with fneg | fpos
    · exact Or.inl fneg
    · right
      refine ⟨fpos, sub_pos.mp goodTwo, ?_⟩
      by_contra! opposite
      have nonnegative : 0 ≤ data.coeff.b * data.coeff.f - data.coeff.c * data.coeff.e +
          data.coeff.e * data.coeff.f * data.coeff.g := by linarith only [opposite]
      exact none (data.passive_two fpos goodTwo nonnegative)
  · rcases lt_or_gt_of_ne fNonzero with fneg | fpos
    · exact none (data.exists_uniformPayoff_of_hamiltonian_projectiveQ full goodOne (Or.inl fneg))
    · rcases lt_or_gt_of_ne twoNe with badTwo | goodTwo
      · obtain ⟨det, gap, entry, room⟩ :=
          data.positive_axis_two_of_bad_deltaTwo generic none fpos badTwo
        apply none
        apply data.compileRatio det
        apply data.coeff.exists_expanding_ratio_of_axis_two fpos data.g_pos data.h_pos
          det entry room (sub_pos.mp gap)
        by_contra! opposite
        have nonnegative : 0 ≤ data.coeff.c * data.coeff.h -
            data.coeff.d * data.coeff.g - data.coeff.f * data.coeff.g * data.coeff.h := by
          linear_combination opposite
        exact none (data.passive_one fpos gap nonnegative)
      · exact none (data.exists_uniformPayoff_of_hamiltonian_projectiveQ
          full goodOne (Or.inr ⟨fpos, goodTwo⟩))

end HamiltonianTable
end GameTheory.FinFourHamiltonianColumnOrbit
