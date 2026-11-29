/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import Research.Quitting.FinFourStrictSingletonReduction
import UniformEquilibrium.Quitting.Classification.LCP.QuittingRewardReindex
import UniformEquilibrium.Quitting.Classification.LCP.ThreeCore.StrictInversePassiveRowCycle
import UniformEquilibrium.Quitting.Classification.PlayerReindex
import UniformEquilibrium.Quitting.Cycles.SignedFourCycleLargerCertificate

/-! # Strict negative-chord Hamiltonian singleton comparisons -/

noncomputable section

namespace GameTheory.FinFourNegativeChordCycle

open Math.LinearProgramming Math.SignedFourCycleCoefficients
open Math.LinearProgramming.ThreeCycleInverseFormulas
open QuittingLCPClassification FinFourPositiveAxisDegree FinFourSingletonSignCensus

private abbrev Reward := {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)

private def firstCofactor (c : Math.SignedFourCycleCoefficients) : ℝ :=
  c.aThree * (c.dZero + c.aZero * c.aOne) + c.dThree * c.aOne

private def diagonalCofactor (c : Math.SignedFourCycleCoefficients) : ℝ :=
  c.dZero * c.dOne * c.aThree + c.aOne

private def lastCofactor (c : Math.SignedFourCycleCoefficients) : ℝ :=
  1 - c.dOne * (c.dThree + c.aThree * c.aZero)

private def outsideFirst (c : Math.SignedFourCycleCoefficients) : ℝ :=
  -c.aOne * (c.dTwo + c.aTwo * c.aThree) - c.dOne * c.aThree

private theorem adjugate_axis_two (c : Math.SignedFourCycleCoefficients) :
    c.normalizedComparisonMatrix.adjugate 0 2 = firstCofactor c ∧
    c.normalizedComparisonMatrix.adjugate 2 2 = diagonalCofactor c ∧
    c.normalizedComparisonMatrix.adjugate 3 2 = lastCofactor c := by
  constructor
  · rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three]
    norm_num [normalizedComparisonMatrix, Matrix.submatrix_apply, Fin.succAbove, firstCofactor]
    ring
  constructor
  · rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three]
    norm_num [normalizedComparisonMatrix, Matrix.submatrix_apply, Fin.succAbove, diagonalCofactor]
    ring
  · rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three]
    norm_num [normalizedComparisonMatrix, Matrix.submatrix_apply, Fin.succAbove, lastCofactor]
    ring

private theorem characteristic_factor (c : Math.SignedFourCycleCoefficients)
    (disc : 0 ≤ c.discriminant) (z : ℝ) :
    c.characteristicAt z = (z - c.smallerEigenvalue) * (z - c.largerEigenvalue) := by
  have hs := Real.sq_sqrt disc
  unfold characteristicAt smallerEigenvalue largerEigenvalue discriminant at *
  nlinarith only [hs]

private theorem larger_weights_positive_of_cofactors (c : Math.SignedFourCycleCoefficients)
    (characteristic : c.characteristicAt 1 < 0)
    (first : 0 < firstCofactor c) (last : 0 < lastCofactor c)
    (diagonal : 0 < diagonalCofactor c) (hd1 : 0 < c.dOne) (hd2 : 0 < c.dTwo)
    (ha2 : c.aTwo < 0) (ha3 : 0 < c.aThree)
    (outside : c.aOne < 0 → outsideFirst c < 0) :
    0 < c.largerPeriodSurvival ∧ c.largerPeriodSurvival < 1 ∧
      0 < c.largerRawWeightZero ∧ 0 < c.largerRawWeightOne ∧
      0 < c.largerRawWeightTwo ∧ 0 < c.largerRawWeightThree := by
  obtain ⟨hdisc, hsmaller, hlarger⟩ :=
    c.eigenvalues_straddle_one_of_characteristic_neg characteristic
  have survival : 0 < c.largerPeriodSurvival := one_div_pos.mpr (zero_lt_one.trans hlarger)
  have survivalUpper : c.largerPeriodSurvival < 1 :=
    (div_lt_one (zero_lt_one.trans hlarger)).mpr hlarger
  have zero : c.largerRawWeightZero = c.dTwo * firstCofactor c := by
    unfold largerRawWeightZero upperRight lowerRight firstCofactor
    ring
  have upper : c.upperLeft - c.aTwo * firstCofactor c = 1 - lastCofactor c := by
    unfold upperLeft lowerLeft firstCofactor lastCofactor
    ring
  let rise := c.largerRawWeightOne + c.aTwo * firstCofactor c
  have rise_eq : rise = c.largerEigenvalue - (1 - lastCofactor c) := by
    dsimp [rise, largerRawWeightOne]
    linarith only [upper]
  have rise_pos : 0 < rise := by linarith only [rise_eq, hlarger, last]
  have zero_pos : 0 < c.largerRawWeightZero := by rw [zero]; exact mul_pos hd2 first
  have three : c.largerRawWeightThree = c.largerPeriodSurvival * c.dTwo * rise := by
    unfold largerRawWeightThree
    rw [zero]
    dsimp [rise]
    ring
  have three_pos : 0 < c.largerRawWeightThree := by
    rw [three]
    positivity
  have one_pos : 0 < c.largerRawWeightOne := by
    dsimp [rise] at rise_pos
    linarith only [rise_pos, mul_neg_of_neg_of_pos ha2 first]
  have two : c.largerRawWeightTwo = c.largerPeriodSurvival * c.dTwo *
      (c.dOne * firstCofactor c + c.aOne * rise) := by
    unfold largerRawWeightTwo
    rw [zero, three]
    ring
  have two_pos : 0 < c.largerRawWeightTwo := by
    rw [two]
    apply mul_pos (mul_pos survival hd2)
    by_cases hsign : 0 ≤ c.aOne
    · exact add_pos_of_pos_of_nonneg (mul_pos hd1 first) (mul_nonneg hsign rise_pos.le)
    · have negative := lt_of_not_ge hsign
      let h := -c.aOne
      have hh : 0 < h := neg_pos.mpr negative
      let far := -c.aTwo + c.dOne / h
      let edge := c.dZero * c.dOne * c.aThree / h
      have edge_gt : 1 < edge := by
        apply (lt_div_iff₀ hh).mpr
        dsimp [h]
        unfold diagonalCofactor at diagonal
        linarith only [diagonal]
      have far_gt : 0 < far - c.dTwo / c.aThree := by
        have heq : (h * c.aThree) * (far - c.dTwo / c.aThree) = -outsideFirst c := by
          dsimp [far, h, outsideFirst]
          field_simp [negative.ne, ha3.ne']
          ring
        have hmul : 0 < (h * c.aThree) * (far - c.dTwo / c.aThree) := by
          rw [heq]
          exact neg_pos.mpr (outside negative)
        exact pos_of_mul_pos_right hmul (mul_pos hh ha3).le
      have edge_eq : edge = c.upperLeft + firstCofactor c * far := by
        dsimp [edge, far, h]
        unfold upperLeft lowerLeft firstCofactor
        field_simp [negative.ne]
        ring
      have endpoint : c.characteristicAt edge =
          firstCofactor c * edge * (far - c.dTwo / c.aThree) := by
        dsimp [edge, far, h]
        unfold characteristicAt upperLeft upperRight lowerLeft lowerRight firstCofactor
        field_simp [negative.ne, ha3.ne']
        ring
      have edge_gt_larger : c.largerEigenvalue < edge := by
        have hχ : 0 < c.characteristicAt edge := by
          rw [endpoint]
          exact mul_pos (mul_pos first (zero_lt_one.trans edge_gt)) far_gt
        rw [characteristic_factor c hdisc.le] at hχ
        exact sub_pos.mp (pos_of_mul_pos_right hχ (sub_pos.mpr (hsmaller.trans edge_gt)).le)
      have paid : c.dOne * firstCofactor c + c.aOne * rise =
          h * (edge - c.largerEigenvalue) := by
        rw [edge_eq]
        dsimp [h, rise, far, largerRawWeightOne]
        field_simp [negative.ne]
        ring
      rw [paid]
      exact mul_pos hh (sub_pos.mpr edge_gt_larger)
  exact ⟨survival, survivalUpper, zero_pos, one_pos, two_pos, three_pos⟩

private abbrev Child := {i : Fin 4 // i ≠ 2}

private def childEquiv : Fin 3 ≃ Child :=
  labelTriple ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩
    (by decide) (by decide) (by decide)

private theorem solo_difference (reward : Reward) (i j : Fin 4) :
    quittingSoloReward reward j i - quittingSoloReward reward i i =
      quittingSingletonMatrix reward i j := by
  rw [← normalizedSoloMatrix_eq_soloReward_sub]
  exact normalized_singletonMatrix_eq_quittingSingletonMatrix reward i j

private theorem passive_child_exit (reward : Reward) (data : SignedFourCycleSingletonData reward)
    (second : data.coefficients.aOne < 0) (positive : 0 < data.coefficients.aThree)
    (twoChord : data.coefficients.aTwo < 0)
    (diagonal : 0 < diagonalCofactor data.coefficients)
    (outside : 0 ≤ outsideFirst data.coefficients) :
    ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target := by
  let c := data.coefficients
  let N := c.normalizedComparisonMatrix
  let G := quittingSingletonMatrix reward
  let child := quittingDeleteReward reward (· = (2 : Fin 4))
  let labeled := quittingRewardReindex childEquiv.symm child
  let h := -c.aOne
  let f := -c.aTwo
  let Δ := diagonalCofactor c
  let u := outsideFirst c
  let v := c.dZero * (c.dTwo - f * c.aThree) - 1
  let w := c.dZero * c.dOne * c.dTwo - c.dOne - f * h
  have hpos : 0 < h := neg_pos.mpr second
  have fpos : 0 < f := neg_pos.mpr twoChord
  have Dpos : ∀ i, 0 < data.b i := data.b_pos
  have dpos (i : Fin 4) : 0 < data.h i / data.b i := div_pos (data.h_pos i) (Dpos i)
  have d0 : 0 < c.dZero := dpos 0
  have d1 : 0 < c.dOne := dpos 1
  have vnonneg : 0 ≤ v := by
    have identity : h * v = c.dZero * u + Δ := by
      dsimp [v, h, f, u, Δ, outsideFirst, diagonalCofactor]
      ring
    have prod : 0 < h * v := by
      rw [identity]
      exact add_pos_of_nonneg_of_pos (mul_nonneg d0.le outside) diagonal
    exact (pos_of_mul_pos_right prod hpos.le).le
  have wnonneg : 0 ≤ w := by
    have identity : w = c.dOne * v + f * Δ := by
      dsimp [w, v, h, f, Δ, diagonalCofactor]
      ring
    rw [identity]
    exact add_nonneg (mul_nonneg d1.le vnonneg) (mul_nonneg fpos.le diagonal.le)
  let normalizedWeight : Fin 3 → ℝ := ![u / Δ, v / Δ, w / Δ]
  have nonneg (i : Fin 3) : 0 ≤ normalizedWeight i := by
    fin_cases i
    · exact div_nonneg outside diagonal.le
    · exact div_nonneg vnonneg diagonal.le
    · exact div_nonneg wnonneg diagonal.le
  have factorN (j : Fin 3) : N 2 (childEquiv j) =
      ∑ i : Fin 3, normalizedWeight i * N (childEquiv i) (childEquiv j) := by
    fin_cases j <;>
      norm_num [N, normalizedComparisonMatrix, childEquiv, normalizedWeight, Fin.sum_univ_three]
    all_goals
      dsimp only [u, v, w, f, h, Δ, outsideFirst]
      field_simp [show diagonalCofactor c ≠ 0 from diagonal.ne']
      unfold diagonalCofactor
      ring
  have entry (i j : Fin 4) : G i j = data.b i * N i j := by
    change quittingSingletonMatrix reward i j = _
    rw [data.singletonMatrix_eq_diagonal_mul_normalized]
    simp [N, c]
  have delete_solo (i j : Child) :
      quittingSoloReward child j i - quittingSoloReward child i i = G i.1 j.1 := by
    have solo (x y : Child) : quittingSoloReward child x y = quittingSoloReward reward x.1 y.1 :=
      quittingDeleteReward_singletonTerminal reward (· = 2) x y
    rw [solo, solo]
    exact solo_difference reward i.1 j.1
  have childEntry (i j : Fin 3) : normalizedSoloMatrix labeled i j =
      G (childEquiv i) (childEquiv j) := by
    have hs (p q : Fin 3) : quittingSoloReward labeled q p =
        quittingSoloReward child (childEquiv q) (childEquiv p) := by
      simp [labeled, quittingSoloReward, quittingCoalitionEquiv]
    rw [normalizedSoloMatrix_eq_soloReward_sub, hs, hs, delete_solo]
  let a' := data.b 0
  let b' := data.b 0 * c.dZero
  let c' := data.b 1 * c.dOne
  let d' := data.b 1 * h
  let e' := data.b 3
  let f' := data.b 3 * c.aThree
  have matrix : normalizedSoloMatrix labeled = directedCycleMatrix a' b' c' d' e' f' := by
    funext i j
    rw [childEntry, entry]
    fin_cases i <;> fin_cases j <;>
      norm_num [N, normalizedComparisonMatrix, directedCycleMatrix, childEquiv, a', b', c', d',
        e', f', h]
  have gap : 0 < cycleGap a' b' c' d' e' f' := by
    have identity : cycleGap a' b' c' d' e' f' =
        data.b 0 * data.b 1 * data.b 3 * Δ := by
      dsimp [cycleGap, a', b', c', d', e', f', h, Δ, diagonalCofactor]
      ring
    rw [identity]
    exact mul_pos (mul_pos (mul_pos (Dpos 0) (Dpos 1)) (Dpos 3)) diagonal
  let cycle := rightSingletonCycle_of_directedSoloMatrix labeled a' b' c' d' e' f'
    (Dpos 0) (mul_pos (Dpos 0) d0) (mul_pos (Dpos 1) d1) (mul_pos (Dpos 1) hpos)
    (Dpos 3) (mul_pos (Dpos 3) positive) gap matrix
  let cert := RightSingletonCycle.toBalancedCertificate_reindex child childEquiv.symm cycle
  let weights : Child → ℝ := fun i => data.b 2 * normalizedWeight (childEquiv.symm i) / data.b i
  let rows : PassiveSingletonRowFactorization reward (· = (2 : Fin 4)) := by
    refine ⟨fun _ i => weights i, ?_, ?_⟩
    · intro _ i _
      exact div_nonneg (mul_nonneg (Dpos 2).le (nonneg _)) (Dpos i).le
    · intro i hi j
      change i = 2 at hi
      subst i
      rw [solo_difference]
      change G 2 j.1 = ∑ inside : Child, weights inside *
        (quittingSoloReward child j inside - quittingSoloReward child inside inside)
      rw [entry, ← childEquiv.sum_comp]
      simp only [delete_solo, entry, weights, childEquiv.symm_apply_apply]
      calc
        data.b 2 * N 2 j =
            data.b 2 * ∑ i : Fin 3, normalizedWeight i * N (childEquiv i) j := by
          obtain ⟨k, rfl⟩ := childEquiv.surjective j
          rw [factorN]
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          field_simp [(Dpos (childEquiv i)).ne']
  let ambient := rows.certificate cert
  exact ⟨ambient.coarse 0, ambient.isUniformEquilibriumPayoff⟩

private theorem full_axis_two (reward : Reward) (data : SignedFourCycleSingletonData reward)
    (strict : ∀ i j, i ≠ j → quittingSingletonMatrix reward i j ≠ 0)
    (oneChord : data.coefficients.aZero < 0) (twoChord : data.coefficients.aTwo < 0)
    (positive : 0 < data.coefficients.aThree)
    (none : ¬ ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target) :
    ∃ x, (∀ i, 0 < x i) ∧ data.coefficients.normalizedComparisonMatrix.mulVec x = axis 2 := by
  let c := data.coefficients
  let G := quittingSingletonMatrix reward
  let N := c.normalizedComparisonMatrix
  have eq : G = Matrix.diagonal data.b * N := data.singletonMatrix_eq_diagonal_mul_normalized
  obtain ⟨hq, hr0, _⟩ := finFourSingletonMatrix_standardQ_r0Degree_of_noUniform reward none
  obtain ⟨z⟩ := hq (-axis 2)
  have root : IsStandardLCPSolution G (-axis 2) z.weight :=
    ⟨z.weight_nonneg, z.residual_nonneg, z.complementary⟩
  have diagonal (i : Fin 4) : G i i = 0 := by simp [G, quittingSingletonMatrix]
  have row (i : Fin 4) (hp : 0 < z.weight i) :
      data.b i * N.mulVec z.weight i = axis 2 i := by
    have hi := mulVec_axis_at_pos G root hp
    rw [eq, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal] at hi
    exact hi
  have hpos : ∀ i, 0 < z.weight i := by
    rcases axis_root_support G diagonal strict hr0 root with hp | ⟨omitted, support⟩
    · exact hp
    exfalso
    have blank : z.weight omitted = 0 := le_antisymm
      (le_of_not_gt fun h => (support omitted).mp h rfl) (root.weight_nonneg omitted)
    have axisPos := axis_root_pivot_pos G hr0 root
    fin_cases omitted
    · change z.weight 0 = 0 at blank
      have h1 := (support 1).mpr (by decide)
      have h3 := (support 3).mpr (by decide)
      have hr := row 3 h3
      norm_num [N, normalizedComparisonMatrix, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, axis, blank] at hr
      have hd : 0 < c.dThree := div_pos (data.h_pos 3) (data.b_pos 3)
      have hstrict : 0 < c.aThree * z.weight 1 + c.dThree * z.weight 2 :=
        add_pos (mul_pos positive h1) (mul_pos hd axisPos)
      exact hr.elim (data.b_pos 3).ne' hstrict.ne'
    · change z.weight 1 = 0 at blank
      have h0 := (support 0).mpr (by decide)
      have h3 := (support 3).mpr (by decide)
      have hr := row 2 axisPos
      norm_num [N, normalizedComparisonMatrix, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, axis, blank] at hr
      have hneg : c.aTwo * z.weight 0 - z.weight 3 < 0 := by
        linarith only [mul_neg_of_neg_of_pos twoChord h0, h3]
      linarith only [hr, mul_neg_of_pos_of_neg (data.b_pos 2) hneg]
    · change z.weight 2 = 0 at blank
      exact axisPos.ne' blank
    · change z.weight 3 = 0 at blank
      have h1 := (support 1).mpr (by decide)
      have hr := row 0 ((support 0).mpr (by decide))
      norm_num [N, normalizedComparisonMatrix, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, axis, blank] at hr
      have hneg : -z.weight 1 + c.aZero * z.weight 2 < 0 :=
        add_neg (neg_neg_of_pos h1) (mul_neg_of_neg_of_pos oneChord axisPos)
      exact hr.elim (data.b_pos 0).ne' hneg.ne
  refine ⟨data.b 2 • z.weight, fun i => mul_pos (data.b_pos 2) (hpos i), ?_⟩
  rw [Matrix.mulVec_smul]
  funext i
  obtain rfl | hne := eq_or_ne i 2
  · exact row 2 (hpos 2)
  · have hi := row i (hpos i)
    have hz : axis 2 i = 0 := by simp [axis, hne]
    rw [hz] at hi ⊢
    exact mul_eq_zero.mpr (Or.inr ((mul_eq_zero.mp hi).resolve_left (data.b_pos i).ne'))

private theorem normalized_cofactors_positive (reward : Reward)
    (data : SignedFourCycleSingletonData reward)
    (detPositive : 0 < (quittingSingletonMatrix reward).det)
    {x : Fin 4 → ℝ} (xPositive : ∀ i, 0 < x i)
    (xProduct : data.coefficients.normalizedComparisonMatrix.mulVec x = axis 2) :
    0 < firstCofactor data.coefficients ∧ 0 < diagonalCofactor data.coefficients ∧
      0 < lastCofactor data.coefficients := by
  let c := data.coefficients
  have diag : 0 < ∏ i, data.b i := Finset.prod_pos (fun i _ => data.b_pos i)
  have det : 0 < c.normalizedComparisonMatrix.det := by
    rw [data.singletonMatrix_eq_diagonal_mul_normalized, Matrix.det_mul,
      Matrix.det_diagonal] at detPositive
    exact pos_of_mul_pos_right detPositive diag.le
  have cof (i : Fin 4) : 0 < c.normalizedComparisonMatrix.adjugate i 2 := by
    have h := congrFun (cramer_mulVec_eq_det_smul c.normalizedComparisonMatrix x) i
    rw [xProduct, Matrix.cramer_eq_adjugate_mulVec, axis, Matrix.mulVec_single_one,
      Matrix.col_apply, Pi.smul_apply, smul_eq_mul] at h
    exact h ▸ mul_pos det (xPositive i)
  obtain ⟨h0, h2, h3⟩ := adjugate_axis_two c
  exact ⟨h0 ▸ cof 0, h2 ▸ cof 2, h3 ▸ cof 3⟩

private theorem larger_cycle_exit (reward : Reward) (data : SignedFourCycleSingletonData reward)
    (characteristic : data.coefficients.characteristicAt 1 < 0)
    (positive : 0 < data.coefficients.largerPeriodSurvival ∧
      data.coefficients.largerPeriodSurvival < 1 ∧
      0 < data.coefficients.largerRawWeightZero ∧ 0 < data.coefficients.largerRawWeightOne ∧
      0 < data.coefficients.largerRawWeightTwo ∧ 0 < data.coefficients.largerRawWeightThree) :
    ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target := by
  let c := data.coefficients
  obtain ⟨hs, hslt, h0, h1, h2, h3⟩ := positive
  let mass := Math.FourPhasePositiveMass.ofPositiveWeights c.largerPeriodSurvival
    c.largerRawWeightZero c.largerRawWeightOne c.largerRawWeightTwo c.largerRawWeightThree
    hs hslt h0 h1 h2 h3
  have balances : FourPhaseSingletonValues.HasSingletonBalance reward mass := by
    obtain ⟨hfirst, hlast⟩ := c.larger_reconstructed_balance_identities characteristic
    unfold FourPhaseSingletonValues.HasSingletonBalance
    rw [data.singletonMatrix_eq_diagonal_mul_normalized]
    simp only [Matrix.diagonal_mul, normalizedComparisonMatrix, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    dsimp only [mass, Math.FourPhasePositiveMass.ofPositiveWeights]
    let common := (1 - c.largerPeriodSurvival) /
      (c.largerRawWeightZero + c.largerRawWeightOne + c.largerRawWeightTwo + c.largerRawWeightThree)
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination -(data.b 0 * common) * hfirst
    · rw [largerRawWeightTwo]
      ring
    · rw [largerRawWeightThree]
      ring
    · linear_combination -(c.largerPeriodSurvival * data.b 3 * common) * hlast
  exact ⟨FourPhaseSingletonValues.targetValue reward mass,
    FourPhaseSingletonValues.targetValue_isUniformEquilibriumPayoff data mass balances⟩

/-- The chronological negative-chord pattern gives an original uniform payoff
once determinant positivity is supplied by the no-equilibrium necessary conditions. -/
theorem exists_uniformPayoff_of_det_pos (reward : Reward)
    (data : SignedFourCycleSingletonData reward)
    (strict : ∀ i j, i ≠ j → quittingSingletonMatrix reward i j ≠ 0)
    (oneChord : data.coefficients.aZero < 0) (twoChord : data.coefficients.aTwo < 0)
    (positive : 0 < data.coefficients.aThree)
    (detPositive : 0 < (quittingSingletonMatrix reward).det) :
    ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target := by
  by_contra none
  let c := data.coefficients
  obtain ⟨x, xp, product⟩ := full_axis_two reward data strict oneChord twoChord positive none
  obtain ⟨first, diagonal, last⟩ := normalized_cofactors_positive reward data detPositive xp product
  have characteristic : c.characteristicAt 1 < 0 := by
    have h := detPositive
    rw [data.singletonMatrix_det_eq_characteristic] at h
    have hb : 0 ≤ ∏ i, data.b i := Finset.prod_nonneg (fun i _ => (data.b_pos i).le)
    exact neg_pos.mp (pos_of_mul_pos_right h hb)
  have outside (ha : c.aOne < 0) : outsideFirst c < 0 := by
    by_contra! h
    exact none (passive_child_exit reward data ha positive twoChord diagonal h)
  apply none
  apply larger_cycle_exit reward data characteristic
  exact larger_weights_positive_of_cofactors c characteristic first last diagonal
    (div_pos (data.h_pos 1) (data.b_pos 1)) (div_pos (data.h_pos 2) (data.b_pos 2))
    twoChord positive outside

/-- Strict counterexamples of positive determinant pass the negative-chord screen. A rejected
pattern yields a same-table positive axis, a passive child or an expanding cycle. -/
theorem excludesNegativeChordCycle_of_det_pos_noUniform (reward : Reward)
    (strict : ∀ i j, i ≠ j → quittingSingletonMatrix reward i j ≠ 0)
    (detPositive : 0 < (quittingSingletonMatrix reward).det)
    (none : ¬ ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target) :
    excludesNegativeChordCycle (finFourSingletonSignPattern reward) = true := by
  cases status : excludesNegativeChordCycle (finFourSingletonSignPattern reward) with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨e, hnext, hprev, h02, h20, h31⟩ :=
      exists_equiv_negativeChordCycle_of_screen_false (finFourSingletonSignPattern reward) status
    let labeled := quittingRewardReindex e.symm reward
    let G := quittingSingletonMatrix reward
    let B := quittingSingletonMatrix labeled
    have reindex : B = Matrix.reindex e.symm e.symm G :=
      quittingSingletonMatrix_rewardReindex e.symm reward
    have entry (i j : Fin 4) : B i j = G (e i) (e j) := by
      rw [reindex]
      simp [Matrix.reindex_apply, Matrix.submatrix_apply]
    have relabeledStrict (i j : Fin 4) (hne : i ≠ j) : B i j ≠ 0 := by
      rw [entry]
      exact strict _ _ (fun h => hne (e.injective h))
    have neg (i j : Fin 4) (test : negative (finFourSingletonSignPattern reward)
        (e i) (e j) = true) : B i j < 0 := by
      simp [negative, finFourSingletonSignPattern] at test
      rw [entry]
      exact lt_of_le_of_ne test.2 (strict _ _ (fun h => test.1 (e.injective h)))
    have pos (i j : Fin 4) (test : positive (finFourSingletonSignPattern reward)
        (e i) (e j) = true) : 0 < B i j := by
      simp only [positive, Bool.and_eq_true_iff] at test
      rw [entry]
      simpa [finFourSingletonSignPattern, G] using test.2
    let data : SignedFourCycleSingletonData labeled := {
      b := fun i => -B i (i + 1)
      g := fun i => B i (i + 2)
      h := fun i => B i (i + 3)
      b_pos := fun i => neg_pos.mpr (neg i (i + 1) (hnext i))
      h_pos := fun i => pos i (i + 3) (hprev i)
      successor := by intro i; simp [B]
      opposite := fun _ => rfl
      predecessor := fun _ => rfl }
    have labeledDet : 0 < B.det := by
      rw [reindex, Matrix.det_reindex_self]
      exact detPositive
    apply none
    apply quittingGame_exists_uniformEquilibriumPayoff_of_reindex e.symm reward
    exact exists_uniformPayoff_of_det_pos labeled data relabeledStrict
      (div_neg_of_neg_of_pos (neg 0 2 h02) (data.b_pos 0))
      (div_neg_of_neg_of_pos (neg 2 0 h20) (data.b_pos 2))
      (div_pos (pos 3 1 h31) (data.b_pos 3)) labeledDet

end GameTheory.FinFourNegativeChordCycle
