/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import Research.Quitting.FinFourStrictSingletonReduction
import UniformEquilibrium.Quitting.Classification.LCP.QuittingRewardReindex
import UniformEquilibrium.Quitting.Classification.LCP.ThreeCore.StrictInversePassiveRowCycle
import UniformEquilibrium.Quitting.Classification.PlayerReindex

/-! # A passive triangle on the exceptional four-player singleton orbit -/

noncomputable section

namespace GameTheory.FinFourExceptionalSingletonOrbit

open QuittingLCPClassification FinFourPositiveAxisDegree
open QuittingLCPClassification.ThreeByThreeZeroDiagonalQ
open FinFourSingletonSignCensus

private abbrev Reward := {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)

/-- The exceptional sign class in the labeling used for its triangle proof. -/
def singletonMatrix (a b c d e f g h i j k l : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -a, -b, c; -d, 0, e, -f; g, -h, 0, i; j, k, -l, 0]

private abbrev Child := {who : Fin 4 // who ≠ 0}

private def childLabel : Fin 3 ≃ Child :=
  labelTriple ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨2, by decide⟩
    (by decide) (by decide) (by decide)

private def labeledChild (reward : Reward) : QuittingReward3 :=
  quittingRewardReindex childLabel.symm (quittingDeleteReward reward (· = 0))

private theorem soloDifference_eq_comparison (reward : Reward) (who owner : Fin 4) :
    quittingSoloReward reward owner who - quittingSoloReward reward who who =
      quittingSingletonMatrix reward who owner := by
  rw [← normalizedSoloMatrix_eq_soloReward_sub]
  exact normalized_singletonMatrix_eq_quittingSingletonMatrix reward who owner

private theorem deletedSolo_eq (reward : Reward) (owner who : Child) :
    quittingSoloReward (quittingDeleteReward reward (· = 0)) owner who =
      quittingSoloReward reward owner.1 who.1 :=
  quittingDeleteReward_singletonTerminal reward (· = 0) owner who

private theorem deletedSoloDifference_eq (reward : Reward) (who owner : Child) :
    quittingSoloReward (quittingDeleteReward reward (· = 0)) owner who -
        quittingSoloReward (quittingDeleteReward reward (· = 0)) who who =
      quittingSingletonMatrix reward who.1 owner.1 := by
  rw [deletedSolo_eq, deletedSolo_eq, soloDifference_eq_comparison]

private theorem labeledChild_matrix_apply (reward : Reward) (who owner : Fin 3) :
    normalizedSoloMatrix (labeledChild reward) who owner =
      quittingSingletonMatrix reward (childLabel who) (childLabel owner) := by
  have reindexSolo (p q : Fin 3) :
      quittingSoloReward (labeledChild reward) p q =
        quittingSoloReward (quittingDeleteReward reward (· = 0)) (childLabel p) (childLabel q) := by
    simp [labeledChild, quittingSoloReward, quittingRewardReindex, quittingCoalitionEquiv]
  rw [normalizedSoloMatrix_eq_soloReward_sub, reindexSolo, reindexSolo,
    deletedSoloDifference_eq]

/-- The literal three-player cycle and positive outside-row factors give a
uniform payoff for this labeled matrix and all higher-coalition rewards. -/
theorem exists_uniformPayoff_of_triangle_inequalities (reward : Reward)
    {a b c d e f g h i j k l : ℝ}
    (matrix : quittingSingletonMatrix reward = singletonMatrix a b c d e f g h i j k l)
    (ha : 0 < a) (hb : 0 < b) (he : 0 < e) (hf : 0 < f) (hh : 0 < h) (hi : 0 < i)
    (hk : 0 < k) (hl : 0 < l)
    (gap : 0 < e * i * k - f * h * l) (outer : 0 < c * h * l - a * i * l - b * k * i) :
    ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target := by
  let det := e * i * k - f * h * l
  let numerator := c * e * h - a * e * i - b * f * h
  let lambda3 := numerator / det
  let lambda1 := (l * lambda3 - b) / e
  let lambda2 := (a + k * lambda3) / h
  have key : 0 < l * numerator - b * det := by
    have identity : l * numerator - b * det = e * (c * h * l - a * i * l - b * k * i) := by
      dsimp [numerator, det]
      ring
    rw [identity]
    exact mul_pos he outer
  have lambda3Lower : b < l * lambda3 := by
    dsimp [lambda3]
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ gap).mpr
    linarith
  have lambda3Pos : 0 < lambda3 :=
    pos_of_mul_pos_right (hb.trans lambda3Lower) hl.le
  have lambda1Pos : 0 < lambda1 := div_pos (sub_pos.mpr lambda3Lower) he
  have lambda2Pos : 0 < lambda2 := div_pos (add_pos ha (mul_pos hk lambda3Pos)) hh
  have column1 : lambda3 * k - lambda2 * h = -a := by
    dsimp [lambda2]
    field_simp [hh.ne']
    ring
  have column2 : lambda1 * e - lambda3 * l = -b := by
    dsimp [lambda1]
    field_simp [he.ne']
    ring
  have column3 : lambda2 * i - lambda1 * f = c := by
    have credit : lambda3 * det = numerator := div_mul_cancel₀ _ gap.ne'
    have identity (t : ℝ) :
        e * h * (((a + k * t) / h) * i - ((l * t - b) / e) * f - c) =
          t * det - numerator := by
      dsimp only [det, numerator]
      field_simp [he.ne', hh.ne']
      ring
    have balance : e * h * (lambda2 * i - lambda1 * f - c) = lambda3 * det - numerator :=
      identity lambda3
    rw [credit, sub_self] at balance
    exact sub_eq_zero.mp ((mul_eq_zero.mp balance).resolve_left (mul_ne_zero he.ne' hh.ne'))
  have childMatrix : normalizedSoloMatrix (labeledChild reward) =
      directedCycleMatrix f e k l h i := by
    funext p q
    rw [labeledChild_matrix_apply, matrix]
    fin_cases p <;> fin_cases q <;> norm_num [childLabel, singletonMatrix, directedCycleMatrix]
  have childGap : 0 < cycleGap f e k l h i := by
    unfold cycleGap
    convert gap using 1
    ring
  let cycle := rightSingletonCycle_of_directedSoloMatrix (labeledChild reward)
    f e k l h i hf he hk hl hh hi childGap childMatrix
  let child := RightSingletonCycle.toBalancedCertificate_reindex
    (quittingDeleteReward reward (· = 0)) childLabel.symm cycle
  let weights : Fin 3 → ℝ := ![lambda1, lambda3, lambda2]
  have factors : PassiveSingletonRowFactorization reward (· = 0) := by
    refine ⟨fun _ q => weights (childLabel.symm q), ?_, ?_⟩
    · intro _ q _
      generalize childLabel.symm q = idx
      fin_cases idx
      · exact lambda1Pos.le
      · exact lambda3Pos.le
      · exact lambda2Pos.le
    · intro outside outsideZero owner
      change outside = 0 at outsideZero
      subst outside
      obtain ⟨o, rfl⟩ := childLabel.surjective owner
      rw [soloDifference_eq_comparison, ← childLabel.sum_comp]
      simp only [childLabel.symm_apply_apply, deletedSoloDifference_eq, matrix, Fin.sum_univ_three]
      fin_cases o
      · norm_num [childLabel, singletonMatrix, weights]
        nlinarith only [column1]
      · norm_num [childLabel, singletonMatrix, weights]
        nlinarith only [column3]
      · norm_num [childLabel, singletonMatrix, weights]
        nlinarith only [column2]
  let ambient := factors.certificate child
  exact ⟨ambient.coarse 0, ambient.isUniformEquilibriumPayoff⟩

/-- Under the det-positive full axis premise, the actual labeled exceptional
orbit has a uniform payoff for arbitrary higher rewards. -/
theorem exists_uniformPayoff_of_labeled_positive_axis (reward : Reward)
    {a b c d e f g h i j k l : ℝ}
    (matrix : quittingSingletonMatrix reward = singletonMatrix a b c d e f g h i j k l)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (detPositive : 0 < (quittingSingletonMatrix reward).det)
    (pivot : Fin 4) (x : Fin 4 → ℝ) (xPositive : ∀ i, 0 < x i)
    (product : (quittingSingletonMatrix reward).mulVec x = axis pivot) :
    ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target := by
  by_contra hno
  let G := quittingSingletonMatrix reward
  have equation : G = singletonMatrix a b c d e f g h i j k l := matrix
  have diagonal (p : Fin 4) : G p p = 0 := by simp [G, quittingSingletonMatrix]
  have strict (p q : Fin 4) (unequal : p ≠ q) : G p q ≠ 0 := by
    rw [equation]
    fin_cases p <;> fin_cases q <;> try exact (unequal rfl).elim
    all_goals
      norm_num [singletonMatrix]
      positivity
  obtain ⟨_, r0, degree⟩ := finFourSingletonMatrix_standardQ_r0Degree_of_noUniform reward hno
  have det1 : (principalTriple G 1).det < 0 := by
    rw [principalTriple_det_eq_cyclic_sum G diagonal
      (⟨0, by decide⟩ : {p : Fin 4 // p ≠ 1}) ⟨2, by decide⟩ ⟨3, by decide⟩
      (by decide) (by decide) (by decide), equation]
    simp [singletonMatrix]
    linarith [mul_pos (mul_pos hb hi) hj, mul_pos (mul_pos hc hl) hg]
  have det3 : (principalTriple G 3).det < 0 := by
    rw [principalTriple_det_eq_cyclic_sum G diagonal
      (⟨0, by decide⟩ : {p : Fin 4 // p ≠ 3}) ⟨1, by decide⟩ ⟨2, by decide⟩
      (by decide) (by decide) (by decide), equation]
    simp [singletonMatrix]
    linarith [mul_pos (mul_pos ha he) hg, mul_pos (mul_pos hb hh) hd]
  have pivotZero : pivot = 0 := by
    fin_cases pivot
    · rfl
    · exact False.elim ((not_lt_of_ge det1.le)
        (principalTriple_det_pos_at_positive_axis G detPositive xPositive product))
    · have positive := principalTriple_det_pos_of_relevant_signs G diagonal strict r0 degree
        detPositive (⟨2, by decide⟩ : {p : Fin 4 // p ≠ 1})
        ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide)
        xPositive product
        (by simpa [equation, singletonMatrix] using mul_pos hc hj)
        (by simpa [equation, singletonMatrix] using mul_neg_of_pos_of_neg hc (neg_lt_zero.mpr hl))
        (by simpa [equation, singletonMatrix] using mul_neg_of_pos_of_neg hj (neg_lt_zero.mpr hb))
      exact False.elim ((not_lt_of_ge det1.le) positive)
    · exact False.elim ((not_lt_of_ge det3.le)
        (principalTriple_det_pos_at_positive_axis G detPositive xPositive product))
  subst pivot
  have det0 := principalTriple_det_pos_at_positive_axis G detPositive xPositive product
  have gap : 0 < e * i * k - f * h * l := by
    rw [principalTriple_det_eq_cyclic_sum G diagonal
      (⟨1, by decide⟩ : {p : Fin 4 // p ≠ 0}) ⟨2, by decide⟩ ⟨3, by decide⟩
      (by decide) (by decide) (by decide), equation] at det0
    simp [singletonMatrix] at det0
    nlinarith only [det0]
  rw [matrix] at product
  have row0 := congrFun product 0
  have row2 := congrFun product 2
  have row3 := congrFun product 3
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four, singletonMatrix, axis] at row0 row2 row3
  have identity : (c * h * l - a * i * l - b * k * i) * x 3 =
      h * l + ((a * l + b * k) * g + b * h * j) * x 0 := by
    linear_combination h * l * row0 - (a * l + b * k) * row2 - b * h * row3
  have outer : 0 < c * h * l - a * i * l - b * k * i := by
    have positive : 0 < (c * h * l - a * i * l - b * k * i) * x 3 := by
      have x0 := xPositive 0
      rw [identity]
      positivity
    exact pos_of_mul_pos_left positive (xPositive 3).le
  exact hno (exists_uniformPayoff_of_triangle_inequalities reward matrix
    ha hb he hf hh hi hk hl gap outer)

/-- The exceptional canonical code is ruled out in counterexamples with a
positive full axis and positive determinant. The positive signs supply the
actual player equivalence used to transport the equilibrium. -/
theorem exists_uniformPayoff_of_exceptionalCode (reward : Reward)
    (strict : ∀ i j, i ≠ j → quittingSingletonMatrix reward i j ≠ 0)
    (code : canonicalCode (finFourSingletonSignPattern reward) = exceptionalCode)
    (detPositive : 0 < (quittingSingletonMatrix reward).det)
    (pivot : Fin 4) (x : Fin 4 → ℝ) (xPositive : ∀ i, 0 < x i)
    (product : (quittingSingletonMatrix reward).mulVec x = axis pivot) :
    ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target := by
  obtain ⟨equiv, signs⟩ :=
    exists_equiv_exceptionalTriangleSign (finFourSingletonSignPattern reward) code
  let labeled := quittingRewardReindex equiv.symm reward
  let G := quittingSingletonMatrix reward
  let B := quittingSingletonMatrix labeled
  have reindex : B = Matrix.reindex equiv.symm equiv.symm G :=
    quittingSingletonMatrix_rewardReindex equiv.symm reward
  have entry (i j : Fin 4) : B i j = G (equiv i) (equiv j) := by
    rw [reindex]
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  have pos (i j : Fin 4) (different : i ≠ j) (hp : exceptionalTriangleSign i j = true) :
      0 < B i j := by
    rw [entry]
    have hsign := (signs i j).trans hp
    have unequal : equiv i ≠ equiv j := fun h => different (equiv.injective h)
    simpa [positive, unequal, finFourSingletonSignPattern, G] using hsign
  have neg (i j : Fin 4) (different : i ≠ j) (hn : exceptionalTriangleSign i j = false) :
      B i j < 0 := by
    rw [entry]
    have hsign := (signs i j).trans hn
    have unequal : equiv i ≠ equiv j := fun h => different (equiv.injective h)
    have nonpositive : G (equiv i) (equiv j) ≤ 0 := by
      simpa [positive, unequal, finFourSingletonSignPattern, G] using hsign
    exact lt_of_le_of_ne nonpositive (strict _ _ unequal)
  have equality : B = singletonMatrix (-B 0 1) (-B 0 2) (B 0 3) (-B 1 0)
      (B 1 2) (-B 1 3) (B 2 0) (-B 2 1) (B 2 3) (B 3 0) (B 3 1) (-B 3 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [singletonMatrix, B, quittingSingletonMatrix]
  have detPositive' : 0 < B.det := by
    rw [reindex, Matrix.det_reindex_self]
    exact detPositive
  have product' : B.mulVec (x ∘ equiv) = axis (equiv.symm pivot) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, entry, Function.comp_apply]
    rw [equiv.sum_comp (fun j => G (equiv i) j * x j)]
    change G.mulVec x (equiv i) = axis (equiv.symm pivot) i
    rw [product]
    have heq : equiv i = pivot ↔ i = equiv.symm pivot := by
      constructor
      · intro h
        apply equiv.injective
        simpa using h
      · intro h
        simp [h]
    simp [axis, Pi.single_apply, heq]
  apply quittingGame_exists_uniformEquilibriumPayoff_of_reindex equiv.symm reward
  exact exists_uniformPayoff_of_labeled_positive_axis labeled equality
    (neg_pos.mpr (neg 0 1 (by decide) (by decide)))
    (neg_pos.mpr (neg 0 2 (by decide) (by decide)))
    (pos 0 3 (by decide) (by decide))
    (neg_pos.mpr (neg 1 0 (by decide) (by decide)))
    (pos 1 2 (by decide) (by decide))
    (neg_pos.mpr (neg 1 3 (by decide) (by decide)))
    (pos 2 0 (by decide) (by decide))
    (neg_pos.mpr (neg 2 1 (by decide) (by decide)))
    (pos 2 3 (by decide) (by decide))
    (pos 3 0 (by decide) (by decide))
    (pos 3 1 (by decide) (by decide))
    (neg_pos.mpr (neg 3 2 (by decide) (by decide)))
    detPositive' (equiv.symm pivot) (x ∘ equiv) (fun i => xPositive (equiv i)) product'

end GameTheory.FinFourExceptionalSingletonOrbit
