/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import Research.Quitting.FinFourAxisSignCoverage
import Research.Quitting.FinFourGenericAxisCoverage
import Research.Quitting.FinFourGenericSingletonDensity
import Research.Quitting.FinFourStrictSingletonReduction
import UniformEquilibrium.Quitting.Classification.LCP.ThreeCore.StrictInversePassiveRowCycle

/-! # A full positive coordinate axis in a generic Fin4 counterexample -/

noncomputable section

namespace GameTheory.FinFourPositiveAxisDegree

open Math.LinearProgramming Matrix QuittingLCPClassification FinFourSingletonSignCensus
open Math.LinearProgramming.ThreeCycleInverseFormulas

private abbrev Reward := {S : Finset Player // S.Nonempty} → Payoff Player

private theorem remaining_roles {h o : Player} (different : h ≠ o) :
    ∃ p r : Player, p ≠ h ∧ p ≠ r ∧ h ≠ r ∧ p ≠ o ∧ r ≠ o := by
  fin_cases h <;> fin_cases o <;> first | contradiction | decide

private theorem encoded_sign_strict (reward : Reward)
    (strict : ∀ i j, i ≠ j → quittingSingletonMatrix reward i j ≠ 0)
    {i j : Player} (different : i ≠ j) :
    FinFourSingletonSignCensus.sign (finFourSingletonSignPattern reward) i j =
      (SignType.sign (quittingSingletonMatrix reward i j) : ℤ) := by
  rcases lt_or_gt_of_ne (strict i j different) with negative | positive
  · simp [FinFourSingletonSignCensus.sign, finFourSingletonSignPattern, different,
      negative.not_gt, sign_neg negative]
  · simp [FinFourSingletonSignCensus.sign, finFourSingletonSignPattern, different,
      positive, sign_pos positive]

private theorem eligible_of_positiveTripleAxisRoot (reward : Reward)
    (strict : ∀ i j, i ≠ j → quittingSingletonMatrix reward i j ≠ 0)
    {h o : Player} (different : h ≠ o)
    (root : PositiveTripleAxisRoot (quittingSingletonMatrix reward) h o)
    (p r : {i : Player // i ≠ o}) (ph : p ≠ ⟨h, different⟩)
    (pr : p ≠ r) (hr : ⟨h, different⟩ ≠ r) :
    eligibleAxisTriple (finFourSingletonSignPattern reward) p h r o = true := by
  let M := quittingSingletonMatrix reward
  have ph' : (p : Player) ≠ h := fun eq => ph (Subtype.ext eq)
  have pr' : (p : Player) ≠ r := fun eq => pr (Subtype.ext eq)
  have hr' : h ≠ r := fun eq => hr (Subtype.ext eq)
  let T := principalTriple M o
  let label := labelTriple p ⟨h, different⟩ r ph pr hr
  let rhs : {i : Player // i ≠ o} → ℝ := fun i => axis h i
  have pullback : rhs ∘ label = Pi.single 1 (1 : ℝ) := by
    funext i
    fin_cases i <;> simp [rhs, label, axis, ph', hr'.symm]
  have reindexed := Matrix.cramer_submatrix_equiv T label (rhs ∘ label)
  have compose : (rhs ∘ label) ∘ label.symm = rhs := by
    funext i
    simp
  change (T.submatrix label label).cramer (rhs ∘ label) =
    T.cramer ((rhs ∘ label) ∘ label.symm) ∘ label at reindexed
  rw [compose, pullback] at reindexed
  have cramer (k : Fin 3) :
      0 < (T.submatrix label label).cramer (Pi.single 1 1) k := by
    rw [reindexed]
    exact root.child_cramer_pos (label k)
  have adjugate (k : Fin 3) : 0 < (T.submatrix label label).adjugate k 1 := by
    simpa only [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_single,
      MulOpposite.op_one, one_smul, Matrix.col_apply] using cramer k
  have first : 0 < M p r * M r h := by
    have hp := adjugate 0
    rw [Matrix.adjugate_fin_three] at hp
    simpa [T, label, principalTriple, Matrix.toSquareBlockProp, M, quittingSingletonMatrix]
      using hp
  have middle : M p r * M r p < 0 := by
    have hp := adjugate 1
    rw [Matrix.adjugate_fin_three] at hp
    simpa [T, label, principalTriple, Matrix.toSquareBlockProp, M, quittingSingletonMatrix]
      using hp
  have last : 0 < M p h * M r p := by
    have hp := adjugate 2
    rw [Matrix.adjugate_fin_three] at hp
    simpa [T, label, principalTriple, Matrix.toSquareBlockProp, M, quittingSingletonMatrix]
      using hp
  have determinant := root.positive_det
  rw [principalTriple_det_eq_cyclic_sum M
    (fun i => by simp [M, quittingSingletonMatrix]) p ⟨h, different⟩ r ph pr hr] at determinant
  have signs (i j : Player) (different : i ≠ j) :=
    encoded_sign_strict reward strict different
  have count : 0 < M p h * M h r * M r p ∨ 0 < M p r * M r h * M h p := by
    by_contra! neither
    linarith
  have roles : distinctAxisRoles p h r o = true := by
    simp [distinctAxisRoles, ph', pr', p.property, hr', different, r.property]
  simp only [eligibleAxisTriple, roles, Bool.true_and,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  rw [signs _ _ ph', signs _ _ pr', signs _ _ hr', signs _ _ hr'.symm,
    signs _ _ pr'.symm, signs _ _ ph'.symm]
  simp only [← SignType.coe_mul, ← sign_mul]
  change (((0 < (SignType.sign (M p r * M r h) : ℤ) ∧
      (SignType.sign (M p r * M r p) : ℤ) < 0) ∧
      0 < (SignType.sign (M p h * M r p) : ℤ)) ∧
      (0 < (SignType.sign (M p h * M h r * M r p) : ℤ) ∨
        0 < (SignType.sign (M p r * M r h * M h p) : ℤ)))
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · norm_num [sign_pos first]
  · norm_num [sign_neg middle]
  · norm_num [sign_pos last]
  · rcases count with hp | hp
    · left
      norm_num [sign_pos hp]
    · right
      norm_num [sign_pos hp]

private theorem soloDifference_eq_comparison (reward : Reward) (who owner : Player) :
    quittingSoloReward reward owner who - quittingSoloReward reward who who =
      quittingSingletonMatrix reward who owner := by
  rw [← normalizedSoloMatrix_eq_soloReward_sub]
  exact normalized_singletonMatrix_eq_quittingSingletonMatrix reward who owner

private theorem deletedSoloDifference_eq (reward : Reward) (o : Player)
    (who owner : {i : Player // i ≠ o}) :
    quittingSoloReward (quittingDeleteReward reward (· = o)) owner who -
        quittingSoloReward (quittingDeleteReward reward (· = o)) who who =
      quittingSingletonMatrix reward who.1 owner.1 := by
  have solo (x y : {i : Player // i ≠ o}) :
      quittingSoloReward (quittingDeleteReward reward (· = o)) x y =
        quittingSoloReward reward x.1 y.1 :=
    quittingDeleteReward_singletonTerminal _ _ _ _
  rw [solo, solo, soloDifference_eq_comparison]

private theorem negative_of_encoded (reward : Reward)
    (strict : ∀ i j, i ≠ j → quittingSingletonMatrix reward i j ≠ 0)
    {i j : Player} (encoded : negative (finFourSingletonSignPattern reward) i j = true) :
    quittingSingletonMatrix reward i j < 0 := by
  simp [negative, finFourSingletonSignPattern] at encoded
  exact lt_of_le_of_ne encoded.2 (strict i j encoded.1)

private theorem positive_of_encoded (reward : Reward)
    {i j : Player} (encoded : positive (finFourSingletonSignPattern reward) i j = true) :
    0 < quittingSingletonMatrix reward i j := by
  simp [positive, finFourSingletonSignPattern] at encoded
  exact encoded.2

/-- A triple covering the middle coordinate axis, with the directed signs and
a suitably signed outside row, gives a fixed uniform payoff for the actual game. -/
theorem exists_uniformPayoff_of_passive_axisTriple (reward : Reward)
    (strict : ∀ i j, i ≠ j → quittingSingletonMatrix reward i j ≠ 0)
    {h o : Player} (different : h ≠ o)
    (root : PositiveTripleAxisRoot (quittingSingletonMatrix reward) h o)
    (p r : {i : Player // i ≠ o}) (ph : p ≠ ⟨h, different⟩)
    (pr : p ≠ r) (hr : ⟨h, different⟩ ≠ r)
    (passive : passiveAxisTriple (finFourSingletonSignPattern reward) p h r o = true) :
    ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target := by
  classical
  simp only [passiveAxisTriple, Bool.and_eq_true] at passive
  obtain ⟨⟨⟨⟨⟨⟨⟨phSign, prSign⟩, hpSign⟩, hrSign⟩, rpSign⟩, rhSign⟩, opSign⟩,
    orSign⟩ := passive
  let M := quittingSingletonMatrix reward
  let label := labelTriple p ⟨h, different⟩ r ph pr hr
  let a := -M p h
  let b := M p r
  let c := M h p
  let d := -M h r
  let e := -M r p
  let f := M r h
  let u := -M o p
  let w := M o r
  have ha : 0 < a := neg_pos.mpr (negative_of_encoded reward strict phSign)
  have hb : 0 < b := positive_of_encoded reward prSign
  have hc : 0 < c := positive_of_encoded reward hpSign
  have hd : 0 < d := neg_pos.mpr (negative_of_encoded reward strict hrSign)
  have he : 0 < e := neg_pos.mpr (negative_of_encoded reward strict rpSign)
  have hf : 0 < f := positive_of_encoded reward rhSign
  have hu : 0 < u := neg_pos.mpr (negative_of_encoded reward strict opSign)
  have hw : 0 < w := positive_of_encoded reward orSign
  let child := principalTriple M o
  let T := directedCycleMatrix a b c d e f
  have childLabel : child.submatrix label label = T := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [child, T, label, principalTriple,
      Matrix.toSquareBlockProp, directedCycleMatrix, a, b, c, d, e, f, M, quittingSingletonMatrix]
  have gap : 0 < cycleGap a b c d e f := by
    rw [← directedCycleMatrix_det]
    change 0 < T.det
    rw [← childLabel, Matrix.det_submatrix_equiv_self]
    exact root.positive_det
  let deleted := quittingDeleteReward reward (· = o)
  let reward3 := quittingRewardReindex label.symm deleted
  have matrix3 : normalizedSoloMatrix reward3 = T := by
    funext i j
    rw [← childLabel, normalizedSoloMatrix_eq_soloReward_sub]
    have solo (x y : Fin 3) :
        quittingSoloReward reward3 x y = quittingSoloReward deleted (label x) (label y) := by
      simp [reward3, quittingSoloReward, quittingCoalitionEquiv]
    rw [solo, solo]
    exact deletedSoloDifference_eq reward o (label i) (label j)
  let x : Fin 3 → ℝ := fun i => root.point (label i)
  have action : T.mulVec x = Pi.single 1 1 := by
    rw [← childLabel, Matrix.submatrix_mulVec_equiv]
    have comp : x ∘ label.symm = fun i : {j : Player // j ≠ o} => root.point i := by
      funext i
      simp [x]
    rw [comp, root.child_action]
    have ph' : (p : Player) ≠ h := fun eq => ph (Subtype.ext eq)
    have rh' : (r : Player) ≠ h := fun eq => hr (Subtype.ext eq.symm)
    funext i
    fin_cases i <;> simp [label, axis, ph', rh']
  let outside : Fin 3 → ℝ := fun j => M o (label j)
  let time := M.mulVec root.point o
  have timePositive : 0 < time := root.outside_action_pos different
  have outsideDot : outside ⬝ᵥ x = time := by
    change (∑ j, M o (label j) * root.point (label j)) = ∑ j, M o j * root.point j
    rw [label.sum_comp (fun j : {i : Player // i ≠ o} => M o j * root.point j)]
    rw [← Finset.sum_subtype (Finset.univ.filter (· ≠ o))
      (fun j => by simp) (fun j => M o j * root.point j), Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases different : j ≠ o
    · simp [different]
    · simp [not_ne_iff.mp different, root.point_omitted]
  let weights : Fin 3 → ℝ := ![(d * time + w) / b, time, (c * time + u) / e]
  have nonnegative (i : Fin 3) : 0 ≤ weights i := by
    fin_cases i
    · exact (div_pos (add_pos (mul_pos hd timePositive) hw) hb).le
    · exact timePositive.le
    · exact (div_pos (add_pos (mul_pos hc timePositive) hu) he).le
  have first : (weights ᵥ* T) 0 = outside 0 := by
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, T, directedCycleMatrix, weights,
      outside, label, u]
    field_simp [he.ne']
    ring
  have last : (weights ᵥ* T) 2 = outside 2 := by
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, T, directedCycleMatrix, weights,
      outside, label, w]
    field_simp [hb.ne']
    ring
  have dot : (weights ᵥ* T) ⬝ᵥ x = outside ⬝ᵥ x := by
    rw [← dotProduct_mulVec, action, dotProduct_single, mul_one, outsideDot]
    rfl
  have middle : (weights ᵥ* T) 1 = outside 1 := by
    simp only [dotProduct, Fin.sum_univ_three, first, last] at dot
    have difference : ((weights ᵥ* T) 1 - outside 1) * x 1 = 0 := by
      nlinarith only [dot]
    have pivotPos : 0 < x 1 := (root.support h).mpr different
    exact sub_eq_zero.mp ((mul_eq_zero.mp difference).resolve_right pivotPos.ne')
  have factor : weights ᵥ* T = outside := by
    funext i
    fin_cases i
    · exact first
    · exact middle
    · exact last
  have factors : PassiveSingletonRowFactorization reward (· = o) := by
    refine ⟨fun _ q => weights (label.symm q), fun _ q _ => nonnegative _, ?_⟩
    intro observer observerDeleted owner
    change observer = o at observerDeleted
    subst observer
    obtain ⟨idx, rfl⟩ := label.surjective owner
    rw [soloDifference_eq_comparison, ← label.sum_comp]
    simp only [label.symm_apply_apply, deletedSoloDifference_eq]
    have eq := congrFun factor idx
    rw [← childLabel, Matrix.vecMul, dotProduct] at eq
    exact eq.symm
  let cycle := rightSingletonCycle_of_directedSoloMatrix reward3 a b c d e f
    ha hb hc hd he hf gap matrix3
  let childCert := RightSingletonCycle.toBalancedCertificate_reindex deleted label.symm cycle
  let ambient := factors.certificate childCert
  exact ⟨ambient.coarse 0, ambient.isUniformEquilibriumPayoff⟩

/-- If every eligible triple at this specified axis admits a passive outside
player, a generic counterexample has a strictly positive inverse column there. -/
theorem positive_axis_of_all_eligible_passive (reward : Reward)
    (generic : IsFinFourGenericSingletonMatrix (quittingSingletonMatrix reward))
    (none : ¬ ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target)
    (h : Player) (passive : ∀ p r o, eligibleAxisTriple (finFourSingletonSignPattern reward)
      p h r o = true → passiveAxisTriple (finFourSingletonSignPattern reward) p h r o = true ∨
        passiveAxisTriple (finFourSingletonSignPattern reward) r h p o = true) :
    0 < (quittingSingletonMatrix reward).det ∧ ∃ x, (∀ i, 0 < x i) ∧
      (quittingSingletonMatrix reward).mulVec x = axis h := by
  by_contra missing
  obtain ⟨_, r0, degree⟩ := finFourSingletonMatrix_standardQ_r0Degree_of_noUniform reward none
  obtain ⟨o, ⟨root⟩⟩ := exists_positiveTripleAxisRoot_of_no_positive_full_axis_at
    (fun i => by simp [quittingSingletonMatrix]) generic.1 generic.2.1 generic.2.2
    r0 degree h missing
  have different := root.pivot_ne_of_r0 r0
  obtain ⟨p, r, ph, pr, hr, po, ro⟩ := remaining_roles different
  let P : {i : Player // i ≠ o} := ⟨p, po⟩
  let R : {i : Player // i ≠ o} := ⟨r, ro⟩
  have ph' : P ≠ ⟨h, different⟩ := fun eq => ph (congrArg Subtype.val eq)
  have pr' : P ≠ R := fun eq => pr (congrArg Subtype.val eq)
  have hr' : (⟨h, different⟩ : {i : Player // i ≠ o}) ≠ R := fun eq => hr (congrArg Subtype.val eq)
  rcases passive p r o (eligible_of_positiveTripleAxisRoot reward generic.1 different root
    P R ph' pr' hr') with first | second
  · exact none (exists_uniformPayoff_of_passive_axisTriple reward generic.1 different root
      P R ph' pr' hr' first)
  · exact none (exists_uniformPayoff_of_passive_axisTriple reward generic.1 different root
      R P hr'.symm pr'.symm ph'.symm second)

/-- A generic strict Fin4 counterexample with a reciprocally negative singleton
pair has positive determinant and a full positive coordinate-axis preimage. -/
theorem det_pos_and_exists_positive_axis_of_generic_noUniform (reward : Reward)
    (generic : IsFinFourGenericSingletonMatrix (quittingSingletonMatrix reward))
    (negativePair : ∃ i j, i ≠ j ∧ finFourSingletonSignPattern reward i j = false ∧
      finFourSingletonSignPattern reward j i = false)
    (none : ¬ ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target) :
    0 < (quittingSingletonMatrix reward).det ∧
      ∃ h x, (∀ i, 0 < x i) ∧ (quittingSingletonMatrix reward).mulVec x = axis h := by
  by_contra noFull
  obtain ⟨strict, detNonzero, adjugateNonzero⟩ := generic
  obtain ⟨_, r0, degree⟩ := finFourSingletonMatrix_standardQ_r0Degree_of_noUniform reward none
  have diagonal (i : Player) : quittingSingletonMatrix reward i i = 0 := by
    simp [quittingSingletonMatrix]
  have cover (h : Player) : ∃ o, Nonempty
      (PositiveTripleAxisRoot (quittingSingletonMatrix reward) h o) :=
    exists_positiveTripleAxisRoot_of_no_positive_full_axis
      diagonal strict detNonzero adjugateNonzero r0 degree noFull h
  have labeled (h : Player) : ∃ (o : Player) (different : h ≠ o),
      ∃ (root : PositiveTripleAxisRoot (quittingSingletonMatrix reward) h o)
      (p r : {i : Player // i ≠ o}),
      ∃ (ph : p ≠ ⟨h, different⟩) (pr : p ≠ r) (hr : ⟨h, different⟩ ≠ r),
        eligibleAxisTriple (finFourSingletonSignPattern reward) p h r o = true := by
    obtain ⟨o, ⟨root⟩⟩ := cover h
    have different := root.pivot_ne_of_r0 r0
    obtain ⟨p, r, ph, pr, hr, po, ro⟩ := remaining_roles different
    have ph' : (⟨p, po⟩ : {i : Player // i ≠ o}) ≠ ⟨h, different⟩ :=
      fun eq => ph (congrArg Subtype.val eq)
    have pr' : (⟨p, po⟩ : {i : Player // i ≠ o}) ≠ ⟨r, ro⟩ :=
      fun eq => pr (congrArg Subtype.val eq)
    have hr' : (⟨h, different⟩ : {i : Player // i ≠ o}) ≠ ⟨r, ro⟩ :=
      fun eq => hr (congrArg Subtype.val eq)
    exact ⟨o, different, root, ⟨p, po⟩, ⟨r, ro⟩, ph', pr', hr',
      eligible_of_positiveTripleAxisRoot reward strict different root ⟨p, po⟩ ⟨r, ro⟩
        ph' pr' hr'⟩
  have mixed := finFourSingletonSign_rowColumnScreen_of_noUniform reward strict none
  obtain ⟨h, passive⟩ := exists_axis_all_eligible_passive (finFourSingletonSignPattern reward)
    (fun i => by simp [finFourSingletonSignPattern, diagonal]) mixed negativePair (by
      intro h
      obtain ⟨o, _, _, p, r, _, _, _, eligible⟩ := labeled h
      exact ⟨p, r, o, eligible⟩)
  obtain ⟨o, different, root, p, r, ph, pr, hr, eligible⟩ := labeled h
  apply none
  rcases passive p r o eligible with ordered | reversed
  · exact exists_uniformPayoff_of_passive_axisTriple reward strict different root p r
      ph pr hr ordered
  · exact exists_uniformPayoff_of_passive_axisTriple reward strict different root r p
      hr.symm pr.symm ph.symm reversed

end GameTheory.FinFourPositiveAxisDegree
