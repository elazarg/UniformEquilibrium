/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import Research.Quitting.FinFourSingletonSignVertices
import UniformEquilibrium.Quitting.Classification.LCP.FourPlayerSingletonColumnBlockers
import UniformEquilibrium.Quitting.Classification.LCP.SingletonDegreeCriterion
import UniformEquilibrium.Quitting.Terminal.TerminalExploitabilityRewardRobustness

/-! # Strict singleton reduction for four-player quitting games -/

noncomputable section

namespace GameTheory

open QuittingLCPClassification Math.LinearProgramming
open ThreeCoreAmbientCarrierElimination FinFourSingletonSignCensus

private theorem exists_rat_close_ne (value : ℝ) (avoid : ℚ) {delta : ℝ}
    (hdelta : 0 < delta) : ∃ q : ℚ, |(q : ℝ) - value| < delta ∧ q ≠ avoid := by
  rcases le_total value (avoid : ℝ) with hle | hge
  · obtain ⟨q, hleft, hright⟩ := exists_rat_btwn (sub_lt_self value hdelta)
    refine ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩, ?_⟩
    exact fun heq => (not_lt_of_ge hle) (heq ▸ hright)
  · obtain ⟨q, hleft, hright⟩ := exists_rat_btwn (lt_add_of_pos_right value hdelta)
    refine ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩, ?_⟩
    exact fun heq => (not_lt_of_ge hge) (heq ▸ hleft)

/-- Rational reward tables are dense even when every centered entry other
than the player's own singleton is required to be nonzero. -/
theorem exists_rationalFinFourReward_close_strictCentered
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ q : {S : Finset (Fin 4) // S.Nonempty} → Fin 4 → ℚ,
      (∀ terminal i, |(q terminal i : ℝ) - reward terminal i| < delta) ∧
        ∀ terminal i, terminal ≠ quittingSingletonTerminal i →
          q terminal i ≠ q (quittingSingletonTerminal i) i := by
  classical
  choose baseline hbaseline using fun i : Fin 4 ↦
    exists_rat_close_ne (reward (quittingSingletonTerminal i) i) 0 hdelta
  choose nearby hnearby using fun terminal i ↦
    exists_rat_close_ne (reward terminal i) (baseline i) hdelta
  let q := fun terminal i ↦
    if terminal = quittingSingletonTerminal i then baseline i else nearby terminal i
  refine ⟨q, ?_, ?_⟩
  · intro terminal i
    by_cases heq : terminal = quittingSingletonTerminal i
    · subst terminal
      simpa only [q, ite_eq_left rfl] using (hbaseline i).1
    · simpa only [q, ite_eq_right heq] using (hnearby terminal i).1
  · intro terminal i hne
    simpa only [q, ite_eq_right hne, ite_eq_left rfl] using (hnearby terminal i).2

/-- It suffices to prove Fin4 existence for rational tables with every
off-diagonal singleton and every higher centered reward nonzero. -/
theorem finFourUniformPayoff_iff_rational_strictCentered :
    (∀ reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4),
      ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target) ↔
    ∀ q : {S : Finset (Fin 4) // S.Nonempty} → Fin 4 → ℚ,
      (∀ terminal i, terminal ≠ quittingSingletonTerminal i →
        q terminal i ≠ q (quittingSingletonTerminal i) i) →
      ∃ target, (quittingGame (fun terminal i ↦ (q terminal i : ℝ))).IsUniformEquilibriumPayoff
        none target := by
  constructor
  · intro h q _
    exact h fun terminal i ↦ (q terminal i : ℝ)
  · intro h reward
    apply exists_uniformEquilibriumPayoff_of_arbitrarily_close_reward_tables
    intro delta hdelta
    obtain ⟨q, hclose, hstrict⟩ := exists_rationalFinFourReward_close_strictCentered reward hdelta
    exact ⟨_, fun terminal i ↦ (hclose terminal i).le, h q hstrict⟩

/-- The ambient singleton matrix of a Fin4 counterexample satisfies standard
Q, full R₀, and degree one. -/
theorem finFourSingletonMatrix_standardQ_r0Degree_of_noUniform
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (hno : ¬ ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target) :
    IsStandardQMatrix (quittingSingletonMatrix reward) ∧
      ∃ hR0 : IsR0Matrix (quittingSingletonMatrix reward),
        r0Degree (quittingSingletonMatrix reward) hR0 = 1 := by
  have hcore := normalCore_eq_univ_of_fourPlayer_not_exists_uniformEquilibriumPayoff
    reward (by simp) hno
  have hside := standardQMatrixSide_of_not_exists_uniformEquilibriumPayoff reward hno
  have hmatrix : normalizedSoloMatrix reward = quittingSingletonMatrix reward := by
    funext who owner
    exact normalized_singletonMatrix_eq_quittingSingletonMatrix reward who owner
  have hQ := isStandardQMatrix_reindexMatrix
    (fullNormalCoreEquiv (normalizedSoloMatrix reward) hcore)
    (normalPlayerMatrix (normalizedSoloMatrix reward)) hside.normal_standardQ
  rw [reindex_normalPlayerMatrix_fullNormalCoreEquiv, hmatrix] at hQ
  have hhom := (exists_singletonColumnBlockerCertificate_of_fourPlayer_noUniform
    reward (by simp) hno).1
  rw [hmatrix] at hhom
  have hR0 := (isR0Matrix_iff_not_singletonLCPFeasible (quittingSingletonMatrix reward)).mpr hhom
  exact ⟨hQ, hR0, singleton_r0Degree_eq_one_of_no_uniformPayoff reward hR0 hno⟩

/-- Every row of a strict Fin4 counterexample has both signs, and every
column has a negative entry. -/
theorem finFourSingletonMatrix_rowColumnSigns_of_noUniform
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (hstrict : ∀ i j, i ≠ j → quittingSingletonMatrix reward i j ≠ 0)
    (hno : ¬ ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target) :
    (∀ i, ∃ j, 0 < quittingSingletonMatrix reward i j) ∧
      (∀ i, ∃ j, quittingSingletonMatrix reward i j < 0) ∧
      ∀ j, ∃ i, quittingSingletonMatrix reward i j < 0 := by
  have hcore := normalCore_eq_univ_of_fourPlayer_not_exists_uniformEquilibriumPayoff
    reward (by simp) hno
  have hmatrix : normalizedSoloMatrix reward = quittingSingletonMatrix reward := by
    funext who owner
    exact normalized_singletonMatrix_eq_quittingSingletonMatrix reward who owner
  have hdiag : ∀ i, quittingSingletonMatrix reward i i = 0 := by
    intro i
    simp [quittingSingletonMatrix]
  obtain ⟨hQ, hR0, _⟩ := finFourSingletonMatrix_standardQ_r0Degree_of_noUniform reward hno
  refine ⟨exists_positive_entry_in_row_of_standardQ _ hQ, ?_, ?_⟩
  · intro i
    have hmem : i ∈ normalCore (normalizedSoloMatrix reward) := by
      rw [hcore]
      exact Finset.mem_univ i
    obtain ⟨j, _, hne, hle⟩ := exists_core_blocker_of_mem_normalCore _ hmem
    rw [hmatrix] at hle
    exact ⟨j, lt_of_le_of_ne hle (hstrict i j hne.symm)⟩
  · exact exists_negative_entry_in_column_of_noHomogeneous _ hdiag
      ((isR0Matrix_iff_not_singletonLCPFeasible _).mp hR0)

/-- Record the positive singleton comparisons. The strict census uses this
encoding on tables with no off-diagonal zero comparison. -/
def finFourSingletonSignPattern
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)) : StrictSignPattern :=
  fun i j ↦ decide (0 < quittingSingletonMatrix reward i j)

private theorem singleton_indices_ne_of_ne_zero
    {reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)}
    {i j : Fin 4} (hnz : quittingSingletonMatrix reward i j ≠ 0) : i ≠ j := by
  intro heq
  subst j
  exact hnz (by simp [quittingSingletonMatrix])

private theorem singleton_sign_eq_false_of_neg
    {reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)}
    {i j : Fin 4} (hn : quittingSingletonMatrix reward i j < 0) :
    finFourSingletonSignPattern reward i j = false := by
  simp [finFourSingletonSignPattern, hn.not_gt]

private theorem singleton_sign_diagonal
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)) (i : Fin 4) :
    finFourSingletonSignPattern reward i i = false := by
  simp [finFourSingletonSignPattern, quittingSingletonMatrix]

/-- A strict Fin4 counterexample passes the row and column sign screen. -/
theorem finFourSingletonSign_rowColumnScreen_of_noUniform
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (hstrict : ∀ i j, i ≠ j → quittingSingletonMatrix reward i j ≠ 0)
    (hno : ¬ ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target) :
    rowColumnScreen (finFourSingletonSignPattern reward) = true := by
  obtain ⟨hpositive, hnegative, hcolumn⟩ :=
    finFourSingletonMatrix_rowColumnSigns_of_noUniform reward hstrict hno
  refine rowColumnScreen_of_witnesses _ ?_ ?_ ?_
  · intro i
    obtain ⟨j, hj⟩ := hpositive i
    exact ⟨j, singleton_indices_ne_of_ne_zero (ne_of_gt hj),
      by simp [finFourSingletonSignPattern, hj]⟩
  · intro i
    obtain ⟨j, hj⟩ := hnegative i
    exact ⟨j, singleton_indices_ne_of_ne_zero (ne_of_lt hj), singleton_sign_eq_false_of_neg hj⟩
  · intro j
    obtain ⟨i, hi⟩ := hcolumn j
    exact ⟨i, singleton_indices_ne_of_ne_zero (ne_of_lt hi), singleton_sign_eq_false_of_neg hi⟩

/-- Every strict Fin4 counterexample is in one of the 37 canonical classes
provided by the row and column sign screen. -/
theorem finFourSingletonSign_mem_rowColumnClasses_of_noUniform
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (hstrict : ∀ i j, i ≠ j → quittingSingletonMatrix reward i j ≠ 0)
    (hno : ¬ ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target) :
    canonicalCode (finFourSingletonSignPattern reward) ∈ rowColumnClasses :=
  canonicalCode_mem_rowColumnClasses _ (singleton_sign_diagonal reward)
    (finFourSingletonSign_rowColumnScreen_of_noUniform reward hstrict hno)

/-- Add the reciprocal-pair and cycle tests to the checked row and column screen. -/
theorem finFourSingletonSign_initialScreen_of_noUniform_of_pair_cycle
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (hstrict : ∀ i j, i ≠ j → quittingSingletonMatrix reward i j ≠ 0)
    (hno : ¬ ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target)
    (hpair : ∃ i j, quittingSingletonMatrix reward i j < 0 ∧
      quittingSingletonMatrix reward j i < 0)
    (hcycle : excludesNegativeChordCycle (finFourSingletonSignPattern reward) = true) :
    initialScreen (finFourSingletonSignPattern reward) = true := by
  refine initialScreen_of_rowColumnScreen _
    (finFourSingletonSign_rowColumnScreen_of_noUniform reward hstrict hno) ?_ hcycle
  obtain ⟨i, j, hij, hji⟩ := hpair
  exact ⟨i, j, singleton_indices_ne_of_ne_zero (ne_of_lt hij),
    singleton_sign_eq_false_of_neg hij, singleton_sign_eq_false_of_neg hji⟩

/-- Classification under the real sign hypotheses that remain to be produced.
The finite enumeration and the row and column tests are consequences. -/
theorem finFourSingletonSign_mem_strictClasses_of_noUniform_of_screens
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (hstrict : ∀ i j, i ≠ j → quittingSingletonMatrix reward i j ≠ 0)
    (hno : ¬ ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target)
    (hpair : ∃ i j, quittingSingletonMatrix reward i j < 0 ∧
      quittingSingletonMatrix reward j i < 0)
    (hcycle : excludesNegativeChordCycle (finFourSingletonSignPattern reward) = true)
    (hdegree : degreeScreen (finFourSingletonSignPattern reward) = true)
    (htriangle : canonicalCode (finFourSingletonSignPattern reward) ≠ exceptionalCode) :
    canonicalCode (finFourSingletonSignPattern reward) ∈ strictClasses := by
  have hinit := finFourSingletonSign_initialScreen_of_noUniform_of_pair_cycle
    reward hstrict hno hpair hcycle
  apply canonicalCode_mem_strictClasses_of_survives
  · exact singleton_sign_diagonal reward
  · simp [survives, hinit, hdegree, htriangle]

/-- The real degree screen follows from a positive full axis at the actual
singleton comparison matrix of a strict counterexample. -/
theorem finFourSingletonSign_degreeScreen_of_noUniform_of_positive_axis
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (hstrict : ∀ i j, i ≠ j → quittingSingletonMatrix reward i j ≠ 0)
    (hno : ¬ ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target)
    (detPositive : 0 < (quittingSingletonMatrix reward).det)
    (pivot : Fin 4) (x : Fin 4 → ℝ) (xPositive : ∀ i, 0 < x i)
    (axisProduct : (quittingSingletonMatrix reward).mulVec x =
      FinFourPositiveAxisDegree.axis pivot) :
    degreeScreen (finFourSingletonSignPattern reward) = true := by
  obtain ⟨_, r0, degree⟩ := finFourSingletonMatrix_standardQ_r0Degree_of_noUniform reward hno
  exact degreeScreen_of_positive_axis (quittingSingletonMatrix reward)
    (fun i => by simp [quittingSingletonMatrix]) hstrict r0 degree detPositive pivot x
    xPositive axisProduct (finFourSingletonSign_rowColumnScreen_of_noUniform reward hstrict hno)

/-- A strict counterexample passes the complete finite census if its original
table supplies the pair, cycle, positive-axis and exceptional-orbit conditions. -/
theorem finFourSingletonSign_mem_strictClasses_of_noUniform_of_positive_axis
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (hstrict : ∀ i j, i ≠ j → quittingSingletonMatrix reward i j ≠ 0)
    (hno : ¬ ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target)
    (hpair : ∃ i j, quittingSingletonMatrix reward i j < 0 ∧
      quittingSingletonMatrix reward j i < 0)
    (hcycle : excludesNegativeChordCycle (finFourSingletonSignPattern reward) = true)
    (detPositive : 0 < (quittingSingletonMatrix reward).det)
    (pivot : Fin 4) (x : Fin 4 → ℝ) (xPositive : ∀ i, 0 < x i)
    (axisProduct : (quittingSingletonMatrix reward).mulVec x =
      FinFourPositiveAxisDegree.axis pivot)
    (htriangle : canonicalCode (finFourSingletonSignPattern reward) ≠ exceptionalCode) :
    canonicalCode (finFourSingletonSignPattern reward) ∈ strictClasses :=
  finFourSingletonSign_mem_strictClasses_of_noUniform_of_screens reward hstrict hno hpair hcycle
    (finFourSingletonSign_degreeScreen_of_noUniform_of_positive_axis reward hstrict hno
      detPositive pivot x xPositive axisProduct) htriangle

/-- Fin4 existence is equivalent to existence on rational strict centered
tables in the 37 classes forced by the checked row and column screen. -/
theorem finFourUniformPayoff_iff_rational_strictCentered_rowColumnClasses :
    (∀ reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4),
      ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target) ↔
    ∀ q : {S : Finset (Fin 4) // S.Nonempty} → Fin 4 → ℚ,
      (∀ terminal i, terminal ≠ quittingSingletonTerminal i →
        q terminal i ≠ q (quittingSingletonTerminal i) i) →
      canonicalCode (finFourSingletonSignPattern (fun terminal i ↦ (q terminal i : ℝ))) ∈
        rowColumnClasses →
      ∃ target, (quittingGame (fun terminal i ↦ (q terminal i : ℝ))).IsUniformEquilibriumPayoff
        none target := by
  constructor
  · intro h q _ _
    exact h fun terminal i ↦ (q terminal i : ℝ)
  · intro h
    apply finFourUniformPayoff_iff_rational_strictCentered.mpr
    intro q hstrict
    by_contra hno
    have hmatrix : ∀ i j : Fin 4, i ≠ j →
        quittingSingletonMatrix (fun terminal k ↦ (q terminal k : ℝ)) i j ≠ 0 := by
      intro i j hij
      have hterminal : quittingSingletonTerminal j ≠ quittingSingletonTerminal i := by
        intro heq
        have sets := congrArg Subtype.val heq
        exact hij (by simpa [quittingSingletonTerminal] using sets.symm)
      have hunequal := hstrict (quittingSingletonTerminal j) i hterminal
      change (q (quittingSingletonTerminal j) i : ℝ) -
        (q (quittingSingletonTerminal i) i : ℝ) ≠ 0
      exact sub_ne_zero.mpr (by exact_mod_cast hunequal)
    exact hno (h q hstrict (finFourSingletonSign_mem_rowColumnClasses_of_noUniform _ hmatrix hno))

end GameTheory
