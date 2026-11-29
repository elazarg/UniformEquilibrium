/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import Mathlib.Data.Fintype.Powerset
import Research.Quitting.FinFourPositiveAxisProducer
import Research.Quitting.FinFourProperPrincipalQ
import UniformEquilibrium.Quitting.Classification.LCP.QuittingRewardReindex
import UniformEquilibrium.Quitting.Classification.PlayerReindex

/-! # Strict singleton graphs without a reciprocally negative pair -/

noncomputable section

namespace GameTheory.FinFourNonnegativeReciprocalPattern

open FinFourSingletonSignCensus FinFourPositiveAxisDegree
open QuittingLCPClassification Math.LinearProgramming
open FinFourProperPrincipalQ

private abbrev Reward := {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)

/-- Each proper nonempty principal has a nonnegative column. -/
def ProperNonnegativeColumns (s : StrictSignPattern) : Prop :=
  ∀ S : Finset (Fin 4), S.Nonempty → S ≠ Finset.univ →
    ∃ j ∈ S, ∀ i ∈ S, negative s i j = false

private instance (s : StrictSignPattern) : Decidable (ProperNonnegativeColumns s) := by
  unfold ProperNonnegativeColumns
  infer_instance

private def selector (s : StrictSignPattern) : Bool :=
  players.any fun i => players.any fun j => negative s i j && negative s j i

private def triangleRows : Fin 4 → Fin 16 := ![10, 12, 1, 6]

/-- Forward Hamiltonian order with one mutually positive chord. -/
def chordRows : Fin 4 → Fin 16 := ![6, 12, 9, 1]

/-- Forward Hamiltonian order in the strict tournament. -/
def tournamentRows : Fin 4 → Fin 16 := ![6, 12, 8, 1]

private def dispatchCheck (code : ℕ) : Bool :=
  let s := patternOfCode code
  !(rowColumnScreen s && !selector s) ||
    decide (ProperNonnegativeColumns s) || hasOrderedRowCode s triangleRows ||
    hasOrderedRowCode s chordRows || hasOrderedRowCode s tournamentRows

private abbrev dispatchBlock (x y : Fin 8) : Prop :=
  (List.range' (512 * x.val + 64 * y.val) 64).all dispatchCheck = true

private theorem dispatch_row0 (y : Fin 8) : dispatchBlock 0 y := by
  fin_cases y <;> decide +kernel

private theorem dispatch_row1 (y : Fin 8) : dispatchBlock 1 y := by
  fin_cases y <;> decide +kernel

private theorem dispatch_row2 (y : Fin 8) : dispatchBlock 2 y := by
  fin_cases y <;> decide +kernel

private theorem dispatch_row3 (y : Fin 8) : dispatchBlock 3 y := by
  fin_cases y <;> decide +kernel

private theorem dispatch_row4 (y : Fin 8) : dispatchBlock 4 y := by
  fin_cases y <;> decide +kernel

private theorem dispatch_row5 (y : Fin 8) : dispatchBlock 5 y := by
  fin_cases y <;> decide +kernel

private theorem dispatch_row6 (y : Fin 8) : dispatchBlock 6 y := by
  fin_cases y <;> decide +kernel

private theorem dispatch_row7 (y : Fin 8) : dispatchBlock 7 y := by
  fin_cases y <;> decide +kernel

private theorem dispatch_block (x y : Fin 8) : dispatchBlock x y := by
  fin_cases x
  · exact dispatch_row0 y
  · exact dispatch_row1 y
  · exact dispatch_row2 y
  · exact dispatch_row3 y
  · exact dispatch_row4 y
  · exact dispatch_row5 y
  · exact dispatch_row6 y
  · exact dispatch_row7 y

private theorem dispatch_of_lt {c : ℕ} (bound : c < 4096) : dispatchCheck c = true := by
  let x : Fin 8 := ⟨c / 512, by omega⟩
  let y : Fin 8 := ⟨c % 512 / 64, by omega⟩
  have hm : c ∈ List.range' (512 * x.val + 64 * y.val) 64 := by
    refine List.mem_range'.mpr ⟨c % 64, Nat.mod_lt _ (by decide), ?_⟩
    simp only [x, y, Nat.one_mul]
    omega
  exact List.all_eq_true.mp (dispatch_block x y) c hm

private def HasOrderedSigns (s : StrictSignPattern) (rows : Fin 4 → Fin 16) : Prop :=
  ∃ e : Fin 4 ≃ Fin 4, ∀ i j, positive s (e i) (e j) = (rows i).val.testBit j.val

/-- The finite dispatch is exhaustive after the checked row-column tests. -/
theorem no_negative_pair_dispatch (s : StrictSignPattern) (diagonal : ∀ i, s i i = false)
    (rows : rowColumnScreen s = true)
    (noPair : ¬ ∃ i j, i ≠ j ∧ s i j = false ∧ s j i = false) :
    ProperNonnegativeColumns s ∨ HasOrderedSigns s triangleRows ∨
      HasOrderedSigns s chordRows ∨ HasOrderedSigns s tournamentRows := by
  have absent : selector s = false := by
    cases h : selector s with
    | false => rfl
    | true =>
      obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h
      obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hi
      have witnesses : i ≠ j ∧ s i j = false ∧ s j i = false := by
        obtain ⟨ab, ba⟩ := Bool.and_eq_true_iff.mp hj
        simp [negative] at ab ba
        exact ⟨ab.1, ab.2, ba.2⟩
      exact False.elim (noPair ⟨i, j, witnesses⟩)
  have dispatch := dispatch_of_lt (codeOfPattern_lt s)
  unfold dispatchCheck at dispatch
  rw [patternOfCode_codeOfPattern s diagonal] at dispatch
  simp [rows, absent, Bool.or_eq_true] at dispatch
  rcases dispatch with ((good | tri) | chord) | tour
  · exact Or.inl good
  · exact Or.inr (Or.inl (exists_equiv_of_orderedRowCode s triangleRows tri))
  · exact Or.inr (Or.inr (Or.inl (exists_equiv_of_orderedRowCode s chordRows chord)))
  · exact Or.inr (Or.inr (Or.inr (exists_equiv_of_orderedRowCode s tournamentRows tour)))

private theorem qbar_exit (reward : Reward)
    (columns : ProperNonnegativeColumns (finFourSingletonSignPattern reward))
    (no : ¬ ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target) : False := by
  obtain ⟨hq, _, _⟩ := finFourSingletonMatrix_standardQ_r0Degree_of_noUniform reward no
  apply no
  apply exists_uniformPayoff_of_properPrincipalProjectiveQ reward hq
  intro S hS whole
  obtain ⟨j, hj, hnonnegative⟩ := columns S hS whole
  apply principal_projectiveQ_of_nonnegative_column _ S hj (by simp [quittingSingletonMatrix])
  intro i hi
  by_cases same : i = j
  · subst i
    simp [quittingSingletonMatrix]
  · have h := hnonnegative i hi
    exact (show 0 < quittingSingletonMatrix reward i j by
      simpa [negative, finFourSingletonSignPattern, same] using h).le

private theorem two_triangles_exit (reward : Reward)
    (generic : IsFinFourGenericSingletonMatrix (quittingSingletonMatrix reward))
    (signs : ∀ i j, positive (finFourSingletonSignPattern reward) i j =
      (triangleRows i).val.testBit j.val)
    (no : ¬ ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target) : False := by
  obtain ⟨strict, detNonzero, adjugateNonzero⟩ := generic
  let G := quittingSingletonMatrix reward
  have diag (i : Fin 4) : G i i = 0 := by simp [G, quittingSingletonMatrix]
  have pos (i j : Fin 4) (ne : i ≠ j) (value : (triangleRows i).val.testBit j.val = true) :
      0 < G i j := by
    have h := (signs i j).trans value
    simpa [positive, finFourSingletonSignPattern, ne, G] using h
  have neg (i j : Fin 4) (ne : i ≠ j) (value : (triangleRows i).val.testBit j.val = false) :
      G i j < 0 := by
    have h := (signs i j).trans value
    have hn : G i j ≤ 0 := by
      simpa [positive, finFourSingletonSignPattern, ne, G] using h
    exact lt_of_le_of_ne hn (strict i j ne)
  have other : (principalTriple G 2).det < 0 := by
    rw [principalTriple_det_eq_cyclic_sum G diag
      (⟨0, by decide⟩ : {i : Fin 4 // i ≠ 2}) ⟨1, by decide⟩ ⟨3, by decide⟩
      (by decide) (by decide) (by decide)]
    exact add_neg
      (mul_neg_of_pos_of_neg
        (mul_pos (pos 0 1 (by decide) (by decide)) (pos 1 3 (by decide) (by decide)))
        (neg 3 0 (by decide) (by decide)))
      (mul_neg_of_pos_of_neg
        (mul_pos (pos 0 3 (by decide) (by decide)) (pos 3 1 (by decide) (by decide)))
        (neg 1 0 (by decide) (by decide)))
  have noFull : ¬ (0 < G.det ∧ ∃ x, (∀ i, 0 < x i) ∧ G.mulVec x = axis 2) := by
    rintro ⟨det, x, xPos, xAction⟩
    exact other.not_ge (principalTriple_det_pos_at_positive_axis G det xPos xAction).le
  obtain ⟨_, r0, degree⟩ := finFourSingletonMatrix_standardQ_r0Degree_of_noUniform reward no
  obtain ⟨o, ⟨root⟩⟩ := exists_positiveTripleAxisRoot_of_no_positive_full_axis_at
    diag strict detNonzero adjugateNonzero r0 degree 2 noFull
  have different := root.pivot_ne_of_r0 r0
  have psgn (i j : Fin 4) (v : (triangleRows i).val.testBit j.val = true) :
      positive (finFourSingletonSignPattern reward) i j = true := (signs i j).trans v
  have nsgn (i j : Fin 4) (ne : i ≠ j) (v : (triangleRows i).val.testBit j.val = false) :
      negative (finFourSingletonSignPattern reward) i j = true := by
    simpa [negative, finFourSingletonSignPattern, ne, G] using (neg i j ne v).le
  fin_cases o
  · have active := mulVec_axis_at_pos G root.solution ((root.support 2).mpr different)
    have zero : root.point 0 = 0 := root.point_omitted
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      zero, diag, axis] at active
    linarith only [active,
      mul_neg_of_neg_of_pos (neg 2 1 (by decide) (by decide))
        ((root.support 1).mpr (by decide)),
      mul_neg_of_neg_of_pos (neg 2 3 (by decide) (by decide))
        ((root.support 3).mpr (by decide))]
  · apply no
    apply exists_uniformPayoff_of_passive_axisTriple reward strict different root
      ⟨0, by decide⟩ ⟨3, by decide⟩
      (fun eq => (by decide : (0 : Fin 4) ≠ 2) (congrArg Subtype.val eq)) (by decide)
      (fun eq => (by decide : (2 : Fin 4) ≠ 3) (congrArg Subtype.val eq))
    simp only [passiveAxisTriple, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨nsgn 0 2 (by decide) (by decide), psgn 0 3 (by decide)⟩,
      psgn 2 0 (by decide)⟩, nsgn 2 3 (by decide) (by decide)⟩,
      nsgn 3 0 (by decide) (by decide)⟩, psgn 3 2 (by decide)⟩,
      nsgn 1 0 (by decide) (by decide)⟩, psgn 1 3 (by decide)⟩
  · exact different rfl
  · apply no
    apply exists_uniformPayoff_of_passive_axisTriple reward strict different root
      ⟨0, by decide⟩ ⟨1, by decide⟩
      (fun eq => (by decide : (0 : Fin 4) ≠ 2) (congrArg Subtype.val eq)) (by decide)
      (fun eq => (by decide : (2 : Fin 4) ≠ 1) (congrArg Subtype.val eq))
    simp only [passiveAxisTriple, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨nsgn 0 2 (by decide) (by decide), psgn 0 1 (by decide)⟩,
      psgn 2 0 (by decide)⟩, nsgn 2 1 (by decide) (by decide)⟩,
      nsgn 1 0 (by decide) (by decide)⟩, psgn 1 2 (by decide)⟩,
      nsgn 3 0 (by decide) (by decide)⟩, psgn 3 1 (by decide)⟩

private theorem labeled_exit (reward : Reward)
    (generic : IsFinFourGenericSingletonMatrix (quittingSingletonMatrix reward))
    (rows : Fin 4 → Fin 16)
    (pattern : HasOrderedSigns (finFourSingletonSignPattern reward) rows)
    (exit : ∀ r : Reward, IsFinFourGenericSingletonMatrix (quittingSingletonMatrix r) →
      (∀ i j, positive (finFourSingletonSignPattern r) i j = (rows i).val.testBit j.val) →
      ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target) :
    ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target := by
  obtain ⟨e, signs⟩ := pattern
  let labeled := quittingRewardReindex e.symm reward
  let G := quittingSingletonMatrix reward
  let B := quittingSingletonMatrix labeled
  have matrix : B = Matrix.reindex e.symm e.symm G :=
    quittingSingletonMatrix_rewardReindex e.symm reward
  have entry (i j : Fin 4) : B i j = G (e i) (e j) := by
    rw [matrix]
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  have strict' (i j : Fin 4) (different : i ≠ j) : B i j ≠ 0 := by
    rw [entry]
    exact generic.1 _ _ (fun eq => different (e.injective eq))
  have det' : B.det ≠ 0 := by
    rw [matrix, Matrix.det_reindex_self]
    exact generic.2.1
  have adj' (i j : Fin 4) : B.adjugate i j ≠ 0 := by
    rw [matrix, Matrix.adjugate_reindex]
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using generic.2.2 (e i) (e j)
  have signs' (i j : Fin 4) : positive (finFourSingletonSignPattern labeled) i j =
      (rows i).val.testBit j.val := by
    have h := signs i j
    change positive (fun i j => decide (0 < B i j)) i j = _
    by_cases same : i = j
    · subst j
      simpa [positive] using h
    · have ne : e i ≠ e j := fun eq => same (e.injective eq)
      have rawBit : (i != j) = true := bne_iff_ne.mpr same
      have labelBit : (e i != e j) = true := bne_iff_ne.mpr ne
      simpa only [positive, rawBit, labelBit, Bool.true_and, finFourSingletonSignPattern,
        entry] using h
  exact quittingGame_exists_uniformEquilibriumPayoff_of_reindex e.symm reward
    (exit labeled ⟨strict', det', adj'⟩ signs')

/-- The finite reciprocal screen, Q-bar exit and two-triangle exit leave only
the two forward Hamiltonian reward chambers as inputs. -/
theorem exists_reciprocal_negative_of_generic_noUniform_of_hamiltonian
    (reward : Reward)
    (generic : IsFinFourGenericSingletonMatrix (quittingSingletonMatrix reward))
    (no : ¬ ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target)
    (hamiltonian : ∀ r : Reward, IsFinFourGenericSingletonMatrix (quittingSingletonMatrix r) →
      ((∀ i j, positive (finFourSingletonSignPattern r) i j = (chordRows i).val.testBit j.val) ∨
        (∀ i j, positive (finFourSingletonSignPattern r) i j =
          (tournamentRows i).val.testBit j.val)) →
        ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target) :
    ∃ i j, quittingSingletonMatrix reward i j < 0 ∧ quittingSingletonMatrix reward j i < 0 := by
  by_contra none
  let s := finFourSingletonSignPattern reward
  have diag (i : Fin 4) : s i i = false := by
    simp [s, finFourSingletonSignPattern, quittingSingletonMatrix]
  have rows := finFourSingletonSign_rowColumnScreen_of_noUniform reward generic.1 no
  have absent : ¬ ∃ i j, i ≠ j ∧ s i j = false ∧ s j i = false := by
    rintro ⟨i, j, different, hij, hji⟩
    have leij : quittingSingletonMatrix reward i j ≤ 0 := by
      simpa [s, finFourSingletonSignPattern] using hij
    have leji : quittingSingletonMatrix reward j i ≤ 0 := by
      simpa [s, finFourSingletonSignPattern] using hji
    exact none ⟨i, j, lt_of_le_of_ne leij (generic.1 i j different),
      lt_of_le_of_ne leji (generic.1 j i different.symm)⟩
  rcases no_negative_pair_dispatch s diag rows absent with columns | tri | chord | tour
  · exact qbar_exit reward columns no
  · apply no (labeled_exit reward generic triangleRows tri ?_)
    intro r rg signs
    by_contra rno
    exact two_triangles_exit r rg signs rno
  · exact no (labeled_exit reward generic chordRows chord
      (fun r rg signs => hamiltonian r rg (Or.inl signs)))
  · exact no (labeled_exit reward generic tournamentRows tour
      (fun r rg signs => hamiltonian r rg (Or.inr signs)))

end GameTheory.FinFourNonnegativeReciprocalPattern
