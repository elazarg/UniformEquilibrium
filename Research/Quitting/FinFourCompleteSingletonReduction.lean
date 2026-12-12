/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import Research.Quitting.CyclicSymmetricStationaryGapIVT
import Research.Quitting.FinFourExceptionalSingletonOrbit
import Research.Quitting.FinFourHamiltonianLabelNormalization
import Research.Quitting.FinFourHamiltonianTriple
import Research.Quitting.FinFourNegativeChordCycle
import UniformEquilibrium.Quitting.Stationary.OneSidedWeakUnitProducer

/-! # Reduction of the original Fin4 question to the singleton census

`finFour_native_participant_tails_at_every_singleton_pattern` selects a donor and recipient
from strict or tied singleton comparisons. With all other original receipts fixed, overwriting the
recipient's payoff on their joint exit gives an original uniform-equilibrium payoff outside a
bounded interval. The endpoints of the interval may depend on the numerical table.
-/

noncomputable section

namespace GameTheory

open QuittingLCPClassification FinFourSingletonSignCensus FinFourPositiveAxisDegree
open FinFourNonnegativeReciprocalPattern FinFourHamiltonianColumnOrbit

private abbrev Reward := {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)

/-- A generic Fin4 counterexample must have one of the 21 canonical strict
singleton sign patterns. All four sign screens consume actual reward tables. -/
theorem finFourSingletonSign_mem_strictClasses_of_generic_noUniform (reward : Reward)
    (generic : IsFinFourGenericSingletonMatrix (quittingSingletonMatrix reward))
    (none : ¬ ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target) :
    canonicalCode (finFourSingletonSignPattern reward) ∈ strictClasses := by
  have hpair := exists_reciprocal_negative_of_generic_noUniform_of_hamiltonian reward generic none
    (fun r g h => (HamiltonianTable.of_ordered_signs r g.1 h).exists_uniformPayoff_of_generic g)
  have encoded : ∃ i j, i ≠ j ∧ finFourSingletonSignPattern reward i j = false ∧
      finFourSingletonSignPattern reward j i = false := by
    obtain ⟨i, j, hij, hji⟩ := hpair
    have ne : i ≠ j := by
      intro eq
      subst j
      simp [quittingSingletonMatrix] at hij
    exact ⟨i, j, ne, by simp [finFourSingletonSignPattern, hij.not_gt],
      by simp [finFourSingletonSignPattern, hji.not_gt]⟩
  obtain ⟨pos, pivot, x, xp, image⟩ :=
    det_pos_and_exists_positive_axis_of_generic_noUniform reward generic encoded none
  have hcycle :=
    FinFourNegativeChordCycle.excludesNegativeChordCycle_of_det_pos_noUniform
      reward generic.1 pos none
  have exceptional : canonicalCode (finFourSingletonSignPattern reward) ≠ exceptionalCode := by
    intro code
    exact none (FinFourExceptionalSingletonOrbit.exists_uniformPayoff_of_exceptionalCode
      reward generic.1 code pos pivot x xp image)
  exact finFourSingletonSign_mem_strictClasses_of_noUniform_of_positive_axis
    reward generic.1 none hpair hcycle pos pivot x xp image exceptional

private def forcedJointAxis (s : StrictSignPattern) (h : Fin 4) : Bool :=
  players.all fun p => players.all fun r => players.all fun o =>
    !eligibleAxisTriple s p h r o || passiveAxisTriple s p h r o || passiveAxisTriple s r h p o

private def jointRoleCheck (code : ℕ) (s : StrictSignPattern) (a b h k : Fin 4) : Bool :=
  distinctAxisRoles a b h k && !s a b && !s b a && !s h k && forcedJointAxis s h &&
    ((!s a h && s a k && ((s b k && code != packRowMasks 2 1 8 4 &&
      code != packRowMasks 2 5 8 5) || (!s b k && s b h && code == packRowMasks 2 1 8 4))) ||
      (!s k h && s a h && s a k && s b h && s b k && forcedJointAxis s k &&
        code == packRowMasks 2 5 8 5))

private def jointRoleClassCheck (code : ℕ) : Bool :=
  let s : StrictSignPattern := fun i j => (code / 16 ^ (3 - i.val) % 16).testBit j.val
  players.any fun a => players.any fun b => players.any fun h => players.any fun k =>
    jointRoleCheck code s a b h k

private theorem strictClasses_have_joint_roles : strictClasses.all jointRoleClassCheck = true := by
  decide +kernel

private theorem forcedJointAxis_sound (reward : Reward)
    (generic : IsFinFourGenericSingletonMatrix (quittingSingletonMatrix reward))
    (none : ¬ ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target)
    (e : Fin 4 ≃ Fin 4) (s : StrictSignPattern)
    (labels : ∀ i j, finFourSingletonSignPattern reward (e i) (e j) = s i j)
    (h : Fin 4) (check : forcedJointAxis s h = true) :
    0 < (quittingSingletonMatrix reward).det ∧ ∃ x, (∀ i, 0 < x i) ∧
      (quittingSingletonMatrix reward).mulVec x = axis (e h) := by
  apply positive_axis_of_all_eligible_passive reward generic none
  intro p r o
  obtain ⟨p, rfl⟩ := e.surjective p
  obtain ⟨r, rfl⟩ := e.surjective r
  obtain ⟨o, rfl⟩ := e.surjective o
  have checked := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check
    p (mem_players p)) r (mem_players r)) o (mem_players o)
  change (!eligibleAxisTriple s p h r o || passiveAxisTriple s p h r o ||
    passiveAxisTriple s r h p o) = true at checked
  have implication : eligibleAxisTriple s p h r o = true →
      passiveAxisTriple s p h r o = true ∨ passiveAxisTriple s r h p o = true := by
    intro eligible
    simpa [eligible] using checked
  simpa [eligibleAxisTriple, passiveAxisTriple, distinctAxisRoles, sign, positive, negative,
    bne_iff_ne, beq_iff_eq, labels, Equiv.apply_eq_iff_eq] using implication

/-- The singleton sign and positive-axis inputs to the joint and ordered solo
construction, in the original player labels. The two named packed exceptions
are the printed witnesses W9 and W14, respectively. -/
def HasFinFourJointSoloRoles (reward : Reward) : Prop :=
    let G := quittingSingletonMatrix reward
    let code := canonicalCode (finFourSingletonSignPattern reward)
    let column := fun h => ∃ x, (∀ i, 0 < x i) ∧ G.mulVec x = axis h
    0 < G.det ∧ ∃ a b h k : Fin 4, distinctAxisRoles a b h k = true ∧
      G a b < 0 ∧ G b a < 0 ∧ G h k < 0 ∧ column h ∧
      ((G a h < 0 ∧ 0 < G a k ∧ ((0 < G b k ∧ code ≠ packRowMasks 2 1 8 4 ∧
          code ≠ packRowMasks 2 5 8 5) ∨ (G b k < 0 ∧ 0 < G b h ∧ code = packRowMasks 2 1 8 4))) ∨
        (G k h < 0 ∧ 0 < G a h ∧ 0 < G a k ∧ 0 < G b h ∧ 0 < G b k ∧ column k ∧
          code = packRowMasks 2 5 8 5))

/-- Actual generic counterexamples admit mutually hostile core players and either a
one- or two-endpoint solo ordering, or two hostile solo players both liked by both
cores. The selected inverse columns are strictly positive in the same labeling. -/
theorem exists_jointSoloRoles_of_generic_noUniform (reward : Reward)
    (generic : IsFinFourGenericSingletonMatrix (quittingSingletonMatrix reward))
    (none : ¬ ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target) :
    HasFinFourJointSoloRoles reward := by
  let G := quittingSingletonMatrix reward
  let pattern := finFourSingletonSignPattern reward
  let code := canonicalCode pattern
  let s : StrictSignPattern := fun i j => (code / 16 ^ (3 - i.val) % 16).testBit j.val
  have mem := finFourSingletonSign_mem_strictClasses_of_generic_noUniform reward generic none
  obtain ⟨e, labels⟩ := exists_equiv_packedRows_of_mem_strictClasses pattern
    (fun i => by simp [pattern, finFourSingletonSignPattern, quittingSingletonMatrix]) mem
  have labels' (i j : Fin 4) : pattern (e i) (e j) = s i j := labels i j
  have found := List.all_eq_true.mp strictClasses_have_joint_roles code mem
  obtain ⟨a, _, rest⟩ := List.any_eq_true.mp found
  obtain ⟨b, _, rest⟩ := List.any_eq_true.mp rest
  obtain ⟨h, _, rest⟩ := List.any_eq_true.mp rest
  obtain ⟨k, _, check⟩ := List.any_eq_true.mp rest
  change jointRoleCheck code s a b h k = true at check
  simp only [jointRoleCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    bne_iff_ne] at check
  obtain ⟨⟨⟨⟨⟨distinct, ab⟩, ba⟩, hk⟩, first⟩, branch⟩ := check
  have actual : distinctAxisRoles (e a) (e b) (e h) (e k) = true := by
    simpa [distinctAxisRoles, bne_iff_ne] using distinct
  have distinct' := distinct
  simp only [distinctAxisRoles, Bool.and_eq_true, bne_iff_ne] at distinct'
  obtain ⟨⟨⟨⟨⟨nab, nah⟩, nak⟩, nbh⟩, nbk⟩, nhk⟩ := distinct'
  have pos (i j : Fin 4) (v : s i j = true) : 0 < G (e i) (e j) := by
    exact of_decide_eq_true ((labels' i j).trans v)
  have neg (i j : Fin 4) (ne : i ≠ j) (v : s i j = false) : G (e i) (e j) < 0 := by
    have bound : ¬ 0 < G (e i) (e j) := of_decide_eq_false ((labels' i j).trans v)
    exact lt_of_le_of_ne (le_of_not_gt bound) (generic.1 _ _ (e.injective.ne ne))
  obtain ⟨det, col⟩ := forcedJointAxis_sound reward generic none e s labels' h first
  refine ⟨det, e a, e b, e h, e k, actual, neg _ _ nab ab, neg _ _ nab.symm ba,
    neg _ _ nhk hk, col, ?_⟩
  rcases branch with ⟨⟨ah, ak⟩, ⟨⟨bk, c9⟩, c14⟩ | ⟨⟨bk, bh⟩, c9⟩⟩ |
    ⟨⟨⟨⟨⟨⟨kh, ah⟩, ak⟩, bh⟩, bk⟩, second⟩, c14⟩
  · exact Or.inl ⟨neg _ _ nah ah, pos _ _ ak, Or.inl ⟨pos _ _ bk, c9, c14⟩⟩
  · exact Or.inl ⟨neg _ _ nah ah, pos _ _ ak, Or.inr ⟨neg _ _ nbk bk, pos _ _ bh, c9⟩⟩
  · exact Or.inr ⟨neg _ _ nhk.symm kh, pos _ _ ah, pos _ _ ak, pos _ _ bh, pos _ _ bk,
      (forcedJointAxis_sound reward generic none e s labels' k second).2, c14⟩

private def singlePriceRoleCheck (code : ℕ) : Bool :=
  let s : StrictSignPattern := fun i j => (code / 16 ^ (3 - i.val) % 16).testBit j.val
  players.any fun o => players.any fun j => players.any fun n => players.any fun p =>
    distinctAxisRoles o j n p && (s n j != s n p) && (s p j != s p n) && forcedJointAxis s o

private theorem strictClasses_have_singlePriceRoles : strictClasses.all singlePriceRoleCheck := by
  decide +kernel

/-- The positive observer axis and the two mixed rows required by a single marked core
pair exist together on every generic original four-player counterexample. -/
theorem exists_singlePriceRoles_of_generic_noUniform (reward : Reward)
    (generic : IsFinFourGenericSingletonMatrix (quittingSingletonMatrix reward))
    (none : ¬ ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target) :
    let G := quittingSingletonMatrix reward
    0 < G.det ∧ ∃ o j n p : Fin 4, distinctAxisRoles o j n p = true ∧
      G n j * G n p < 0 ∧ G p j * G p n < 0 ∧
      ∃ x, (∀ i, 0 < x i) ∧ G.mulVec x = axis o := by
  let G := quittingSingletonMatrix reward
  let pattern := finFourSingletonSignPattern reward
  let code := canonicalCode pattern
  let s : StrictSignPattern := fun i j => (code / 16 ^ (3 - i.val) % 16).testBit j.val
  have mem := finFourSingletonSign_mem_strictClasses_of_generic_noUniform reward generic none
  obtain ⟨e, labels⟩ := exists_equiv_packedRows_of_mem_strictClasses pattern
    (fun i => by simp [pattern, finFourSingletonSignPattern, quittingSingletonMatrix]) mem
  have labels' (i j : Fin 4) : pattern (e i) (e j) = s i j := labels i j
  have found := List.all_eq_true.mp strictClasses_have_singlePriceRoles code mem
  obtain ⟨o, _, rest⟩ := List.any_eq_true.mp found
  obtain ⟨j, _, rest⟩ := List.any_eq_true.mp rest
  obtain ⟨n, _, rest⟩ := List.any_eq_true.mp rest
  obtain ⟨p, _, check⟩ := List.any_eq_true.mp rest
  change distinctAxisRoles o j n p && (s n j != s n p) && (s p j != s p n) &&
    forcedJointAxis s o = true at check
  simp only [Bool.and_eq_true, bne_iff_ne] at check
  obtain ⟨⟨⟨distinct, hn⟩, hp⟩, haxis⟩ := check
  have actual : distinctAxisRoles (e o) (e j) (e n) (e p) = true := by
    simpa [distinctAxisRoles, bne_iff_ne] using distinct
  simp only [distinctAxisRoles, Bool.and_eq_true, bne_iff_ne] at distinct
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, hjn⟩, hjp⟩, hnp⟩ := distinct
  have mixed (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hm : s a b ≠ s a c) :
      G (e a) (e b) * G (e a) (e c) < 0 := by
    have compare (k : Fin 4) : decide (0 < G (e a) (e k)) = s a k := labels' a k
    rw [← compare b, ← compare c] at hm
    have hb := generic.1 (e a) (e b) (e.injective.ne hab)
    have hc := generic.1 (e a) (e c) (e.injective.ne hac)
    change G (e a) (e b) ≠ 0 at hb
    change G (e a) (e c) ≠ 0 at hc
    by_cases pos : 0 < G (e a) (e b)
    · have neg : G (e a) (e c) < 0 := by
        by_contra! h
        simp [pos, lt_of_le_of_ne h hc.symm] at hm
      exact mul_neg_of_pos_of_neg pos neg
    · have pos' : 0 < G (e a) (e c) := by
        by_contra h
        simp [pos, h] at hm
      exact mul_neg_of_neg_of_pos (lt_of_le_of_ne (le_of_not_gt pos) hb) pos'
  obtain ⟨hdet, x, hx, he⟩ := forcedJointAxis_sound reward generic none e s labels' o haxis
  exact ⟨hdet, e o, e j, e n, e p, actual, mixed n j p hjn.symm hnp hn,
    mixed p j n hjp.symm hnp.symm hp, x, hx, he⟩

/-- Two opposing coefficients in each unmarked row force a strictly signed inverse
column of the actual three-by-three minor. The marked coordinate is labeled zero. -/
private theorem signedMinorAxis_of_mixedRows (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hdet : A.det ≠ 0) (hdiag : ∀ i, A i i = 0)
    (hn : A 1 0 * A 1 2 < 0) (hp : A 2 0 * A 2 1 < 0) :
    ∃ v : Fin 3 → ℝ, (∀ i, 0 < v i) ∧
      (A.mulVec v = Pi.single 0 1 ∨ A.mulVec v = Pi.single 0 (-1)) := by
  have ratio (a b : ℝ) (h : a * b < 0) : 0 < -a / b := by
    rcases mul_neg_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact div_pos_of_neg_of_neg (neg_neg_of_pos ha) hb
    · exact div_pos (neg_pos.mpr ha) hb
  let x : Fin 3 → ℝ := ![1, -A 2 0 / A 2 1, -A 1 0 / A 1 2]
  have hx (i : Fin 3) : 0 < x i := by
    fin_cases i
    · exact zero_lt_one
    · exact ratio _ _ hp
    · exact ratio _ _ hn
  have h12 : A 1 2 ≠ 0 := fun eq => by simp [eq] at hn
  have h21 : A 2 1 ≠ 0 := fun eq => by simp [eq] at hp
  have axisEq : A.mulVec x = Pi.single 0 (A.mulVec x 0) := by
    funext i
    fin_cases i
    · simp
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hdiag, x,
        h12, mul_div_cancel₀]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hdiag, x,
        h21, mul_div_cancel₀]
  have nonzero : A.mulVec x 0 ≠ 0 := by
    intro hz
    rw [hz, Pi.single_zero] at axisEq
    have same : x = 0 := Matrix.mulVec_injective_of_det_ne_zero hdet (by simpa using axisEq)
    exact (hx 0).ne' (congrFun same 0)
  refine ⟨|A.mulVec x 0|⁻¹ • x, fun i => mul_pos (inv_pos.mpr (abs_pos.mpr nonzero)) (hx i), ?_⟩
  rw [Matrix.mulVec_smul, axisEq]
  rcases lt_or_gt_of_ne nonzero with neg | pos
  · right
    ext i
    by_cases hi : i = 0
    · subst i
      simp [abs_of_neg neg, nonzero]
    · simp [hi]
  · left
    ext i
    by_cases hi : i = 0
    · subst i
      simp [abs_of_pos pos, nonzero]
    · simp [hi]

private theorem minorAxis_of_actual_singlePriceRoles (reward : Reward)
    (roles : let G := quittingSingletonMatrix reward
      0 < G.det ∧ ∃ o j n p : Fin 4, distinctAxisRoles o j n p = true ∧
        G n j * G n p < 0 ∧ G p j * G p n < 0 ∧
        ∃ x, (∀ i, 0 < x i) ∧ G.mulVec x = axis o) :
    let G := quittingSingletonMatrix reward
    0 < G.det ∧ ∃ o j n p : Fin 4, distinctAxisRoles o j n p = true ∧
      (∃ x, (∀ i, 0 < x i) ∧ G.mulVec x = axis o) ∧
      let A := G.submatrix ![j, n, p] ![j, n, p]
      0 < A.det ∧ ∃ v : Fin 3 → ℝ, (∀ i, 0 < v i) ∧
        (A.mulVec v = Pi.single 0 1 ∨ A.mulVec v = Pi.single 0 (-1)) := by
  let G := quittingSingletonMatrix reward
  obtain ⟨det, o, j, n, p, distinct, hn, hp, x, hx, heq⟩ := roles
  refine ⟨det, o, j, n, p, distinct, ⟨x, hx, heq⟩, ?_⟩
  simp only [distinctAxisRoles, Bool.and_eq_true, bne_iff_ne] at distinct
  obtain ⟨⟨⟨⟨⟨oj, on'⟩, op⟩, jn⟩, jp⟩, np⟩ := distinct
  let label := labelTriple (⟨j, oj.symm⟩ : {i : Fin 4 // i ≠ o})
    ⟨n, on'.symm⟩ ⟨p, op.symm⟩ (fun h => jn (congrArg Subtype.val h))
    (fun h => jp (congrArg Subtype.val h)) (fun h => np (congrArg Subtype.val h))
  let A := G.submatrix ![j, n, p] ![j, n, p]
  have same : A = (principalTriple G o).submatrix label label := by
    ext r c
    fin_cases r <;> fin_cases c <;> rfl
  have minor : 0 < A.det := by
    rw [same, Matrix.det_submatrix_equiv_self]
    exact principalTriple_det_pos_at_positive_axis G det hx heq
  exact ⟨minor, signedMinorAxis_of_mixedRows A minor.ne'
    (fun i => by fin_cases i <;> simp [A, G, Matrix.submatrix, quittingSingletonMatrix]) hn hp⟩

/-- At the selected roles the omitted principal determinant is positive and the actual
marked minor admits a positive preimage of one of the two signed coordinate vectors. -/
theorem exists_singlePriceMinorAxis_of_generic_noUniform (reward : Reward)
    (generic : IsFinFourGenericSingletonMatrix (quittingSingletonMatrix reward))
    (none : ¬ ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target) :
    let G := quittingSingletonMatrix reward
    0 < G.det ∧ ∃ o j n p : Fin 4, distinctAxisRoles o j n p = true ∧
      (∃ x, (∀ i, 0 < x i) ∧ G.mulVec x = axis o) ∧
      let A := G.submatrix ![j, n, p] ![j, n, p]
      0 < A.det ∧ ∃ v : Fin 3 → ℝ, (∀ i, 0 < v i) ∧
        (A.mulVec v = Pi.single 0 1 ∨ A.mulVec v = Pi.single 0 (-1)) :=
  minorAxis_of_actual_singlePriceRoles reward (exists_singlePriceRoles_of_generic_noUniform
    reward generic none)

/-- Solving all reward completions in the 21 strict sign classes suffices
for all four-player quitting games, including ties and singular matrices. -/
theorem finFourUniformPayoff_iff_strictClasses :
    (∀ reward : Reward, ∃ target,
      (quittingGame reward).IsUniformEquilibriumPayoff none target) ↔
    ∀ reward : Reward, (∀ i j, i ≠ j → quittingSingletonMatrix reward i j ≠ 0) →
      canonicalCode (finFourSingletonSignPattern reward) ∈ strictClasses →
      ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target := by
  constructor
  · exact fun all reward _ _ => all reward
  · intro restricted
    apply finFourUniformPayoff_iff_genericSingletonMatrix.mpr
    intro reward generic
    by_contra none
    exact none (restricted reward generic.1
      (finFourSingletonSign_mem_strictClasses_of_generic_noUniform reward generic none))

/-- Solving the three joint/solo role configurations on generic tables in the
strict census suffices for every signed four-player game, including singular
singleton matrices and ties. -/
theorem finFourUniformPayoff_iff_jointSoloRoles :
    (∀ reward : Reward, ∃ target,
      (quittingGame reward).IsUniformEquilibriumPayoff none target) ↔
    ∀ reward : Reward, IsFinFourGenericSingletonMatrix (quittingSingletonMatrix reward) →
      canonicalCode (finFourSingletonSignPattern reward) ∈ strictClasses →
      HasFinFourJointSoloRoles reward →
      ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target := by
  constructor
  · exact fun all reward _ _ _ => all reward
  · intro produce
    apply finFourUniformPayoff_iff_genericSingletonMatrix.mpr
    intro reward generic
    by_contra none
    exact none (produce reward generic
      (finFourSingletonSign_mem_strictClasses_of_generic_noUniform reward generic none)
      (exists_jointSoloRoles_of_generic_noUniform reward generic none))

/-- A joining comparison for each nonempty set of rivals and absent player. -/
def FinFourStrictJoins (r : Reward) : Prop :=
  ∀ (S : {S : Finset (Fin 4) // S.Nonempty}) (i : Fin 4), i ∉ S.val →
    r ⟨insert i S.val, Finset.insert_nonempty _ _⟩ i ≠ r S i

/-- At a fixed singleton table, one may prescribe either side of every joining tie.
All passive receipts and all already strict comparisons are preserved. -/
theorem finFourUniformPayoff_of_joiningRefinement (r : Reward)
    (up : {S : Finset (Fin 4) // S.Nonempty} → Fin 4 → Bool)
    (solve : ∀ t : Reward,
      (∀ j, t (quittingSingletonTerminal j) = r (quittingSingletonTerminal j)) →
      (∀ S i, i ∉ S.val → t S i = r S i) →
      (∀ (S : {S : Finset (Fin 4) // S.Nonempty}) i, i ∉ S.val →
        let T := (⟨insert i S.val, Finset.insert_nonempty _ _⟩ :
          {S : Finset (Fin 4) // S.Nonempty})
        if r T i = r S i then
          (if up S i then r S i < t T i else t T i < r S i)
        else t T i = r T i) →
      FinFourStrictJoins t →
      ∃ target, (quittingGame t).IsUniformEquilibriumPayoff none target) :
    ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target := by
  classical
  apply exists_uniformEquilibriumPayoff_of_arbitrarily_close_reward_tables
  intro δ hδ
  let t : Reward := fun T i =>
    if i ∈ T.val then
      if h : (T.val.erase i).Nonempty then
        let S := (⟨T.val.erase i, h⟩ : {S : Finset (Fin 4) // S.Nonempty})
        if r T i = r S i then r T i + (if up S i then δ else -δ) else r T i
      else r T i
    else r T i
  have absent (S) (i) (h : i ∉ S.val) : t S i = r S i := by simp [t, h]
  have joined (S : {S : Finset (Fin 4) // S.Nonempty}) (i) (h : i ∉ S.val) :
      let T := (⟨insert i S.val, Finset.insert_nonempty _ _⟩ :
        {S : Finset (Fin 4) // S.Nonempty})
      t T i = if r T i = r S i then r T i + (if up S i then δ else -δ) else r T i := by
    simp [t, Finset.erase_insert h, S.property]
  refine ⟨t, ?_, solve t ?_ absent ?_ ?_⟩
  · intro T i
    simp only [t]
    split_ifs <;> simp [abs_of_pos hδ, hδ.le]
  · intro j
    funext i
    by_cases h : i = j
    · subst i
      simp [t, quittingSingletonTerminal]
    · simp [t, quittingSingletonTerminal, h]
  · intro S i h
    dsimp only
    rw [joined S i h]
    split_ifs <;> simp_all
  · intro S i h
    rw [joined S i h, absent S i h]
    split_ifs <;> first | assumption | linarith

/-- The 21 strict singleton classes and strict joining comparisons suffice for
every signed four-player quitting table. -/
theorem finFourUniformPayoff_iff_strictClasses_strictJoins :
    (∀ r : Reward, ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target) ↔
    ∀ r : Reward, (∀ i j, i ≠ j → quittingSingletonMatrix r i j ≠ 0) →
      canonicalCode (finFourSingletonSignPattern r) ∈ strictClasses → FinFourStrictJoins r →
      ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target := by
  constructor
  · exact fun all r _ _ _ => all r
  · intro solve
    apply finFourUniformPayoff_iff_strictClasses.mpr
    intro r strict mem
    apply finFourUniformPayoff_of_joiningRefinement r (fun _ _ => true)
    intro t same _ _ joins
    have mat : quittingSingletonMatrix t = quittingSingletonMatrix r := by
      ext i j
      exact congrArg₂ (· - ·) (congrFun (same j) i) (congrFun (same i) i)
    apply solve t _ _ joins
    · rw [mat]
      exact strict
    · change canonicalCode (fun i j => decide (0 < quittingSingletonMatrix t i j)) ∈ strictClasses
      rw [mat]
      exact mem

open QuittingSureSetOwnerRepair
open ThreeCoreAmbientCarrierElimination

/-- Joining edges of the nonempty coalition cube, indexed by smaller endpoint and owner. -/
def finFourJoiningEdges : Finset (Finset (Fin 4) × Fin 4) :=
  Finset.univ.filter fun e => e.1.Nonempty ∧ e.2 ∉ e.1

/-- Number of the 28 comparisons where joining leaves the owner's receipt unchanged. -/
noncomputable def finFourJoiningTieCount (r : Reward) : ℕ := by
  classical
  exact (finFourJoiningEdges.filter fun e =>
    quittingSetReward r (insert e.2 e.1) e.2 = quittingSetReward r e.1 e.2).card

/-- Fourteen joining ties leave a nonempty coalition with no profitable nonempty
membership toggle. A singleton uses the signed Fin4 no-join completion. -/
theorem finFourUniformPayoff_of_fourteen_joiningTies (r : Reward)
    (ties : 14 ≤ finFourJoiningTieCount r) :
    ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target := by
  classical
  let low (e : Finset (Fin 4) × Fin 4) := quittingSetReward r e.1 e.2
  let high (e : Finset (Fin 4) × Fin 4) := quittingSetReward r (insert e.2 e.1) e.2
  let strict := finFourJoiningEdges.filter fun e => ¬ high e = low e
  let source (e : Finset (Fin 4) × Fin 4) :=
    if low e < high e then e.1 else insert e.2 e.1
  have partition := finFourJoiningEdges.card_filter_add_card_filter_not
    (fun e => high e = low e)
  have total : finFourJoiningEdges.card = 28 := by decide
  change 14 ≤ (finFourJoiningEdges.filter fun e => high e = low e).card at ties
  have bound : strict.card ≤ 14 := by dsimp only [strict]; omega
  let vertices := (Finset.univ : Finset (Finset (Fin 4))).erase ∅
  have vertexCount : vertices.card = 15 := by decide
  have missing : ¬ vertices ⊆ strict.image source := by
    intro covered
    have := (Finset.card_le_card covered).trans Finset.card_image_le
    omega
  obtain ⟨S, hS, outside⟩ := Finset.not_subset.mp missing
  have nonempty : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
  have noEdge (e) (he : e ∈ finFourJoiningEdges) (ne : high e ≠ low e)
      (atS : source e = S) : False :=
    outside (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, ne⟩, atS⟩)
  have noJoin (i : Fin 4) (hi : i ∉ S) :
      quittingSetReward r (insert i S) i ≤ quittingSetReward r S i := by
    by_contra! gain
    exact noEdge (S, i) (by simp [finFourJoiningEdges, nonempty, hi]) gain.ne'
      (ite_eq_left gain)
  by_cases singleton : ∃ owner, S = {owner}
  · obtain ⟨owner, rfl⟩ := singleton
    apply exists_uniformPayoff_of_finFour_instantNoJoin r owner
    intro i hi
    have hj := noJoin i (by simpa using hi)
    rwa [quittingSetReward_insert_singleton, quittingSetReward_of_nonempty
      r (Finset.singleton_nonempty owner)] at hj
  · refine ⟨_, isUniformEquilibriumPayoff_setReward_of_isQuittingSureExitSet r ⟨?_, noJoin⟩⟩
    intro i hi
    have erased : (S.erase i).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.erase_eq_empty_iff]
      exact fun h => h.elim nonempty.ne_empty (fun eq => singleton ⟨i, eq⟩)
    by_contra! gain
    have adverse : high (S.erase i, i) < low (S.erase i, i) := by
      simpa only [high, low, Finset.insert_erase hi] using gain
    apply noEdge (S.erase i, i) (by simp [finFourJoiningEdges, erased]) adverse.ne
    exact (ite_eq_right adverse.not_gt).trans (Finset.insert_erase hi)

/-- The two-corner payoff uses the owner's signed singleton as its refusal
annotation when deleting a unique sure player leaves no quitter. -/
def finFourChordValue (r : Reward) (T : Finset (Fin 4)) (mixer : Fin 4)
    (p : ℝ) (who : Fin 4) : ℝ :=
  quittingSureSetOwnerValue r T mixer p who +
    (if T = ∅ then (1 - p) * quittingSoloReward r who who else 0)

/-- Tied action of one mixer and the two raw weighted endpoint inequalities
for each other actor suffice, including when the sure set is a singleton. -/
theorem finFourUniformPayoff_of_chordCorners (r : Reward) (T : Finset (Fin 4))
    (mixer : Fin 4) (hT : T.Nonempty) (hm : mixer ∉ T)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (tie : quittingSetReward r (insert mixer T) mixer = quittingSetReward r T mixer)
    (guards : ∀ who, who ≠ mixer →
      finFourChordValue r (insert who T) mixer p who ≤ finFourChordValue r T mixer p who ∧
      finFourChordValue r (T.erase who) mixer p who ≤ finFourChordValue r T mixer p who) :
    ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target := by
  classical
  by_contra none
  obtain ⟨sure, hsure⟩ := hT
  have hT : T.Nonempty := ⟨sure, hsure⟩
  have core := normalCore_eq_univ_of_fourPlayer_not_exists_uniformEquilibriumPayoff
    r (by norm_num) none
  have normal := all_punishmentNormal_of_normalCore_eq_univ r core sure
  apply none
  apply quittingGame_exists_uniformEquilibriumPayoff_of_terminalNash_all_errors
  intro ε hε
  obtain ⟨punish, hpunish⟩ := exists_quittingStationaryPunishmentRoot_lt_add r sure hε
  let root := quittingSureSetOwnerRoot T mixer p hp hp'
  refine ⟨quittingOneStagePunishedProfile r root punish, ?_⟩
  intro who dev
  have bound := quittingTerminalPayoff_update_oneStagePunishedProfile_le r root punish who dev
  rw [ge_iff_le, quittingTerminalPayoff_oneStagePunishedProfile r root punish who
    (stationaryContinueMass_sureSetOwnerRoot_of_nonempty hT hm p hp hp'),
    quittingRootAbsorbingContribution_sureSetOwnerRoot r hm p hp hp' who]
  apply bound.trans
  dsimp only [root]
  by_cases eq : who = mixer
  · subst who
    rw [fixedOpponentsQuitValue_sureSetOwnerRoot_owner,
      fixedOpponentsContinueReward_sureSetOwnerRoot_owner r hm,
      fixedOpponentsContinueMass_sureSetOwnerRoot_owner hT hm, zero_mul, add_zero, tie,
      max_self, quittingSureSetOwnerValue, tie]
    linarith
  obtain ⟨quit, stay⟩ := guards who eq
  simp only [finFourChordValue, hT.ne_empty, Finset.insert_ne_empty,
    ite_false, add_zero] at quit stay
  rw [fixedOpponentsQuitValue_sureSetOwnerRoot_other r hm eq,
    fixedOpponentsContinueReward_sureSetOwnerRoot_other r hm eq]
  refine max_le (quit.trans (le_add_of_nonneg_right hε.le)) ?_
  by_cases ne : (T.erase who).Nonempty
  · rw [fixedOpponentsContinueMass_sureSetOwnerRoot_other_of_erase_nonempty hm eq ne,
      zero_mul, add_zero]
    simpa only [ne.ne_empty, ite_false, add_zero] using stay.trans (le_add_of_nonneg_right hε.le)
  have empty := Finset.not_nonempty_iff_eq_empty.mp ne
  have hwho : who = sure := by
    by_contra h
    exact ne ⟨sure, Finset.mem_erase.mpr ⟨Ne.symm h, hsure⟩⟩
  subst who
  rw [fixedOpponentsContinueMass_sureSetOwnerRoot_other_of_erase_empty eq empty]
  simp only [empty, ite_true] at stay ⊢
  change quittingPunishmentValue r sure ≤ quittingSoloReward r sure sure at normal
  have upper := mul_le_mul_of_nonneg_left
    (show quittingStationaryUnilateralCap r punish sure ≤ quittingSoloReward r sure sure + ε by
      linarith) (sub_nonneg.mpr hp')
  nlinarith [mul_nonneg hp hε.le]

/-- On the blank corner a fixed actor's refusal is priced at its own singleton. -/
def finFourChordReceipt (r : Reward) (S : Finset (Fin 4)) (who : Fin 4) : ℝ :=
  if S = ∅ then quittingSoloReward r who who else quittingSetReward r S who

/-- Toggle one player's membership in a coalition. -/
def finFourChordFlip (S : Finset (Fin 4)) (who : Fin 4) : Finset (Fin 4) :=
  if who ∈ S then S.erase who else insert who S

/-- Signed advantage of keeping the prescribed action at a pure nonempty corner. -/
def finFourChordSlack (r : Reward) (S : Finset (Fin 4)) (who : Fin 4) : ℝ :=
  finFourChordReceipt r S who -
    finFourChordReceipt r (finFourChordFlip S who) who

private theorem finFourChordValue_eq_mix (r : Reward) (S : Finset (Fin 4))
    (m : Fin 4) (p : ℝ) (who : Fin 4) :
    finFourChordValue r S m p who =
      (1 - p) * finFourChordReceipt r S who + p * finFourChordReceipt r (insert m S) who := by
  by_cases h : S = ∅
  · subst S
    simp [finFourChordValue, finFourChordReceipt, quittingSureSetOwnerValue, add_comm]
  · simp [finFourChordValue, finFourChordReceipt, h, quittingSureSetOwnerValue]

/-- A tied chord with nonnegative odds-weighted raw slacks for its three fixed actors
admits an original signed uniform payoff. -/
theorem finFourUniformPayoff_of_chordSlacks (r : Reward) (T : Finset (Fin 4))
    (m : Fin 4) (hT : T.Nonempty) (hm : m ∉ T) (x : ℝ) (hx : 0 < x)
    (tie : quittingSetReward r (insert m T) m = quittingSetReward r T m)
    (slacks : ∀ j, j ≠ m → 0 ≤ finFourChordSlack r T j +
      x * finFourChordSlack r (insert m T) j) :
    ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target := by
  have pos : 0 < 1 + x := by linarith
  let p := x / (1 + x)
  have p0 : 0 ≤ p := div_nonneg hx.le pos.le
  have p1 : p ≤ 1 := (div_le_one pos).mpr (by linarith)
  apply finFourUniformPayoff_of_chordCorners r T m hT hm p p0 p1 tie
  intro j ne
  have weighted : 0 ≤ (1 - p) * finFourChordSlack r T j +
      p * finFourChordSlack r (insert m T) j := by
    have := div_nonneg (slacks j ne) pos.le
    convert this using 1
    dsimp [p]
    field_simp
    ring
  rw [finFourChordValue_eq_mix, finFourChordValue_eq_mix, finFourChordValue_eq_mix]
  by_cases hj : j ∈ T
  · rw [Finset.insert_eq_of_mem hj]
    refine ⟨le_rfl, ?_⟩
    simp only [finFourChordSlack, finFourChordFlip, hj, Finset.mem_insert, or_true, ite_true,
      Finset.erase_insert_of_ne ne.symm] at weighted
    linarith
  · rw [Finset.erase_eq_of_notMem hj]
    refine ⟨?_, le_rfl⟩
    simp only [finFourChordSlack, finFourChordFlip, hj, Finset.mem_insert, ne, or_self,
      ite_false] at weighted
    rw [Finset.insert_comm m j]
    linarith

/-- Equal products of the positive incoming and outgoing gains pay one entire chord. -/
theorem finFourUniformPayoff_of_balancedChordFamily
    {I : Type} [Fintype I] [Nonempty I]
    (r : Reward) (T : I → Finset (Fin 4)) (m : I → Fin 4)
    (hT : ∀ k, (T k).Nonempty) (hm : ∀ k, m k ∉ T k)
    (tie : ∀ k, quittingSetReward r (insert (m k) (T k)) (m k) =
      quittingSetReward r (T k) (m k))
    (lo hi lowIn highIn : I → ℝ) (hl : ∀ k, 0 < lo k)
    (hL : ∀ k, 0 < lowIn k) (hU : ∀ k, 0 < highIn k)
    (balance : (∏ k, lowIn k * highIn k) = ∏ k, lo k * hi k)
    (guards : ∀ k j, j ≠ m k →
      let A := finFourChordSlack r (T k) j
      let B := finFourChordSlack r (insert (m k) (T k)) j
      (-lo k ≤ A ∧ highIn k ≤ B) ∨ (lowIn k ≤ A ∧ -hi k ≤ B) ∨ (0 ≤ A ∧ 0 ≤ B)) :
    ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target := by
  classical
  have winner : ∃ k, lo k * hi k ≤ lowIn k * highIn k := by
    by_contra! none
    have strict := Finset.prod_lt_prod_of_nonempty₀
      (fun k (_ : k ∈ (Finset.univ : Finset I)) => mul_pos (hL k) (hU k))
      (fun k _ => none k) Finset.univ_nonempty
    rw [balance] at strict
    exact lt_irrefl _ strict
  obtain ⟨k, hk⟩ := winner
  let x := lo k / highIn k
  have hx : 0 < x := div_pos (hl k) (hU k)
  have payLower : x * highIn k = lo k := div_mul_cancel₀ _ (hU k).ne'
  have payUpper : x * hi k ≤ lowIn k := by
    dsimp only [x]
    rw [div_mul_eq_mul_div, div_le_iff₀ (hU k)]
    exact hk
  apply finFourUniformPayoff_of_chordSlacks r (T k) (m k) (hT k) (hm k) x hx (tie k)
  intro j hj
  rcases guards k j hj with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · linarith [mul_le_mul_of_nonneg_left b hx.le]
  · linarith [mul_le_mul_of_nonneg_left b hx.le]
  · exact add_nonneg a (mul_nonneg hx.le b)

/-- Cancellation of the incoming and outgoing gains picks an obedient physical chord.
The two permutations need not belong to the same directed cycle. -/
theorem finFourUniformPayoff_of_matchedChordFamily
    {I : Type} [Fintype I] [Nonempty I]
    (r : Reward) (T : I → Finset (Fin 4)) (m : I → Fin 4)
    (hT : ∀ k, (T k).Nonempty) (hm : ∀ k, m k ∉ T k)
    (tie : ∀ k, quittingSetReward r (insert (m k) (T k)) (m k) =
      quittingSetReward r (T k) (m k))
    (lo hi : I → ℝ) (hl : ∀ k, 0 < lo k) (hu : ∀ k, 0 < hi k)
    (L U : Equiv.Perm I)
    (guards : ∀ k j, j ≠ m k →
      let A := finFourChordSlack r (T k) j
      let B := finFourChordSlack r (insert (m k) (T k)) j
      (-lo k ≤ A ∧ hi (U k) ≤ B) ∨ (lo (L k) ≤ A ∧ -hi k ≤ B) ∨ (0 ≤ A ∧ 0 ≤ B)) :
    ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target := by
  apply finFourUniformPayoff_of_balancedChordFamily r T m hT hm tie lo hi
    (fun k => lo (L k)) (fun k => hi (U k)) hl (fun k => hl _) (fun k => hu _) _ guards
  simp only [Finset.prod_mul_distrib, Equiv.prod_comp]

/-- Coalition masks 2, 6, 4, 12, 8 and 10 in cyclic order.  Inserting player zero
gives the six opposite ends of the tied chords. -/
def finFourSixChordCoalition : Fin 6 → Finset (Fin 4) :=
  ![{1}, {1, 2}, {2}, {2, 3}, {3}, {3, 1}]

/-- Changing players on the forward cycle at the lower endpoints. -/
def finFourSixChordLabel : Fin 6 → Fin 4 := ![2, 1, 3, 2, 1, 3]

/-- The two opposed six-cycles have one strict departure at each of twelve
corners, with six ties in the player-zero direction. All conditions concern
literal coalition receipts, with the singleton refusal priced at its own level. -/
structure FinFourOpposedSixCycles (r : Reward) : Prop where
  tie : ∀ k, quittingSetReward r (insert 0 (finFourSixChordCoalition k)) 0 =
    quittingSetReward r (finFourSixChordCoalition k) 0
  lowerDeparture : ∀ k, finFourChordSlack r (finFourSixChordCoalition k)
    (finFourSixChordLabel k) < 0
  upperDeparture : ∀ k, finFourChordSlack r (insert 0 (finFourSixChordCoalition k))
    (finFourSixChordLabel ((finRotate 6).symm k)) < 0
  lowerOther : ∀ k j, j ≠ 0 → j ≠ finFourSixChordLabel k →
    0 ≤ finFourChordSlack r (finFourSixChordCoalition k) j
  upperOther : ∀ k j, j ≠ 0 → j ≠ finFourSixChordLabel ((finRotate 6).symm k) →
    0 ≤ finFourChordSlack r (insert 0 (finFourSixChordCoalition k)) j

private theorem finFourChordSlack_flip (r : Reward) (S : Finset (Fin 4)) (j : Fin 4) :
    finFourChordSlack r (finFourChordFlip S j) j = -finFourChordSlack r S j := by
  by_cases hj : j ∈ S <;> simp [finFourChordSlack, finFourChordFlip, hj]

/-- Unconditional in all monetary coordinates and the magnitudes of the strict joins
on the explicit tied skeleton 2→6→4→12→8→10 and its reversed player-zero translate. -/
theorem finFourUniformPayoff_of_opposedSixCycles (r : Reward) (h : FinFourOpposedSixCycles r) :
    ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target := by
  let L := (finRotate 6).symm
  let U := finRotate 6
  let A := finFourSixChordCoalition
  let B := fun k => insert 0 (A k)
  let j := finFourSixChordLabel
  have lowStep : ∀ k, finFourChordFlip (A k) (j k) = A (U k) := by decide
  have highStep : ∀ k, finFourChordFlip (B k) (j (L k)) = B (L k) := by decide
  have LU (k : Fin 6) : L (U k) = k := Equiv.symm_apply_apply _ k
  have UL (k : Fin 6) : U (L k) = k := Equiv.apply_symm_apply _ k
  let lo := fun k => -finFourChordSlack r (A k) (j k)
  let hi := fun k => -finFourChordSlack r (B k) (j (L k))
  apply finFourUniformPayoff_of_matchedChordFamily r A (fun _ => 0)
    (by decide) (by decide) h.tie lo hi (fun k => neg_pos.mpr (h.lowerDeparture k))
    (fun k => neg_pos.mpr (h.upperDeparture k)) L U
  intro k who ne
  change (-lo k ≤ finFourChordSlack r (A k) who ∧ hi (U k) ≤ finFourChordSlack r (B k) who) ∨
    (lo (L k) ≤ finFourChordSlack r (A k) who ∧ -hi k ≤ finFourChordSlack r (B k) who) ∨ _
  by_cases out : who = j k
  · subst who
    left
    have opposed := finFourChordSlack_flip r (B (U k)) (j (L (U k)))
    rw [highStep, LU] at opposed
    simp only [lo, hi, LU, neg_neg]
    exact ⟨le_rfl, opposed.ge⟩
  by_cases incoming : who = j (L k)
  · subst who
    right
    left
    have opposed := finFourChordSlack_flip r (A (L k)) (j (L k))
    rw [lowStep, UL] at opposed
    simp only [lo, hi, neg_neg]
    exact ⟨opposed.ge, le_rfl⟩
  exact Or.inr (Or.inr ⟨h.lowerOther k _ ne out, h.upperOther k _ ne incoming⟩)

/-- The conventional 28-bit joining order uses increasing nonempty coalition mask,
then increasing player index among the absent players. -/
def finFourJoiningMaskEdges : List (ℕ × ℕ) :=
  (List.range 16).flatMap fun code =>
    if code = 0 then [] else
      ((List.range 4).filter fun j => !code.testBit j).map fun j => (code, j)

/-- Prescribed-minus-flipped sign at one endpoint of a binary joining word.
A set bit in the positive mask prefers the larger coalition. -/
def finFourJoiningMaskSign (strict positive : ℕ) (S : Finset (Fin 4)) (j : Fin 4) : Ordering :=
  let small := S.erase j
  let code := small.sum fun i => 2 ^ i.val
  let k := finFourJoiningMaskEdges.idxOf (code, j.val)
  if small = ∅ ∨ !strict.testBit k then .eq
  else if positive.testBit k = decide (j ∈ S) then .gt else .lt

/-- The literal signed joining word on an original table. The singleton-to-blank
comparison is evaluated with the signed refusal annotation in the chord slack. -/
def FinFourFitsJoiningMasks (r : Reward) (strict positive : ℕ) : Prop :=
  ∀ S : Finset (Fin 4), S.Nonempty → ∀ j : Fin 4,
    match finFourJoiningMaskSign strict positive S j with
    | .lt => finFourChordSlack r S j < 0
    | .eq => finFourChordSlack r S j = 0
    | .gt => 0 < finFourChordSlack r S j

private def finFourMaskHasOpposedSixCycles (strict positive : ℕ) : Prop :=
  ∀ k : Fin 6,
    let A := finFourSixChordCoalition k
    let B := insert 0 A
    let a := finFourSixChordLabel k
    let b := finFourSixChordLabel ((finRotate 6).symm k)
    finFourJoiningMaskSign strict positive A 0 = .eq ∧
    finFourJoiningMaskSign strict positive A a = .lt ∧
    finFourJoiningMaskSign strict positive B b = .lt ∧
    (∀ j, j ≠ 0 → j ≠ a → finFourJoiningMaskSign strict positive A j ≠ .lt) ∧
    (∀ j, j ≠ 0 → j ≠ b → finFourJoiningMaskSign strict positive B j ≠ .lt)

private theorem finFourOpposedSixCycles_of_masks (r : Reward) {strict positive : ℕ}
    (fits : FinFourFitsJoiningMasks r strict positive)
    (signs : finFourMaskHasOpposedSixCycles strict positive) : FinFourOpposedSixCycles r := by
  have nA : ∀ k, (finFourSixChordCoalition k).Nonempty := by decide
  have quiet : ∀ k, 0 ∉ finFourSixChordCoalition k := by decide
  have other {S : Finset (Fin 4)} (hS : S.Nonempty) (j : Fin 4)
      (h : finFourJoiningMaskSign strict positive S j ≠ .lt) : 0 ≤ finFourChordSlack r S j := by
    have raw := fits S hS j
    cases eq : finFourJoiningMaskSign strict positive S j with
    | lt => exact (h eq).elim
    | gt => rw [eq] at raw; exact raw.le
    | eq => rw [eq] at raw; exact raw.ge
  constructor
  · intro k
    have raw := fits _ (nA k) 0
    rw [(signs k).1] at raw
    symm
    simpa only [finFourChordSlack, finFourChordFlip, quiet k, ite_false,
      finFourChordReceipt, (nA k).ne_empty, Finset.insert_ne_empty,
      sub_eq_zero] using raw
  · intro k
    have raw := fits _ (nA k) (finFourSixChordLabel k)
    rwa [(signs k).2.1] at raw
  · intro k
    have raw := fits _ (Finset.insert_nonempty 0 (finFourSixChordCoalition k))
      (finFourSixChordLabel ((finRotate 6).symm k))
    rwa [(signs k).2.2.1] at raw
  · intro k j h0 hj
    exact other (nA k) j ((signs k).2.2.2.1 j h0 hj)
  · intro k j h0 hj
    exact other (Finset.insert_nonempty _ _) j ((signs k).2.2.2.2 j h0 hj)

/-- Literal 28-bit realization of the opposed-six-cycle thirteen-tie example. -/
theorem finFourUniformPayoff_of_joiningMask_136208113_1182865 (r : Reward)
    (fits : FinFourFitsJoiningMasks r 136208113 1182865) :
    ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target := by
  apply finFourUniformPayoff_of_opposedSixCycles r
  apply finFourOpposedSixCycles_of_masks r fits
  unfold finFourMaskHasOpposedSixCycles
  decide

/-- A second literal realization has just six ties and the same two cycles. -/
theorem finFourUniformPayoff_of_joiningMask_249487095_1182871 (r : Reward)
    (fits : FinFourFitsJoiningMasks r 249487095 1182871) :
    ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target := by
  apply finFourUniformPayoff_of_opposedSixCycles r
  apply finFourOpposedSixCycles_of_masks r fits
  unfold finFourMaskHasOpposedSixCycles
  decide

/-- A finite collection of six adjacent pairs of nonempty coalitions, with one
departing actor and one selected predecessor at each of the twelve corners. -/
structure FinFourSixChordSystem where
  lower : Fin 6 → Finset (Fin 4)
  mixer : Fin 6 → Fin 4
  depart : Fin 6 × Bool → Fin 4
  pred : Fin 6 × Bool → Fin 6 × Bool

namespace FinFourSixChordSystem

def corner (d : FinFourSixChordSystem) (v : Fin 6 × Bool) : Finset (Fin 4) :=
  if v.2 then insert (d.mixer v.1) (d.lower v.1) else d.lower v.1

/-- Predecessors permute the corners, land by a single toggle, and use the
opposite endpoint's departing label. This uses only finite combinatorial data. -/
def Matched (d : FinFourSixChordSystem) : Prop :=
  (∀ k, (d.lower k).Nonempty ∧ d.mixer k ∉ d.lower k) ∧ Function.Bijective d.pred ∧
    ∀ v, finFourChordFlip (d.corner (d.pred v)) (d.depart (d.pred v)) = d.corner v ∧
      d.depart (d.pred v) = d.depart (v.1, !v.2)

/-- The original signed table ties each chord and gives each corner its
specified strict departure, with all other fixed actors weakly obedient. -/
def Fits (d : FinFourSixChordSystem) (r : Reward) : Prop :=
  (∀ k, quittingSetReward r (d.corner (k, true)) (d.mixer k) =
    quittingSetReward r (d.lower k) (d.mixer k)) ∧
    ∀ v, finFourChordSlack r (d.corner v) (d.depart v) < 0 ∧
      ∀ j, j ≠ d.mixer v.1 → j ≠ d.depart v → 0 ≤ finFourChordSlack r (d.corner v) j

theorem exists_uniformPayoff (d : FinFourSixChordSystem) (r : Reward)
    (h : d.Matched) (fits : d.Fits r) :
    ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target := by
  let cost := fun v => -finFourChordSlack r (d.corner v) (d.depart v)
  have pos (v) : 0 < cost v := neg_pos.mpr (fits.2 v).1
  let incoming := fun v => cost (d.pred v)
  have repaid (v) : finFourChordSlack r (d.corner v) (d.depart (v.1, !v.2)) = incoming v := by
    have opp := finFourChordSlack_flip r (d.corner (d.pred v)) (d.depart (d.pred v))
    rw [(h.2.2 v).1] at opp
    rw [← (h.2.2 v).2]
    exact opp
  apply finFourUniformPayoff_of_balancedChordFamily r d.lower d.mixer
    (fun k => (h.1 k).1) (fun k => (h.1 k).2) fits.1
    (fun k => cost (k, false)) (fun k => cost (k, true))
    (fun k => incoming (k, false)) (fun k => incoming (k, true))
    (fun k => pos _) (fun k => pos _) (fun k => pos _)
  · let P := Equiv.ofBijective d.pred h.2.1
    have perm := Equiv.prod_comp P cost
    change (∏ v : Fin 6 × Bool, incoming v) = ∏ v : Fin 6 × Bool, cost v at perm
    simpa only [Fintype.prod_prod_type, Fintype.prod_bool, mul_comm] using perm
  · intro k j hj
    by_cases hl : j = d.depart (k, false)
    · subst j
      exact Or.inl ⟨(neg_neg _).le, (repaid (k, true)).ge⟩
    by_cases hu : j = d.depart (k, true)
    · subst j
      exact Or.inr (Or.inl ⟨(repaid (k, false)).ge, (neg_neg _).le⟩)
    exact Or.inr (Or.inr ⟨(fits.2 (k, false)).2 j hj hl, (fits.2 (k, true)).2 j hj hu⟩)

end FinFourSixChordSystem

/-- Three representative matched skeletons in the thirteen-tie census. -/
def finFourCensusChordSystem : Fin 3 → FinFourSixChordSystem
  | 0 =>
    { lower := ![{2}, {0, 2}, {3}, {0, 3}, {2, 3}, {1, 2, 3}]
      mixer := ![1, 1, 1, 1, 0, 0]
      depart := fun v => if v.2 then ![3, 0, 0, 2, 2, 3] v.1
        else ![0, 3, 2, 0, 3, 2] v.1
      pred := fun v => if v.2 then
        ![(1, true), (5, true), (5, false), (2, true), (1, false), (3, true)] v.1
        else ![(4, false), (0, false), (3, false), (4, true), (2, false), (0, true)] v.1 }
  | 1 =>
    { lower := ![{2}, {0, 2}, {3}, {1, 3}, {2, 3}, {1, 2, 3}]
      mixer := ![1, 1, 0, 0, 0, 0]
      depart := fun v => if v.2 then ![3, 0, 1, 2, 2, 3] v.1
        else ![0, 3, 2, 1, 3, 2] v.1
      pred := fun v => if v.2 then
        ![(1, true), (5, true), (4, true), (2, true), (1, false), (3, true)] v.1
        else ![(4, false), (0, false), (3, false), (5, false), (2, false), (0, true)] v.1 }
  | 2 =>
    { lower := ![{1}, {2}, {1, 2}, {3}, {1, 3}, {2, 3}]
      mixer := ![0, 0, 0, 0, 0, 0]
      depart := fun v => if v.2 then ![3, 1, 2, 2, 1, 3] v.1
        else ![2, 3, 1, 1, 3, 2] v.1
      pred := fun v => if v.2 then
        ![(2, true), (5, true), (1, true), (4, true), (0, true), (3, true)] v.1
        else ![(4, false), (2, false), (0, false), (5, false), (3, false), (1, false)] v.1 }

/-- For each of the three finite skeletons every signed table meeting the local
raw corner inequalities admits a uniform-equilibrium payoff. -/
theorem finFourUniformPayoff_of_censusChordSystem (shape : Fin 3) (r : Reward)
    (fits : (finFourCensusChordSystem shape).Fits r) :
    ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target := by
  apply (finFourCensusChordSystem shape).exists_uniformPayoff r _ fits
  clear fits
  revert shape
  unfold FinFourSixChordSystem.Matched Function.Bijective Function.Injective Function.Surjective
  decide

/-- A finite sign test certifies original reward tables against any of the enumerated
skeletons. Entries away from the twelve selected corners need no additional checks. -/
theorem finFourUniformPayoff_of_censusChordMask (shape : Fin 3) (r : Reward)
    (strict positive : ℕ) (raw : FinFourFitsJoiningMasks r strict positive)
    (ties : ∀ k, let d := finFourCensusChordSystem shape
      finFourJoiningMaskSign strict positive (d.lower k) (d.mixer k) = .eq)
    (directions : ∀ v, let d := finFourCensusChordSystem shape
      finFourJoiningMaskSign strict positive (d.corner v) (d.depart v) = .lt ∧
      ∀ j, j ≠ d.mixer v.1 → j ≠ d.depart v → finFourJoiningMaskSign strict positive
        (d.corner v) j ≠ .lt) :
    ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target := by
  have cornerData : ∀ (s : Fin 3) (k : Fin 6),
      let d := finFourCensusChordSystem s
      (d.lower k).Nonempty ∧ d.mixer k ∉ d.lower k := by decide
  apply finFourUniformPayoff_of_censusChordSystem shape r
  let d := finFourCensusChordSystem shape
  constructor
  · intro k
    obtain ⟨hn, hm⟩ := cornerData shape k
    have value := raw _ hn (d.mixer k)
    rw [ties k] at value
    dsimp only [d] at value
    symm
    simpa only [finFourChordSlack, finFourChordFlip, hm, ite_false, finFourChordReceipt,
      hn.ne_empty, Finset.insert_ne_empty, sub_eq_zero, FinFourSixChordSystem.corner,
      Bool.true_eq, ite_true] using value
  · intro v
    have hn : (d.corner v).Nonempty := by
      rcases v with ⟨k, b⟩
      cases b
      · exact (cornerData shape k).1
      · exact Finset.insert_nonempty _ _
    constructor
    · have value := raw _ hn (d.depart v)
      rwa [(directions v).1] at value
    · intro j hj hd
      have value := raw _ hn j
      cases sign : finFourJoiningMaskSign strict positive (d.corner v) j with
      | lt => exact ((directions v).2 j hj hd sign).elim
      | eq => rw [sign] at value; exact value.ge
      | gt => rw [sign] at value; exact value.le

/-- A strictly negative determinant of the original singleton comparison matrix suffices
for existence, including tables whose other minors or singleton comparisons vanish. -/
theorem exists_uniformPayoff_of_finFour_singleton_det_neg (r : Reward)
    (negative : (quittingSingletonMatrix r).det < 0) :
    ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target := by
  have cont : Continuous (fun R : Reward => (quittingSingletonMatrix R).det) := by
    apply Continuous.matrix_det
    unfold quittingSingletonMatrix
    fun_prop
  obtain ⟨ε, pos, ball⟩ := Metric.isOpen_iff.mp
    (isOpen_lt cont continuous_const) r negative
  apply exists_uniformEquilibriumPayoff_of_arbitrarily_close_reward_tables
  intro δ dpos
  obtain ⟨R, gen, near, _⟩ := exists_finFourGenericSingletonReward_close r (lt_min pos dpos)
  refine ⟨R, fun S i => ((near S i).trans_le (min_le_right _ _)).le, ?_⟩
  by_contra no
  have Rneg : (quittingSingletonMatrix R).det < 0 := by
    apply ball
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff pos]
    intro S
    rw [pi_norm_lt_iff pos]
    exact fun i => (near S i).trans_le (min_le_left _ _)
  exact Rneg.not_gt (exists_singlePriceMinorAxis_of_generic_noUniform R gen no).1

/-- A nonpositive singleton determinant suffices on arbitrary signed Fin4 reward tables.
At determinant zero, multilinearity over independent row reflections produces negative
determinants arbitrarily close to the original reward. -/
theorem exists_uniformPayoff_of_finFour_singleton_det_nonpos (r : Reward)
    (bound : (quittingSingletonMatrix r).det ≤ 0) :
    ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target := by
  rcases lt_or_eq_of_le bound with hneg | hz
  · exact exists_uniformPayoff_of_finFour_singleton_det_neg r hneg
  apply exists_uniformEquilibriumPayoff_of_arbitrarily_close_reward_tables
  intro δ hd
  obtain ⟨R, gen, near, _⟩ := exists_finFourGenericSingletonReward_close r hd
  let G := quittingSingletonMatrix r
  let B := quittingSingletonMatrix R
  let C := (2 : ℝ) • G - B
  let corner (S : Finset (Fin 4)) : Reward := fun T i =>
    if i ∈ S then R T i else 2 * r T i - R T i
  have close (S : Finset (Fin 4)) (T) (i) : |corner S T i - r T i| ≤ δ := by
    by_cases hi : i ∈ S
    · simpa [corner, hi] using (near T i).le
    · simpa only [corner, ite_eq_right hi, show 2 * r T i - R T i - r T i =
          -(R T i - r T i) by ring, abs_neg] using (near T i).le
  have matrix (S : Finset (Fin 4)) : quittingSingletonMatrix (corner S) = S.piecewise B C := by
    ext i j
    by_cases hi : i ∈ S
    · simp [B, quittingSingletonMatrix, corner, Finset.piecewise, hi]
    · simp [B, C, G, quittingSingletonMatrix, corner, Finset.piecewise, hi]
      ring
  have sum := Matrix.detRowAlternating.toMultilinearMap.map_add_univ B C
  change (B + C).det = ∑ S : Finset (Fin 4), Matrix.det (S.piecewise B C) at sum
  have add : B + C = (2 : ℝ) • G := by dsimp [C]; abel
  rw [add, Matrix.det_smul, show G.det = 0 from hz, mul_zero] at sum
  have someNeg : ∃ S : Finset (Fin 4), Matrix.det (S.piecewise B C) < 0 := by
    by_contra! nonneg
    have Bu : 0 < Matrix.det ((Finset.univ : Finset (Fin 4)).piecewise B C) := by
      have all : Matrix.det ((Finset.univ : Finset (Fin 4)).piecewise B C) = B.det :=
        congrArg Matrix.det (show (Finset.univ : Finset (Fin 4)).piecewise B C = B from
          Finset.piecewise_univ _ _)
      rw [all]
      have Bnonneg := nonneg Finset.univ
      rw [all] at Bnonneg
      exact lt_of_le_of_ne Bnonneg (show B.det ≠ 0 from gen.2.1).symm
    exact (Finset.sum_pos' (fun S _ => nonneg S)
      ⟨Finset.univ, Finset.mem_univ _, Bu⟩).ne' sum.symm
  obtain ⟨S, hs⟩ := someNeg
  exact ⟨corner S, close S, exists_uniformPayoff_of_finFour_singleton_det_neg _ ((matrix S) ▸ hs)⟩

private theorem finFour_det_eq_core_det_mul_tangent (G : Matrix (Fin 4) (Fin 4) ℝ)
    (h : Fin 3 → ℝ) (hh : (G.submatrix Fin.castSucc Fin.castSucc).mulVec h =
      fun i => -G i.castSucc 3) (diag : G 3 3 = 0) :
    G.det = (G.submatrix Fin.castSucc Fin.castSucc).det * ∑ i : Fin 3, h i * G 3 i.castSucc := by
  let v : Fin 4 → ℝ := Fin.snoc h 1
  let p := ∑ i : Fin 3, h i * G 3 i.castSucc
  have image : G.mulVec v = Pi.single (Fin.last 3) p := by
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    simp only [v, Fin.snoc_castSucc, Fin.snoc_last, mul_one]
    cases i using Fin.lastCases with
    | last => simp [diag, p, show Fin.last 3 = (3 : Fin 4) from rfl, mul_comm]
    | cast i =>
      have t := congrFun hh i
      change (∑ j : Fin 3, G i.castSucc j.castSucc * h j) = -G i.castSucc 3 at t
      rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last i), t]
      exact neg_add_cancel _
  have cofactor : G.adjugate (Fin.last 3) (Fin.last 3) =
      (G.submatrix Fin.castSucc Fin.castSucc).det := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last]
    norm_num [Fin.val_last]
  have val := congrFun (cramer_mulVec_eq_det_smul G v) (Fin.last 3)
  rw [image, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_single] at val
  change G.adjugate (Fin.last 3) (Fin.last 3) * p = G.det * v (Fin.last 3) at val
  rw [cofactor, show v (Fin.last 3) = 1 by simp only [v, Fin.snoc_last], mul_one] at val
  exact val.symm

open CyclicSymmetricStationaryGapIVT CyclicSymmetricStationaryGapIVT.MarkedCorePair in
/-- A positive principal core determinant permits every receipt of the observer to be
set after the marked pair price. A nonpositive full determinant uses payoff closure. -/
theorem exists_uniformPayoff_eventually_shift_corePair_free_observer (r : Reward)
    (h a : Fin 3 → ℝ) (s : ℝ) (hp : ∀ i, 0 < h i) (ap : ∀ i, 0 < a i)
    (hh : ((quittingSingletonMatrix r).submatrix Fin.castSucc Fin.castSucc).mulVec h =
      fun i => -quittingSingletonMatrix r i.castSucc 3)
    (ha : ((quittingSingletonMatrix r).submatrix Fin.castSucc Fin.castSucc).mulVec a =
      Pi.single 0 s)
    (det : 0 < ((quittingSingletonMatrix r).submatrix Fin.castSucc Fin.castSucc).det) :
    ∀ᶠ M : ℝ in Filter.atTop, ∀ other : Reward, (∀ (i : Fin 3) S,
      other S i.castSucc = shiftRivalPrice r 0 {1, 2} (-s * M) S i.castSucc) →
      ∃ target, (quittingGame other).IsUniformEquilibriumPayoff none target := by
  filter_upwards [exists_stationaryUniformPayoff_eventually_shift_corePair r h a s hp ap hh ha
    det.ne'] with M hm
  intro other same
  by_cases tangent : 0 < ∑ i : Fin 3, h i * quittingSingletonMatrix other 3 i.castSucc
  · obtain ⟨_, _, pay⟩ := hm other same tangent
    exact ⟨_, pay⟩
  have small (j : Fin 4) : ({j} : Finset (Fin 4)).erase 0 ≠ {1, 2} := by fin_cases j <;> decide
  have entry (i : Fin 3) (j : Fin 4) : quittingSingletonMatrix other i.castSucc j =
      quittingSingletonMatrix r i.castSucc j := by
    simp only [quittingSingletonMatrix, same, shiftRivalPrice, small, and_false, ite_false,
      add_zero]
  have sub : (quittingSingletonMatrix other).submatrix Fin.castSucc Fin.castSucc =
      (quittingSingletonMatrix r).submatrix Fin.castSucc Fin.castSucc :=
    Matrix.ext fun i j => entry i j.castSucc
  apply exists_uniformPayoff_of_finFour_singleton_det_nonpos
  rw [finFour_det_eq_core_det_mul_tangent _ h (by simpa only [sub, entry] using hh)
    (by simp [quittingSingletonMatrix]), sub]
  exact mul_nonpos_of_nonneg_of_nonpos det.le (le_of_not_gt tangent)

private theorem singlePrice_tail_of_actual_minor_axis (r : Reward)
    (roles :
    let G := quittingSingletonMatrix r
    0 < G.det ∧ ∃ o j n p : Fin 4, distinctAxisRoles o j n p = true ∧
      (∃ x, (∀ i, 0 < x i) ∧ G.mulVec x = axis o) ∧
      let A := G.submatrix ![j, n, p] ![j, n, p]
      0 < A.det ∧ ∃ v : Fin 3 → ℝ, (∀ i, 0 < v i) ∧
        (A.mulVec v = Pi.single 0 1 ∨ A.mulVec v = Pi.single 0 (-1))) :
    ∃ (e : Fin 4 ≃ Fin 4) (h : Fin 3 → ℝ) (s : ℝ), (∀ i, 0 < h i) ∧
      (s = 1 ∨ s = -1) ∧
      0 < (∑ i : Fin 3, h i * quittingSingletonMatrix (quittingRewardReindex e r) 3 i.castSucc) ∧
      ∀ base : Reward, (∀ (i : Fin 3) (k : Fin 4),
        quittingSingletonMatrix (quittingRewardReindex e base) i.castSucc k =
          quittingSingletonMatrix (quittingRewardReindex e r) i.castSucc k) →
      ∀ᶠ M : ℝ in Filter.atTop, ∀ other : Reward,
        (∀ (i : Fin 3) S, quittingRewardReindex e other S i.castSucc =
          CyclicSymmetricStationaryGapIVT.shiftRivalPrice (quittingRewardReindex e base)
            0 {1, 2} (-s * M) S i.castSucc) →
        ∃ target, (quittingGame other).IsUniformEquilibriumPayoff Option.none target := by
  obtain ⟨_, o, j, n, p, distinct, ⟨x, xp, image⟩, minor, a, ap, col⟩ := roles
  simp only [distinctAxisRoles, Bool.and_eq_true, bne_iff_ne] at distinct
  obtain ⟨⟨⟨⟨⟨oj, on'⟩, op⟩, jn⟩, jp⟩, np⟩ := distinct
  let f : Fin 4 → Fin 4 := ![j, n, p, o]
  have inj : Function.Injective f := by
    intro k l he
    fin_cases k <;> fin_cases l <;> simp_all [f, ne_comm]
  let label := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj)
  have last : label (Fin.last 3) = o := rfl
  let R := quittingRewardReindex label.symm r
  let B := quittingSingletonMatrix R
  let A := B.submatrix Fin.castSucc Fin.castSucc
  have ent (i k : Fin 4) : B i k = quittingSingletonMatrix r (label i) (label k) := by
    rw [show B = _ from quittingSingletonMatrix_rewardReindex label.symm r]
    rfl
  have sub : A = (quittingSingletonMatrix r).submatrix ![j, n, p] ![j, n, p] := by
    ext i k
    change B i.castSucc k.castSucc = _
    rw [ent]
    fin_cases i <;> fin_cases k <;> rfl
  let h (i : Fin 3) := x (label i.castSucc) / x o
  have hp (i : Fin 3) : 0 < h i := div_pos (xp _) (xp _)
  have eq (i : Fin 4) : (∑ k : Fin 3, B i k.castSucc * x (label k.castSucc)) +
      B i 3 * x o = axis o (label i) := by
    have t := congrFun image (label i)
    change (∑ k, quittingSingletonMatrix r (label i) k * x k) = _ at t
    rw [← label.sum_comp (fun k => quittingSingletonMatrix r (label i) k * x k),
      Fin.sum_univ_castSucc] at t
    simpa only [ent, last, show label 3 = o from rfl] using t
  have core : A.mulVec h = fun i => -B i.castSucc 3 := by
    ext i
    have neq : label i.castSucc ≠ o := fun he =>
      (Fin.castSucc_ne_last i) (label.injective
        (show label i.castSucc = label (Fin.last 3) from he))
    have z := eq i.castSucc
    simp [axis, neq] at z
    change (∑ k : Fin 3, B i.castSucc k.castSucc * (x (label k.castSucc) / x o)) = _
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, div_eq_iff (xp o).ne']
    linarith
  have tangent : 0 < ∑ k : Fin 3, h k * B 3 k.castSucc := by
    have z := eq 3
    have z3 : B 3 3 = 0 := by simp [B, quittingSingletonMatrix]
    rw [z3, zero_mul, add_zero] at z
    change _ = axis o o at z
    simp [axis] at z
    simp only [h, div_mul_eq_mul_div, ← Finset.sum_div]
    apply div_pos _ (xp o)
    simpa only [mul_comm] using (show 0 < ∑ k : Fin 3, B 3 k.castSucc * x (label k.castSucc) by
      linarith)
  obtain ⟨s, sign, col'⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ A.mulVec a = Pi.single 0 s := by
    rw [sub]
    rcases col with pos | neg
    · exact ⟨1, Or.inl rfl, pos⟩
    · exact ⟨-1, Or.inr rfl, neg⟩
  refine ⟨label.symm, h, s, hp, sign, tangent, ?_⟩
  intro base keep
  let baseR := quittingRewardReindex label.symm base
  let baseG := quittingSingletonMatrix baseR
  have coreSub : baseG.submatrix Fin.castSucc Fin.castSucc = A :=
    Matrix.ext fun i k => keep i k.castSucc
  have baseCore : (baseG.submatrix Fin.castSucc Fin.castSucc).mulVec h =
      fun i => -baseG i.castSucc 3 := by
    simpa only [coreSub, show ∀ i : Fin 3, baseG i.castSucc 3 = B i.castSucc 3 from
      fun i => keep i 3] using core
  have tail := exists_uniformPayoff_eventually_shift_corePair_free_observer baseR h a s hp ap
    baseCore (show (baseG.submatrix Fin.castSucc Fin.castSucc).mulVec a = _ by rw [coreSub, col'])
    (show 0 < (baseG.submatrix Fin.castSucc Fin.castSucc).det by rw [coreSub, sub]; exact minor)
  filter_upwards [tail] with M hm
  intro other same
  exact quittingGame_exists_uniformEquilibriumPayoff_of_reindex label.symm other
    (hm (quittingRewardReindex label.symm other) same)

open CyclicSymmetricStationaryGapIVT.MarkedCorePair in
/-- A hypothetical generic failed original table supplies a permutation, a direction for one
physical pair price and a positive observer tangent. Changing that price far enough in the
selected direction produces a signed payoff in the original player labels. The observer's
entire reward row may be supplied after the price. The selection precedes all higher core
receipts. -/
theorem exists_reindexed_singlePrice_tail_of_generic_noUniform (r : Reward)
    (generic : IsFinFourGenericSingletonMatrix (quittingSingletonMatrix r))
    (none : ¬ ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target) :
    ∃ (e : Fin 4 ≃ Fin 4) (h : Fin 3 → ℝ) (s : ℝ), (∀ i, 0 < h i) ∧
      (s = 1 ∨ s = -1) ∧
      0 < (∑ i : Fin 3, h i * quittingSingletonMatrix (quittingRewardReindex e r) 3 i.castSucc) ∧
      ∀ base : Reward, (∀ (i : Fin 3) (k : Fin 4),
        quittingSingletonMatrix (quittingRewardReindex e base) i.castSucc k =
          quittingSingletonMatrix (quittingRewardReindex e r) i.castSucc k) →
      ∀ᶠ M : ℝ in Filter.atTop, ∀ other : Reward,
        (∀ (i : Fin 3) S, quittingRewardReindex e other S i.castSucc =
          CyclicSymmetricStationaryGapIVT.shiftRivalPrice (quittingRewardReindex e base)
            0 {1, 2} (-s * M) S i.castSucc) →
        ∃ target, (quittingGame other).IsUniformEquilibriumPayoff Option.none target :=
  singlePrice_tail_of_actual_minor_axis r (exists_singlePriceMinorAxis_of_generic_noUniform
    r generic none)

private theorem finFour_failedReward_isOpen :
    IsOpen {r : Reward | ¬ ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target} := by
  rw [Metric.isOpen_iff]
  intro r none
  by_contra! fail
  apply none
  apply exists_uniformEquilibriumPayoff_of_arbitrarily_close_reward_tables
  intro δ hd
  obtain ⟨R, near, hR⟩ := Set.not_subset.mp (fail δ hd)
  refine ⟨R, ?_, by simpa using hR⟩
  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hd] at near
  exact fun S i => ((pi_norm_lt_iff hd).mp (near S) i).le

private theorem exists_finFourGeneric_in_open {U : Set Reward} (op : IsOpen U)
    {r : Reward} (hr : r ∈ U) :
    ∃ R ∈ U, IsFinFourGenericSingletonMatrix (quittingSingletonMatrix R) := by
  obtain ⟨δ, hd, ball⟩ := Metric.isOpen_iff.mp op r hr
  obtain ⟨R, gen, near, _⟩ := exists_finFourGenericSingletonReward_close r hd
  refine ⟨R, ball ?_, gen⟩
  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hd]
  exact fun S => (pi_norm_lt_iff hd).mpr fun i => near S i

private theorem exists_strictly_positive_row_annihilator (g : Fin 4 → ℝ)
    (hp : ∃ i, 0 < g i) (hn : ∃ i, g i < 0) :
    ∃ w : Fin 4 → ℝ, (∀ i, 0 < w i) ∧ g ⬝ᵥ w = 0 := by
  let m := ∑ i, g i
  obtain ⟨j, hj, hs⟩ : ∃ j, g j ≠ 0 ∧ 0 ≤ -m / g j := by
    by_cases hm : 0 ≤ m
    · obtain ⟨j, h⟩ := hn
      exact ⟨j, h.ne, by rw [le_div_iff_of_neg h]; simpa using neg_nonpos.mpr hm⟩
    · obtain ⟨j, h⟩ := hp
      exact ⟨j, h.ne', div_nonneg (neg_nonneg.mpr (le_of_not_ge hm)) h.le⟩
  refine ⟨1 + Pi.single j (-m / g j), ?_, ?_⟩
  · intro i
    by_cases eq : i = j
    · subst i
      simpa only [Pi.add_apply, Pi.one_apply, Pi.single_eq_same] using
        add_pos_of_pos_of_nonneg zero_lt_one hs
    · simp [eq]
  · rw [dotProduct_add, dotProduct_single]
    simp only [dotProduct, Pi.one_apply, mul_one]
    change m + g j * (-m / g j) = 0
    field_simp
    ring

private theorem generic_positive_transport (r : Reward)
    (pos : ∀ i, ∃ j, 0 < quittingSingletonMatrix r i j)
    (neg : ∀ i, ∃ j, quittingSingletonMatrix r i j < 0)
    (none : ¬ ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target) :
    let G := quittingSingletonMatrix r
    ∃ R : Reward, IsFinFourGenericSingletonMatrix (quittingSingletonMatrix R) ∧
      (¬ ∃ target, (quittingGame R).IsUniformEquilibriumPayoff Option.none target) ∧
      (∀ i j, 0 < (G⁻¹ * quittingSingletonMatrix R) i j) ∧
      ∀ i j, G i j ≠ 0 → 0 < G i j * quittingSingletonMatrix R i j := by
  let G := quittingSingletonMatrix r
  have det : 0 < G.det := by
    by_contra! hd
    exact none (exists_uniformPayoff_of_finFour_singleton_det_nonpos r hd)
  choose w wp wz using fun i => exists_strictly_positive_row_annihilator (G i) (pos i) (neg i)
  let D : Matrix (Fin 4) (Fin 4) ℝ := fun j i => w i j
  let H := G * D
  have diag (i : Fin 4) : H i i = 0 := wz i
  let R (t : ℝ) : Reward := fun S i => r S i + t * ∑ j ∈ S.val, H i j
  have R0 : R 0 = r := by ext; simp [R]
  have Rmat (t : ℝ) : quittingSingletonMatrix (R t) = G + t • H := by
    ext i j
    simp [R, G, quittingSingletonMatrix, diag]
    ring
  let V : Set Reward := {b | (¬ ∃ target, (quittingGame b).IsUniformEquilibriumPayoff
    Option.none target) ∧ ∀ i j, G i j ≠ 0 → 0 < G i j * quittingSingletonMatrix b i j}
  have entry (i j : Fin 4) : Continuous (fun b : Reward => quittingSingletonMatrix b i j) := by
    unfold quittingSingletonMatrix
    fun_prop
  have vo : IsOpen V := by
    change IsOpen ({b : Reward | ¬ ∃ target, (quittingGame b).IsUniformEquilibriumPayoff
      Option.none target} ∩ {b : Reward | ∀ i j, G i j ≠ 0 →
        0 < G i j * quittingSingletonMatrix b i j})
    apply finFour_failedReward_isOpen.inter
    convert isOpen_iInter_of_finite (fun i : Fin 4 => isOpen_iInter_of_finite (fun j : Fin 4 =>
      show IsOpen {b : Reward | G i j ≠ 0 → 0 < G i j * quittingSingletonMatrix b i j} from
        by
          by_cases zero : G i j = 0
          · simp [zero]
          · rw [show {b : Reward | G i j ≠ 0 → 0 < G i j * quittingSingletonMatrix b i j} =
                {b : Reward | 0 < G i j * quittingSingletonMatrix b i j} from
                Set.ext fun _ => ⟨fun h => h zero, fun h _ => h⟩]
            exact isOpen_lt (continuous_const (y := (0 : ℝ)))
              (continuous_const.mul (entry i j)))) using 1
    ext b
    simp
  have vr : r ∈ V := ⟨none, fun i j hn => mul_self_pos.mpr hn⟩
  have ct : Continuous R := by dsimp [R]; fun_prop
  have near := ct.continuousAt.preimage_mem_nhds (vo.mem_nhds (R0 ▸ vr))
  obtain ⟨t, ht, tv⟩ := (show ∀ᶠ t in nhds (0 : ℝ), R t ∈ V from near).exists_gt
  let W : Set Reward := {b | ∀ i j, 0 < (G⁻¹ * quittingSingletonMatrix b) i j}
  have wo : IsOpen W := by
    convert isOpen_iInter_of_finite (fun i : Fin 4 => isOpen_iInter_of_finite (fun j : Fin 4 =>
      show IsOpen {b : Reward | 0 < (G⁻¹ * quittingSingletonMatrix b) i j} from
        isOpen_lt continuous_const (by simp only [Matrix.mul_apply]; fun_prop))) using 1
    ext b
    simp [W]
  have wt : R t ∈ W := by
    have test : G⁻¹ * quittingSingletonMatrix (R t) = 1 + t • D := by
      rw [Rmat, Matrix.mul_add, Matrix.mul_smul, show H = G * D from rfl, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr det.ne'), Matrix.one_mul]
    intro i j
    rw [test]
    exact add_pos_of_nonneg_of_pos (show 0 ≤ (1 : Matrix (Fin 4) (Fin 4) ℝ) i j by
      rw [Matrix.one_apply]; split <;> norm_num) (mul_pos ht (wp j i))
  obtain ⟨b, ⟨vb, wb⟩, gen⟩ := exists_finFourGeneric_in_open (vo.inter wo) ⟨tv, wt⟩
  exact ⟨b, gen, vb.1, wb, vb.2⟩

private theorem transported_full_axis (G B : Matrix (Fin 4) (Fin 4) ℝ)
    (det : 0 < G.det) (mix : ∀ i j, 0 < (G⁻¹ * B) i j)
    (o : Fin 4) {x : Fin 4 → ℝ} (pos : ∀ i, 0 < x i) (image : B.mulVec x = axis o) :
    ∃ y, (∀ i, 0 < y i) ∧ G.mulVec y = axis o := by
  refine ⟨(G⁻¹ * B).mulVec x, fun i =>
    Finset.sum_pos (fun j _ => mul_pos (mix i j) (pos j)) Finset.univ_nonempty, ?_⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
    det.ne'), Matrix.one_mul, image]

/-- Strict original singleton comparisons suffice for the simultaneous full axis and the two
mixed rows at the same marked core. Off-diagonal cofactors of the supplied table may vanish. -/
theorem exists_singlePriceRoles_of_strict_noUniform (r : Reward)
    (strict : ∀ i j, i ≠ j → quittingSingletonMatrix r i j ≠ 0)
    (none : ¬ ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target) :
    let G := quittingSingletonMatrix r
    0 < G.det ∧ ∃ o j n p : Fin 4, distinctAxisRoles o j n p = true ∧
      G n j * G n p < 0 ∧ G p j * G p n < 0 ∧
      ∃ x, (∀ i, 0 < x i) ∧ G.mulVec x = axis o := by
  obtain ⟨pos, neg, _⟩ := finFourSingletonMatrix_rowColumnSigns_of_noUniform r strict none
  obtain ⟨R, gen, noR, mix, signs⟩ := generic_positive_transport r pos neg none
  obtain ⟨_, o, j, n, p, dist, hn, hp, x, xp, img⟩ := exists_singlePriceRoles_of_generic_noUniform
    R gen noR
  let G := quittingSingletonMatrix r
  have det : 0 < G.det := lt_of_not_ge (fun hz =>
    none (exists_uniformPayoff_of_finFour_singleton_det_nonpos r hz))
  have tr (i j k : Fin 4) (hi : i ≠ j) (hk : i ≠ k)
      (minor : quittingSingletonMatrix R i j * quittingSingletonMatrix R i k < 0) :
      G i j * G i k < 0 := by
    have a := signs i j (strict i j hi)
    have b := signs i k (strict i k hk)
    change 0 < G i j * _ at a
    change 0 < G i k * _ at b
    have t := mul_pos a b
    have tt : 0 < (G i j * G i k) *
        (quittingSingletonMatrix R i j * quittingSingletonMatrix R i k) := by
      convert t using 1; ring
    exact (mul_pos_iff.mp tt).resolve_left (fun h => minor.not_gt h.2) |>.1
  refine ⟨det, o, j, n, p, dist, ?_⟩
  simp only [distinctAxisRoles, Bool.and_eq_true, bne_iff_ne] at dist
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, jn⟩, jp⟩, np⟩ := dist
  exact ⟨tr n j p jn.symm np hn, tr p j n jp.symm np.symm hp,
    transported_full_axis G _ det mix o xp img⟩

/-- The actual permutation and marked price direction apply at every strictly signed
singleton table, including tables with vanishing off-diagonal cofactors. -/
theorem exists_reindexed_singlePrice_tail_of_strict_noUniform (r : Reward)
    (strict : ∀ i j, i ≠ j → quittingSingletonMatrix r i j ≠ 0)
    (none : ¬ ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target) :
    ∃ (e : Fin 4 ≃ Fin 4) (h : Fin 3 → ℝ) (s : ℝ), (∀ i, 0 < h i) ∧
      (s = 1 ∨ s = -1) ∧
      0 < (∑ i : Fin 3, h i * quittingSingletonMatrix (quittingRewardReindex e r) 3 i.castSucc) ∧
      ∀ base : Reward, (∀ (i : Fin 3) (k : Fin 4),
        quittingSingletonMatrix (quittingRewardReindex e base) i.castSucc k =
          quittingSingletonMatrix (quittingRewardReindex e r) i.castSucc k) →
      ∀ᶠ M : ℝ in Filter.atTop, ∀ other : Reward,
        (∀ (i : Fin 3) S, quittingRewardReindex e other S i.castSucc =
          CyclicSymmetricStationaryGapIVT.shiftRivalPrice (quittingRewardReindex e base)
            0 {1, 2} (-s * M) S i.castSucc) →
        ∃ target, (quittingGame other).IsUniformEquilibriumPayoff Option.none target :=
  singlePrice_tail_of_actual_minor_axis r
    (minorAxis_of_actual_singlePriceRoles r
      (exists_singlePriceRoles_of_strict_noUniform r strict none))

private theorem finFour_mixedRows_of_noUniform (r : Reward)
    (none : ¬ ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target) :
    (∀ i, ∃ j, 0 < quittingSingletonMatrix r i j) ∧
      ∀ i, ∃ j, quittingSingletonMatrix r i j < 0 := by
  refine ⟨exists_positive_entry_in_row_of_standardQ _
    (finFourSingletonMatrix_standardQ_r0Degree_of_noUniform r none).1, ?_⟩
  let G := quittingSingletonMatrix r
  let R (t : ℝ) : Reward := fun S i => r S i + if S.val = {i} then 0 else t
  have R0 : R 0 = r := by ext; simp [R]
  have mat (t : ℝ) (i j : Fin 4) (hne : i ≠ j) : quittingSingletonMatrix (R t) i j =
      G i j + t := by
    simp [quittingSingletonMatrix, R, G, Ne.symm hne]
    ring
  have ct : Continuous R := by
    apply continuous_pi
    intro S
    apply continuous_pi
    intro i
    by_cases eq : S.val = {i} <;> simp [R, eq] <;> fun_prop
  have bad : ∀ᶠ t in nhds (0 : ℝ),
      ¬ ∃ target, (quittingGame (R t)).IsUniformEquilibriumPayoff Option.none target :=
    ct.continuousAt.preimage_mem_nhds (finFour_failedReward_isOpen.mem_nhds (R0 ▸ none))
  have avoid (i j : Fin 4) : ∀ᶠ t in nhds (0 : ℝ), G i j ≠ 0 → G i j + t ≠ 0 := by
    by_cases zero : G i j = 0
    · exact Filter.Eventually.of_forall fun _ h => (h zero).elim
    · have h := (continuous_const.add continuous_id).continuousAt.eventually_ne
          (show G i j + (0 : ℝ) ≠ 0 by simpa using zero)
      exact h.mono fun _ hz _ => hz
  have good := bad.and (Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (avoid i))
  obtain ⟨t, ht, noR, nozero⟩ := good.exists_gt
  have strict (i j : Fin 4) (hne : i ≠ j) : quittingSingletonMatrix (R t) i j ≠ 0 := by
    rw [mat t i j hne]
    by_cases zero : G i j = 0
    · simpa [zero] using ht.ne'
    · exact nozero i j zero
  intro i
  obtain ⟨j, hj⟩ := (finFourSingletonMatrix_rowColumnSigns_of_noUniform (R t) strict noR).2.1 i
  have hne : i ≠ j := by rintro rfl; simp [quittingSingletonMatrix] at hj
  rw [mat t i j hne] at hj
  exact ⟨j, (lt_add_of_pos_right _ ht).trans hj⟩

/-- A failed original signed Fin4 table has a strict positive inverse column on its literal
singleton matrix, without genericity or any restriction on tied singleton comparisons. -/
theorem finFour_singleton_det_pos_and_positive_axis_of_noUniform (r : Reward)
    (none : ¬ ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target) :
    let G := quittingSingletonMatrix r
    0 < G.det ∧ ∃ o x, (∀ i, 0 < x i) ∧ G.mulVec x = axis o := by
  obtain ⟨pos, neg⟩ := finFour_mixedRows_of_noUniform r none
  obtain ⟨R, gen, noR, mix, _⟩ := generic_positive_transport r pos neg none
  obtain ⟨_, o, _, _, _, _, _, _, x, xp, image⟩ := exists_singlePriceRoles_of_generic_noUniform
    R gen noR
  have det : 0 < (quittingSingletonMatrix r).det := lt_of_not_ge (fun hd =>
    none (exists_uniformPayoff_of_finFour_singleton_det_nonpos r hd))
  exact ⟨det, o, transported_full_axis _ _ det mix o xp image⟩

private theorem exists_generic_refinement_in_open {U : Set Reward} (op : IsOpen U)
    (r : Reward) (hr : r ∈ U) (s : StrictSignPattern) (diag : ∀ i, s i i = false)
    (keep : ∀ i j, quittingSingletonMatrix r i j ≠ 0 →
      decide (0 < quittingSingletonMatrix r i j) = s i j) :
    ∃ R ∈ U, IsFinFourGenericSingletonMatrix (quittingSingletonMatrix R) ∧
      finFourSingletonSignPattern R = s := by
  let G := quittingSingletonMatrix r
  let P : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
    if i = j then 0 else if s i j then 1 else -1
  let R (t : ℝ) : Reward := fun S i => r S i + t * ∑ j ∈ S.val, P i j
  have R0 : R 0 = r := by ext; simp [R]
  have mat (t : ℝ) (i j : Fin 4) : quittingSingletonMatrix (R t) i j = G i j + t * P i j := by
    simp [R, G, quittingSingletonMatrix, show P i i = 0 by simp [P]]
    ring
  have ct : Continuous R := by dsimp [R]; fun_prop
  have near : ∀ᶠ t in nhds (0 : ℝ), R t ∈ U := ct.continuousAt.preimage_mem_nhds
    (op.mem_nhds (R0 ▸ hr))
  let V : Set Reward := {b | ∀ i j, i ≠ j → 0 < P i j * quittingSingletonMatrix b i j}
  have vo : IsOpen V := by
    convert isOpen_iInter_of_finite (fun i : Fin 4 => isOpen_iInter_of_finite (fun j : Fin 4 =>
      show IsOpen {b : Reward | i ≠ j → 0 < P i j * quittingSingletonMatrix b i j} from by
        by_cases eq : i = j
        · simp [eq]
        · rw [show {b : Reward | i ≠ j → 0 < P i j * quittingSingletonMatrix b i j} =
              {b : Reward | 0 < P i j * quittingSingletonMatrix b i j} from
              Set.ext fun _ => ⟨fun h => h eq, fun h _ => h⟩]
          exact isOpen_lt continuous_const (by unfold quittingSingletonMatrix; fun_prop))) using 1
    ext b
    simp [V]
  have current (t : ℝ) (ht : 0 < t) : R t ∈ V := by
    intro i j ne
    rw [mat]
    by_cases which : s i j = true
    · have nonneg : 0 ≤ G i j := by
        by_contra! lt
        have h := keep i j lt.ne
        simp [which] at h
        exact lt.not_gt h
      simp [P, ne, which, add_pos_of_nonneg_of_pos nonneg ht]
    · have nonpos : G i j ≤ 0 := by
        by_contra! lt
        have h := keep i j lt.ne'
        simp [which] at h
        exact lt.not_ge h
      simp [P, ne, which]
      linarith
  obtain ⟨t, ht, hU⟩ := near.exists_gt
  obtain ⟨b, ⟨bu, bv⟩, bg⟩ := exists_finFourGeneric_in_open (op.inter vo) ⟨hU, current t ht⟩
  refine ⟨b, bu, bg, ?_⟩
  funext i j
  by_cases ne : i = j
  · subst j
    simp [finFourSingletonSignPattern, quittingSingletonMatrix, diag]
  · have positive := bv i j ne
    by_cases h : s i j = true <;> simp [P, ne, h] at positive <;>
      simp [finFourSingletonSignPattern, positive, h, positive.not_gt]

private theorem cofactor_nonneg_of_forced_refinement (r : Reward) (s : StrictSignPattern)
    (diag : ∀ i, s i i = false) (o : Fin 4) (forced : forcedJointAxis s o = true)
    (compatible : ∀ i j, quittingSingletonMatrix r i j ≠ 0 →
      decide (0 < quittingSingletonMatrix r i j) = s i j)
    (none : ¬ ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target) (i : Fin 4) :
    0 ≤ (quittingSingletonMatrix r).adjugate i o := by
  by_contra! neg
  let V := {b : Reward | (quittingSingletonMatrix b).adjugate i o < 0}
  have vo : IsOpen V := by
    apply isOpen_lt _ continuous_const
    simp only [Matrix.adjugate_fin_succ_eq_det_submatrix]
    apply continuous_const.mul
    change Continuous (fun b : Reward =>
      ((quittingSingletonMatrix b).submatrix o.succAbove i.succAbove).det)
    apply Continuous.matrix_det
    unfold Matrix.submatrix quittingSingletonMatrix
    fun_prop
  obtain ⟨b, ⟨noB, bad⟩, gen, same⟩ := exists_generic_refinement_in_open
    (finFour_failedReward_isOpen.inter vo) r ⟨none, neg⟩ s diag compatible
  obtain ⟨det, x, xp, eq⟩ := forcedJointAxis_sound b gen noB (Equiv.refl _) s
    (fun k j => congrFun (congrFun same k) j) o forced
  have cr := congrFun (cramer_mulVec_eq_det_smul (quittingSingletonMatrix b) x) i
  rw [eq, axis, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_single_one] at cr
  change (quittingSingletonMatrix b).adjugate i o = (quittingSingletonMatrix b).det * x i at cr
  exact (show (quittingSingletonMatrix b).adjugate i o < 0 from bad).not_gt
    (cr.symm ▸ mul_pos det (xp i))

private theorem det_ne_zero_of_signed_corners {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) ℝ) (d : D.det ≠ 0) (c : ℝ) (hc : c ≠ 0)
    (nonnegative : ∀ S : Finset (Fin n), 0 ≤ c * Matrix.det (S.piecewise (A + D) (A - D))) :
    A.det ≠ 0 := by
  intro eq
  let P := A + D
  let N := A - D
  have add : P + N = (2 : ℝ) • A := by ext i j; simp [P, N]; ring
  have sub : P + -N = (2 : ℝ) • D := by ext i j; simp [P, N]; ring
  have first := Matrix.detRowAlternating.toMultilinearMap.map_add_univ P N
  change (P + N).det = ∑ S : Finset (Fin n), Matrix.det (S.piecewise P N) at first
  rw [add, Matrix.det_smul, eq, mul_zero] at first
  have zero : ∀ S : Finset (Fin n), Matrix.det (S.piecewise P N) = 0 := by
    intro S
    apply (mul_eq_zero.mp ?_).resolve_left hc
    apply (Finset.sum_eq_zero_iff_of_nonneg (fun T _ => nonnegative T)).mp _ S (Finset.mem_univ S)
    rw [← Finset.mul_sum, first.symm, mul_zero]
  have second := Matrix.detRowAlternating.toMultilinearMap.map_add_univ P (-N)
  change (P + -N).det = ∑ S : Finset (Fin n), Matrix.det (S.piecewise P (-N)) at second
  have vanish (S : Finset (Fin n)) : Matrix.det (S.piecewise P (-N)) = 0 := by
    let row (i : Fin n) : ℝ := if i ∈ S then 1 else -1
    have factors : (S.piecewise P (-N) : Matrix (Fin n) (Fin n) ℝ) =
        Matrix.diagonal row * Matrix.of (S.piecewise P N) := by
      ext i j
      rw [Matrix.diagonal_mul]
      by_cases hi : i ∈ S <;> simp [Finset.piecewise, hi, row, Matrix.of_apply]
    rw [factors, Matrix.det_mul, show (Matrix.of (S.piecewise P N)).det = 0 from zero S,
      mul_zero]
  rw [sub, Matrix.det_smul, Finset.sum_eq_zero (fun S _ => vanish S)] at second
  exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) d) second

private theorem cofactor_pos_of_forced_refinement (r : Reward) (s : StrictSignPattern)
    (diag : ∀ i, s i i = false) (o : Fin 4) (forced : forcedJointAxis s o = true)
    (keep : ∀ i j, quittingSingletonMatrix r i j ≠ 0 →
      decide (0 < quittingSingletonMatrix r i j) = s i j)
    (none : ¬ ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target)
    (E : Matrix (Fin 4) (Fin 4) ℝ) (mask : ∀ i j, quittingSingletonMatrix r i j = 0 → E i j = 0)
    (i : Fin 4) (witness : E.adjugate i o ≠ 0) : 0 < (quittingSingletonMatrix r).adjugate i o := by
  let G := quittingSingletonMatrix r
  let A := G.submatrix o.succAbove i.succAbove
  let H := E.submatrix o.succAbove i.succAbove
  let c : ℝ := (-1) ^ (o.val + i.val)
  have hc : c ≠ 0 := pow_ne_zero _ (by norm_num)
  have hd : H.det ≠ 0 := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix] at witness
    exact right_ne_zero_of_mul witness
  let row (S : Finset (Fin 3)) (k : Fin 4) : ℝ := if k ∈ S.image o.succAbove then 1 else -1
  let R (S : Finset (Fin 3)) (t : ℝ) : Reward := fun T k =>
    r T k + t * row S k * ∑ j ∈ T.val, E k j
  have R0 (S) : R S 0 = r := by ext; simp [R]
  have mat (S t k j) : quittingSingletonMatrix (R S t) k j = G k j + t * row S k * E k j := by
    have d : E k k = 0 := mask k k (by simp [quittingSingletonMatrix])
    simp [R, G, quittingSingletonMatrix, d]
    ring
  have cont (S) : Continuous (R S) := by unfold R; fun_prop
  have near (S) : ∀ᶠ t : ℝ in nhds 0,
      ¬ ∃ target, (quittingGame (R S t)).IsUniformEquilibriumPayoff Option.none target :=
    (cont S).continuousAt.preimage_mem_nhds (finFour_failedReward_isOpen.mem_nhds (R0 S ▸ none))
  have signs (S k j) : ∀ᶠ t : ℝ in nhds 0, quittingSingletonMatrix (R S t) k j ≠ 0 →
      decide (0 < quittingSingletonMatrix (R S t) k j) = s k j := by
    by_cases zero : G k j = 0
    · exact Filter.Eventually.of_forall fun t => by simp [mat, mask k j zero, zero]
    · have at0 : decide (0 < G k j) = s k j := keep k j zero
      have cp : Continuous (fun t : ℝ => quittingSingletonMatrix (R S t) k j) := by
        simp only [mat]
        fun_prop
      rcases lt_or_gt_of_ne zero with z | z
      · have neg := cp.continuousAt.eventually_lt_const
          (show quittingSingletonMatrix (R S 0) k j < 0 by rwa [R0])
        filter_upwards [neg] with t ht
        intro _
        simpa only [decide_eq_false ht.not_gt, decide_eq_false z.not_gt] using at0
      · have pos := cp.continuousAt.eventually_const_lt
          (show 0 < quittingSingletonMatrix (R S 0) k j by rwa [R0])
        filter_upwards [pos] with t ht
        intro _
        simpa only [decide_eq_true ht, decide_eq_true z] using at0
  have good := Filter.eventually_all.mpr fun S => (near S).and
    (Filter.eventually_all.mpr fun k => Filter.eventually_all.mpr (signs S k))
  obtain ⟨t, ht, packet⟩ := good.exists_gt
  have same (S : Finset (Fin 3)) :
      (quittingSingletonMatrix (R S t)).submatrix o.succAbove i.succAbove =
        S.piecewise (A + t • H) (A - t • H) := by
    ext k j
    by_cases hk : k ∈ S <;> simp [Matrix.submatrix_apply, mat, Finset.piecewise, row, hk,
      A, H]; ring
  have nonneg (S : Finset (Fin 3)) : 0 ≤ c * Matrix.det (S.piecewise (A + t • H) (A - t • H)) := by
    have val := cofactor_nonneg_of_forced_refinement (R S t) s diag o forced
      (packet S).2 (packet S).1 i
    rwa [Matrix.adjugate_fin_succ_eq_det_submatrix, same] at val
  have d' : (t • H).det ≠ 0 := by rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ ht.ne') hd
  apply lt_of_le_of_ne (cofactor_nonneg_of_forced_refinement r s diag o forced keep none i)
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  exact (mul_ne_zero hc (det_ne_zero_of_signed_corners A (t • H) d' c hc nonneg)).symm

private def plusPattern (code : ℕ) (i j : Fin 4) : Bool :=
  (code / 16 ^ (3 - i.val) % 16).testBit j.val

private def survivingRows (s : StrictSignPattern) (i : Fin 4) : List (List (Fin 4)) :=
  ((players.filter (s i)).sublists).filter fun row => !row.isEmpty

private def filled (s p : StrictSignPattern) (v : List (Fin 4)) (i j : Fin 4) : Bool :=
  p i j || (v.contains i && s i j)

private def mixedOnFace (s p : StrictSignPattern) (i j k : Fin 4) : Bool :=
  (p i j && !s i k) || (p i k && !s i j)

private def testEntry (s p : StrictSignPattern) (i j : Fin 4) : ℤ :=
  if i ≠ j && (!s i j || p i j) then (i.val + 1 : ℤ) ^ j.val else 0

private def minorValue (s p : StrictSignPattern) (i o : Fin 4) : ℤ :=
  let a (k l : Fin 3) := testEntry s p (o.succAbove k) (i.succAbove l)
  a 0 0 * a 1 1 * a 2 2 - a 0 0 * a 1 2 * a 2 1 -
    a 0 1 * a 1 0 * a 2 2 + a 0 1 * a 1 2 * a 2 0 +
    a 0 2 * a 1 0 * a 2 1 - a 0 2 * a 1 1 * a 2 0

private def weakRoleCheck (s p : StrictSignPattern) : Bool :=
  players.any fun o => players.any fun j => players.any fun n => players.any fun k =>
    distinctAxisRoles o j n k && mixedOnFace s p n j k && mixedOnFace s p k j n &&
      (players.all fun i => minorValue s p i o != 0) &&
      players.sublists.any (fun v => forcedJointAxis (filled s p v) o)

private def weakClassCheck (code : ℕ) : Bool :=
  let s := plusPattern code
  (survivingRows s 0).all fun a => (survivingRows s 1).all fun b =>
    (survivingRows s 2).all fun c => (survivingRows s 3).all fun d =>
      weakRoleCheck s (fun i j => (![a,b,c,d] i).contains j)

private theorem weakClasses_have_singlePriceRoles : strictClasses.all weakClassCheck = true := by
  decide +kernel

private def faceAxisCheck (u p : StrictSignPattern) (o : Fin 4) : Bool :=
  (players.all fun i => minorValue u p i o != 0) &&
    players.sublists.any (fun v => forcedJointAxis (filled u p v) o)

private theorem faceAxisCheck_sound (r : Reward) (u p : StrictSignPattern) (o : Fin 4)
    (high : ∀ i j, u i j = decide (i ≠ j ∧ 0 ≤ quittingSingletonMatrix r i j))
    (low : ∀ i j, p i j = decide (0 < quittingSingletonMatrix r i j))
    (good : faceAxisCheck u p o = true)
    (no : ¬ ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target) :
    let G := quittingSingletonMatrix r
    ∃ x, (∀ i, 0 < x i) ∧ G.mulVec x = axis o := by
  let G := quittingSingletonMatrix r
  have dd (i) : G i i = 0 := by simp [G,quittingSingletonMatrix]
  change ∀ i j, u i j = decide (i ≠ j ∧ 0 ≤ G i j) at high
  change ∀ i j, p i j = decide (0 < G i j) at low
  obtain ⟨minors,reach⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨v,_,forced⟩ := List.any_eq_true.mp reach
  let t := filled u p v
  have tdiag (i) : t i i = false := by simp [t, filled, low, high, dd]
  have keep (i j) (nonzero : G i j ≠ 0) : decide (0 < G i j) = t i j := by
    rcases lt_or_gt_of_ne nonzero with lt | gt
    · simp [t, filled, low, high, lt.not_gt, lt.not_ge]
    · simp [t, filled, low, gt]
  let E : Matrix (Fin 4) (Fin 4) ℝ := fun i j => (testEntry u p i j : ℝ)
  have mask (i j) (z : G i j = 0) : E i j = 0 := by
    by_cases eq : i = j <;> simp [E, testEntry, high, low, eq, z, dd]
  have each (i : Fin 4) : 0 < G.adjugate i o := by
    apply cofactor_pos_of_forced_refinement r t tdiag o forced keep no E mask
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    apply mul_ne_zero (pow_ne_zero _ (by norm_num))
    rw [Matrix.det_fin_three]
    have num : minorValue u p i o ≠ 0 := by simpa using List.all_eq_true.mp minors i (mem_players i)
    dsimp only [minorValue] at num
    dsimp only [Matrix.submatrix, Matrix.of_apply, E]
    exact_mod_cast num
  have det : 0 < G.det := lt_of_not_ge fun hz =>
    no (exists_uniformPayoff_of_finFour_singleton_det_nonpos r hz)
  let x := G⁻¹.mulVec (axis o)
  have image : G.mulVec x = axis o := by
    rw [show x = _ from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr det.ne'), Matrix.one_mulVec]
  refine ⟨x, fun i => ?_, image⟩
  have cr := congrFun (cramer_mulVec_eq_det_smul G x) i
  rw [image, axis, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_single_one] at cr
  change G.adjugate i o = G.det * x i at cr
  exact pos_of_mul_pos_right (cr ▸ each i) det.le

private theorem weakRoles_at_canonical_order (r : Reward) (code : ℕ) (mem : code ∈ strictClasses)
    (upper : ∀ i j, plusPattern code i j =
      decide (i ≠ j ∧ 0 ≤ quittingSingletonMatrix r i j))
    (no : ¬ ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target) :
    let G := quittingSingletonMatrix r
    ∃ o j n k : Fin 4, distinctAxisRoles o j n k = true ∧ G n j * G n k < 0 ∧
      G k j * G k n < 0 ∧ ∃ x, (∀ i, 0 < x i) ∧ G.mulVec x = axis o := by
  let G := quittingSingletonMatrix r
  let u := plusPattern code
  let p : StrictSignPattern := fun i j => decide (0 < G i j)
  have dd (i) : G i i = 0 := by simp [G, quittingSingletonMatrix]
  have high (i j) : u i j = decide (i ≠ j ∧ 0 ≤ G i j) := upper i j
  let row (i : Fin 4) := (players.filter (u i)).filter (p i)
  have has (i j) : (row i).contains j = p i j := by
    apply Bool.eq_iff_iff.mpr
    simp only [row, List.contains_iff_mem, List.mem_filter, mem_players, true_and]
    exact ⟨And.right, fun pos => by
      have z : 0 < G i j := of_decide_eq_true pos
      have ne : i ≠ j := by rintro rfl; rw [dd] at z; exact z.false
      exact ⟨(high i j).trans (decide_eq_true ⟨ne, z.le⟩), pos⟩⟩
  have inRow (i) : row i ∈ survivingRows u i := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_sublists.mpr (List.filter_sublist ..), ?_⟩
    obtain ⟨j, pos⟩ := (finFour_mixedRows_of_noUniform r no).1 i
    have found : (row i).contains j = true := (has i j).trans (decide_eq_true pos)
    cases h : row i with
    | nil => simp [h] at found
    | cons => rfl
  have result := List.all_eq_true.mp weakClasses_have_singlePriceRoles code mem
  have raw := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp result _ (inRow 0)) _ (inRow 1)) _ (inRow 2)) _ (inRow 3)
  have lookup : (fun i j : Fin 4 => (![row 0, row 1, row 2, row 3] i).contains j) = p := by
    funext i j
    fin_cases i <;> exact has _ j
  change weakRoleCheck u _ = true at raw
  rw [lookup] at raw
  obtain ⟨o, _, chooseJ⟩ := List.any_eq_true.mp raw
  obtain ⟨j, _, chooseN⟩ := List.any_eq_true.mp chooseJ
  obtain ⟨n, _, chooseK⟩ := List.any_eq_true.mp chooseN
  obtain ⟨k, _, win⟩ := List.any_eq_true.mp chooseK
  simp only [Bool.and_eq_true] at win
  obtain ⟨⟨⟨⟨distinct, m1⟩, m2⟩, minors⟩, reach⟩ := win
  have ne (i j) (neq : i ≠ j) (neg : u i j = false) : G i j < 0 := by
    by_contra! nonneg
    simp [high, neq, nonneg] at neg
  have cross (i j k) (ij : i ≠ j) (ik : i ≠ k) (m : mixedOnFace u p i j k = true) :
      G i j * G i k < 0 := by
    simp only [mixedOnFace, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at m
    rcases m with ⟨a, b⟩ | ⟨a, b⟩
    · exact mul_neg_of_pos_of_neg (of_decide_eq_true a) (ne _ _ ik b)
    · exact mul_neg_of_neg_of_pos (ne _ _ ij b) (of_decide_eq_true a)
  refine ⟨o, j, n, k, distinct, ?_⟩
  simp only [distinctAxisRoles, Bool.and_eq_true, bne_iff_ne] at distinct
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, jn⟩, jk⟩, nk⟩ := distinct
  refine ⟨cross n j k jn.symm nk m1, cross k j n jk.symm nk.symm m2, ?_⟩
  exact faceAxisCheck_sound r u p o high (fun _ _ => rfl)
    (Bool.and_eq_true_iff.mpr ⟨minors,reach⟩) no

/-- A failed original signed table selects all four physical roles and both strict ratios
at its literal singleton matrix, including tied comparisons and singular proper minors. -/
theorem exists_singlePriceRoles_of_noUniform (r : Reward)
    (no : ¬ ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target) :
    let G := quittingSingletonMatrix r
    0 < G.det ∧ ∃ o j n p : Fin 4, distinctAxisRoles o j n p = true ∧
      G n j * G n p < 0 ∧ G p j * G p n < 0 ∧
      ∃ x, (∀ i, 0 < x i) ∧ G.mulVec x = axis o := by
  let G := quittingSingletonMatrix r
  let sign : StrictSignPattern := fun i j => decide (i ≠ j ∧ 0 ≤ G i j)
  have diag (i) : sign i i = false := by simp [sign]
  have keep (i j) (ne : G i j ≠ 0) : decide (0 < G i j) = sign i j := by
    have ij : i ≠ j := by rintro rfl; simp [G, quittingSingletonMatrix] at ne
    rcases lt_or_gt_of_ne ne with lt | lt <;> simp [sign, ij, lt, lt.le, lt.not_gt, lt.not_ge]
  obtain ⟨near, noNear, gen, pattern⟩ := exists_generic_refinement_in_open
    finFour_failedReward_isOpen r no sign diag keep
  have member := finFourSingletonSign_mem_strictClasses_of_generic_noUniform near gen noNear
  rw [pattern] at member
  obtain ⟨e, labels⟩ := exists_equiv_packedRows_of_mem_strictClasses sign diag member
  let R := quittingRewardReindex e.symm r
  let B := quittingSingletonMatrix R
  have ent (i j : Fin 4) : B i j = G (e i) (e j) := by
    rw [show B = _ from quittingSingletonMatrix_rewardReindex e.symm r]
    rfl
  have noR : ¬ ∃ target, (quittingGame R).IsUniformEquilibriumPayoff none target :=
    fun paid => no (quittingGame_exists_uniformEquilibriumPayoff_of_reindex e.symm r paid)
  have upper (i j : Fin 4) : plusPattern (canonicalCode sign) i j = decide (i ≠ j ∧ 0 ≤ B i j) := by
    rw [ent, ← show sign (e i) (e j) = plusPattern (canonicalCode sign) i j from labels i j]
    simp [sign]
  obtain ⟨o, j, n, k, dist, m1, m2, x, xp, image⟩ := weakRoles_at_canonical_order R _ member
    upper noR
  have det : 0 < G.det := lt_of_not_ge fun hz =>
    no (exists_uniformPayoff_of_finFour_singleton_det_nonpos r hz)
  have d : distinctAxisRoles (e o) (e j) (e n) (e k) = true := by
    simpa [distinctAxisRoles, bne_iff_ne] using dist
  refine ⟨det, e o, e j, e n, e k, d, ?_, ?_, x ∘ e.symm, fun i => xp _, ?_⟩
  · change B n j * B n k < 0 at m1
    rwa [ent, ent] at m1
  · change B k j * B k n < 0 at m2
    rwa [ent, ent] at m2
  · funext i
    obtain ⟨i, rfl⟩ := e.surjective i
    change (∑ j, G (e i) j * x (e.symm j)) = _
    rw [← e.sum_comp (fun j => G (e i) j * x (e.symm j))]
    have row := congrFun image i
    change (∑ j, B i j * x j) = axis o i at row
    simp only [ent] at row
    simpa [axis, Pi.single_apply] using row

/-- An actual failed table chooses a marked price direction before all higher receipts,
including on tied singleton faces. The observer row can follow the marked price. -/
theorem exists_reindexed_singlePrice_tail_of_noUniform (r : Reward)
    (none : ¬ ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target) :
    ∃ (e : Fin 4 ≃ Fin 4) (h : Fin 3 → ℝ) (s : ℝ), (∀ i, 0 < h i) ∧
      (s = 1 ∨ s = -1) ∧
      0 < (∑ i : Fin 3, h i * quittingSingletonMatrix (quittingRewardReindex e r) 3 i.castSucc) ∧
      ∀ base : Reward, (∀ (i : Fin 3) (k : Fin 4),
        quittingSingletonMatrix (quittingRewardReindex e base) i.castSucc k =
          quittingSingletonMatrix (quittingRewardReindex e r) i.castSucc k) →
      ∀ᶠ M : ℝ in Filter.atTop, ∀ other : Reward,
        (∀ (i : Fin 3) S, quittingRewardReindex e other S i.castSucc =
          CyclicSymmetricStationaryGapIVT.shiftRivalPrice (quittingRewardReindex e base)
            0 {1, 2} (-s * M) S i.castSucc) →
        ∃ target, (quittingGame other).IsUniformEquilibriumPayoff Option.none target :=
  singlePrice_tail_of_actual_minor_axis r
    (minorAxis_of_actual_singlePriceRoles r
      (exists_singlePriceRoles_of_noUniform r none))


/-- At every prescribed original singleton comparison matrix, some marked core pair and sign
work before any higher receipt is specified. After fixing a base table, every sufficiently
large marked price yields a signed uniform-equilibrium payoff. All higher receipts of the
fourth player can be chosen after the marked price. -/
theorem finFour_singlePrice_tail_at_every_singleton_matrix (r : Reward) :
    ∃ (e : Fin 4 ≃ Fin 4) (s : ℝ), (s = 1 ∨ s = -1) ∧
      ∀ base : Reward, quittingSingletonMatrix base = quittingSingletonMatrix r →
        ∀ᶠ M : ℝ in Filter.atTop, ∀ other : Reward,
          quittingSingletonMatrix other = quittingSingletonMatrix r →
          (∀ (i : Fin 3) S, quittingRewardReindex e other S i.castSucc =
            CyclicSymmetricStationaryGapIVT.shiftRivalPrice (quittingRewardReindex e base)
              0 {1, 2} (-s * M) S i.castSucc) →
          ∃ target, (quittingGame other).IsUniformEquilibriumPayoff none target := by
  by_cases all : ∀ other : Reward, quittingSingletonMatrix other = quittingSingletonMatrix r →
      ∃ target, (quittingGame other).IsUniformEquilibriumPayoff none target
  · exact ⟨Equiv.refl _, 1, Or.inl rfl, fun _ _ => Filter.Eventually.of_forall
      (fun _ other eq _ => all other eq)⟩
  obtain ⟨bad, hbad⟩ := Classical.not_forall.mp all
  obtain ⟨same, unpaid⟩ := not_imp.mp hbad
  obtain ⟨e, _, s, _, sign, _, tail⟩ := exists_reindexed_singlePrice_tail_of_noUniform bad unpaid
  refine ⟨e, s, sign, fun base eq => ?_⟩
  have exactG : quittingSingletonMatrix (quittingRewardReindex e base) =
      quittingSingletonMatrix (quittingRewardReindex e bad) := by
    rw [quittingSingletonMatrix_rewardReindex, quittingSingletonMatrix_rewardReindex, eq, same]
  filter_upwards [tail base (fun i j => congrFun (congrFun exactG i.castSucc) j)] with M hm
  exact fun other _ agree => hm other agree

open CyclicSymmetricStationaryGapIVT CyclicSymmetricStationaryGapIVT.MarkedCorePair in
/-- At opposite signed core and full columns, only a bounded interval of the *same physical
pair price* remains after all other original data are fixed. One end has a fully proper
stationary equilibrium, and the other end allows an arbitrary observer row after its cutoff. -/
theorem finFour_two_tails_of_opposite_signed_columns (r : Reward)
    (h a : Fin 3 → ℝ) (b : Fin 4 → ℝ) (s : ℝ) (sign : s = 1 ∨ s = -1)
    (hp : ∀ i, 0 < h i) (ap : ∀ i, 0 < a i) (bp : ∀ i, 0 < b i)
    (hh : ((quittingSingletonMatrix r).submatrix Fin.castSucc Fin.castSucc).mulVec h =
      fun i => -quittingSingletonMatrix r i.castSucc 3)
    (ha : ((quittingSingletonMatrix r).submatrix Fin.castSucc Fin.castSucc).mulVec a =
      Pi.single 0 s)
    (hb : (quittingSingletonMatrix r).mulVec b = Pi.single 0 (-s))
    (minor : 0 < ((quittingSingletonMatrix r).submatrix Fin.castSucc Fin.castSucc).det)
    (det : (quittingSingletonMatrix r).det ≠ 0) :
    ∃ cutoff > (0 : ℝ), ∀ Y : ℝ, cutoff ≤ |Y| →
      ∃ target, (quittingGame (shiftRivalPrice r 0 {1, 2} Y)).IsUniformEquilibriumPayoff
        none target := by
  let Paid (Y : ℝ) := ∃ target,
    (quittingGame (shiftRivalPrice r 0 {1, 2} Y)).IsUniformEquilibriumPayoff none target
  have both : ∀ᶠ M : ℝ in Filter.atTop, Paid (-s * M) ∧ Paid (s * M) := by
    filter_upwards [exists_uniformPayoff_eventually_shift_corePair_free_observer r h a s hp ap
      hh ha minor, exists_fullyProper_stationaryUniformPayoff_eventually_shift_pair r b (-s) bp
      hb det] with M first second
    obtain ⟨_, _, _, paid⟩ := second
    have hpaid : Paid (- -s * M) := ⟨_, paid⟩
    rw [neg_neg] at hpaid
    exact ⟨first _ (fun _ _ => rfl), hpaid⟩
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp both
  refine ⟨max 1 K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun Y hY => ?_⟩
  change Paid Y
  have sides := hK |Y| ((le_max_right 1 K).trans hY)
  rcases sign with rfl | rfl <;> rcases le_total 0 Y with nonneg | nonpos
  · simpa only [one_mul, abs_of_nonneg nonneg] using sides.2
  · simpa only [neg_one_mul, abs_of_nonpos nonpos, neg_neg] using sides.1
  · simpa only [neg_neg, one_mul, abs_of_nonneg nonneg] using sides.1
  · simpa only [neg_one_mul, abs_of_nonpos nonpos, neg_neg] using sides.2

private theorem full_axis_of_forced_strict_pattern (r : Reward) (s : StrictSignPattern)
    (strict : ∀ i j, i ≠ j → quittingSingletonMatrix r i j ≠ 0)
    (labels : ∀ i j, finFourSingletonSignPattern r i j = s i j)
    (unpaid : ¬ ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target)
    (o : Fin 4) (forced : forcedJointAxis s o = true) :
    let G := quittingSingletonMatrix r
    ∃ x, (∀ i, 0 < x i) ∧ G.mulVec x = axis o := by
  obtain ⟨pos, neg⟩ := finFour_mixedRows_of_noUniform r unpaid
  obtain ⟨R, gen, noR, mix, signs⟩ := generic_positive_transport r pos neg unpaid
  have table (i j) : finFourSingletonSignPattern R i j = s i j := by
    rw [← labels]
    by_cases eq : i = j
    · subst j; simp [finFourSingletonSignPattern, quittingSingletonMatrix]
    · have z := signs i j (strict i j eq)
      rcases mul_pos_iff.mp z with ⟨p, q⟩ | ⟨p, q⟩
      · simp [finFourSingletonSignPattern, p, q]
      · simp [finFourSingletonSignPattern, p.not_gt, q.not_gt]
  obtain ⟨_, x, xp, eq⟩ := forcedJointAxis_sound R gen noR (Equiv.refl _) s table o forced
  have det : 0 < (quittingSingletonMatrix r).det := lt_of_not_ge fun hz =>
    unpaid (exists_uniformPayoff_of_finFour_singleton_det_nonpos r hz)
  exact transported_full_axis _ _ det mix o xp eq

private def matchedSingletonPattern (i j : Fin 4) : Bool := decide (i.val + j.val = 3)

private theorem normalizedCore_of_last_axis (G : Matrix (Fin 4) (Fin 4) ℝ)
    (det : 0 < G.det) (diag : G 3 3 = 0)
    (x : Fin 4 → ℝ) (pos : ∀ i, 0 < x i) (image : G.mulVec x = axis 3) :
    let A := G.submatrix Fin.castSucc Fin.castSucc
    0 < A.det ∧ ∃ h : Fin 3 → ℝ, (∀ i, 0 < h i) ∧
      A.mulVec h = fun i => -G i.castSucc 3 := by
  let h (i : Fin 3) := x i.castSucc / x 3
  have eq (i : Fin 4) : (∑ k : Fin 3, G i k.castSucc * x k.castSucc) + G i 3 * x 3 =
      axis 3 i := by
    have a := congrFun image i
    change (∑ k, G i k * x k) = _ at a
    rwa [Fin.sum_univ_castSucc] at a
  have hcore : (G.submatrix Fin.castSucc Fin.castSucc).mulVec h = fun i => -G i.castSucc 3 := by
    ext i
    have z := eq i.castSucc
    rw [axis, Pi.single_eq_of_ne (show i.castSucc ≠ (3 : Fin 4) from Fin.castSucc_ne_last i)] at z
    change (∑ k : Fin 3, G i.castSucc k.castSucc * (x k.castSucc / x 3)) = _
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, div_eq_iff (pos 3).ne']
    linarith
  have tangent : 0 < ∑ i : Fin 3, h i * G 3 i.castSucc := by
    have z := eq 3
    simp [diag, axis] at z
    simp only [h, div_mul_eq_mul_div, ← Finset.sum_div]
    apply div_pos _ (pos 3)
    simpa only [mul_comm] using
      (show 0 < ∑ i : Fin 3, G 3 i.castSucc * x i.castSucc by linarith)
  have factor := finFour_det_eq_core_det_mul_tangent G h hcore diag
  exact ⟨pos_of_mul_pos_left (factor ▸ det) tangent.le, h, fun i => div_pos (pos _) (pos _), hcore⟩

private def twoPositiveColumnsCheck (s : StrictSignPattern) : Bool :=
  forcedJointAxis s 0 && forcedJointAxis s 3 && (s 1 0 != s 1 2) &&
    (s 2 0 != s 2 1) && (s 1 2 == s 2 1)

private theorem same_singleton_pair_shift (r : Reward) (Y : ℝ) :
    quittingSingletonMatrix (CyclicSymmetricStationaryGapIVT.shiftRivalPrice r 0 {1, 2} Y) =
      quittingSingletonMatrix r := by
  have small (j : Fin 4) : ({j} : Finset (Fin 4)).erase 0 ≠ {1, 2} := by fin_cases j <;> decide
  ext i j
  simp only [quittingSingletonMatrix, CyclicSymmetricStationaryGapIVT.shiftRivalPrice, small,
    and_false, ite_false, add_zero]

open CyclicSymmetricStationaryGapIVT in
private theorem axis_packet_of_two_positive_columns (r : Reward) (s : StrictSignPattern)
    (strict : ∀ i j, i ≠ j → quittingSingletonMatrix r i j ≠ 0)
    (labels : finFourSingletonSignPattern r = s) (check : twoPositiveColumnsCheck s = true) :
    let G := quittingSingletonMatrix r
    let A := G.submatrix Fin.castSucc Fin.castSucc
    (∀ R : Reward, quittingSingletonMatrix R = G →
      ∃ target, (quittingGame R).IsUniformEquilibriumPayoff none target) ∨
    ∃ (h a : Fin 3 → ℝ) (b : Fin 4 → ℝ), (∀ i, 0 < h i) ∧ (∀ i, 0 < a i) ∧
      (∀ i, 0 < b i) ∧ A.mulVec h = (fun i => -G i.castSucc 3) ∧
      A.mulVec a = Pi.single 0 (-1) ∧ G.mulVec b = axis 0 ∧ 0 < A.det ∧ 0 < G.det := by
  let G := quittingSingletonMatrix r
  by_cases paid : ∀ R : Reward, quittingSingletonMatrix R = G →
      ∃ target, (quittingGame R).IsUniformEquilibriumPayoff none target
  · exact Or.inl paid
  obtain ⟨bad, un⟩ := Classical.not_forall.mp paid
  obtain ⟨same, unpaid⟩ := not_imp.mp un
  have det : 0 < G.det := lt_of_not_ge fun hz =>
    unpaid (exists_uniformPayoff_of_finFour_singleton_det_nonpos bad (same ▸ hz))
  have column (o : Fin 4) (forced : forcedJointAxis s o = true) :
      ∃ b, (∀ i, 0 < b i) ∧ G.mulVec b = axis o := by
    rw [← same]
    apply full_axis_of_forced_strict_pattern bad s
      (by simpa only [same] using strict) _ unpaid o forced
    intro i j
    change decide (0 < quittingSingletonMatrix bad i j) = _
    rw [same]
    exact congrFun (congrFun labels i) j
  simp only [twoPositiveColumnsCheck, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at check
  obtain ⟨⟨⟨⟨mark, obs⟩, dif1⟩, dif2⟩, samePair⟩ := check
  obtain ⟨x, xp, eq⟩ := column 3 obs
  have d (i) : G i i = 0 := by simp [G, quittingSingletonMatrix]
  obtain ⟨minor, h, hp, core⟩ := normalizedCore_of_last_axis G det (d 3) x xp eq
  let A := G.submatrix Fin.castSucc Fin.castSucc
  have bit (i j) : decide (0 < G i j) = s i j := congrFun (congrFun labels i) j
  have diff (i j k) (ij : i ≠ j) (ik : i ≠ k) (bits : s i j ≠ s i k) : G i j * G i k < 0 := by
    rw [← bit, ← bit] at bits
    rcases lt_or_gt_of_ne (strict i j ij) with lo | hi
    · have low : G i j < 0 := lo
      have high : 0 < G i k := by simpa [low.not_gt] using bits
      exact mul_neg_of_neg_of_pos low high
    · have high : 0 < G i j := hi
      have low : G i k ≤ 0 := by simpa [high] using bits
      exact mul_neg_of_pos_of_neg high (lt_of_le_of_ne low (strict i k ik))
  have pair : 0 < G 1 2 * G 2 1 := by
    rw [← bit, ← bit] at samePair
    rcases lt_or_gt_of_ne (strict 1 2 (by decide)) with lo | hi
    · have low : G 1 2 < 0 := lo
      have other : G 2 1 ≤ 0 := by simpa [low.not_gt] using samePair
      exact mul_pos_of_neg_of_neg low (lt_of_le_of_ne other (strict 2 1 (by decide)))
    · have high : 0 < G 1 2 := hi
      have other : 0 < G 2 1 := by simpa [high] using samePair
      exact mul_pos high other
  obtain ⟨a, ap, base⟩ := signedMinorAxis_of_mixedRows A minor.ne' (fun i => d _)
    (diff 1 0 2 (by decide) (by decide) dif1) (diff 2 0 1 (by decide) (by decide) dif2)
  have cof : A.adjugate 0 0 < 0 := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_two]
    change (-1 : ℝ) ^ (0 + 0 : ℕ) * (G 1 1 * G 2 2 - G 1 2 * G 2 1) < 0
    simpa [d] using neg_lt_zero.mpr pair
  have signed := base.resolve_left fun fail => by
    have val := congrFun (cramer_mulVec_eq_det_smul A a) 0
    rw [fail, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_single_one] at val
    change A.adjugate 0 0 = A.det * a 0 at val
    exact cof.not_gt (val.symm ▸ mul_pos minor (ap 0))
  obtain ⟨b, bp, rb⟩ := column 0 mark
  exact Or.inr ⟨h, a, b, hp, ap, bp, core, signed, rb, minor, det⟩

open CyclicSymmetricStationaryGapIVT in
private theorem two_tails_of_two_positive_columns (r : Reward) (s : StrictSignPattern)
    (strict : ∀ i j, i ≠ j → quittingSingletonMatrix r i j ≠ 0)
    (labels : finFourSingletonSignPattern r = s) (check : twoPositiveColumnsCheck s = true) :
    ∃ cutoff > (0 : ℝ), ∀ Y : ℝ, cutoff ≤ |Y| →
      ∃ target, (quittingGame (shiftRivalPrice r 0 {1, 2} Y)).IsUniformEquilibriumPayoff
        none target := by
  rcases axis_packet_of_two_positive_columns r s strict labels check with paid |
    ⟨h, a, b, hp, ap, bp, core, signed, rb, minor, det⟩
  · exact ⟨1, zero_lt_one, fun Y _ => paid _ (same_singleton_pair_shift r Y)⟩
  exact finFour_two_tails_of_opposite_signed_columns r h a b (-1) (Or.inr rfl) hp ap bp
    core signed (by rw [neg_neg]; exact rb) minor det.ne'

open CyclicSymmetricStationaryGapIVT in
/-- On the chamber with positive reciprocal pairs 03 and 12 and all other singleton
comparisons strictly negative, only a bounded interval of player zero's price on pair
12 can remain at each fixed choice of all other original data. No genericity is required. -/
theorem finFour_two_tails_of_matched_singleton_chamber (r : Reward)
    (strict : ∀ i j, i ≠ j → quittingSingletonMatrix r i j ≠ 0)
    (matched : ∀ i j : Fin 4,
      (0 < quittingSingletonMatrix r i j ↔ i.val + j.val = 3)) :
    ∃ cutoff > (0 : ℝ), ∀ Y : ℝ, cutoff ≤ |Y| →
      ∃ target, (quittingGame (shiftRivalPrice r 0 {1, 2} Y)).IsUniformEquilibriumPayoff
        none target := by
  apply two_tails_of_two_positive_columns r matchedSingletonPattern strict
  · funext i j
    change decide (0 < quittingSingletonMatrix r i j) = decide (i.val + j.val = 3)
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using matched i j)
  · decide +kernel

private def threeCycleDonor : Fin 4 → Fin 4 := ![2, 0, 1, 2]

private def threeCyclePattern (i j : Fin 4) : Bool := decide (j = threeCycleDonor i)

private theorem last_forced_threeCyclePattern : forcedJointAxis threeCyclePattern 3 = true := by
  decide +kernel

private theorem negative_axis_of_threeCycle (G : Matrix (Fin 4) (Fin 4) ℝ)
    (diag : ∀ i, G i i = 0) (p10 : 0 < G 1 0) (p21 : 0 < G 2 1)
    (n13 : G 1 3 < 0) (n23 : G 2 3 < 0) (n20 : G 2 0 < 0)
    (n01 : G 0 1 < 0) (n03 : G 0 3 < 0) (n30 : G 3 0 < 0) (n31 : G 3 1 < 0)
    (x : Fin 4 → ℝ) (xp : ∀ i, 0 < x i) (img : G.mulVec x = axis 3) :
    ∃ b : Fin 4 → ℝ, (∀ i, 0 < b i) ∧ G.mulVec b = Pi.single 0 (-1) := by
  let u := -(G 1 3) / G 1 0
  let w := -(G 2 0 * u + G 2 3) / G 2 1
  have up : 0 < u := div_pos (neg_pos.mpr n13) p10
  have wp : 0 < w := div_pos (neg_pos.mpr (add_neg (mul_neg_of_neg_of_pos n20 up) n23)) p21
  let v : Fin 4 → ℝ := ![u, w, 0, 1]
  let c := G 0 1 * w + G 0 3
  let d := G 3 0 * u + G 3 1 * w
  have cn : c < 0 := add_neg (mul_neg_of_neg_of_pos n01 wp) n03
  have dn : d < 0 := add_neg (mul_neg_of_neg_of_pos n30 up) (mul_neg_of_neg_of_pos n31 wp)
  have vv : G.mulVec v = Pi.single 0 c + Pi.single 3 d := by
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, v, diag, c, d]
    · dsimp [u]
      field_simp [p10.ne']
      ring
    · dsimp [w]
      field_simp [p21.ne']
      ring
  let y := v + (-d) • x
  have yp (i) : 0 < y i := by
    have v0 : 0 ≤ v i := by fin_cases i <;> simp [v, up.le, wp.le]
    exact add_pos_of_nonneg_of_pos v0 (mul_pos (neg_pos.mpr dn) (xp i))
  have yrole : G.mulVec y = Pi.single 0 c := by
    rw [show y = v + (-d) • x from rfl, Matrix.mulVec_add, Matrix.mulVec_smul, img, vv]
    ext i
    by_cases h : i = 3 <;> simp [axis, Pi.single_apply, h]
  refine ⟨(-c)⁻¹ • y, fun i => mul_pos (inv_pos.mpr (neg_pos.mpr cn)) (yp i), ?_⟩
  rw [Matrix.mulVec_smul, yrole]
  ext i
  by_cases eq : i = 0
  · subst i; simp [cn.ne]
  · simp [eq]

open CyclicSymmetricStationaryGapIVT in
/-- The W1 chamber in the physical order (marked core, two other core owners, observer)
has two opposite ends on player zero's pair price at every singleton magnitude. -/
theorem finFour_two_tails_of_threeCycle_singleton_chamber (r : Reward)
    (strict : ∀ i j, i ≠ j → quittingSingletonMatrix r i j ≠ 0)
    (pattern : ∀ i j : Fin 4, (0 < quittingSingletonMatrix r i j ↔ j = ![2, 0, 1, 2] i)) :
    ∃ cutoff > (0 : ℝ), ∀ Y : ℝ, cutoff ≤ |Y| →
      ∃ target, (quittingGame (shiftRivalPrice r 0 {1, 2} Y)).IsUniformEquilibriumPayoff
        none target := by
  let G := quittingSingletonMatrix r
  by_cases paid : ∀ R : Reward, quittingSingletonMatrix R = G →
      ∃ target, (quittingGame R).IsUniformEquilibriumPayoff none target
  · exact ⟨1, zero_lt_one, fun Y _ => paid _ (same_singleton_pair_shift r Y)⟩
  obtain ⟨bad, un⟩ := Classical.not_forall.mp paid
  obtain ⟨same, unpaid⟩ := not_imp.mp un
  have det : 0 < G.det := lt_of_not_ge fun hz =>
    unpaid (exists_uniformPayoff_of_finFour_singleton_det_nonpos bad (same ▸ hz))
  have axis3 : ∃ x, (∀ i, 0 < x i) ∧ G.mulVec x = axis 3 := by
    rw [← same]
    apply full_axis_of_forced_strict_pattern bad threeCyclePattern
      (by simpa only [same] using strict) _ unpaid 3 last_forced_threeCyclePattern
    intro i j
    change decide (0 < quittingSingletonMatrix bad i j) = decide (j = threeCycleDonor i)
    rw [same]
    have equiv : 0 < G i j ↔ j = threeCycleDonor i := pattern i j
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using equiv)
  obtain ⟨x, xp, image⟩ := axis3
  have d (i) : G i i = 0 := by simp [G, quittingSingletonMatrix]
  have neg (i j : Fin 4) (dif : i ≠ j) (hn : j ≠ threeCycleDonor i) : G i j < 0 :=
    lt_of_le_of_ne (le_of_not_gt fun p => hn ((pattern i j).mp p)) (strict i j dif)
  have p10 : 0 < G 1 0 := (pattern 1 0).mpr rfl
  have p21 : 0 < G 2 1 := (pattern 2 1).mpr rfl
  have n12 := neg 1 2 (by decide) (by decide +kernel)
  obtain ⟨b, bp, full⟩ := negative_axis_of_threeCycle G d p10 p21
    (neg 1 3 (by decide) (by decide +kernel)) (neg 2 3 (by decide) (by decide +kernel))
    (neg 2 0 (by decide) (by decide +kernel)) (neg 0 1 (by decide) (by decide +kernel))
    (neg 0 3 (by decide) (by decide +kernel)) (neg 3 0 (by decide) (by decide +kernel))
    (neg 3 1 (by decide) (by decide +kernel)) x xp image
  obtain ⟨minor, h, hp, core⟩ := normalizedCore_of_last_axis G det (d 3) x xp image
  let A := G.submatrix Fin.castSucc Fin.castSucc
  obtain ⟨a, ap, signed⟩ := signedMinorAxis_of_mixedRows A minor.ne' (fun i => d _)
    (mul_neg_of_pos_of_neg p10 n12)
    (mul_neg_of_neg_of_pos (neg 2 0 (by decide) (by decide +kernel)) p21)
  have cof : 0 < A.adjugate 0 0 := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_two]
    change 0 < (-1 : ℝ) ^ (0 + 0 : ℕ) * (G 1 1 * G 2 2 - G 1 2 * G 2 1)
    simpa [d] using neg_pos.mpr (mul_neg_of_neg_of_pos n12 p21)
  have positive := signed.resolve_right fun fail => by
    have val := congrFun (cramer_mulVec_eq_det_smul A a) 0
    rw [fail, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_single] at val
    change A.adjugate 0 0 * (-1) = A.det * a 0 at val
    linarith [mul_pos minor (ap 0)]
  exact finFour_two_tails_of_opposite_signed_columns r h a b 1 (Or.inl rfl) hp ap bp
    core positive full minor det.ne'

/-- Canonical singleton sign codes of the thirteen two-tail chambers, in the
printed order W1, W2, W3, W4, W7, W9, W10, W11, W12, W13, W14, W17, W20. -/
def finFourTwoTailSingletonClasses : List ℕ := [
  packRowMasks 2 4 1 1, packRowMasks 2 1 1 2, packRowMasks 2 4 3 4, packRowMasks 2 1 1 4,
  packRowMasks 2 1 1 6, packRowMasks 2 1 8 4, packRowMasks 2 1 8 5, packRowMasks 2 4 3 1,
  packRowMasks 2 5 3 4, packRowMasks 2 5 8 6, packRowMasks 2 5 8 5, packRowMasks 2 4 3 5,
  packRowMasks 2 1 9 6]

theorem finFourTwoTailSingletonClasses_nodup_length :
    finFourTwoTailSingletonClasses.Nodup ∧ finFourTwoTailSingletonClasses.length = 13 := by
  decide +kernel

private def exactThreeCycle (s : StrictSignPattern) : Bool :=
  players.all fun i => players.all fun j => s i j == threeCyclePattern i j

private def twoTailClassCheck (code : ℕ) : Bool :=
  let s := plusPattern code
  players.any fun o => players.any fun j => players.any fun n => players.any fun k =>
    let f := ![j, n, k, o]
    let t := fun i l => s (f i) (f l)
    distinctAxisRoles o j n k && (twoPositiveColumnsCheck t || exactThreeCycle t)

private theorem twoTailClasses_checked :
    finFourTwoTailSingletonClasses.all (fun c => strictClasses.contains c && twoTailClassCheck c) =
      true := by decide +kernel

open CyclicSymmetricStationaryGapIVT in
private theorem reindex_physical_pair_shift (e : Fin 4 ≃ Fin 4) (r : Reward) (Y : ℝ) :
    quittingRewardReindex e.symm (shiftRivalPrice r (e 0) {e 1, e 2} Y) =
      shiftRivalPrice (quittingRewardReindex e.symm r) 0 {1, 2} Y := by
  funext S i
  have pair : ({e 1, e 2} : Finset (Fin 4)) = ({1, 2} : Finset (Fin 4)).map e.toEmbedding := by
    simp
  have key : (S.val.map e.toEmbedding).erase (e 0) = {e 1, e 2} ↔ S.val.erase 0 = {1, 2} := by
    change (S.val.map e.toEmbedding).erase (e.toEmbedding 0) = _ ↔ _
    rw [pair, ← Finset.map_erase]
    exact Finset.map_inj
  change _ + (if e i = e 0 ∧ (S.val.map e.toEmbedding).erase (e 0) = {e 1, e 2} then Y else 0) =
    _ + (if i = 0 ∧ S.val.erase 0 = {1, 2} then Y else 0)
  simp only [key, Equiv.apply_eq_iff_eq]
  rfl

open CyclicSymmetricStationaryGapIVT in
/-- Every one of thirteen strict singleton sign chambers selects the *same labeled price*
for both tails before any monetary magnitude is fixed. Each signed input table then has a
finite cutoff beyond which shifting that physical price in either direction yields a payoff. -/
theorem finFour_two_price_tails_on_thirteen_singleton_classes (s : StrictSignPattern)
    (diag : ∀ i, s i i = false) (member : canonicalCode s ∈ finFourTwoTailSingletonClasses) :
    ∃ e : Fin 4 ≃ Fin 4, ∀ r : Reward, finFourSingletonSignPattern r = s →
      (∀ i j, i ≠ j → quittingSingletonMatrix r i j ≠ 0) →
      ∃ cutoff > (0 : ℝ), ∀ Y : ℝ, cutoff ≤ |Y| →
        ∃ target, (quittingGame (shiftRivalPrice r (e 0) {e 1, e 2} Y)).IsUniformEquilibriumPayoff
          none target := by
  have check := List.all_eq_true.mp twoTailClasses_checked _ member
  simp only [Bool.and_eq_true, List.contains_iff_mem] at check
  obtain ⟨a, ha⟩ := exists_equiv_packedRows_of_mem_strictClasses s diag check.1
  obtain ⟨o, _, c1⟩ := List.any_eq_true.mp check.2
  obtain ⟨j, _, c2⟩ := List.any_eq_true.mp c1
  obtain ⟨n, _, c3⟩ := List.any_eq_true.mp c2
  obtain ⟨k, _, ok⟩ := List.any_eq_true.mp c3
  let f : Fin 4 → Fin 4 := ![j, n, k, o]
  let t := fun i l => plusPattern (canonicalCode s) (f i) (f l)
  change (distinctAxisRoles o j n k &&
    (twoPositiveColumnsCheck t || exactThreeCycle t)) = true at ok
  have dist : distinctAxisRoles o j n k = true := (Bool.and_eq_true_iff.mp ok).1
  have either := Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2
  simp only [distinctAxisRoles, Bool.and_eq_true, bne_iff_ne] at dist
  obtain ⟨⟨⟨⟨⟨oj, on'⟩, ok'⟩, jn⟩, jk⟩, nk⟩ := dist
  have inj : Function.Injective f := by
    intro i l eq
    fin_cases i <;> fin_cases l <;> simp_all [f, ne_comm]
  let e := (Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)).trans a
  refine ⟨e, fun r same strict => ?_⟩
  let R := quittingRewardReindex e.symm r
  have ent (i l : Fin 4) : quittingSingletonMatrix R i l =
      quittingSingletonMatrix r (e i) (e l) := by
    rw [show quittingSingletonMatrix R = _ from quittingSingletonMatrix_rewardReindex e.symm r]
    rfl
  have strictR (i l : Fin 4) (ne : i ≠ l) : quittingSingletonMatrix R i l ≠ 0 := by
    rw [ent]
    exact strict _ _ (e.injective.ne ne)
  have labels : finFourSingletonSignPattern R = t := by
    funext i l
    change decide (0 < quittingSingletonMatrix R i l) = _
    rw [ent]
    exact (congrFun (congrFun same (e i)) (e l)).trans (ha (f i) (f l))
  have tail : ∃ cutoff > (0 : ℝ), ∀ Y : ℝ, cutoff ≤ |Y| →
      ∃ target, (quittingGame (shiftRivalPrice R 0 {1, 2} Y)).IsUniformEquilibriumPayoff
        none target := by
    rcases either with positive | cycle
    · exact two_tails_of_two_positive_columns R t strictR labels positive
    · apply finFour_two_tails_of_threeCycle_singleton_chamber R strictR
      intro i l
      have h₁ := List.all_eq_true.mp (List.all_eq_true.mp cycle i (mem_players i)) l (mem_players l)
      have h₂ := congrFun (congrFun labels i) l
      change decide (0 < quittingSingletonMatrix R i l) = t i l at h₂
      have eq := Bool.eq_iff_iff.mp (h₂.trans (beq_iff_eq.mp h₁))
      change (decide (0 < quittingSingletonMatrix R i l) = true) ↔
        decide (l = threeCycleDonor i) = true at eq
      exact ⟨fun h => of_decide_eq_true (eq.mp (decide_eq_true h)),
        fun h => of_decide_eq_true (eq.mpr (decide_eq_true h))⟩
  obtain ⟨cutoff, pos, outside⟩ := tail
  refine ⟨cutoff, pos, fun Y hy => ?_⟩
  apply quittingGame_exists_uniformEquilibriumPayoff_of_reindex e.symm
  rw [reindex_physical_pair_shift]
  exact outside Y hy

open CyclicSymmetricStationaryGapIVT.MarkedCorePair in
/-- A strict sign chamber where zero is a forced positive axis and both other spectators
prefer donor one's singleton supplies both tails of the same native participant receipt. -/
theorem finFour_participant_tails_of_forced_column_and_volunteer (r : Reward)
    (strict : ∀ i j, i ≠ j → quittingSingletonMatrix r i j ≠ 0)
    (forced : forcedJointAxis (finFourSingletonSignPattern r) 0 = true)
    (fav : ∀ k : Fin 4, k ≠ 0 → k ≠ 1 → 0 < quittingSingletonMatrix r k 1) :
    ∃ K > (0 : ℝ), ∀ Y : ℝ, K ≤ |Y| → ∃ target,
      (quittingGame (setParticipantPairReceipt r 1 0 Y)).IsUniformEquilibriumPayoff
        none target := by
  let G := quittingSingletonMatrix r
  by_cases paid : ∀ R : Reward, quittingSingletonMatrix R = G →
      ∃ target, (quittingGame R).IsUniformEquilibriumPayoff none target
  · refine ⟨1, zero_lt_one, fun Y _ => paid _ ?_⟩
    funext i j
    have ne (k : Fin 4) : ({k} : Finset (Fin 4)) ≠ {1,0} := by
      fin_cases k <;> decide
    simp [G, quittingSingletonMatrix, setParticipantPairReceipt, ne]
  obtain ⟨bad, failed⟩ := Classical.not_forall.mp paid
  obtain ⟨same, unpaid⟩ := not_imp.mp failed
  have det : 0 < G.det := lt_of_not_ge fun hz =>
    unpaid (exists_uniformPayoff_of_finFour_singleton_det_nonpos bad (same ▸ hz))
  have ax : ∃ b, (∀ i, 0 < b i) ∧ G.mulVec b = axis 0 := by
    rw [← same]
    apply full_axis_of_forced_strict_pattern bad (finFourSingletonSignPattern r)
      (by simpa only [same] using strict) _ unpaid 0 forced
    intro i j
    change decide (0 < quittingSingletonMatrix bad i j) = decide (0 < G i j)
    rw [same]
  obtain ⟨x, xp, img⟩ := ax
  obtain ⟨h, hh⟩ := (finFour_mixedRows_of_noUniform bad unpaid).2 1
  rw [same] at hh
  have hn : (1 : Fin 4) ≠ h := by
    rintro rfl
    simp [G, quittingSingletonMatrix] at hh
  apply two_tails_setParticipantPairReceipt r x xp img det.ne' h hn
  · exact le_of_lt (sub_neg.mp hh)
  · intro k hk1 hk0
    exact sub_pos.mp (fav k hk0 hk1)

private def participantRoleCheck (code : ℕ) (j n k o : Fin 4) : Bool :=
  let f := ![j,n,k,o]
  let s := fun a b => plusPattern code (f a) (f b)
  distinctAxisRoles o j n k && forcedJointAxis s 0 && s 2 1 && s 3 1

/-- The strict singleton chambers with the positive full column and the volunteer
negative-tail certificate on one common ordered pair. -/
def finFourParticipantVolunteerClasses : List ℕ := strictClasses.filter fun code =>
  players.any fun j => players.any fun n => players.any fun k => players.any fun o =>
    participantRoleCheck code j n k o

theorem finFourParticipantVolunteerClasses_length :
    finFourParticipantVolunteerClasses.length = 20 := by decide +kernel

private theorem reindex_setParticipantPairReceipt (e : Fin 4 ≃ Fin 4) (r : Reward) (Y : ℝ) :
    quittingRewardReindex e.symm (setParticipantPairReceipt r (e 1) (e 0) Y) =
      setParticipantPairReceipt (quittingRewardReindex e.symm r) 1 0 Y := by
  funext S i
  have key : S.val.map e.toEmbedding = {e 1, e 0} ↔ S.val = {1,0} := by
    rw [← show ({1,0} : Finset (Fin 4)).map e.toEmbedding = {e 1,e 0} by simp]
    exact Finset.map_inj
  change (if e i = e 0 ∧ S.val.map e.toEmbedding = {e 1,e 0} then Y else _) =
    (if i = 0 ∧ S.val = {1,0} then Y else _)
  simp only [key, Equiv.apply_eq_iff_eq]
  rfl

/-- The labels are selected before the numerical singleton matrix and the original
rewards. The parameter overwrites only the recipient's own payoff on the joint exit. -/
theorem finFour_participant_tails_on_volunteer_classes (s : StrictSignPattern)
    (diag : ∀ i, s i i = false) (member : canonicalCode s ∈ finFourParticipantVolunteerClasses) :
    ∃ (owner marked : Fin 4), owner ≠ marked ∧ ∀ r : Reward,
      finFourSingletonSignPattern r = s → (∀ i j, i ≠ j → quittingSingletonMatrix r i j ≠ 0) →
      ∃ K > (0 : ℝ), ∀ Y : ℝ, K ≤ |Y| → ∃ target,
        (quittingGame (setParticipantPairReceipt r owner marked Y)).IsUniformEquilibriumPayoff
          none target := by
  obtain ⟨mem, check⟩ := List.mem_filter.mp member
  obtain ⟨a, ha⟩ := exists_equiv_packedRows_of_mem_strictClasses s diag mem
  obtain ⟨j, _, c1⟩ := List.any_eq_true.mp check
  obtain ⟨n, _, c2⟩ := List.any_eq_true.mp c1
  obtain ⟨k, _, c3⟩ := List.any_eq_true.mp c2
  obtain ⟨o, _, ok⟩ := List.any_eq_true.mp c3
  let f : Fin 4 → Fin 4 := ![j,n,k,o]
  let t := fun i l => plusPattern (canonicalCode s) (f i) (f l)
  change (distinctAxisRoles o j n k && forcedJointAxis t 0 && t 2 1 && t 3 1) = true at ok
  simp only [Bool.and_eq_true, distinctAxisRoles, bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨oj,on'⟩,ok'⟩,jn⟩,jk⟩,nk⟩,axis⟩,f2⟩,f3⟩ := ok
  have inj : Function.Injective f := by
    intro i l eq
    fin_cases i <;> fin_cases l <;> simp_all [f, ne_comm]
  let e := (Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)).trans a
  refine ⟨e 1, e 0, e.injective.ne (by decide), fun r same strict => ?_⟩
  let R := quittingRewardReindex e.symm r
  have ent (i l : Fin 4) : quittingSingletonMatrix R i l =
      quittingSingletonMatrix r (e i) (e l) := by
    rw [show quittingSingletonMatrix R = _ from quittingSingletonMatrix_rewardReindex e.symm r]
    rfl
  have labels : finFourSingletonSignPattern R = t := by
    funext i l
    change decide (0 < quittingSingletonMatrix R i l) = _
    rw [ent]
    exact (congrFun (congrFun same (e i)) (e l)).trans (ha (f i) (f l))
  have fav (h : Fin 4) (hn : h ≠ 0) (hm : h ≠ 1) : 0 < quittingSingletonMatrix R h 1 := by
    apply of_decide_eq_true
    change finFourSingletonSignPattern R h 1 = true
    rw [labels]
    fin_cases h <;> first | exact (hn rfl).elim | exact (hm rfl).elim | exact f2 | exact f3
  obtain ⟨K, kp, tail⟩ := finFour_participant_tails_of_forced_column_and_volunteer R
    (fun i l il => by rw [ent]; exact strict _ _ (e.injective.ne il)) (labels ▸ axis) fav
  refine ⟨K, kp, fun Y hy => ?_⟩
  apply quittingGame_exists_uniformEquilibriumPayoff_of_reindex e.symm
  rw [reindex_setParticipantPairReceipt]
  exact tail Y hy

private theorem singletonMatrix_setParticipantPairReceipt (r : Reward) (Y : ℝ) :
    quittingSingletonMatrix (setParticipantPairReceipt r 1 0 Y) = quittingSingletonMatrix r := by
  have ne (k : Fin 4) : ({k} : Finset (Fin 4)) ≠ {1,0} := by fin_cases k <;> decide
  funext i j
  simp [quittingSingletonMatrix, setParticipantPairReceipt, ne]

open CyclicSymmetricStationaryGapIVT.MarkedCorePair in
private theorem participant_tails_of_negative_core_and_full_column (r : Reward)
    (h a : Fin 3 → ℝ) (b : Fin 4 → ℝ) (hp : ∀ i, 0 < h i) (ap : ∀ i, 0 < a i)
    (bp : ∀ i, 0 < b i)
    (core : (coreMatrix r).mulVec h = fun i => -quittingSingletonMatrix r i.castSucc 3)
    (signed : (coreMatrix r).mulVec a = Pi.single 0 (-1))
    (rb : (quittingSingletonMatrix r).mulVec b = axis 0)
    (minor : 0 < (coreMatrix r).det) (det : 0 < (quittingSingletonMatrix r).det) :
    ∃ K > (0 : ℝ), ∀ Y : ℝ, K ≤ |Y| → ∃ target,
      (quittingGame (setParticipantPairReceipt r 1 0 Y)).IsUniformEquilibriumPayoff
        none target := by
  obtain ⟨upper, hi⟩ := Filter.eventually_atTop.mp
    (eventually_uniformPayoff_setParticipantPairReceipt r b bp rb det.ne')
  let base := quittingSingletonCollisionReward r 1 0
  have ht : 0 < ∑ i : Fin 3, h i * quittingSingletonMatrix r 3 i.castSucc := by
    have eq := finFour_det_eq_core_det_mul_tangent _ h core
      (show quittingSingletonMatrix r 3 3 = 0 by simp [quittingSingletonMatrix])
    exact pos_of_mul_pos_right (eq ▸ det) minor.le
  obtain ⟨lower, lo⟩ := Filter.eventually_atTop.mp
    (eventually_coreParticipantPairReceipt_freeObserver r h a (-1) hp ap core signed minor.ne')
  refine ⟨max 1 (max upper (lower - base)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro Y bound
  rcases le_total 0 Y with hy | hy
  · rw [abs_of_nonneg hy] at bound
    exact hi _ ((le_max_left _ _).trans ((le_max_right _ _).trans bound))
  · rw [abs_of_nonpos hy] at bound
    have bnd := (le_max_right upper (lower - base)).trans ((le_max_right 1 _).trans bound)
    apply lo (base - Y) (by linarith)
    · intro i S
      rw [show quittingSingletonCollisionReward r 1 0 + -1 * (base - Y) = Y by dsimp [base]; ring]
    · simpa only [singletonMatrix_setParticipantPairReceipt] using ht

open CyclicSymmetricStationaryGapIVT.MarkedCorePair in
/-- In the matching chamber W9, one literal participating price admits an equilibrium
on both tails at each fixed choice of the other 59 receipts. -/
theorem finFour_participant_tails_of_matched_singleton_chamber (r : Reward)
    (strict : ∀ i j, i ≠ j → quittingSingletonMatrix r i j ≠ 0)
    (matched : ∀ i j : Fin 4, 0 < quittingSingletonMatrix r i j ↔ i.val + j.val = 3) :
    ∃ K > (0 : ℝ), ∀ Y : ℝ, K ≤ |Y| → ∃ target,
      (quittingGame (setParticipantPairReceipt r 1 0 Y)).IsUniformEquilibriumPayoff
        none target := by
  have labels : finFourSingletonSignPattern r = matchedSingletonPattern := by
    funext i j
    change decide (0 < quittingSingletonMatrix r i j) = decide (i.val + j.val = 3)
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using matched i j)
  rcases axis_packet_of_two_positive_columns r matchedSingletonPattern strict labels
    (by decide +kernel) with paid | ⟨h, a, b, hp, ap, bp, core, signed, rb, minor, det⟩
  · exact ⟨1,zero_lt_one,fun Y _ => paid _ (singletonMatrix_setParticipantPairReceipt r Y)⟩
  exact participant_tails_of_negative_core_and_full_column r h a b hp ap bp core signed rb minor det

/-- Every strict singleton sign pattern selects a fixed ordered pair before any
monetary inputs. On the literal one-entry line, every finite price outside one
bounded interval has an original uniform-equilibrium payoff. -/
theorem finFour_native_participant_tails_at_every_strict_singleton_pattern (s : StrictSignPattern)
    (diag : ∀ i, s i i = false) :
    ∃ (owner marked : Fin 4), owner ≠ marked ∧ ∀ r : Reward,
      finFourSingletonSignPattern r = s → (∀ i j, i ≠ j → quittingSingletonMatrix r i j ≠ 0) →
      ∃ K > (0 : ℝ), ∀ Y : ℝ, K ≤ |Y| → ∃ target,
        (quittingGame (setParticipantPairReceipt r owner marked Y)).IsUniformEquilibriumPayoff
          none target := by
  by_cases member : canonicalCode s ∈ finFourParticipantVolunteerClasses
  · exact finFour_participant_tails_on_volunteer_classes s diag member
  by_cases hard : canonicalCode s ∈ strictClasses
  · have rest : strictClasses.all (fun c => decide (c ∈ finFourParticipantVolunteerClasses ∨
        c = packRowMasks 2 1 8 4)) = true := by decide +kernel
    have code := (of_decide_eq_true (List.all_eq_true.mp rest _ hard)).resolve_left member
    obtain ⟨a, ha⟩ := exists_equiv_packedRows_of_mem_strictClasses s diag hard
    let f : Fin 4 → Fin 4 := ![0,2,3,1]
    have inj : Function.Injective f := by decide +kernel
    let e := (Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)).trans a
    have mask : ∀ i j, plusPattern (packRowMasks 2 1 8 4) (f i) (f j) =
        decide (i.val + j.val = 3) := by decide +kernel
    refine ⟨e 1,e 0,e.injective.ne (by decide),fun r same strict => ?_⟩
    let R := quittingRewardReindex e.symm r
    have ent (i j : Fin 4) : quittingSingletonMatrix R i j =
        quittingSingletonMatrix r (e i) (e j) := by
      rw [show quittingSingletonMatrix R = _ from quittingSingletonMatrix_rewardReindex e.symm r]
      rfl
    have matching (i j : Fin 4) : 0 < quittingSingletonMatrix R i j ↔ i.val + j.val = 3 := by
      have bits := (congrFun (congrFun same (e i)) (e j)).trans (ha (f i) (f j))
      change finFourSingletonSignPattern r (e i) (e j) =
        plusPattern (canonicalCode s) (f i) (f j) at bits
      rw [code, mask] at bits
      rw [ent]
      change decide (0 < quittingSingletonMatrix r (e i) (e j)) = _ at bits
      simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp bits
    obtain ⟨K,kp,paid⟩ := finFour_participant_tails_of_matched_singleton_chamber R
      (fun i j ne => by rw [ent]; exact strict _ _ (e.injective.ne ne)) matching
    refine ⟨K,kp,fun Y hy => ?_⟩
    apply quittingGame_exists_uniformEquilibriumPayoff_of_reindex e.symm
    rw [reindex_setParticipantPairReceipt]
    exact paid Y hy
  refine ⟨1,0,by decide,fun r same _ => ⟨1,zero_lt_one,fun Y _ => ?_⟩⟩
  let R := setParticipantPairReceipt r 1 0 Y
  by_contra failed
  have sig : finFourSingletonSignPattern R = s := by
    rw [← same]
    funext i j
    change decide (0 < quittingSingletonMatrix R i j) = _
    rw [show quittingSingletonMatrix R = _ from singletonMatrix_setParticipantPairReceipt r Y]
    rfl
  obtain ⟨near, bad, generic, pattern⟩ := exists_generic_refinement_in_open
    finFour_failedReward_isOpen R failed s diag (fun i j _ => congrFun (congrFun sig i) j)
  have found := finFourSingletonSign_mem_strictClasses_of_generic_noUniform near generic bad
  exact hard (pattern ▸ found)

private def participantFaceCheck (u p : StrictSignPattern) : Bool :=
  faceAxisCheck u p 0 && ((p 2 1 && p 3 1) ||
    (faceAxisCheck u p 3 && mixedOnFace u p 1 0 2 && mixedOnFace u p 2 0 1 &&
      ((p 1 2 && p 2 1) || (!u 1 2 && !u 2 1))))

private theorem participantFaceCheck_sound (r : Reward) (u p : StrictSignPattern)
    (high : ∀ i j, u i j = decide (i ≠ j ∧ 0 ≤ quittingSingletonMatrix r i j))
    (low : ∀ i j, p i j = decide (0 < quittingSingletonMatrix r i j))
    (check : participantFaceCheck u p = true) :
    ∃ K > (0 : ℝ), ∀ Y : ℝ, K ≤ |Y| → ∃ target,
      (quittingGame (setParticipantPairReceipt r 1 0 Y)).IsUniformEquilibriumPayoff
        none target := by
  let G := quittingSingletonMatrix r
  by_cases all : ∀ R : Reward, quittingSingletonMatrix R = G →
      ∃ target, (quittingGame R).IsUniformEquilibriumPayoff none target
  · exact ⟨1,zero_lt_one,fun Y _ => all _ (singletonMatrix_setParticipantPairReceipt r Y)⟩
  obtain ⟨bad, un⟩ := Classical.not_forall.mp all
  obtain ⟨same, no⟩ := not_imp.mp un
  have det : 0 < G.det := lt_of_not_ge fun hz =>
    no (exists_uniformPayoff_of_finFour_singleton_det_nonpos bad (same ▸ hz))
  have full (o : Fin 4) (cert : faceAxisCheck u p o = true) :
      ∃ b, (∀ i, 0 < b i) ∧ G.mulVec b = axis o := by
    rw [← same]
    exact faceAxisCheck_sound bad u p o (by simpa only [same] using high)
      (by simpa only [same] using low) cert no
  have pos (i j) (bit : p i j = true) : 0 < G i j := of_decide_eq_true ((low i j).symm.trans bit)
  have neg (i j) (ne : i ≠ j) (bit : u i j = false) : G i j < 0 := by
    simpa [high, ne, G] using bit
  obtain ⟨f0, rest⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨b,bp,img⟩ := full 0 f0
  rcases Bool.or_eq_true_iff.mp rest with vol | core
  · obtain ⟨f2,f3⟩ := Bool.and_eq_true_iff.mp vol
    obtain ⟨h,hh⟩ := (finFour_mixedRows_of_noUniform bad no).2 1
    rw [same] at hh
    have ne : (1 : Fin 4) ≠ h := by rintro rfl; simp [G,quittingSingletonMatrix] at hh
    apply CyclicSymmetricStationaryGapIVT.MarkedCorePair.two_tails_setParticipantPairReceipt
      r b bp img det.ne' h ne (le_of_lt (sub_neg.mp hh))
    intro i i1 i0
    apply sub_pos.mp (show 0 < G i 1 from ?_)
    fin_cases i
    · exact (i0 rfl).elim
    · exact (i1 rfl).elim
    · exact pos 2 1 f2
    · exact pos 3 1 f3
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at core
  obtain ⟨⟨⟨other, m1⟩,m2⟩,edge⟩ := core
  have cross (i j k) (ij : i ≠ j) (ik : i ≠ k) (mix : mixedOnFace u p i j k = true) :
      G i j * G i k < 0 := by
    simp only [mixedOnFace,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at mix
    rcases mix with ⟨x,y⟩ | ⟨x,y⟩
    · exact mul_neg_of_pos_of_neg (pos _ _ x) (neg _ _ ik y)
    · exact mul_neg_of_neg_of_pos (neg _ _ ij y) (pos _ _ x)
  have xy : 0 < G 1 2 * G 2 1 := by
    rcases edge with ⟨x,y⟩ | ⟨x,y⟩
    · exact mul_pos (pos _ _ x) (pos _ _ y)
    · exact mul_pos_of_neg_of_neg (neg _ _ (by decide) x) (neg _ _ (by decide) y)
  have d (i) : G i i = 0 := by simp [G,quittingSingletonMatrix]
  obtain ⟨x,xp,last⟩ := full 3 other
  obtain ⟨minor,h,hp,hh⟩ := normalizedCore_of_last_axis G det (d 3) x xp last
  let A := G.submatrix Fin.castSucc Fin.castSucc
  obtain ⟨a,ap,base⟩ := signedMinorAxis_of_mixedRows A minor.ne' (fun i => d _)
    (cross 1 0 2 (by decide) (by decide) m1) (cross 2 0 1 (by decide) (by decide) m2)
  have cof : A.adjugate 0 0 < 0 := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix,Matrix.det_fin_two]
    change (-1 : ℝ) ^ (0 + 0 : ℕ) * (G 1 1 * G 2 2 - G 1 2 * G 2 1) < 0
    simpa [d] using neg_lt_zero.mpr xy
  have signed := base.resolve_left fun fail => by
    have v := congrFun (cramer_mulVec_eq_det_smul A a) 0
    rw [fail,Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_single_one] at v
    change A.adjugate 0 0 = A.det * a 0 at v
    exact cof.not_gt (v.symm ▸ mul_pos minor (ap 0))
  exact participant_tails_of_negative_core_and_full_column r h a b hp ap bp hh signed img minor det

/-- Shortlists for the finite verification. Each entry is the packed upper sign
mask followed by possible (recipient, donor, third core, observer) orders.
The kernel checks all actual certificates and that the lists cover every case. -/
private def participantOrderHints : ℕ → List (Fin 4 × Fin 4 × Fin 4 × Fin 4)
  | 0x2112 => [(2,0,1,3)]
  | 0x2114 => [(0,1,2,3)]
  | 0x2116 => [(2,0,1,3)]
  | 0x2184 => [(0,2,3,1)]
  | 0x2185 => [(2,0,1,3)]
  | 0x2196 => [(2,0,1,3)]
  | 0x2411 => [(1,0,2,3)]
  | 0x2413 => [(1,0,2,3), (2,1,0,3)]
  | 0x2431 => [(0,2,3,1), (3,1,0,2)]
  | 0x2434 => [(0,2,1,3)]
  | 0x2435 => [(0,2,1,3), (1,0,2,3), (3,1,0,2)]
  | 0x2492 => [(2,1,0,3)]
  | 0x2494 => [(0,2,1,3)]
  | 0x2495 => [(0,2,1,3), (1,0,2,3)]
  | 0x2496 => [(2,1,0,3), (0,2,1,3)]
  | 0x2534 => [(0,2,1,3), (3,0,1,2)]
  | 0x2585 => [(0,2,1,3), (3,0,1,2)]
  | 0x2586 => [(1,0,3,2), (0,2,3,1)]
  | 0x2592 => [(2,1,0,3)]
  | 0x2596 => [(2,1,0,3), (0,2,1,3), (3,0,1,2)]
  | 0x2C96 => [(2,1,0,3), (0,3,1,2), (0,2,1,3)]
  | _ => []

private def participantFaceOrders (code : ℕ) (u p : StrictSignPattern) : Bool :=
  (participantOrderHints code).any fun (j,n,k,o) =>
    let f := ![j,n,k,o]
    distinctAxisRoles o j n k && participantFaceCheck (fun i l => u (f i) (f l))
      (fun i l => p (f i) (f l))

private def participantClassFaces (code : ℕ) : Bool :=
  let u := plusPattern code
  (survivingRows u 0).all fun a => (survivingRows u 1).all fun b =>
    (survivingRows u 2).all fun c => (survivingRows u 3).all fun d =>
      let p := fun i j => (![a,b,c,d] i).contains j
      participantFaceOrders code u p ||
        players.sublists.any fun v => !strictClasses.contains (canonicalCode (filled u p v))

private theorem participantClasses_checked :
    strictClasses.all participantClassFaces = true := by
  decide +kernel

private theorem participant_orders_at_canonical_order (r : Reward) (code : ℕ)
    (mem : code ∈ strictClasses)
    (upper : ∀ i j, plusPattern code i j =
      decide (i ≠ j ∧ 0 ≤ quittingSingletonMatrix r i j))
    (no : ¬ ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target) :
    participantFaceOrders code (plusPattern code)
      (fun i j => decide (0 < quittingSingletonMatrix r i j)) = true := by
  let G := quittingSingletonMatrix r
  let u := plusPattern code
  let p : StrictSignPattern := fun i j => decide (0 < G i j)
  have dd (i) : G i i = 0 := by simp [G, quittingSingletonMatrix]
  have high (i j) : u i j = decide (i ≠ j ∧ 0 ≤ G i j) := upper i j
  let row (i : Fin 4) := (players.filter (u i)).filter (p i)
  have has (i j) : (row i).contains j = p i j := by
    apply Bool.eq_iff_iff.mpr
    simp only [row, List.contains_iff_mem, List.mem_filter, mem_players, true_and]
    exact ⟨And.right, fun pos => by
      have z : 0 < G i j := of_decide_eq_true pos
      have ne : i ≠ j := by rintro rfl; rw [dd] at z; exact z.false
      exact ⟨(high i j).trans (decide_eq_true ⟨ne, z.le⟩), pos⟩⟩
  have inRow (i) : row i ∈ survivingRows u i := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_sublists.mpr (List.filter_sublist ..), ?_⟩
    obtain ⟨j, pos⟩ := (finFour_mixedRows_of_noUniform r no).1 i
    have found : (row i).contains j = true := (has i j).trans (decide_eq_true pos)
    cases h : row i with
    | nil => simp [h] at found
    | cons => rfl
  have result := List.all_eq_true.mp participantClasses_checked code mem
  have raw := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp result _ (inRow 0)) _ (inRow 1)) _ (inRow 2)) _ (inRow 3)
  have lookup : (fun i j : Fin 4 => (![row 0, row 1, row 2, row 3] i).contains j) = p := by
    funext i j
    fin_cases i <;> exact has _ j
  let p' := fun i j : Fin 4 => (![row 0,row 1,row 2,row 3] i).contains j
  change (participantFaceOrders code u p' || players.sublists.any (fun v =>
    !strictClasses.contains (canonicalCode (filled u p' v)))) = true at raw
  change p' = p at lookup
  rw [lookup] at raw
  rcases Bool.or_eq_true_iff.mp raw with done | exclude
  · exact done
  obtain ⟨v,_,outside⟩ := List.any_eq_true.mp exclude
  have diag (i) : filled u p v i i = false := by simp [filled,p,high,dd]
  have keep (i j) (nz : G i j ≠ 0) : decide (0 < G i j) = filled u p v i j := by
    rcases lt_or_gt_of_ne nz with lt | gt
    · simp [filled,p,high,lt.not_gt,lt.not_ge]
    · simp [filled,p,gt]
  obtain ⟨near,bad,generic,pattern⟩ := exists_generic_refinement_in_open
    finFour_failedReward_isOpen r no _ diag keep
  have inside := finFourSingletonSign_mem_strictClasses_of_generic_noUniform near generic bad
  rw [pattern] at inside
  simp [inside] at outside

private theorem participantOrder_injective (j n k o : Fin 4)
    (oj : o ≠ j) (on' : o ≠ n) (ok' : o ≠ k) (jn : j ≠ n) (jk : j ≠ k) (nk : n ≠ k) :
    Function.Injective (![j,n,k,o] : Fin 4 → Fin 4) := by
  intro i l eq
  fin_cases i <;> fin_cases l <;> simp_all [ne_comm]

/-- For every strict or tied singleton sign pattern the selected donor and recipient
precede all monetary magnitudes. Every sufficiently large positive or negative value of
the literal participating receipt gives a signed original uniform-equilibrium payoff. -/
theorem finFour_native_participant_tails_at_every_singleton_pattern
    (u p : StrictSignPattern) :
    ∃ (donor recipient : Fin 4), donor ≠ recipient ∧ ∀ r : Reward,
      (∀ i j, u i j = decide (i ≠ j ∧ 0 ≤ quittingSingletonMatrix r i j)) →
      (∀ i j, p i j = decide (0 < quittingSingletonMatrix r i j)) →
      ∃ K > (0 : ℝ), ∀ Y : ℝ, K ≤ |Y| → ∃ target,
        (quittingGame (setParticipantPairReceipt r donor recipient Y)).IsUniformEquilibriumPayoff
          none target := by
  by_cases all : ∀ r : Reward,
      (∀ i j, u i j = decide (i ≠ j ∧ 0 ≤ quittingSingletonMatrix r i j)) →
      (∀ i j, p i j = decide (0 < quittingSingletonMatrix r i j)) →
      ∃ target, (quittingGame r).IsUniformEquilibriumPayoff none target
  · refine ⟨1,0,by decide,fun r high low => ⟨1,zero_lt_one,fun Y _ => ?_⟩⟩
    apply all
    · simpa only [singletonMatrix_setParticipantPairReceipt] using high
    · simpa only [singletonMatrix_setParticipantPairReceipt] using low
  obtain ⟨bad, noBad⟩ := Classical.not_forall.mp all
  obtain ⟨high, stillBad⟩ := not_imp.mp noBad
  obtain ⟨low, no⟩ := not_imp.mp stillBad
  have diag (i) : u i i = false := by simp [high]
  have keep (i j) (nz : quittingSingletonMatrix bad i j ≠ 0) :
      decide (0 < quittingSingletonMatrix bad i j) = u i j := by
    have ne : i ≠ j := by rintro rfl; simp [quittingSingletonMatrix] at nz
    rcases lt_or_gt_of_ne nz with lt | gt
    · simp [high,ne,lt.not_gt,lt.not_ge]
    · simp [high,ne,gt,gt.le]
  obtain ⟨near,badNear,generic,pattern⟩ := exists_generic_refinement_in_open
    finFour_failedReward_isOpen bad no u diag keep
  have member := finFourSingletonSign_mem_strictClasses_of_generic_noUniform near generic badNear
  rw [pattern] at member
  obtain ⟨a, ha⟩ := exists_equiv_packedRows_of_mem_strictClasses u diag member
  let R := quittingRewardReindex a.symm bad
  have ent (i j : Fin 4) : quittingSingletonMatrix R i j =
      quittingSingletonMatrix bad (a i) (a j) := by
    rw [show quittingSingletonMatrix R = _ from quittingSingletonMatrix_rewardReindex a.symm bad]
    rfl
  have upper (i j) : plusPattern (canonicalCode u) i j =
      decide (i ≠ j ∧ 0 ≤ quittingSingletonMatrix R i j) := by
    rw [ent, ← show u (a i) (a j) = plusPattern (canonicalCode u) i j from ha i j, high]
    simp
  have noR : ¬ ∃ target, (quittingGame R).IsUniformEquilibriumPayoff none target :=
    fun pay => no (quittingGame_exists_uniformEquilibriumPayoff_of_reindex a.symm bad pay)
  have orders := participant_orders_at_canonical_order R _ member upper noR
  obtain ⟨⟨j,n,k,o⟩,_,ok⟩ := List.any_eq_true.mp orders
  let f : Fin 4 → Fin 4 := ![j,n,k,o]
  let U := fun i l => plusPattern (canonicalCode u) (f i) (f l)
  let P := fun i l => decide (0 < quittingSingletonMatrix R (f i) (f l))
  change (distinctAxisRoles o j n k && participantFaceCheck U P) = true at ok
  obtain ⟨distinct,cert⟩ := Bool.and_eq_true_iff.mp ok
  simp only [distinctAxisRoles,Bool.and_eq_true,bne_iff_ne] at distinct
  obtain ⟨⟨⟨⟨⟨oj,on'⟩,ok'⟩,jn⟩,jk⟩,nk⟩ := distinct
  have inj : Function.Injective f := participantOrder_injective _ _ _ _ oj on' ok' jn jk nk
  let e := (Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)).trans a
  refine ⟨e 1,e 0,e.injective.ne (by decide),fun r rhi rlo => ?_⟩
  let T := quittingRewardReindex e.symm r
  have te (i l : Fin 4) : quittingSingletonMatrix T i l =
      quittingSingletonMatrix r (e i) (e l) := by
    rw [show quittingSingletonMatrix T = _ from quittingSingletonMatrix_rewardReindex e.symm r]
    rfl
  have hi (i l) : U i l = decide (i ≠ l ∧ 0 ≤ quittingSingletonMatrix T i l) := by
    change plusPattern (canonicalCode u) (f i) (f l) = _
    rw [te, ← show u (e i) (e l) = plusPattern (canonicalCode u) (f i) (f l) from ha _ _, rhi]
    simp
  have lo (i l) : P i l = decide (0 < quittingSingletonMatrix T i l) := by
    rw [te,← rlo]
    change decide (0 < quittingSingletonMatrix R (f i) (f l)) = _
    rw [ent,← low]
    rfl
  obtain ⟨K,kp,outside⟩ := participantFaceCheck_sound T U P hi lo cert
  refine ⟨K,kp,fun Y hy => ?_⟩
  apply quittingGame_exists_uniformEquilibriumPayoff_of_reindex e.symm
  rw [reindex_setParticipantPairReceipt]
  exact outside Y hy

end GameTheory
