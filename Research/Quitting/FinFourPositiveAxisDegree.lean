/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import MathUE.LinearProgramming.R0DegreeSum
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-! # Complementarity roots at a positive coordinate axis in dimension four -/

noncomputable section

namespace GameTheory.FinFourPositiveAxisDegree

open Math.LinearProgramming Matrix

abbrev Player := Fin 4

variable (matrix : Matrix Player Player ℝ)

/-- The principal triple obtained by omitting one coordinate. -/
def principalTriple (omitted : Player) : Matrix {i : Player // i ≠ omitted}
    {i : Player // i ≠ omitted} ℝ :=
  matrix.toSquareBlockProp (· ≠ omitted)

/-- The nonnegative coordinate unit vector. -/
def axis (coordinate : Player) : Player → ℝ :=
  Pi.single coordinate 1

/-- Cramer's map on a matrix image, including singular matrices. -/
theorem cramer_mulVec_eq_det_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (point : ι → ℝ) :
    M.cramer (M.mulVec point) = M.det • point := by
  rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec]

private theorem cramer_axis_self (omitted : Player) :
    matrix.cramer (axis omitted) omitted = (principalTriple matrix omitted).det := by
  rw [Matrix.cramer_apply]
  let replacement := matrix.updateCol omitted (axis omitted)
  change replacement.det = _
  rw [Matrix.twoBlockTriangular_det' _ (· ≠ omitted)]
  · have active : replacement.toSquareBlockProp (· ≠ omitted) =
        principalTriple matrix omitted := by
      ext i j
      exact Matrix.updateCol_ne j.property
    have inactive : replacement.toSquareBlockProp (fun i => ¬i ≠ omitted) = 1 := by
      ext i j
      have hi : i.val = omitted := not_ne_iff.mp i.property
      have hj : j.val = omitted := not_ne_iff.mp j.property
      have heq : i = j := Subtype.ext (hi.trans hj.symm)
      simp [replacement, Matrix.toSquareBlockProp, Matrix.one_apply, axis, hj, heq]
    rw [active, inactive, Matrix.det_one, mul_one]
  · intro i hi j hj
    have heq : j = omitted := not_ne_iff.mp hj
    simp [replacement, axis, hi, heq]

private theorem residual_at_pos {offset point : Player → ℝ}
    (root : IsStandardLCPSolution matrix offset point) {i : Player} (positive : 0 < point i) :
    lcpResidual matrix offset point i = 0 :=
  (mul_eq_zero.mp (root.complementary i)).resolve_left positive.ne'

theorem mulVec_axis_at_pos {pivot : Player} {point : Player → ℝ}
    (root : IsStandardLCPSolution matrix (-axis pivot) point)
    {i : Player} (positive : 0 < point i) :
    (matrix.mulVec point) i = axis pivot i := by
  have equation := residual_at_pos matrix root positive
  rw [lcpResidual_eq_add_mulVec] at equation
  exact eq_of_sub_eq_zero (by simpa only [Pi.add_apply, Pi.neg_apply, sub_eq_add_neg,
    add_comm] using equation)

theorem axis_root_pivot_pos (r0 : IsR0Matrix matrix) {pivot : Player} {point : Player → ℝ}
    (root : IsStandardLCPSolution matrix (-axis pivot) point) :
    0 < point pivot := by
  by_contra notPositive
  have zeroPivot : point pivot = 0 :=
    le_antisymm (le_of_not_gt notPositive) (root.weight_nonneg pivot)
  have homogeneous : IsStandardLCPSolution matrix 0 point := by
    have lift (i : Player) : lcpResidual matrix 0 point i =
        lcpResidual matrix (-axis pivot) point i + axis pivot i := by
      simp [lcpResidual_eq_add_mulVec, add_comm, add_left_comm]
    refine ⟨root.weight_nonneg, ?_, ?_⟩
    · intro i
      rw [lift i]
      exact add_nonneg (root.residual_nonneg i) (by
        simp only [axis, Pi.single_apply]
        split <;> norm_num)
    · intro i
      by_cases equal : i = pivot
      · simp [equal, zeroPivot]
      · simpa [lift i, axis, Pi.single_apply, equal] using root.complementary i
  have zero (i : Player) := r0 point homogeneous i
  have nonnegative := root.residual_nonneg pivot
  norm_num [lcpResidual, zero, axis] at nonnegative

private theorem axis_root_exists_positive_triple (diagonal : ∀ i, matrix i i = 0)
    (offDiagonal : ∀ i j, i ≠ j → matrix i j ≠ 0) (r0 : IsR0Matrix matrix)
    {pivot : Player} {point : Player → ℝ}
    (root : IsStandardLCPSolution matrix (-axis pivot) point) :
    ∃ i j : Player, i ≠ pivot ∧ j ≠ pivot ∧ i ≠ j ∧
      0 < point pivot ∧ 0 < point i ∧ 0 < point j := by
  have pivotPositive := axis_root_pivot_pos matrix r0 root
  have first : ∃ i, i ≠ pivot ∧ 0 < point i := by
    by_contra noFirst
    push Not at noFirst
    have row := mulVec_axis_at_pos matrix root pivotPositive
    change ∑ j, matrix pivot j * point j = _ at row
    rw [Finset.sum_eq_single pivot] at row
    · simp [diagonal, axis] at row
    · intro j _ unequal
      rw [le_antisymm (noFirst j unequal) (root.weight_nonneg j), mul_zero]
    · simp
  obtain ⟨i, hi, hiPositive⟩ := first
  have second : ∃ j, j ≠ pivot ∧ j ≠ i ∧ 0 < point j := by
    by_contra noSecond
    push Not at noSecond
    have row := mulVec_axis_at_pos matrix root hiPositive
    change ∑ j, matrix i j * point j = _ at row
    rw [Finset.sum_eq_single pivot] at row
    · exact (mul_ne_zero (offDiagonal i pivot hi) pivotPositive.ne')
        (by simpa [axis, Pi.single_apply, hi] using row)
    · intro j _ unequal
      by_cases eqi : j = i
      · simp [eqi, diagonal]
      · rw [le_antisymm (noSecond j unequal eqi) (root.weight_nonneg j), mul_zero]
    · simp
  obtain ⟨j, hj, hij, hjPositive⟩ := second
  exact ⟨i, j, hi, hj, hij.symm, pivotPositive, hiPositive, hjPositive⟩

theorem axis_root_support (diagonal : ∀ i, matrix i i = 0)
    (offDiagonal : ∀ i j, i ≠ j → matrix i j ≠ 0) (r0 : IsR0Matrix matrix)
    {pivot : Player} {point : Player → ℝ}
    (root : IsStandardLCPSolution matrix (-axis pivot) point) :
    (∀ i, 0 < point i) ∨ ∃ omitted, ∀ i, 0 < point i ↔ i ≠ omitted := by
  classical
  let support := Finset.univ.filter (fun i => 0 < point i)
  have memSupport (i : Player) : i ∈ support ↔ 0 < point i := by simp [support]
  obtain ⟨i, j, hi, hj, hij, hp, hpi, hpj⟩ :=
    axis_root_exists_positive_triple matrix diagonal offDiagonal r0 root
  have cardLower : 3 ≤ support.card := by
    have subset : ({pivot, i, j} : Finset Player) ⊆ support := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · exact (memSupport _).mpr hp
      · exact (memSupport _).mpr hpi
      · exact (memSupport _).mpr hpj
    have card : ({pivot, i, j} : Finset Player).card = 3 := by
      simp [hi.symm, hj.symm, hij]
    rw [← card]
    exact Finset.card_le_card subset
  by_cases full : support = Finset.univ
  · exact Or.inl (fun i => (memSupport i).mp (full.symm ▸ Finset.mem_univ i))
  · have proper : support ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, full⟩
    have cardUpper : support.card < 4 := by
      simpa using Finset.card_lt_card proper
    have complementCard : supportᶜ.card = 1 := by
      rw [Finset.card_compl]
      simp only [Fintype.card_fin]
      omega
    obtain ⟨omitted, homitted⟩ := Finset.card_eq_one.mp complementCard
    refine Or.inr ⟨omitted, fun i => ?_⟩
    rw [← memSupport i]
    have equal : i ∉ support ↔ i = omitted := by
      rw [← Finset.mem_compl, homitted, Finset.mem_singleton]
    simpa only [not_not] using not_congr equal

private theorem cramer_axis_pos (detPositive : 0 < matrix.det)
    {pivot : Player} {positiveRoot : Player → ℝ}
    (rootPositive : ∀ i, 0 < positiveRoot i) (product : matrix.mulVec positiveRoot = axis pivot)
    (i : Player) : 0 < matrix.cramer (axis pivot) i := by
  rw [← product, cramer_mulVec_eq_det_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_pos detPositive (rootPositive i)

/-- The diagonal cofactor at an axis with a full positive solution is positive
when the ambient determinant is positive. -/
theorem principalTriple_det_pos_at_positive_axis (detPositive : 0 < matrix.det)
    {pivot : Player} {positiveRoot : Player → ℝ}
    (rootPositive : ∀ i, 0 < positiveRoot i) (product : matrix.mulVec positiveRoot = axis pivot) :
    0 < (principalTriple matrix pivot).det := by
  rw [← cramer_axis_self]
  exact cramer_axis_pos matrix detPositive rootPositive product pivot

/-- The omitted Cramer coordinate balances the exact slack of a
three-coordinate axis root. -/
theorem proper_axis_root_cramer_balance {pivot : Player} {point : Player → ℝ}
    (root : IsStandardLCPSolution matrix (-axis pivot) point)
    {omitted : Player} (support : ∀ i, 0 < point i ↔ i ≠ omitted) :
    matrix.cramer (axis pivot) omitted + lcpResidual matrix (-axis pivot) point omitted *
      (principalTriple matrix omitted).det = 0 := by
  let slack := lcpResidual matrix (-axis pivot) point omitted
  have zero : point omitted = 0 := le_antisymm
    (le_of_not_gt (fun h => (support omitted).mp h rfl)) (root.weight_nonneg omitted)
  have hproduct : matrix.mulVec point = axis pivot + slack • axis omitted := by
    funext i
    by_cases equal : i = omitted
    · subst i
      simp [slack, lcpResidual_eq_add_mulVec, axis]
    · have hrow := mulVec_axis_at_pos matrix root ((support i).mpr equal)
      simpa [Pi.add_apply, Pi.smul_apply, axis, Pi.single_apply, equal] using hrow
  have equation := congrFun (cramer_mulVec_eq_det_smul matrix point) omitted
  rw [hproduct, map_add, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, cramer_axis_self, zero, mul_zero] at equation
  exact equation

private theorem proper_axis_root_regular (detPositive : 0 < matrix.det)
    {pivot : Player} {positiveRoot : Player → ℝ}
    (rootPositive : ∀ i, 0 < positiveRoot i) (product : matrix.mulVec positiveRoot = axis pivot)
    {point : Player → ℝ} (root : IsStandardLCPSolution matrix (-axis pivot) point)
    {omitted : Player} (support : ∀ i, 0 < point i ↔ i ≠ omitted) :
    0 < lcpResidual matrix (-axis pivot) point omitted ∧
      (matrix.toSquareBlockProp (fun i => 0 < point i)).det < 0 := by
  have hslack := root.residual_nonneg omitted
  have axisPositive := cramer_axis_pos matrix detPositive rootPositive product omitted
  have balance := proper_axis_root_cramer_balance matrix root support
  have negative : lcpResidual matrix (-axis pivot) point omitted *
      (principalTriple matrix omitted).det < 0 := by linarith
  have factors := (mul_neg_iff.mp negative).resolve_right
    (fun opposite => (not_lt_of_ge hslack) opposite.1)
  have activeDet : (matrix.toSquareBlockProp (fun i => 0 < point i)).det =
      (principalTriple matrix omitted).det :=
    Matrix.equiv_block_det matrix (fun i => (support i).symm)
  exact ⟨factors.1, activeDet ▸ factors.2⟩

private theorem full_axis_root_eq (detPositive : 0 < matrix.det)
    {pivot : Player} {positiveRoot : Player → ℝ}
    (product : matrix.mulVec positiveRoot = axis pivot)
    {point : Player → ℝ} (root : IsStandardLCPSolution matrix (-axis pivot) point)
    (full : ∀ i, 0 < point i) : point = positiveRoot := by
  have same : matrix.mulVec point = matrix.mulVec positiveRoot := by
    rw [product]
    funext i
    exact mulVec_axis_at_pos matrix root (full i)
  apply congrArg (matrix⁻¹.mulVec) at same
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr detPositive.ne'), Matrix.one_mulVec,
    Matrix.one_mulVec] at same

theorem full_root_active_det {positiveRoot : Player → ℝ}
    (rootPositive : ∀ i, 0 < positiveRoot i) :
    (matrix.toSquareBlockProp (fun i => 0 < positiveRoot i)).det = matrix.det := by
  have selected : lcpSelectedMatrix matrix positiveRoot = matrix := by
    ext i j
    simp [lcpSelectedMatrix, rootPositive i]
  rw [← det_lcpSelectedMatrix, selected]

/-- Degree one makes the full positive solution the unique actual root of the
axis problem. Every other root would have negative active index. -/
theorem axis_root_eq_of_degree_one (diagonal : ∀ i, matrix i i = 0)
    (offDiagonal : ∀ i j, i ≠ j → matrix i j ≠ 0) (r0 : IsR0Matrix matrix)
    (degree : r0Degree matrix r0 = 1) (detPositive : 0 < matrix.det)
    {pivot : Player} {positiveRoot : Player → ℝ}
    (rootPositive : ∀ i, 0 < positiveRoot i) (product : matrix.mulVec positiveRoot = axis pivot)
    {point : Player → ℝ} (root : IsStandardLCPSolution matrix (-axis pivot) point) :
    point = positiveRoot := by
  classical
  have rootCases (y : Player → ℝ) (hy : IsStandardLCPSolution matrix (-axis pivot) y) :=
    axis_root_support matrix diagonal offDiagonal r0 hy
  have properRegular (y : Player → ℝ) (hy : IsStandardLCPSolution matrix (-axis pivot) y)
      (hne : y ≠ positiveRoot) :
      (∀ i, y i = 0 → 0 < lcpResidual matrix (-axis pivot) y i) ∧
        (matrix.toSquareBlockProp (fun i => 0 < y i)).det < 0 := by
    rcases rootCases y hy with full | ⟨omitted, support⟩
    · exact False.elim (hne (full_axis_root_eq matrix detPositive product hy full))
    · obtain ⟨slack, activeDet⟩ :=
        proper_axis_root_regular matrix detPositive rootPositive product hy support
      refine ⟨?_, activeDet⟩
      intro i zero
      have equal : i = omitted := by
        by_contra different
        exact ((support i).mpr different).ne' zero
      simpa [equal] using slack
  have posRoot : IsStandardLCPSolution matrix (-axis pivot) positiveRoot := by
    have residualZero : lcpResidual matrix (-axis pivot) positiveRoot = 0 := by
      rw [lcpResidual_eq_add_mulVec, product, neg_add_cancel]
    refine ⟨fun i => (rootPositive i).le, ?_, ?_⟩
    · simp [residualZero]
    · simp [residualZero]
  have posRootDet := full_root_active_det matrix rootPositive
  obtain ⟨roots, memRoots, signedSum⟩ := exists_finset_r0Degree_eq_sum_sign_det
    matrix r0 (-axis pivot) (fun y hy i zero => by
      by_cases equal : y = positiveRoot
      · subst y
        exact False.elim ((rootPositive i).ne' zero)
      · exact (properRegular y hy equal).1 i zero) (fun y hy => by
      by_cases equal : y = positiveRoot
      · subst y
        rw [posRootDet]
        exact detPositive.ne'
      · exact (properRegular y hy equal).2.ne)
  by_contra unequal
  let index (y : Player → ℝ) : ℤ :=
    SignType.sign (matrix.toSquareBlockProp (fun i => 0 < y i)).det
  have positiveMem := (memRoots positiveRoot).mpr posRoot
  have positiveIndex : index positiveRoot = 1 := by
    simp [index, posRootDet, sign_pos detPositive]
  have negativeIndex (y : Player → ℝ) (hy : y ∈ roots.erase positiveRoot) : index y = -1 := by
    obtain ⟨hne, hy'⟩ := Finset.mem_erase.mp hy
    have negative := (properRegular y ((memRoots y).mp hy') hne).2
    simp [index, sign_neg negative]
  have otherMem : point ∈ roots.erase positiveRoot :=
    Finset.mem_erase.mpr ⟨unequal, (memRoots point).mpr root⟩
  have negativeSum : ∑ y ∈ roots.erase positiveRoot, index y < 0 := by
    apply Finset.sum_neg' (fun y hy => (negativeIndex y hy).symm ▸ (by decide))
    exact ⟨point, otherMem, by rw [negativeIndex point otherMem]; decide⟩
  change r0Degree matrix r0 = ∑ y ∈ roots, index y at signedSum
  have split := Finset.sum_erase_add roots index positiveMem
  rw [degree] at signedSum
  linarith

/-- Extend the coordinates of a principal triple by zero at the omitted coordinate. -/
def extendTriple (omitted : Player) (child : {i : Player // i ≠ omitted} → ℝ) :
    Player → ℝ :=
  fun i => if hi : i ≠ omitted then child ⟨i, hi⟩ else 0

theorem mulVec_extendTriple_at_ne (omitted : Player)
    (child : {i : Player // i ≠ omitted} → ℝ) (i : {i : Player // i ≠ omitted}) :
    matrix.mulVec (extendTriple omitted child) i =
      (principalTriple matrix omitted).mulVec child i := by
  have same (j : {i : Player // i ≠ omitted}) :
      principalTriple matrix omitted i j * child j =
        matrix i j * extendTriple omitted child j := by
    simp [principalTriple, Matrix.toSquareBlockProp, extendTriple, j.property]
  simp only [Matrix.mulVec, dotProduct, same]
  rw [← Finset.sum_subtype (Finset.univ.filter (· ≠ omitted))
    (fun j => by simp) (fun j => matrix i j * extendTriple omitted child j)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases different : j ≠ omitted
  · simp [different]
  · simp [extendTriple, different]

private theorem det_updateRow_axis (omitted : Player) :
    (matrix.updateRow omitted (axis omitted)).det = (principalTriple matrix omitted).det := by
  calc
    _ = matrixᵀ.cramer (axis omitted) omitted := by rw [Matrix.cramer_transpose_apply]
    _ = (principalTriple matrixᵀ omitted).det := cramer_axis_self matrixᵀ omitted
    _ = _ := Matrix.det_transpose (principalTriple matrix omitted)

/-- The cofactor in the replaced-column determinant agrees with the negative
Cramer coordinate on the principal triple. -/
private theorem adjugate_updateCol_axis_at_ne (pivot omitted : Player)
    (j : {i : Player // i ≠ omitted}) :
    (matrix.updateCol omitted (axis pivot)).adjugate j omitted =
      -((principalTriple matrix omitted).cramer (fun i => axis pivot i) j) := by
  let replaced := matrix.updateCol omitted (axis pivot)
  let rowReplaced := replaced.updateRow omitted (axis j)
  let swapped := rowReplaced.submatrix id (Equiv.swap (j : Player) omitted)
  have rowAt : swapped omitted = axis omitted := by
    funext k
    by_cases same : k = omitted
    · subst k
      simp [swapped, rowReplaced, axis]
    · by_cases samej : k = (j : Player)
      · subst k
        simp [swapped, rowReplaced, axis, j.property]
      · simp [swapped, rowReplaced, axis, Equiv.swap_apply_of_ne_of_ne samej same, samej, same]
  have child : principalTriple swapped omitted =
      (principalTriple matrix omitted).updateCol j (fun i => axis pivot i) := by
    ext i k
    change rowReplaced i (Equiv.swap (j : Player) omitted (k : Player)) =
      (principalTriple matrix omitted).updateCol j (fun i => axis pivot i) i k
    by_cases same : k = j
    · subst k
      simp [rowReplaced, replaced, i.property]
    · have different : (k : Player) ≠ (j : Player) := fun h => same (Subtype.ext h)
      simp [rowReplaced, replaced, principalTriple, Matrix.toSquareBlockProp,
        Equiv.swap_apply_of_ne_of_ne different k.property, i.property, k.property, same]
  have sign : swapped.det = -rowReplaced.det := by
    simp [swapped, Matrix.det_permute', Equiv.Perm.sign_swap j.property]
  have expansion : swapped.det = ((principalTriple matrix omitted).updateCol j
      (fun i => axis pivot i)).det := by
    rw [← Matrix.updateRow_eq_self swapped omitted, rowAt, det_updateRow_axis, child]
  rw [Matrix.adjugate_apply, Matrix.cramer_apply]
  change rowReplaced.det = _
  linarith

/-- The omitted row times the extended Cramer vector gives the negative full
axis cofactor. This identity includes singular principal triples. -/
theorem mulVec_extendTriple_cramer_at_omitted (pivot omitted : Player)
    (different : pivot ≠ omitted) :
    matrix.mulVec (extendTriple omitted ((principalTriple matrix omitted).cramer
      (fun i => axis pivot i))) omitted = -matrix.cramer (axis pivot) omitted := by
  let replaced := matrix.updateCol omitted (axis pivot)
  let v := (principalTriple matrix omitted).cramer (fun i => axis pivot i)
  rw [Matrix.cramer_apply]
  change matrix.mulVec (extendTriple omitted v) omitted = -replaced.det
  rw [Matrix.det_eq_sum_mul_adjugate_row replaced omitted, ← Finset.sum_neg_distrib]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  by_cases same : j = omitted
  · subst j
    simp [replaced, extendTriple, axis, different.symm]
  · have entry := adjugate_updateCol_axis_at_ne matrix pivot omitted ⟨j, same⟩
    change replaced.adjugate j omitted = -v ⟨j, same⟩ at entry
    rw [entry]
    simp [replaced, extendTriple, same]

/-- A strictly negative Cramer vector on a principal triple forces positive
principal determinant at a degree-one full positive axis. No invertibility
of unrelated principal submatrices is required. -/
theorem principalTriple_det_pos_of_negative_cramer
    (diagonal : ∀ i, matrix i i = 0)
    (offDiagonal : ∀ i j, i ≠ j → matrix i j ≠ 0) (r0 : IsR0Matrix matrix)
    (degree : r0Degree matrix r0 = 1) (detPositive : 0 < matrix.det)
    {pivot omitted : Player} (different : pivot ≠ omitted)
    {positiveRoot : Player → ℝ} (rootPositive : ∀ i, 0 < positiveRoot i)
    (product : matrix.mulVec positiveRoot = axis pivot)
    (cramerNegative : ∀ i, (principalTriple matrix omitted).cramer
      (fun j => axis pivot j) i < 0) :
    0 < (principalTriple matrix omitted).det := by
  let d := (principalTriple matrix omitted).det
  let v := (principalTriple matrix omitted).cramer (fun i => axis pivot i)
  let w := extendTriple omitted v
  have wOmit : w omitted = 0 := by simp [w, extendTriple]
  have wNegative {i : Player} (hne : i ≠ omitted) : w i < 0 := by
    simpa [w, extendTriple, hne, v] using cramerNegative ⟨i, hne⟩
  have omittedImage : matrix.mulVec w omitted < 0 := by
    rw [show w = extendTriple omitted ((principalTriple matrix omitted).cramer
      (fun i => axis pivot i)) from rfl, mulVec_extendTriple_cramer_at_omitted
        matrix pivot omitted different]
    exact neg_neg_of_pos (cramer_axis_pos matrix detPositive rootPositive product omitted)
  have activeImage {i : Player} (hne : i ≠ omitted) :
      matrix.mulVec w i = d * axis pivot i := by
    change matrix.mulVec (extendTriple omitted v) (↑(⟨i, hne⟩ : {j : Player // j ≠ omitted})) = _
    rw [mulVec_extendTriple_at_ne]
    change (principalTriple matrix omitted).mulVec
      ((principalTriple matrix omitted).cramer (fun j => axis pivot j)) ⟨i, hne⟩ = _
    rw [Matrix.mulVec_cramer, Pi.smul_apply, smul_eq_mul]
  have scaledRoot (scale : ℝ) (negative : scale < 0) :
      IsStandardLCPSolution matrix (-((scale * d) • axis pivot)) (scale • w) := by
    have residual (i : Player) : lcpResidual matrix (-((scale * d) • axis pivot))
        (scale • w) i = if i = omitted then scale * matrix.mulVec w omitted else 0 := by
      rw [lcpResidual_eq_add_mulVec, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      by_cases same : i = omitted
      · subst i
        simp [axis, different.symm]
      · rw [activeImage same, ite_eq_right same]
        ring
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases same : i = omitted
      · simp [same, wOmit]
      · exact (mul_pos_of_neg_of_neg negative (wNegative same)).le
    · intro i
      rw [residual]
      split
      · exact (mul_pos_of_neg_of_neg negative omittedImage).le
      · exact le_rfl
    · intro i
      rw [residual]
      by_cases same : i = omitted
      · simp [same, wOmit]
      · simp [same]
  by_contra notPositive
  rcases eq_or_lt_of_le (le_of_not_gt notPositive : d ≤ 0) with zero | negative
  · have homogeneousRoot : IsStandardLCPSolution matrix 0 ((-1 : ℝ) • w) := by
      simpa [zero] using scaledRoot (-1) (by norm_num)
    have result := r0 _ homogeneousRoot pivot
    simp only [Pi.smul_apply, smul_eq_mul] at result
    linarith [wNegative different]
  · have axisRoot : IsStandardLCPSolution matrix (-axis pivot) (d⁻¹ • w) := by
      simpa [inv_mul_cancel₀ negative.ne] using scaledRoot d⁻¹ (inv_lt_zero.mpr negative)
    have same := axis_root_eq_of_degree_one matrix diagonal offDiagonal r0 degree
      detPositive rootPositive product axisRoot
    have equal := congrFun same omitted
    simp [wOmit] at equal
    exact (rootPositive omitted).ne' equal.symm

/-- Label a principal triple in its chosen order. -/
def labelTriple {omitted : Player} (p q r : {i : Player // i ≠ omitted})
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    Fin 3 ≃ {i : Player // i ≠ omitted} := by
  let label : Fin 3 → {i : Player // i ≠ omitted} := ![p, q, r]
  apply Equiv.ofBijective label
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, Fintype.card_congr (finSuccAboveEquiv omitted)⟩
  intro i j same
  fin_cases i <;> fin_cases j <;> simp_all [label]

@[simp] theorem labelTriple_zero {omitted : Player} (p q r : {i : Player // i ≠ omitted})
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) : labelTriple p q r pq pr qr 0 = p :=
  rfl

@[simp] theorem labelTriple_one {omitted : Player} (p q r : {i : Player // i ≠ omitted})
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) : labelTriple p q r pq pr qr 1 = q :=
  rfl

@[simp] theorem labelTriple_two {omitted : Player} (p q r : {i : Player // i ≠ omitted})
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) : labelTriple p q r pq pr qr 2 = r :=
  rfl

/-- The two cyclic monomials give the determinant of any hollow principal triple. -/
theorem principalTriple_det_eq_cyclic_sum (diagonal : ∀ i, matrix i i = 0)
    {omitted : Player} (p q r : {i : Player // i ≠ omitted})
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    (principalTriple matrix omitted).det =
      matrix p q * matrix q r * matrix r p + matrix p r * matrix r q * matrix q p := by
  rw [← Matrix.det_submatrix_equiv_self (labelTriple p q r pq pr qr), Matrix.det_fin_three]
  simp [principalTriple, Matrix.toSquareBlockProp, diagonal]
  ring

/-- The sign products in the census force a positive principal determinant on
each relevant triple through a degree-one positive axis. -/
theorem principalTriple_det_pos_of_relevant_signs
    (diagonal : ∀ i, matrix i i = 0)
    (offDiagonal : ∀ i j, i ≠ j → matrix i j ≠ 0) (r0 : IsR0Matrix matrix)
    (degree : r0Degree matrix r0 = 1) (detPositive : 0 < matrix.det)
    {omitted : Player} (p q r : {i : Player // i ≠ omitted})
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    {positiveRoot : Player → ℝ} (rootPositive : ∀ i, 0 < positiveRoot i)
    (product : matrix.mulVec positiveRoot = axis p)
    (reciprocal : 0 < matrix q r * matrix r q)
    (opposedFirst : matrix q r * matrix r p < 0)
    (opposedSecond : matrix r q * matrix q p < 0) :
    0 < (principalTriple matrix omitted).det := by
  apply principalTriple_det_pos_of_negative_cramer matrix diagonal offDiagonal r0 degree
    detPositive p.property rootPositive product
  let child := principalTriple matrix omitted
  let label := labelTriple p q r pq pr qr
  let rhs : {i : Player // i ≠ omitted} → ℝ := fun i => axis p i
  have pullback : rhs ∘ label = Pi.single 0 (1 : ℝ) := by
    funext i
    have eqPq : (q : Player) ≠ p := fun he => pq (Subtype.ext he.symm)
    have eqPr : (r : Player) ≠ p := fun he => pr (Subtype.ext he.symm)
    fin_cases i <;> simp [rhs, label, axis, eqPq, eqPr]
  have reindexed := Matrix.cramer_submatrix_equiv child label (rhs ∘ label)
  change Matrix.cramer (child.submatrix label label) (rhs ∘ label) =
    Matrix.cramer child (rhs ∘ label ∘ label.symm) ∘ label at reindexed
  have compose : (rhs ∘ label) ∘ label.symm = rhs := by
    funext i
    simp
  rw [show rhs ∘ label ∘ label.symm = rhs from compose, pullback] at reindexed
  intro i
  obtain ⟨k, rfl⟩ := label.surjective i
  change (Matrix.cramer child rhs ∘ label) k < 0
  rw [← reindexed, Matrix.cramer_eq_adjugate_mulVec]
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
  rw [Matrix.adjugate_fin_three]
  fin_cases k <;> simp_all [child, label, principalTriple, Matrix.toSquareBlockProp]
  simpa only [mul_comm] using opposedSecond

private theorem cramer_axis_eq_of_eq_off_pivot
    (other : Matrix Player Player ℝ) (pivot column : Player)
    (agrees : ∀ i, i ≠ pivot → matrix i = other i) :
    matrix.cramer (axis pivot) column = other.cramer (axis pivot) column := by
  let left := matrix.updateCol column (axis pivot)
  let right := other.updateCol column (axis pivot)
  have replacedEqual :
      left.updateRow pivot (axis column) = right.updateRow pivot (axis column) := by
    ext i j
    by_cases hi : i = pivot
    · subst i
      simp
    · have row := congrFun (agrees i hi) j
      simp [left, right, Matrix.updateRow_apply, Matrix.updateCol_apply, hi, row]
  rw [Matrix.cramer_apply, Matrix.cramer_apply]
  change left.det = right.det
  have digit (T : Matrix Player Player ℝ) :
      (T.updateCol column (axis pivot)).det =
        (T.updateCol column (axis pivot)).adjugate column pivot := by
    rw [Matrix.det_eq_sum_mul_adjugate_col _ column]
    rw [Finset.sum_eq_single_of_mem pivot (Finset.mem_univ _)]
    · simp [axis]
    · intro i _ hi
      simp [axis, hi]
  rw [digit matrix, digit other, Matrix.adjugate_apply, Matrix.adjugate_apply]
  exact congrArg Matrix.det replacedEqual

/-- A matrix that maps the all-ones vector to a coordinate axis keeps its
determinant when the pivot row is replaced by any coordinate unit row. -/
theorem det_update_pivot_row_axis (pivot column : Player)
    (rowSums : matrix.mulVec (1 : Player → ℝ) = axis pivot) :
    (matrix.updateRow pivot (axis column)).det = matrix.det := by
  let other := matrix.updateRow pivot (axis column)
  have agrees (i : Player) (unequal : i ≠ pivot) : matrix i = other i :=
    (Matrix.updateRow_ne unequal).symm
  have otherSums : other.mulVec (1 : Player → ℝ) = axis pivot := by
    funext i
    by_cases same : i = pivot
    · subst i
      simp [other, Matrix.mulVec, dotProduct, axis, Pi.single_apply]
    · have row := congrFun rowSums i
      simpa [Matrix.mulVec, dotProduct, ← agrees i same] using row
  have determinant (M : Matrix Player Player ℝ) (h : M.mulVec (1 : Player → ℝ) = axis pivot) :
      M.cramer (axis pivot) column = M.det := by
    rw [← h, cramer_mulVec_eq_det_smul, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← determinant other otherSums, ← determinant matrix rowSums]
  exact (cramer_axis_eq_of_eq_off_pivot matrix other pivot column agrees).symm

end GameTheory.FinFourPositiveAxisDegree
