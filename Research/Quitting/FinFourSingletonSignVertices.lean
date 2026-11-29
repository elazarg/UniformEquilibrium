/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import Research.Quitting.FinFourPositiveAxisDegree
import Research.Quitting.FinFourSingletonSignCensus
import Mathlib.Analysis.Convex.Combination

/-! # Real balanced-row witnesses for the finite singleton census -/

noncomputable section

namespace GameTheory.FinFourSingletonSignCensus

open Matrix
open scoped BigOperators

private abbrev RealRow := Player → ℝ

private def realRow (row : IntRow) : RealRow := fun j => row j

/-- The real matrix at the integer vertex recorded by the finite screen. -/
def Vertex.toMatrix (vertex : Vertex) : Matrix Player Player ℝ :=
  fun i => realRow (vertex.entry i)

private def rowVertexSet (pattern : StrictSignPattern) (pivot i : Player) : Set RealRow :=
  realRow '' {row | row ∈ rowVertices pattern pivot i}

private def AffineInRows (f : Matrix Player Player ℝ → ℝ) : Prop :=
  ∀ (M : Matrix Player Player ℝ) (i : Player) (u v : RealRow) (a b : ℝ), a + b = 1 →
    f (M.updateRow i (a • u + b • v)) =
      a * f (M.updateRow i u) + b * f (M.updateRow i v)

private theorem det_affineInRows : AffineInRows Matrix.det := by
  intro M i u v a b _
  rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul]

private theorem exists_row_vertex_positive (pattern : StrictSignPattern) (pivot i : Player)
    (f : Matrix Player Player ℝ → ℝ) (affinity : AffineInRows f)
    (M : Matrix Player Player ℝ) (inHull : M i ∈ convexHull ℝ (rowVertexSet pattern pivot i))
    (positive : 0 < f M) :
    ∃ row ∈ rowVertices pattern pivot i, 0 < f (M.updateRow i (realRow row)) := by
  let barrier : Set RealRow := {row | f (M.updateRow i row) ≤ 0}
  have convex : Convex ℝ barrier := by
    intro u hu v hv a b ha hb total
    change f (M.updateRow i (a • u + b • v)) ≤ 0
    rw [affinity M i u v a b total]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hu)
      (mul_nonpos_of_nonneg_of_nonpos hb hv)
  by_contra none
  push Not at none
  have subset : rowVertexSet pattern pivot i ⊆ barrier := by
    rintro _ ⟨v, hv, rfl⟩
    exact none v hv
  have current := convexHull_min subset convex inHull
  change f (M.updateRow i (M i)) ≤ 0 at current
  rw [Matrix.updateRow_eq_self] at current
  exact (not_le_of_gt positive) current

private theorem exists_axis_vertex_positive (pattern : StrictSignPattern) (pivot : Player)
    (f : Matrix Player Player ℝ → ℝ) (affinity : AffineInRows f)
    (M : Matrix Player Player ℝ)
    (inHull : ∀ i, M i ∈ convexHull ℝ (rowVertexSet pattern pivot i)) (positive : 0 < f M) :
    ∃ vertex ∈ axisVertices pattern pivot, 0 < f vertex.toMatrix := by
  obtain ⟨r0, hr0, positive0⟩ :=
    exists_row_vertex_positive pattern pivot 0 f affinity M (inHull 0) positive
  let M0 := M.updateRow 0 (realRow r0)
  have hull1 : M0 1 ∈ convexHull ℝ (rowVertexSet pattern pivot 1) := by
    simpa [M0, show (1 : Player) ≠ 0 by decide] using inHull 1
  obtain ⟨r1, hr1, positive1⟩ :=
    exists_row_vertex_positive pattern pivot 1 f affinity M0 hull1 positive0
  let M1 := M0.updateRow 1 (realRow r1)
  have hull2 : M1 2 ∈ convexHull ℝ (rowVertexSet pattern pivot 2) := by
    simpa [M1, M0, show (2 : Player) ≠ 0 by decide, show (2 : Player) ≠ 1 by decide]
      using inHull 2
  obtain ⟨r2, hr2, positive2⟩ :=
    exists_row_vertex_positive pattern pivot 2 f affinity M1 hull2 positive1
  let M2 := M1.updateRow 2 (realRow r2)
  have hull3 : M2 3 ∈ convexHull ℝ (rowVertexSet pattern pivot 3) := by
    simpa [M2, M1, M0, show (3 : Player) ≠ 0 by decide,
      show (3 : Player) ≠ 1 by decide, show (3 : Player) ≠ 2 by decide] using inHull 3
  obtain ⟨r3, hr3, positive3⟩ :=
    exists_row_vertex_positive pattern pivot 3 f affinity M2 hull3 positive2
  let vertex : Vertex := ⟨r0, r1, r2, r3⟩
  refine ⟨vertex, ?_, ?_⟩
  · change vertex ∈ (rowVertices pattern pivot 0).flatMap (fun s0 =>
        (rowVertices pattern pivot 1).flatMap (fun s1 =>
          (rowVertices pattern pivot 2).flatMap (fun s2 =>
            (rowVertices pattern pivot 3).flatMap (fun s3 => [⟨s0, s1, s2, s3⟩]))))
    exact List.mem_flatMap.mpr ⟨r0, hr0, List.mem_flatMap.mpr
      ⟨r1, hr1, List.mem_flatMap.mpr
        ⟨r2, hr2, List.mem_flatMap.mpr ⟨r3, hr3, List.mem_singleton.mpr rfl⟩⟩⟩⟩
  · have equal : vertex.toMatrix = M2.updateRow 3 (realRow r3) := by
      ext i j
      fin_cases i <;> norm_num [vertex, Vertex.toMatrix, Vertex.entry, M2, M1, M0,
        Matrix.updateRow_apply]
    rw [equal]
    exact positive3

private theorem Vertex.det_toMatrix (v : Vertex) : v.toMatrix.det = (v.determinant : ℝ) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply,
    show (0 : Fin 4).succAbove (0 : Fin 3) = 1 by decide,
    show (0 : Fin 4).succAbove (1 : Fin 3) = 2 by decide,
    show (0 : Fin 4).succAbove (2 : Fin 3) = 3 by decide,
    show (1 : Fin 4).succAbove (0 : Fin 3) = 0 by decide,
    show (1 : Fin 4).succAbove (1 : Fin 3) = 2 by decide,
    show (1 : Fin 4).succAbove (2 : Fin 3) = 3 by decide,
    show (2 : Fin 4).succAbove (0 : Fin 3) = 0 by decide,
    show (2 : Fin 4).succAbove (1 : Fin 3) = 1 by decide,
    show (2 : Fin 4).succAbove (2 : Fin 3) = 3 by decide,
    show (3 : Fin 4).succAbove (0 : Fin 3) = 0 by decide,
    show (3 : Fin 4).succAbove (1 : Fin 3) = 1 by decide,
    show (3 : Fin 4).succAbove (2 : Fin 3) = 2 by decide,
    show (0 : Fin 3).succ = (1 : Fin 4) from rfl,
    show (1 : Fin 3).succ = (2 : Fin 4) from rfl,
    show (2 : Fin 3).succ = (3 : Fin 4) from rfl]
  have entry0 : v.entry 0 = v.row0 := by simp [Vertex.entry]
  have entry1 : v.entry 1 = v.row1 := by simp [Vertex.entry]
  have entry2 : v.entry 2 = v.row2 := by simp [Vertex.entry]
  have entry3 : v.entry 3 = v.row3 := by simp [Vertex.entry]
  simp only [Vertex.toMatrix, realRow, entry0, entry1, entry2, entry3, Vertex.determinant,
    twoMinor, Int.cast_add, Int.cast_sub, Int.cast_mul]
  norm_num
  ring

private def positiveSet (pattern : StrictSignPattern) (i : Player) : Finset Player :=
  (positiveColumns pattern i).toFinset

private def negativeSet (pattern : StrictSignPattern) (i : Player) : Finset Player :=
  (negativeColumns pattern i).toFinset

private theorem mem_positiveSet (pattern : StrictSignPattern) (i j : Player) :
    j ∈ positiveSet pattern i ↔ positive pattern i j = true := by
  simp [positiveSet, positiveColumns, mem_players j]

private theorem mem_negativeSet (pattern : StrictSignPattern) (i j : Player) :
    j ∈ negativeSet pattern i ↔ negative pattern i j = true := by
  simp [negativeSet, negativeColumns, mem_players j]

private theorem realRow_coordinate (j : Player) :
    realRow (coordinate j) = FinFourPositiveAxisDegree.axis j := by
  funext k
  simp [realRow, coordinate, FinFourPositiveAxisDegree.axis, Pi.single_apply]

private theorem realRow_sub (a b : IntRow) : realRow (a - b) = realRow a - realRow b := by
  funext k
  simp [realRow]

private theorem mem_rowVertexSet_of_balanced_row (pattern : StrictSignPattern)
    {pivot i : Player} (notPivot : i ≠ pivot) (row : RealRow)
    (positiveNonneg : ∀ p ∈ positiveSet pattern i, 0 ≤ row p)
    (negativeNonpos : ∀ n ∈ negativeSet pattern i, row n ≤ 0)
    (positiveMass : ∑ p ∈ positiveSet pattern i, row p = 1)
    (negativeMass : ∑ n ∈ negativeSet pattern i, -row n = 1)
    (zeroOutside : ∀ j, j ∉ positiveSet pattern i → j ∉ negativeSet pattern i → row j = 0) :
    row ∈ convexHull ℝ (rowVertexSet pattern pivot i) := by
  let pos := positiveSet pattern i
  let neg := negativeSet pattern i
  let choices := pos ×ˢ neg
  let weight (a : Player × Player) := row a.1 * (-row a.2)
  let point (a : Player × Player) := realRow (coordinate a.1 - coordinate a.2)
  have weightsNonneg (a : Player × Player) (ha : a ∈ choices) : 0 ≤ weight a := by
    obtain ⟨hp, hn⟩ := Finset.mem_product.mp ha
    exact mul_nonneg (positiveNonneg _ hp) (neg_nonneg.mpr (negativeNonpos _ hn))
  have mass : ∑ a ∈ choices, weight a = 1 := by
    rw [show choices = pos ×ˢ neg from rfl, Finset.sum_product]
    simp_rw [weight, ← Finset.mul_sum, show ∑ n ∈ neg, -row n = 1 from negativeMass, mul_one]
    exact positiveMass
  have pointsInHull (a : Player × Player) (ha : a ∈ choices) :
      point a ∈ convexHull ℝ (rowVertexSet pattern pivot i) := by
    obtain ⟨hp, hn⟩ := Finset.mem_product.mp ha
    apply subset_convexHull ℝ _
    refine ⟨coordinate a.1 - coordinate a.2, ?_, rfl⟩
    have positiveMember : a.1 ∈ positiveColumns pattern i := by
      simpa [pos, positiveSet] using hp
    have negativeMember : a.2 ∈ negativeColumns pattern i := by
      simpa [neg, negativeSet] using hn
    simp only [Set.mem_ofPred_eq, rowVertices, beq_eq_false_iff_ne.mpr notPivot,
      Bool.false_eq_true, ite_false]
    change (fun k => coordinate a.1 k - coordinate a.2 k) ∈
      (positiveColumns pattern i).flatMap (fun p =>
        (negativeColumns pattern i).map (fun n => fun k => coordinate p k - coordinate n k))
    exact List.mem_flatMap.mpr ⟨a.1, positiveMember,
      List.mem_map.mpr ⟨a.2, negativeMember, rfl⟩⟩
  have average := (convex_convexHull ℝ (rowVertexSet pattern pivot i)).sum_mem
    weightsNonneg mass pointsInHull
  suffices equal : ∑ a ∈ choices, weight a • point a = row by rwa [equal] at average
  funext k
  let e (j : Player) : ℝ := if k = j then 1 else 0
  have pointValue (p n : Player) : point (p, n) k = e p - e n := by
    simp [point, realRow_sub, realRow_coordinate, FinFourPositiveAxisDegree.axis,
      Pi.single_apply, e]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [show choices = pos ×ˢ neg from rfl, Finset.sum_product]
  simp only [weight, pointValue]
  have factor :
      ∑ p ∈ pos, ∑ n ∈ neg, row p * (-row n) * (e p - e n) =
        (∑ p ∈ pos, row p * e p * (∑ n ∈ neg, -row n)) -
          ∑ p ∈ pos, row p * (∑ n ∈ neg, -row n * e n) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro p _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      ring
    · apply Finset.sum_congr rfl
      intro p _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      ring
  rw [factor, show ∑ n ∈ neg, -row n = 1 from negativeMass]
  simp only [mul_one]
  rw [← Finset.sum_mul, show ∑ p ∈ pos, row p = 1 from positiveMass, one_mul]
  have sumPos : ∑ p ∈ pos, row p * e p = if k ∈ pos then row k else 0 := by
    simp [e, mul_ite]
  have sumNeg : ∑ n ∈ neg, -row n * e n = if k ∈ neg then -row k else 0 := by
    simp [e, mul_ite]
  rw [sumPos, sumNeg]
  by_cases hp : k ∈ pos
  · have hn : k ∉ neg := by
      intro hn
      have posSign := (mem_positiveSet pattern i k).mp hp
      have negSign := (mem_negativeSet pattern i k).mp hn
      simp [positive, negative] at posSign negSign
      exact (by simp [posSign.2] at negSign)
    simp [hp, hn]
  · by_cases hn : k ∈ neg
    · simp [hp, hn]
    · simp [hp, hn, zeroOutside k hp hn]

private def correctedDet (pattern : StrictSignPattern) (pivot i j : Player)
    (M : Matrix Player Player ℝ) : ℝ :=
  M.det + (sign pattern pivot i : ℝ) * (M i j * M j pivot) +
    (sign pattern pivot j : ℝ) * (M j i * M i pivot)

private theorem correctedDet_affineInRows (pattern : StrictSignPattern) (pivot : Player)
    {i j : Player} (different : i ≠ j) : AffineInRows (correctedDet pattern pivot i j) := by
  intro M row u v a b total
  have hb : b = 1 - a := by linarith
  unfold correctedDet
  rw [det_affineInRows M row u v a b total]
  rw [hb]
  by_cases rowi : row = i
  · subst row
    simp [Matrix.updateRow_apply, different.symm, Pi.smul_apply, Pi.add_apply]
    ring
  · by_cases rowj : row = j
    · subst row
      simp [Matrix.updateRow_apply, different, Pi.smul_apply, Pi.add_apply]
      ring
    · simp [Matrix.updateRow_apply, Ne.symm rowi, Ne.symm rowj]
      ring

private theorem correctedDet_toMatrix (pattern : StrictSignPattern) (pivot i j : Player)
    (v : Vertex) : correctedDet pattern pivot i j v.toMatrix =
      ((v.determinant + degreeCorrection pattern pivot i j v : ℤ) : ℝ) := by
  unfold correctedDet degreeCorrection
  rw [v.det_toMatrix]
  push_cast
  simp only [Vertex.toMatrix, realRow, add_assoc]

private theorem relevant_distinct (pattern : StrictSignPattern) (pivot i j : Player)
    (relevant : relevantTriple pattern pivot i j = true) :
    i ≠ pivot ∧ j ≠ pivot ∧ i ≠ j := by
  simp only [relevantTriple, Bool.and_eq_true_iff, decide_eq_true_eq, bne_iff_ne,
    beq_iff_eq] at relevant
  obtain ⟨⟨⟨⟨⟨lt, hi⟩, hj⟩, _⟩, _⟩, _⟩ := relevant
  exact ⟨hi, hj, ne_of_lt lt⟩

private theorem sum_only_positive_and_other_pos (pattern : StrictSignPattern) (pivot : Player)
    (M : Matrix Player Player ℝ)
    (diagonal : ∀ i, M i i = 0)
    (signs : ∀ i j, i ≠ j → if pattern i j then 0 < M i j else M i j < 0)
    (rowSums : M.mulVec (1 : Player → ℝ) = FinFourPositiveAxisDegree.axis pivot)
    {p n : Player} (different : p ≠ n)
    (positive : positive pattern pivot p = true)
    (onePositive : (positiveColumns pattern pivot).length = 1) :
    0 < M pivot p + M pivot n := by
  obtain ⟨only, ls⟩ := List.length_eq_one_iff.mp onePositive
  have mem : p ∈ positiveColumns pattern pivot := by
    simp [positiveColumns, mem_players p, positive]
  have pOnly : p = only := List.mem_singleton.mp (ls ▸ mem)
  have othersNonpos (j : Player) (hne : j ≠ p) : M pivot j ≤ 0 := by
    by_cases self : j = pivot
    · subst j
      rw [diagonal]
    · by_cases positiveBit : pattern pivot j = true
      · have member : j ∈ positiveColumns pattern pivot := by
          simp [positiveColumns, mem_players j, FinFourSingletonSignCensus.positive,
            Ne.symm self, positiveBit]
        have equal : j = only := List.mem_singleton.mp (ls ▸ member)
        exact False.elim (hne (equal.trans pOnly.symm))
      · exact (by simpa [positiveBit] using (signs pivot j (Ne.symm self)) :
          M pivot j < 0).le
  have total : ∑ j, M pivot j = 1 := by
    have equation := congrFun rowSums pivot
    simpa [Matrix.mulVec, dotProduct, FinFourPositiveAxisDegree.axis] using equation
  have sumSplit : (∑ j ∈ (Finset.univ.erase p).erase n, M pivot j) +
      M pivot n + M pivot p = 1 := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨different.symm, Finset.mem_univ n⟩),
      Finset.sum_erase_add _ _ (Finset.mem_univ p)]
    exact total
  have residualNonpos : ∑ j ∈ (Finset.univ.erase p).erase n, M pivot j ≤ 0 :=
    Finset.sum_nonpos fun j hj =>
      othersNonpos j (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
  linarith

private theorem difference_pos_of_mixed_signed_pair
    {u v a b : ℝ} (vnegative : v < 0) (sumPositive : 0 < u + v) (aNegative : a < 0)
    (combinedPositive : 0 < u * a + v * b) : 0 < a - b := by
  by_contra notPositive
  have order : a ≤ b := by linarith
  have scaled : v * b ≤ v * a := mul_le_mul_of_nonpos_left order vnegative.le
  have negative : (u + v) * a < 0 := mul_neg_of_pos_of_neg sumPositive aNegative
  rw [add_mul] at negative
  linarith

private theorem pivot_real_positive (pattern : StrictSignPattern) {pivot i : Player}
    (M : Matrix Player Player ℝ)
    (signs : ∀ i j, i ≠ j → if pattern i j then 0 < M i j else M i j < 0)
    (positive : positive pattern pivot i = true) : 0 < M pivot i := by
  have data : pivot ≠ i ∧ pattern pivot i = true := by
    simpa [FinFourSingletonSignCensus.positive] using positive
  simpa [data.2] using signs pivot i data.1

private theorem pivot_real_negative (pattern : StrictSignPattern) {pivot i : Player}
    (M : Matrix Player Player ℝ)
    (signs : ∀ i j, i ≠ j → if pattern i j then 0 < M i j else M i j < 0)
    (different : pivot ≠ i) (negative : positive pattern pivot i = false) : M pivot i < 0 := by
  have bit : pattern pivot i = false := by
    simpa [FinFourSingletonSignCensus.positive, different] using negative
  simpa [bit] using signs pivot i different

private theorem hubSign_eq_of_positiveBit (pattern : StrictSignPattern) {pivot i : Player}
    (different : pivot ≠ i) : (sign pattern pivot i : ℝ) =
      if positive pattern pivot i then 1 else -1 := by
  simp [sign, positive, different]

private theorem vertexHull_of_balanced (pattern : StrictSignPattern) (pivot donor : Player)
    (M : Matrix Player Player ℝ)
    (diagonal : ∀ i, M i i = 0)
    (signs : ∀ i j, i ≠ j → if pattern i j then 0 < M i j else M i j < 0)
    (isDonor : (positiveColumns pattern pivot).head? = some donor)
    (positiveMass : ∀ i, i ≠ pivot → ∑ j ∈ positiveSet pattern i, M i j = 1)
    (negativeMass : ∀ i, i ≠ pivot → ∑ j ∈ negativeSet pattern i, -M i j = 1) :
    ∀ i, (M.updateRow pivot (FinFourPositiveAxisDegree.axis donor)) i ∈
      convexHull ℝ (rowVertexSet pattern pivot i) := by
  intro i
  by_cases self : i = pivot
  · subst i
    rw [Matrix.updateRow_self, ← realRow_coordinate]
    apply subset_convexHull ℝ _
    exact ⟨coordinate donor, by simp [rowVertices, isDonor], rfl⟩
  · rw [Matrix.updateRow_ne self]
    refine mem_rowVertexSet_of_balanced_row pattern self (M i) ?_ ?_
      (positiveMass i self) (negativeMass i self) ?_
    · intro p hp
      exact (pivot_real_positive pattern M signs ((mem_positiveSet pattern i p).mp hp)).le
    · intro n hn
      have test := (mem_negativeSet pattern i n).mp hn
      have data : i ≠ n ∧ pattern i n = false := by simpa [negative] using test
      exact (by simpa [data.2] using signs i n data.1 : M i n < 0).le
    · intro j notPos notNeg
      by_cases equal : j = i
      · subst j
        exact diagonal i
      · cases bit : pattern i j
        · exact False.elim (notNeg ((mem_negativeSet pattern i j).mpr (by
            simp [negative, Ne.symm equal, bit])))
        · exact False.elim (notPos ((mem_positiveSet pattern i j).mpr (by
            simp [positive, Ne.symm equal, bit])))

private theorem degreeScreen_of_balanced_real_matrix
    (pattern : StrictSignPattern) (pivot : Player) (M : Matrix Player Player ℝ)
    (diagonal : ∀ i, M i i = 0)
    (signs : ∀ i j, i ≠ j → if pattern i j then 0 < M i j else M i j < 0)
    (hasDonor : (positiveColumns pattern pivot).head?.isSome = true)
    (rowSums : M.mulVec (1 : Player → ℝ) = FinFourPositiveAxisDegree.axis pivot)
    (detPositive : 0 < M.det)
    (positiveMass : ∀ i, i ≠ pivot → ∑ j ∈ positiveSet pattern i, M i j = 1)
    (negativeMass : ∀ i, i ≠ pivot → ∑ j ∈ negativeSet pattern i, -M i j = 1)
    (triple : ∀ i j, relevantTriple pattern pivot i j = true →
      M i j * M j pivot < 0 ∧ M j i * M i pivot < 0 ∧
      0 < M pivot i * (M i j * M j pivot) + M pivot j * (M j i * M i pivot)) :
    degreeScreen pattern = true := by
  obtain ⟨donor, isDonor⟩ := Option.isSome_iff_exists.mp hasDonor
  let balanced := M.updateRow pivot (FinFourPositiveAxisDegree.axis donor)
  have hull := vertexHull_of_balanced pattern pivot donor M diagonal signs isDonor
    positiveMass negativeMass
  have sameDet : balanced.det = M.det :=
    FinFourPositiveAxisDegree.det_update_pivot_row_axis M pivot donor rowSums
  have balancedPos : 0 < balanced.det := sameDet.symm ▸ detPositive
  apply List.any_eq_true.mpr
  refine ⟨pivot, mem_players pivot, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
  · obtain ⟨v, hv, hpos⟩ := exists_axis_vertex_positive pattern pivot _ det_affineInRows
      balanced hull balancedPos
    rw [v.det_toMatrix] at hpos
    exact List.any_eq_true.mpr ⟨v, hv, decide_eq_true (by exact_mod_cast hpos)⟩
  · apply List.all_eq_true.mpr
    intro i _
    apply List.all_eq_true.mpr
    intro j _
    by_cases relevant : relevantTriple pattern pivot i j = true
    · obtain ⟨hi, hj, hij⟩ := relevant_distinct pattern pivot i j relevant
      obtain ⟨negativeA, negativeB, positiveTotal⟩ := triple i j relevant
      have notBoth : (positive pattern pivot i && positive pattern pivot j) = false := by
        apply Bool.eq_false_iff.mpr
        intro both
        obtain ⟨pi, pj⟩ := Bool.and_eq_true_iff.mp both
        have hpi := pivot_real_positive pattern M signs pi
        have hpj := pivot_real_positive pattern M signs pj
        linarith [mul_neg_of_pos_of_neg hpi negativeA, mul_neg_of_pos_of_neg hpj negativeB]
      simp only [tripleScreen, relevant, Bool.not_true, Bool.false_or, notBoth, Bool.not_false,
        Bool.true_and]
      split
      next guard =>
        obtain ⟨onePositive, distinctBits⟩ := Bool.and_eq_true_iff.mp guard
        have count : (positiveColumns pattern pivot).length = 1 := beq_iff_eq.mp onePositive
        have pi_ne_pj := bne_iff_ne.mp distinctBits
        have correctionPositive :
            0 < (sign pattern pivot i : ℝ) * (M i j * M j pivot) +
              (sign pattern pivot j : ℝ) * (M j i * M i pivot) := by
          rw [hubSign_eq_of_positiveBit pattern hi.symm,
            hubSign_eq_of_positiveBit pattern hj.symm]
          cases pi : positive pattern pivot i <;> cases pj : positive pattern pivot j
          · exact False.elim (pi_ne_pj (pi.trans pj.symm))
          · have rowPos := sum_only_positive_and_other_pos pattern pivot M diagonal signs
              rowSums hij.symm pj count
            have vneg := pivot_real_negative pattern M signs hi.symm pi
            have diff := difference_pos_of_mixed_signed_pair vneg rowPos negativeB (by
              simpa only [add_comm] using positiveTotal)
            simp only [Bool.false_eq_true, ite_true, ite_false]
            linarith
          · have rowPos := sum_only_positive_and_other_pos pattern pivot M diagonal signs
              rowSums hij pi count
            have vneg := pivot_real_negative pattern M signs hj.symm pj
            have diff := difference_pos_of_mixed_signed_pair vneg rowPos negativeA positiveTotal
            simp only [Bool.false_eq_true, ite_true, ite_false]
            linarith
          · exact False.elim (pi_ne_pj (pi.trans pj.symm))
        have objectivePositive : 0 < correctedDet pattern pivot i j balanced := by
          simp only [correctedDet, balanced, Matrix.updateRow_ne hi, Matrix.updateRow_ne hj]
          linarith
        obtain ⟨v, hv, hpos⟩ :=
          exists_axis_vertex_positive pattern pivot _ (correctedDet_affineInRows pattern pivot hij)
            balanced hull objectivePositive
        rw [correctedDet_toMatrix] at hpos
        exact List.any_eq_true.mpr ⟨v, hv, decide_eq_true (by exact_mod_cast hpos)⟩
      next _ => rfl
    · simp [tripleScreen, relevant]

/-- The positive entries of a real comparison matrix, keeping its labeling. -/
def realSingletonSigns (M : Matrix Player Player ℝ) : StrictSignPattern :=
  fun i j => decide (0 < M i j)

private theorem relevant_booleanSigns (pattern : StrictSignPattern) (pivot i j : Player)
    (relevant : relevantTriple pattern pivot i j = true) :
    pattern j i = pattern i j ∧
      pattern i pivot = !pattern i j ∧ pattern j pivot = !pattern i j := by
  obtain ⟨hi, hj, hij⟩ := relevant_distinct pattern pivot i j relevant
  simp only [relevantTriple, Bool.and_eq_true_iff, decide_eq_true_eq, bne_iff_ne,
    beq_iff_eq] at relevant
  obtain ⟨⟨⟨_, mirrored⟩, reversedI⟩, reversedJ⟩ := relevant
  let signed := fun b : Bool => if b then (1 : ℤ) else -1
  have flags (a b c d : Bool) (s1 : signed a = signed b)
      (s2 : signed a = -signed c) (s3 : signed a = -signed d) :
      b = a ∧ c = !a ∧ d = !a := by
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all [signed]
  exact flags _ _ _ _
    (by simpa [signed, sign, hij, hij.symm] using mirrored)
    (by simpa [signed, sign, hij, hi] using reversedI)
    (by simpa [signed, sign, hij, hj] using reversedJ)

private theorem products_of_relevant_signs (pattern : StrictSignPattern) (pivot i j : Player)
    (M : Matrix Player Player ℝ)
    (signs : ∀ h k, h ≠ k → if pattern h k then 0 < M h k else M h k < 0)
    (relevant : relevantTriple pattern pivot i j = true) :
    0 < M i j * M j i ∧ M i j * M j pivot < 0 ∧ M j i * M i pivot < 0 := by
  obtain ⟨hi, hj, hij⟩ := relevant_distinct pattern pivot i j relevant
  obtain ⟨mirrored, reversedI, reversedJ⟩ := relevant_booleanSigns pattern pivot i j relevant
  cases b : pattern i j
  · have first : M i j < 0 := by simpa [b] using signs i j hij
    have second : M j i < 0 := by simpa [mirrored, b] using signs j i hij.symm
    have firstAxis : 0 < M i pivot := by simpa [reversedI, b] using signs i pivot hi
    have secondAxis : 0 < M j pivot := by simpa [reversedJ, b] using signs j pivot hj
    exact ⟨mul_pos_of_neg_of_neg first second, mul_neg_of_neg_of_pos first secondAxis,
      mul_neg_of_neg_of_pos second firstAxis⟩
  · have first : 0 < M i j := by simpa [b] using signs i j hij
    have second : 0 < M j i := by simpa [mirrored, b] using signs j i hij.symm
    have firstAxis : M i pivot < 0 := by simpa [reversedI, b] using signs i pivot hi
    have secondAxis : M j pivot < 0 := by simpa [reversedJ, b] using signs j pivot hj
    exact ⟨mul_pos first second, mul_neg_of_pos_of_neg first secondAxis,
      mul_neg_of_pos_of_neg second firstAxis⟩

private theorem sum_positiveSet_add_sum_negativeSet (pattern : StrictSignPattern)
    (M : Matrix Player Player ℝ) (i : Player) (diagonal : M i i = 0) :
    (∑ j ∈ positiveSet pattern i, M i j) + (∑ j ∈ negativeSet pattern i, M i j) =
      ∑ j, M i j := by
  have disjoint : Disjoint (positiveSet pattern i) (negativeSet pattern i) := by
    apply Finset.disjoint_left.mpr
    intro j hp hn
    rw [mem_positiveSet, positive] at hp
    rw [mem_negativeSet, negative] at hn
    simp_all
  have union : positiveSet pattern i ∪ negativeSet pattern i = Finset.univ.erase i := by
    ext j
    rw [Finset.mem_union, mem_positiveSet, mem_negativeSet]
    by_cases same : j = i
    · simp [same, positive, negative]
    · cases bit : pattern i j <;> simp [positive, negative, same, Ne.symm same, bit]
  rw [← Finset.sum_union disjoint, union]
  have split := Finset.sum_erase_add Finset.univ (M i) (Finset.mem_univ i)
  simp only [diagonal, add_zero] at split
  exact split

open Math.LinearProgramming FinFourPositiveAxisDegree in
/-- A full positive axis at a strict degree-one R0 matrix supplies the
finite determinant screen on its actual sign pattern. -/
theorem degreeScreen_of_positive_axis (M : Matrix Player Player ℝ)
    (diagonal : ∀ i, M i i = 0)
    (strict : ∀ i j, i ≠ j → M i j ≠ 0) (r0 : IsR0Matrix M)
    (degree : r0Degree M r0 = 1) (detPositive : 0 < M.det)
    (pivot : Player) (x : Player → ℝ) (xPositive : ∀ i, 0 < x i)
    (axisProduct : M.mulVec x = axis pivot)
    (rowScreen : rowColumnScreen (realSingletonSigns M) = true) :
    degreeScreen (realSingletonSigns M) = true := by
  let pattern := realSingletonSigns M
  let scaled := M * Matrix.diagonal x
  let mass i := ∑ j ∈ positiveSet pattern i, M i j * x j
  let scale i := if i = pivot then 1 else (mass i)⁻¹
  let balanced := Matrix.diagonal scale * scaled
  have rowHasPositive (i : Player) : ∃ j, positive pattern i j = true := by
    have screened := rowScreen
    rw [rowColumnScreen] at screened
    have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp screened).1 i (mem_players i)
    obtain ⟨j, _, member⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp row).1
    exact ⟨j, member⟩
  have massPositive (i : Player) : 0 < mass i := by
    have termPositive (j : Player) (hj : j ∈ positiveSet pattern i) : 0 < M i j * x j := by
      have entry := (mem_positiveSet pattern i j).mp hj
      simp only [positive, Bool.and_eq_true_iff, pattern, realSingletonSigns,
        decide_eq_true_eq] at entry
      exact mul_pos entry.2 (xPositive j)
    obtain ⟨j, hj⟩ := rowHasPositive i
    have mem := (mem_positiveSet pattern i j).mpr hj
    exact Finset.sum_pos' (fun k hk => (termPositive k hk).le)
      ⟨j, mem, termPositive j mem⟩
  have scalePositive (i : Player) : 0 < scale i := by
    unfold scale
    split
    · norm_num
    · exact inv_pos.mpr (massPositive i)
  have entry (i j : Player) : balanced i j = scale i * (M i j * x j) := by
    simp [balanced, scaled, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have diagBalanced (i : Player) : balanced i i = 0 := by
    rw [entry, diagonal, zero_mul, mul_zero]
  have originalSigns (i j : Player) (hij : i ≠ j) :
      if pattern i j then 0 < M i j else M i j < 0 := by
    by_cases above : 0 < M i j
    · simp [pattern, realSingletonSigns, above]
    · simpa [pattern, realSingletonSigns, above] using
        lt_of_le_of_ne (le_of_not_gt above) (strict i j hij)
  have balancedSigns (i j : Player) (hij : i ≠ j) :
      if pattern i j then 0 < balanced i j else balanced i j < 0 := by
    have original := originalSigns i j hij
    rw [entry]
    by_cases above : pattern i j = true
    · have hp : 0 < M i j := by simpa [above] using original
      simpa [above] using mul_pos (scalePositive i) (mul_pos hp (xPositive j))
    · have hp : M i j < 0 := by simpa [above] using original
      simpa [above] using
        mul_neg_of_pos_of_neg (scalePositive i) (mul_neg_of_neg_of_pos hp (xPositive j))
  have balancedAxis : balanced.mulVec (1 : Player → ℝ) = axis pivot := by
    have scaledAxis : scaled.mulVec (1 : Player → ℝ) = axis pivot := by
      change (M * Matrix.diagonal x).mulVec 1 = _
      have ones : (Matrix.diagonal x).mulVec (1 : Player → ℝ) = x := by
        funext i
        simp [Matrix.mulVec_diagonal]
      rw [← Matrix.mulVec_mulVec, ones, axisProduct]
    change (Matrix.diagonal scale * scaled).mulVec 1 = _
    rw [← Matrix.mulVec_mulVec, scaledAxis]
    funext i
    rw [Matrix.mulVec_diagonal]
    by_cases same : i = pivot
    · simp [same, scale, axis]
    · simp [axis, same]
  have balancedDetPositive : 0 < balanced.det := by
    change 0 < (Matrix.diagonal scale * (M * Matrix.diagonal x)).det
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    exact mul_pos (Finset.prod_pos (fun i _ => scalePositive i))
      (mul_pos detPositive (Finset.prod_pos (fun i _ => xPositive i)))
  have positiveMass (i : Player) (hi : i ≠ pivot) :
      ∑ j ∈ positiveSet pattern i, balanced i j = 1 := by
    simp_rw [entry, ← Finset.mul_sum]
    change scale i * mass i = 1
    simp [scale, hi, (massPositive i).ne']
  have negativeMass (i : Player) (hi : i ≠ pivot) :
      ∑ j ∈ negativeSet pattern i, -balanced i j = 1 := by
    have zero : ∑ j, balanced i j = 0 := by
      have component := congrFun balancedAxis i
      simpa [Matrix.mulVec, dotProduct, axis, hi] using component
    have split := sum_positiveSet_add_sum_negativeSet pattern balanced i (diagBalanced i)
    rw [positiveMass i hi, zero] at split
    rw [Finset.sum_neg_distrib]
    linarith
  have donor : (positiveColumns pattern pivot).head?.isSome = true := by
    obtain ⟨j, hj⟩ := rowHasPositive pivot
    have member : j ∈ positiveColumns pattern pivot := by
      simp [positiveColumns, mem_players j, hj]
    cases hlist : positiveColumns pattern pivot with
    | nil => simp [hlist] at member
    | cons k ks => simp
  apply degreeScreen_of_balanced_real_matrix pattern pivot balanced diagBalanced
    balancedSigns donor balancedAxis balancedDetPositive positiveMass negativeMass
  intro i j relevant
  obtain ⟨_, negA, negB⟩ := products_of_relevant_signs pattern pivot i j balanced
    balancedSigns relevant
  refine ⟨negA, negB, ?_⟩
  obtain ⟨hi, hj, hij⟩ := relevant_distinct pattern pivot i j relevant
  obtain ⟨recip, oppositeA, oppositeB⟩ := products_of_relevant_signs pattern pivot i j M
    originalSigns relevant
  let chosen : Finset Player := {pivot, i, j}
  have chosenCard : chosen.card = 3 := by simp [chosen, hi.symm, hj.symm, hij]
  have complement : chosenᶜ.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_compl, chosenCard, Fintype.card_fin]
    decide)
  obtain ⟨omitted, outside⟩ := complement
  have neAll : omitted ≠ pivot ∧ omitted ≠ i ∧ omitted ≠ j := by
    simpa [chosen] using outside
  let p' : {k : Player // k ≠ omitted} := ⟨pivot, neAll.1.symm⟩
  let i' : {k : Player // k ≠ omitted} := ⟨i, neAll.2.1.symm⟩
  let j' : {k : Player // k ≠ omitted} := ⟨j, neAll.2.2.symm⟩
  have p'_i' : p' ≠ i' := fun h => hi.symm (congrArg Subtype.val h)
  have p'_j' : p' ≠ j' := fun h => hj.symm (congrArg Subtype.val h)
  have i'_j' : i' ≠ j' := fun h => hij (congrArg Subtype.val h)
  have minor := principalTriple_det_pos_of_relevant_signs M diagonal strict r0 degree
    detPositive p' i' j' p'_i' p'_j' i'_j' xPositive axisProduct recip oppositeA oppositeB
  have originalPositive : 0 < M pivot i * (M i j * M j pivot) +
      M pivot j * (M j i * M i pivot) := by
    rw [principalTriple_det_eq_cyclic_sum M diagonal p' i' j' p'_i' p'_j' i'_j'] at minor
    simpa only [mul_assoc] using minor
  have factor : balanced pivot i * (balanced i j * balanced j pivot) +
      balanced pivot j * (balanced j i * balanced i pivot) =
      (scale pivot * scale i * scale j * x pivot * x i * x j) *
        (M pivot i * (M i j * M j pivot) + M pivot j * (M j i * M i pivot)) := by
    simp only [entry]
    ring
  rw [factor]
  have posScale := mul_pos (mul_pos (scalePositive pivot) (scalePositive i)) (scalePositive j)
  exact mul_pos (mul_pos (mul_pos (mul_pos posScale (xPositive pivot)) (xPositive i))
    (xPositive j)) originalPositive

end GameTheory.FinFourSingletonSignCensus
