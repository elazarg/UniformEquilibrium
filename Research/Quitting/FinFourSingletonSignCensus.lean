/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# Finite screening of strict four-player singleton signs

The input is the sign of the twelve strict, off-diagonal singleton comparisons.
The arithmetic screens use integer vertices of the balanced row polytopes.
The final excluded orbit has a separate continuous singleton path argument.
-/

namespace GameTheory.FinFourSingletonSignCensus

abbrev Player := Fin 4

/-- The off-diagonal sign is positive exactly where this function is true. -/
abbrev StrictSignPattern := Player → Player → Bool

def players : List Player := [0, 1, 2, 3]

private structure Order where
  first : Player
  second : Player
  third : Player
  fourth : Player

private def playerOrders : List Order := [
  ⟨0, 1, 2, 3⟩, ⟨0, 1, 3, 2⟩, ⟨0, 2, 1, 3⟩, ⟨0, 2, 3, 1⟩, ⟨0, 3, 1, 2⟩, ⟨0, 3, 2, 1⟩,
  ⟨1, 0, 2, 3⟩, ⟨1, 0, 3, 2⟩, ⟨1, 2, 0, 3⟩, ⟨1, 2, 3, 0⟩, ⟨1, 3, 0, 2⟩, ⟨1, 3, 2, 0⟩,
  ⟨2, 0, 1, 3⟩, ⟨2, 0, 3, 1⟩, ⟨2, 1, 0, 3⟩, ⟨2, 1, 3, 0⟩, ⟨2, 3, 0, 1⟩, ⟨2, 3, 1, 0⟩,
  ⟨3, 0, 1, 2⟩, ⟨3, 0, 2, 1⟩, ⟨3, 1, 0, 2⟩, ⟨3, 1, 2, 0⟩, ⟨3, 2, 0, 1⟩, ⟨3, 2, 1, 0⟩]

def positive (pattern : StrictSignPattern) (i j : Player) : Bool :=
  i != j && pattern i j

def negative (pattern : StrictSignPattern) (i j : Player) : Bool :=
  i != j && !pattern i j

def positiveColumns (pattern : StrictSignPattern) (i : Player) : List Player :=
  players.filter (positive pattern i)

def negativeColumns (pattern : StrictSignPattern) (i : Player) : List Player :=
  players.filter (negative pattern i)

private def oppositeEdge (pattern : StrictSignPattern) (i j : Player) : Bool :=
  positive pattern i j && negative pattern j i

private def negativePair (pattern : StrictSignPattern) (i j : Player) : Bool :=
  negative pattern i j && negative pattern j i

private def excludedCycle (pattern : StrictSignPattern) (order : Order) : Bool :=
  oppositeEdge pattern order.first order.second &&
  oppositeEdge pattern order.second order.third &&
  oppositeEdge pattern order.third order.fourth &&
  oppositeEdge pattern order.fourth order.first &&
  negativePair pattern order.first order.third &&
  (positive pattern order.second order.fourth || positive pattern order.fourth order.second)

/-- Exclude an opposite-edge cycle with a reciprocally negative chord
and a positive comparison on the other chord. -/
def excludesNegativeChordCycle (pattern : StrictSignPattern) : Bool :=
  !(playerOrders.any (excludedCycle pattern))

/-- Both strict signs in each row and a negative entry in every column. -/
def rowColumnScreen (pattern : StrictSignPattern) : Bool :=
  players.all (fun i => players.any (positive pattern i) && players.any (negative pattern i)) &&
  players.all (fun j => players.any (fun i => negative pattern i j))

private def pairCycleScreen (pattern : StrictSignPattern) : Bool :=
  players.any (fun i => players.any (negativePair pattern i)) &&
  excludesNegativeChordCycle pattern

/-- Both signs in every row, a negative entry in every column, and the pair
and cycle conditions of the first screen. -/
def initialScreen (pattern : StrictSignPattern) : Bool :=
  rowColumnScreen pattern && pairCycleScreen pattern

theorem mem_players (i : Player) : i ∈ players := by
  fin_cases i <;> decide

/-- Construct the row and column screen from sign witnesses on the labeled matrix. -/
theorem rowColumnScreen_of_witnesses (pattern : StrictSignPattern)
    (rowPositive : ∀ i, ∃ j, i ≠ j ∧ pattern i j = true)
    (rowNegative : ∀ i, ∃ j, i ≠ j ∧ pattern i j = false)
    (columnNegative : ∀ j, ∃ i, i ≠ j ∧ pattern i j = false) :
    rowColumnScreen pattern = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro i _
    obtain ⟨j, hij, hj⟩ := rowPositive i
    obtain ⟨k, hik, hk⟩ := rowNegative i
    exact Bool.and_eq_true_iff.mpr
      ⟨List.any_eq_true.mpr ⟨j, mem_players j, by simp [positive, hij, hj]⟩,
       List.any_eq_true.mpr ⟨k, mem_players k, by simp [negative, hik, hk]⟩⟩
  · apply List.all_eq_true.mpr
    intro j _
    obtain ⟨i, hij, hi⟩ := columnNegative j
    exact List.any_eq_true.mpr ⟨i, mem_players i, by simp [negative, hij, hi]⟩

/-- Add the pair and cycle tests to the row and column screen. -/
theorem initialScreen_of_rowColumnScreen (pattern : StrictSignPattern)
    (rowColumn : rowColumnScreen pattern = true)
    (reciprocalNegative : ∃ i j, i ≠ j ∧ pattern i j = false ∧ pattern j i = false)
    (cycle : excludesNegativeChordCycle pattern = true) :
    initialScreen pattern = true := by
  have hn : players.any (fun i => players.any (negativePair pattern i)) = true := by
    obtain ⟨i, j, hij, hpij, hpji⟩ := reciprocalNegative
    exact List.any_eq_true.mpr ⟨i, mem_players i, List.any_eq_true.mpr
      ⟨j, mem_players j, by simp [negativePair, negative, hij, Ne.symm hij, hpij, hpji]⟩⟩
  simp [initialScreen, pairCycleScreen, rowColumn, hn, cycle]

abbrev IntRow := Player → ℤ

def coordinate (j : Player) : IntRow :=
  fun k => if k == j then 1 else 0

def rowVertices (pattern : StrictSignPattern) (pivot i : Player) : List IntRow :=
  let pos := positiveColumns pattern i
  if i == pivot then
    pos.head?.toList.map coordinate
  else
    pos.flatMap fun p =>
      (negativeColumns pattern i).map fun n => fun k => coordinate p k - coordinate n k

structure Vertex where
  row0 : IntRow
  row1 : IntRow
  row2 : IntRow
  row3 : IntRow

def Vertex.entry (vertex : Vertex) (i : Player) : IntRow :=
  if i == 0 then vertex.row0
  else if i == 1 then vertex.row1
  else if i == 2 then vertex.row2
  else vertex.row3

def axisVertices (pattern : StrictSignPattern) (pivot : Player) : List Vertex := do
  let row0 ← rowVertices pattern pivot 0
  let row1 ← rowVertices pattern pivot 1
  let row2 ← rowVertices pattern pivot 2
  let row3 ← rowVertices pattern pivot 3
  pure ⟨row0, row1, row2, row3⟩

def twoMinor (r s : IntRow) (i j : Player) : ℤ :=
  r i * s j - r j * s i

/-- Laplace expansion along the first two rows. -/
def Vertex.determinant (vertex : Vertex) : ℤ :=
  let upper := twoMinor vertex.row0 vertex.row1
  let lower := twoMinor vertex.row2 vertex.row3
  upper 0 1 * lower 2 3 - upper 0 2 * lower 1 3 + upper 0 3 * lower 1 2 +
  upper 1 2 * lower 0 3 - upper 1 3 * lower 0 2 + upper 2 3 * lower 0 1

/-- Some balanced axis vertex has positive determinant. -/
def axisScreen (pattern : StrictSignPattern) : Bool :=
  players.any fun pivot => (axisVertices pattern pivot).any fun vertex =>
    0 < vertex.determinant

def sign (pattern : StrictSignPattern) (i j : Player) : ℤ :=
  if i == j then 0 else if pattern i j then 1 else -1

def relevantTriple (pattern : StrictSignPattern) (pivot i j : Player) : Bool :=
  i < j && i != pivot && j != pivot &&
  (sign pattern i j == sign pattern j i) &&
  (sign pattern i j == -sign pattern i pivot) &&
  (sign pattern i j == -sign pattern j pivot)

/-- The correction uses the signed products. On a relevant triple each
product is nonpositive on the row vertices. -/
def degreeCorrection (pattern : StrictSignPattern) (pivot i j : Player)
    (vertex : Vertex) : ℤ :=
  sign pattern pivot i * (vertex.entry i j * vertex.entry j pivot) +
    sign pattern pivot j * (vertex.entry j i * vertex.entry i pivot)

def tripleScreen (pattern : StrictSignPattern) (pivot i j : Player)
    (vertices : List Vertex) : Bool :=
  !relevantTriple pattern pivot i j ||
  (! (positive pattern pivot i && positive pattern pivot j) &&
    if (positiveColumns pattern pivot).length == 1 &&
        (positive pattern pivot i != positive pattern pivot j) then
      vertices.any fun vertex => 0 < vertex.determinant + degreeCorrection pattern pivot i j vertex
    else true)

/-- Some positive axis passes every necessary three-player determinant screen. -/
def degreeScreen (pattern : StrictSignPattern) : Bool :=
  players.any fun pivot =>
    let vertices := axisVertices pattern pivot
    vertices.any (fun vertex => 0 < vertex.determinant) &&
    players.all (fun i => players.all (fun j => tripleScreen pattern pivot i j vertices))

/-- Lexicographic order of four row masks agrees with numerical order of their packing. -/
def packRowMasks (a b c d : Nat) : Nat :=
  ((a * 16 + b) * 16 + c) * 16 + d

private def orderedRowMask (pattern : StrictSignPattern) (order : Order) (i : Player) : Nat :=
  (if positive pattern i order.first then 1 else 0) +
  (if positive pattern i order.second then 2 else 0) +
  (if positive pattern i order.third then 4 else 0) +
  (if positive pattern i order.fourth then 8 else 0)

private def orderedCode (pattern : StrictSignPattern) (order : Order) : Nat :=
  let row := orderedRowMask pattern order
  packRowMasks (row order.first) (row order.second) (row order.third) (row order.fourth)

/-- The least packed row-mask tuple among all simultaneous row and column permutations. -/
def canonicalCode (pattern : StrictSignPattern) : Nat :=
  playerOrders.foldl (fun least order => min least (orderedCode pattern order)) 65535

/-- The remaining triangle orbit after the degree screen. -/
def exceptionalCode : Nat := packRowMasks 2 5 8 3

private def Order.label (order : Order) : Player → Player :=
  ![order.first, order.second, order.third, order.fourth]

private theorem order_label_injective (order : Order) (horder : order ∈ playerOrders) :
    Function.Injective order.label := by
  have checked : playerOrders.all (fun order => players.all (fun i => players.all (fun j =>
      (order.label i != order.label j) || (i == j)))) = true := by decide
  have hok := List.all_eq_true.mp checked order horder
  intro i j heq
  have h := List.all_eq_true.mp (List.all_eq_true.mp hok i (mem_players i)) j (mem_players j)
  simpa [heq] using h

private noncomputable def Order.equiv (order : Order) (horder : order ∈ playerOrders) :
    Player ≃ Player :=
  Equiv.ofBijective order.label (Finite.injective_iff_bijective.mp
    (order_label_injective order horder))

private theorem foldl_min_attained {α : Type} (f : α → ℕ) (orders : List α) (start : ℕ) :
    orders.foldl (fun v a => min v (f a)) start = start ∨
      ∃ a ∈ orders, orders.foldl (fun v a => min v (f a)) start = f a := by
  induction orders generalizing start with
  | nil => exact Or.inl rfl
  | cons a orders ih =>
    rw [List.foldl_cons]
    rcases ih (min start (f a)) with h | ⟨b, hb, h⟩
    · by_cases hle : start ≤ f a
      · exact Or.inl (h.trans (min_eq_left hle))
      · exact Or.inr ⟨a, by simp, h.trans (min_eq_right (by omega))⟩
    · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, h⟩

private def rowBits (a b c d : Bool) : ℕ :=
  (if a then 1 else 0) + (if b then 2 else 0) +
    (if c then 4 else 0) + (if d then 8 else 0)

private theorem rowBits_lt (a b c d : Bool) : rowBits a b c d < 16 := by
  revert a b c d
  decide

private theorem rowBits_testBit (a b c d : Bool) (j : Player) :
    (rowBits a b c d).testBit j.val = (![a, b, c, d] : Player → Bool) j := by
  revert a b c d j
  decide

private theorem orderedRowMask_lt (pattern : StrictSignPattern) (order : Order) (i : Player) :
    orderedRowMask pattern order i < 16 := rowBits_lt _ _ _ _

private theorem orderedRowMask_bit (pattern : StrictSignPattern) (order : Order) (i j : Player) :
    (orderedRowMask pattern order i).testBit j.val = positive pattern i (order.label j) := by
  change (rowBits (positive pattern i order.first) (positive pattern i order.second)
    (positive pattern i order.third) (positive pattern i order.fourth)).testBit j.val = _
  rw [rowBits_testBit]
  fin_cases j <;> rfl

private theorem orderedRowMask_of_exceptional (pattern : StrictSignPattern) (order : Order)
    (hcode : orderedCode pattern order = exceptionalCode) (i : Player) :
    orderedRowMask pattern order (order.label i) = (![2, 5, 8, 3] : Player → ℕ) i := by
  have h0 := orderedRowMask_lt pattern order order.first
  have h1 := orderedRowMask_lt pattern order order.second
  have h2 := orderedRowMask_lt pattern order order.third
  have h3 := orderedRowMask_lt pattern order order.fourth
  dsimp only [orderedCode, exceptionalCode, packRowMasks] at hcode
  fin_cases i
  · change orderedRowMask pattern order order.first = 2
    omega
  · change orderedRowMask pattern order order.second = 5
    omega
  · change orderedRowMask pattern order order.third = 8
    omega
  · change orderedRowMask pattern order order.fourth = 3
    omega

private def triangleRelabel : Player → Player := ![0, 2, 3, 1]

private noncomputable def triangleRelabelEquiv : Player ≃ Player :=
  Equiv.ofBijective triangleRelabel (by
    have inj : ∀ i j, triangleRelabel i = triangleRelabel j → i = j := by decide
    exact Finite.injective_iff_bijective.mp (fun _ _ => inj _ _))

/-- Positive entries of the exceptional orbit in the labeling of its triangle exit. -/
def exceptionalTriangleSign (i j : Player) : Bool :=
  ((![8, 4, 9, 3] : Player → ℕ) i).testBit j.val

/-- The canonical exceptional code supplies a literal relabeling to the triangle exit. -/
theorem exists_equiv_exceptionalTriangleSign (pattern : StrictSignPattern)
    (hcode : canonicalCode pattern = exceptionalCode) :
    ∃ e : Player ≃ Player, ∀ i j, positive pattern (e i) (e j) = exceptionalTriangleSign i j := by
  obtain h | ⟨order, horder, hord⟩ := foldl_min_attained (orderedCode pattern) playerOrders 65535
  · change canonicalCode pattern = 65535 at h
    rw [hcode] at h
    exact False.elim ((by decide : exceptionalCode ≠ 65535) h)
  change canonicalCode pattern = orderedCode pattern order at hord
  have code : orderedCode pattern order = exceptionalCode := hord.symm.trans hcode
  have rows (i j : Player) : positive pattern (order.label i) (order.label j) =
      ((![2, 5, 8, 3] : Player → ℕ) i).testBit j.val := by
    rw [← orderedRowMask_bit, orderedRowMask_of_exceptional pattern order code]
  refine ⟨triangleRelabelEquiv.trans (order.equiv horder), fun i j => ?_⟩
  change positive pattern (order.label (triangleRelabel i))
    (order.label (triangleRelabel j)) = exceptionalTriangleSign i j
  rw [rows]
  revert i j
  decide

/-- Whether an actual permutation of the four labels yields the given row masks. -/
def hasOrderedRowCode (pattern : StrictSignPattern) (rows : Player → Fin 16) : Bool :=
  playerOrders.any fun order =>
    orderedCode pattern order == packRowMasks (rows 0) (rows 1) (rows 2) (rows 3)

/-- A successful order test yields a literal equivalence with the given row masks. -/
theorem exists_equiv_of_orderedRowCode (pattern : StrictSignPattern) (rows : Player → Fin 16)
    (h : hasOrderedRowCode pattern rows = true) :
    ∃ e : Player ≃ Player, ∀ i j, positive pattern (e i) (e j) = (rows i).val.testBit j.val := by
  obtain ⟨order, member, code⟩ := List.any_eq_true.mp h
  have equality := beq_iff_eq.mp code
  dsimp only [orderedCode, packRowMasks] at equality
  have h0 := orderedRowMask_lt pattern order order.first
  have h1 := orderedRowMask_lt pattern order order.second
  have h2 := orderedRowMask_lt pattern order order.third
  have h3 := orderedRowMask_lt pattern order order.fourth
  have g0 := (rows 0).isLt
  have g1 := (rows 1).isLt
  have g2 := (rows 2).isLt
  have g3 := (rows 3).isLt
  have mask (i : Player) : orderedRowMask pattern order (order.label i) = (rows i).val := by
    fin_cases i
    · change orderedRowMask pattern order order.first = (rows 0).val
      omega
    · change orderedRowMask pattern order order.second = (rows 1).val
      omega
    · change orderedRowMask pattern order order.third = (rows 2).val
      omega
    · change orderedRowMask pattern order order.fourth = (rows 3).val
      omega
  refine ⟨order.equiv member, fun i j => ?_⟩
  change positive pattern (order.label i) (order.label j) = _
  rw [← orderedRowMask_bit, mask]

private def reverseCycleLabels (secondChord : Bool) : Player → Player :=
  if secondChord then ![0, 3, 2, 1] else ![2, 1, 0, 3]

private noncomputable def reverseCycleEquiv (secondChord : Bool) : Player ≃ Player :=
  Equiv.ofBijective (reverseCycleLabels secondChord) (by
    have inj : ∀ (b : Bool) (i j : Player),
        reverseCycleLabels b i = reverseCycleLabels b j → i = j := by decide
    exact Finite.injective_iff_bijective.mp (fun _ _ => inj secondChord _ _))

/-- Failure of the chord screen supplies an actual chronological labeling,
with the positive chord entry oriented as row three, column one. -/
theorem exists_equiv_negativeChordCycle_of_screen_false (pattern : StrictSignPattern)
    (hfalse : excludesNegativeChordCycle pattern = false) :
    ∃ e : Player ≃ Player,
      (∀ i, negative pattern (e i) (e (i + 1)) = true) ∧
      (∀ i, positive pattern (e i) (e (i + 3)) = true) ∧
      negative pattern (e 0) (e 2) = true ∧ negative pattern (e 2) (e 0) = true ∧
      positive pattern (e 3) (e 1) = true := by
  have any : playerOrders.any (excludedCycle pattern) = true := by
    simpa [excludesNegativeChordCycle] using hfalse
  obtain ⟨order, horder, hcycle⟩ := List.any_eq_true.mp any
  simp only [excludedCycle, oppositeEdge, negativePair, Bool.and_eq_true_iff,
    Bool.or_eq_true_iff] at hcycle
  have chord : positive pattern order.second order.fourth = true ∨
      positive pattern order.fourth order.second = true := hcycle.2
  rcases chord with forward | reverse
  · let e := (reverseCycleEquiv true).trans (order.equiv horder)
    refine ⟨e, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> tauto
    · intro i
      fin_cases i <;> tauto
    · change negative pattern order.first order.third = true
      tauto
    · change negative pattern order.third order.first = true
      tauto
    · exact forward
  · let e := (reverseCycleEquiv false).trans (order.equiv horder)
    refine ⟨e, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> tauto
    · intro i
      fin_cases i <;> tauto
    · change negative pattern order.third order.first = true
      tauto
    · change negative pattern order.first order.third = true
      tauto
    · exact reverse

/-- The complete finite predicate for the 21 candidates, treating the triangle-orbit
exclusion as an explicit screen. -/
def survives (pattern : StrictSignPattern) : Bool :=
  initialScreen pattern && degreeScreen pattern && canonicalCode pattern != exceptionalCode

/-- Decode a packed twelve-bit pattern using three off-diagonal bits per row. -/
def patternOfCode (code : Nat) (i j : Player) : Bool :=
  if i == j then false
  else code.testBit (3 * (3 - i.val) + (if j < i then j.val else j.val - 1))

private def offDiagonalBits (pattern : StrictSignPattern) : List Bool :=
  [pattern 3 0, pattern 3 1, pattern 3 2,
    pattern 2 0, pattern 2 1, pattern 2 3,
    pattern 1 0, pattern 1 2, pattern 1 3,
    pattern 0 1, pattern 0 2, pattern 0 3]

/-- Encode the off-diagonal entries in the order used by `patternOfCode`. -/
def codeOfPattern (pattern : StrictSignPattern) : Nat :=
  (offDiagonalBits pattern).foldr Nat.bit 0

private theorem foldr_bit_lt (bits : List Bool) :
    bits.foldr Nat.bit 0 < 2 ^ bits.length := by
  induction bits with
  | nil => decide
  | cons b bs ih =>
    simpa only [List.foldr_cons, List.length_cons, Nat.bit_lt_two_pow_succ_iff] using ih

theorem codeOfPattern_lt (pattern : StrictSignPattern) : codeOfPattern pattern < 4096 := by
  have bound := foldr_bit_lt (offDiagonalBits pattern)
  have length : (offDiagonalBits pattern).length = 12 := rfl
  rw [length] at bound
  exact bound

private theorem testBit_foldr_bit (bits : List Bool) (i : Nat) :
    (bits.foldr Nat.bit 0).testBit i = bits.getD i false := by
  induction bits generalizing i with
  | nil => simp
  | cons b bs ih =>
    cases i with
    | zero => simp
    | succ i => simpa [Nat.testBit_bit_succ] using ih i

theorem patternOfCode_codeOfPattern (pattern : StrictSignPattern)
    (diagonal : ∀ i, pattern i i = false) :
    patternOfCode (codeOfPattern pattern) = pattern := by
  funext i j
  by_cases same : i = j
  · subst j
    simp [patternOfCode, diagonal]
  · fin_cases i <;> fin_cases j <;> try (exact (same rfl).elim)
    all_goals
      change (codeOfPattern pattern).testBit _ = _
      rw [codeOfPattern, testBit_foldr_bit]
      rfl

/-- The 21 proposed least packed row-mask tuples. -/
def strictClasses : List Nat := [
  packRowMasks 2 1 1 2, packRowMasks 2 1 1 4, packRowMasks 2 1 1 6,
  packRowMasks 2 1 8 4, packRowMasks 2 1 8 5, packRowMasks 2 1 9 6,
  packRowMasks 2 4 1 1, packRowMasks 2 4 1 3, packRowMasks 2 4 3 1,
  packRowMasks 2 4 3 4, packRowMasks 2 4 3 5, packRowMasks 2 4 9 2,
  packRowMasks 2 4 9 4, packRowMasks 2 4 9 5, packRowMasks 2 4 9 6,
  packRowMasks 2 5 3 4, packRowMasks 2 5 8 5, packRowMasks 2 5 8 6,
  packRowMasks 2 5 9 2, packRowMasks 2 5 9 6, packRowMasks 2 12 9 6]

/-- The canonical classes meeting the row and column sign requirements. -/
def rowColumnClasses : List Nat := [
  packRowMasks 2 1 1 2, packRowMasks 2 1 1 4, packRowMasks 2 1 1 6,
  packRowMasks 2 1 3 4, packRowMasks 2 1 8 4, packRowMasks 2 1 8 5,
  packRowMasks 2 1 9 6, packRowMasks 2 4 1 1, packRowMasks 2 4 1 3,
  packRowMasks 2 4 3 1, packRowMasks 2 4 3 4, packRowMasks 2 4 3 5,
  packRowMasks 2 4 8 1, packRowMasks 2 4 8 3, packRowMasks 2 4 8 5,
  packRowMasks 2 4 9 2, packRowMasks 2 4 9 3, packRowMasks 2 4 9 4,
  packRowMasks 2 4 9 5, packRowMasks 2 4 9 6, packRowMasks 2 4 10 4,
  packRowMasks 2 4 10 5, packRowMasks 2 5 2 5, packRowMasks 2 5 3 4,
  packRowMasks 2 5 8 3, packRowMasks 2 5 8 5, packRowMasks 2 5 8 6,
  packRowMasks 2 5 9 2, packRowMasks 2 5 9 6, packRowMasks 2 5 10 4,
  packRowMasks 2 5 10 5, packRowMasks 2 12 3 4, packRowMasks 2 12 3 5,
  packRowMasks 2 12 9 5, packRowMasks 2 12 9 6, packRowMasks 6 9 9 6,
  packRowMasks 6 9 10 5]

private def chunkCodes (block : Fin 64) : List Nat :=
  List.range' (block.val * 64) 64

private structure ClassifiedPattern where
  code : Nat
  canonical : Nat
  final : Bool

private def classifyPattern (code : Nat) : Option ClassifiedPattern :=
  let pattern := patternOfCode code
  if rowColumnScreen pattern then
    let canonical := canonicalCode pattern
    let final := pairCycleScreen pattern && degreeScreen pattern && canonical != exceptionalCode
    some ⟨code, canonical, final⟩
  else none

private theorem classifyPattern_of_rowColumn {code : Nat}
    (rows : rowColumnScreen (patternOfCode code) = true) :
    classifyPattern code =
      some ⟨code, canonicalCode (patternOfCode code), survives (patternOfCode code)⟩ := by
  simp [classifyPattern, survives, initialScreen, rows]

private def chunkClassified (block : Fin 64) : List ClassifiedPattern :=
  (chunkCodes block).filterMap classifyPattern

private def chunkClassCheck (block : Fin 64) : Bool :=
  (chunkClassified block).all fun item =>
    rowColumnClasses.contains item.canonical &&
    (!item.final || strictClasses.contains item.canonical)

private def chunkExpectedLengths : List (Nat × Nat) := [
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (19, 17), (27, 19), (19, 11), (27, 19), (19, 11), (27, 15), (0, 0),
  (0, 0), (27, 19), (18, 15), (12, 6), (36, 23), (27, 17), (18, 12), (0, 0),
  (0, 0), (19, 11), (12, 6), (7, 6), (27, 17), (19, 7), (12, 6), (0, 0),
  (0, 0), (27, 19), (36, 23), (27, 17), (18, 15), (12, 6), (18, 12), (0, 0),
  (0, 0), (19, 11), (27, 17), (19, 7), (12, 6), (7, 6), (12, 6), (0, 0),
  (0, 0), (27, 15), (18, 12), (12, 6), (18, 12), (12, 6), (9, 2), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

private def chunkExpectedLength (block : Fin 64) : Nat × Nat :=
  chunkExpectedLengths.getD block.val (0, 0)

private def chunkResult (block : Fin 64) : (Nat × Nat) × Bool :=
  (((chunkClassified block).length, ((chunkClassified block).filter (·.final)).length),
    chunkClassCheck block)

private abbrev ChunkChecked (block : Fin 64) : Prop :=
  chunkResult block = (chunkExpectedLength block, true)

private def blockAt (row col : Fin 8) : Fin 64 :=
  ⟨8 * row.val + col.val, by omega⟩

private theorem checkedChunkRow0 (col : Fin 8) : ChunkChecked (blockAt 0 col) := by
  fin_cases col <;> decide +kernel

private theorem checkedChunkRow1 (col : Fin 8) : ChunkChecked (blockAt 1 col) := by
  fin_cases col <;> decide +kernel

private theorem checkedChunkRow2 (col : Fin 8) : ChunkChecked (blockAt 2 col) := by
  fin_cases col <;> decide +kernel

private theorem checkedChunkRow3 (col : Fin 8) : ChunkChecked (blockAt 3 col) := by
  fin_cases col <;> decide +kernel

private theorem checkedChunkRow4 (col : Fin 8) : ChunkChecked (blockAt 4 col) := by
  fin_cases col <;> decide +kernel

private theorem checkedChunkRow5 (col : Fin 8) : ChunkChecked (blockAt 5 col) := by
  fin_cases col <;> decide +kernel

private theorem checkedChunkRow6 (col : Fin 8) : ChunkChecked (blockAt 6 col) := by
  fin_cases col <;> decide +kernel

private theorem checkedChunkRow7 (col : Fin 8) : ChunkChecked (blockAt 7 col) := by
  fin_cases col <;> decide +kernel

private theorem checkedChunkAt (row col : Fin 8) : ChunkChecked (blockAt row col) := by
  fin_cases row
  · exact checkedChunkRow0 col
  · exact checkedChunkRow1 col
  · exact checkedChunkRow2 col
  · exact checkedChunkRow3 col
  · exact checkedChunkRow4 col
  · exact checkedChunkRow5 col
  · exact checkedChunkRow6 col
  · exact checkedChunkRow7 col

private theorem checkedChunk (block : Fin 64) : ChunkChecked block := by
  let row : Fin 8 := ⟨block.val / 8, by omega⟩
  let col : Fin 8 := ⟨block.val % 8, by omega⟩
  have index : blockAt row col = block := by
    apply Fin.ext
    exact Nat.div_add_mod block.val 8
  rw [← index]
  exact checkedChunkAt row col

/-- The labeled strict patterns satisfying the row and column requirements. -/
def rowColumnCodes : List Nat :=
  (List.finRange 64).flatMap fun block => (chunkClassified block).map (·.code)

/-- The labeled strict patterns satisfying all finite screens. -/
def survivingCodes : List Nat :=
  (List.finRange 64).flatMap fun block =>
    ((chunkClassified block).filter (·.final)).map (·.code)

/-- The row and column screen retains 702 of the 4096 labeled strict patterns. -/
theorem rowColumnCodes_length : rowColumnCodes.length = 702 := by
  have hlength (block : Fin 64) :
      (chunkClassified block).length = (chunkExpectedLength block).1 :=
    congrArg (fun data => data.1.1) (checkedChunk block)
  rw [rowColumnCodes, List.length_flatMap]
  simp only [List.length_map]
  rw [List.map_congr_left (fun block _ => hlength block)]
  decide +kernel

/-- The full finite screens retain 435 of the 4096 labeled strict patterns. -/
theorem survivingCodes_length : survivingCodes.length = 435 := by
  have hlength (block : Fin 64) :
      ((chunkClassified block).filter (·.final)).length = (chunkExpectedLength block).2 :=
    congrArg (fun data => data.1.2) (checkedChunk block)
  rw [survivingCodes, List.length_flatMap]
  simp only [List.length_map]
  rw [List.map_congr_left (fun block _ => hlength block)]
  decide +kernel

private theorem exists_chunk_of_code_lt {code : Nat} (bound : code < 4096) :
    ∃ block : Fin 64, code ∈ chunkCodes block := by
  let block : Fin 64 := ⟨code / 64, by omega⟩
  refine ⟨block, List.mem_range'.mpr ⟨code % 64, Nat.mod_lt _ (by decide), ?_⟩⟩
  simp only [block, Nat.one_mul]
  rw [Nat.mul_comm (code / 64)]
  exact (Nat.div_add_mod code 64).symm

private theorem canonicalCode_class_checks_of_rowColumn {code : Nat} (bound : code < 4096)
    (rows : rowColumnScreen (patternOfCode code) = true) :
    rowColumnClasses.contains (canonicalCode (patternOfCode code)) = true ∧
      ((!survives (patternOfCode code)) ||
        strictClasses.contains (canonicalCode (patternOfCode code))) = true := by
  obtain ⟨block, member⟩ := exists_chunk_of_code_lt bound
  have checked : chunkClassCheck block = true := congrArg Prod.snd (checkedChunk block)
  let item : ClassifiedPattern :=
    ⟨code, canonicalCode (patternOfCode code), survives (patternOfCode code)⟩
  have hmem : item ∈ chunkClassified block := by
    rw [chunkClassified, List.mem_filterMap]
    exact ⟨code, member, classifyPattern_of_rowColumn rows⟩
  unfold chunkClassCheck at checked
  rw [List.all_eq_true] at checked
  exact Bool.and_eq_true_iff.mp (checked item hmem)

/-- Every pattern passing the row and column screen has one of the listed canonical codes. -/
theorem canonicalCode_mem_rowColumnClasses (pattern : StrictSignPattern)
    (diagonal : ∀ i, pattern i i = false) (rows : rowColumnScreen pattern = true) :
    canonicalCode pattern ∈ rowColumnClasses := by
  rw [← patternOfCode_codeOfPattern pattern diagonal] at rows ⊢
  exact List.contains_iff_mem.mp
    (canonicalCode_class_checks_of_rowColumn (codeOfPattern_lt pattern) rows).1

/-- Every encoded pattern passing the full screens has one of the listed canonical codes. -/
theorem canonicalCode_mem_strictClasses_of_code {code : Nat} (bound : code < 4096)
    (passes : survives (patternOfCode code) = true) :
    canonicalCode (patternOfCode code) ∈ strictClasses := by
  have rows : rowColumnScreen (patternOfCode code) = true := by
    exact (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp passes).1).1).1
  have check := (canonicalCode_class_checks_of_rowColumn bound rows).2
  exact List.contains_iff_mem.mp (by simpa [passes] using check)

/-- The full screens apply to every diagonal-free sign function. -/
theorem canonicalCode_mem_strictClasses_of_survives (pattern : StrictSignPattern)
    (diagonal : ∀ i, pattern i i = false) (passes : survives pattern = true) :
    canonicalCode pattern ∈ strictClasses := by
  rw [← patternOfCode_codeOfPattern pattern diagonal] at passes ⊢
  exact canonicalCode_mem_strictClasses_of_code (codeOfPattern_lt pattern) passes

private def patternOfPackedRows (code : Nat) (i j : Player) : Bool :=
  if i == j then false else (code / 16 ^ (3 - i.val) % 16).testBit j.val

/-- The canonical packed rows describe the signs in one simultaneous ordering. -/
theorem exists_equiv_packedRows_of_mem_strictClasses (pattern : StrictSignPattern)
    (diagonal : ∀ i, pattern i i = false) (mem : canonicalCode pattern ∈ strictClasses) :
    ∃ e : Player ≃ Player, ∀ i j, pattern (e i) (e j) =
      ((canonicalCode pattern / 16 ^ (3 - i.val) % 16).testBit j.val) := by
  obtain start | ⟨order, ho, code⟩ := foldl_min_attained (orderedCode pattern) playerOrders 65535
  · change canonicalCode pattern = 65535 at start
    rw [start] at mem
    exact False.elim ((by decide : 65535 ∉ strictClasses) mem)
  change canonicalCode pattern = orderedCode pattern order at code
  have h0 := orderedRowMask_lt pattern order order.first
  have h1 := orderedRowMask_lt pattern order order.second
  have h2 := orderedRowMask_lt pattern order order.third
  have h3 := orderedRowMask_lt pattern order order.fourth
  have masks (i : Player) : canonicalCode pattern / 16 ^ (3 - i.val) % 16 =
      orderedRowMask pattern order (order.label i) := by
    rw [code]
    dsimp only [orderedCode, packRowMasks]
    fin_cases i
    · change _ / 4096 % 16 = orderedRowMask pattern order order.first
      omega
    · change _ / 256 % 16 = orderedRowMask pattern order order.second
      omega
    · change _ / 16 % 16 = orderedRowMask pattern order order.third
      omega
    · change _ / 1 % 16 = orderedRowMask pattern order order.fourth
      omega
  refine ⟨order.equiv ho, fun i j => ?_⟩
  rw [masks, orderedRowMask_bit]
  change pattern (order.label i) (order.label j) = positive pattern (order.label i) (order.label j)
  by_cases eq : order.label i = order.label j <;> simp [positive, eq, diagonal]

private def classIsRealized (screen : StrictSignPattern → Bool) (code : Nat) : Bool :=
  let pattern := patternOfPackedRows code
  screen pattern && canonicalCode pattern == code

private theorem classIsRealized_sound
    {screen : StrictSignPattern → Bool} {code : Nat}
    (checked : classIsRealized screen code = true) :
    ∃ pattern : StrictSignPattern, (∀ i, pattern i i = false) ∧
      screen pattern = true ∧ canonicalCode pattern = code := by
  rw [classIsRealized, Bool.and_eq_true_iff, beq_iff_eq] at checked
  exact ⟨patternOfPackedRows code, fun i => by simp [patternOfPackedRows], checked⟩

private theorem allRowColumnClassesRealized :
    rowColumnClasses.all (classIsRealized rowColumnScreen) = true := by
  decide +kernel

private theorem allStrictClassesRealized :
    strictClasses.all (classIsRealized survives) = true := by
  decide +kernel

/-- Each listed row and column class is realized by a strict sign pattern. -/
theorem exists_rowColumn_pattern_of_mem_rowColumnClasses {code : Nat}
    (member : code ∈ rowColumnClasses) :
    ∃ pattern : StrictSignPattern, (∀ i, pattern i i = false) ∧
      rowColumnScreen pattern = true ∧ canonicalCode pattern = code :=
  classIsRealized_sound (List.all_eq_true.mp allRowColumnClassesRealized code member)

/-- Each listed strict class is realized by a strict sign pattern passing all screens. -/
theorem exists_surviving_pattern_of_mem_strictClasses {code : Nat}
    (member : code ∈ strictClasses) :
    ∃ pattern : StrictSignPattern, (∀ i, pattern i i = false) ∧
      survives pattern = true ∧ canonicalCode pattern = code :=
  classIsRealized_sound (List.all_eq_true.mp allStrictClassesRealized code member)

/-- The row and column screen leaves 37 distinct canonical codes. -/
theorem rowColumnClasses_nodup_length : rowColumnClasses.Nodup ∧ rowColumnClasses.length = 37 := by
  decide

/-- The full finite screens leave 21 distinct canonical codes. -/
theorem strictClasses_nodup_length : strictClasses.Nodup ∧ strictClasses.length = 21 := by
  decide

end GameTheory.FinFourSingletonSignCensus
