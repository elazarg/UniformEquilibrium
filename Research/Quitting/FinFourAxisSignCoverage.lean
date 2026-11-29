/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import Research.Quitting.FinFourSingletonSignCensus

/-! # Sign coverage of the literal coordinate axes by positive-index triples -/

namespace GameTheory.FinFourSingletonSignCensus

/-- The order is first endpoint, pivot, second endpoint, outside player. -/
def distinctAxisRoles (p h r o : Player) : Bool :=
  p != h && p != r && p != o && h != r && h != o && r != o

/-- Necessary signs for a positive-index triple at the middle coordinate axis.
The Cramer column is positive and at least one cyclic determinant term is positive. -/
def eligibleAxisTriple (s : StrictSignPattern) (p h r o : Player) : Bool :=
  distinctAxisRoles p h r o &&
    (0 < sign s p r * sign s r h) &&
    (sign s p r * sign s r p < 0) &&
    (0 < sign s p h * sign s r p) &&
    ((0 < sign s p h * sign s h r * sign s r p) ||
      (0 < sign s p r * sign s r h * sign s h p))

/-- Directed three-cycle with the signs for a passive outside player. -/
def passiveAxisTriple (s : StrictSignPattern) (p h r o : Player) : Bool :=
  negative s p h && positive s p r && positive s h p && negative s h r &&
    negative s r p && positive s r h && negative s o p && positive s o r

private def coversAxes (s : StrictSignPattern) : Bool :=
  players.all fun h => players.any fun p => players.any fun r => players.any fun o =>
    eligibleAxisTriple s p h r o

private def hasPassiveAxis (s : StrictSignPattern) : Bool :=
  players.any fun h => players.all fun p => players.all fun r => players.all fun o =>
    !eligibleAxisTriple s p h r o || passiveAxisTriple s p h r o || passiveAxisTriple s r h p o

private def hasReciprocalNegative (s : StrictSignPattern) : Bool :=
  players.any fun i => players.any fun j => negative s i j && negative s j i

private def coverageCheck (c : Nat) : Bool :=
  let s := patternOfCode c
  !(rowColumnScreen s && hasReciprocalNegative s && coversAxes s) || hasPassiveAxis s

private abbrev coverageBlock (x y : Fin 8) : Prop :=
  (List.range' (512 * x.val + 64 * y.val) 64).all coverageCheck = true

private theorem coverage_row0 (y : Fin 8) : coverageBlock 0 y := by
  fin_cases y <;> decide +kernel

private theorem coverage_row1 (y : Fin 8) : coverageBlock 1 y := by
  fin_cases y <;> decide +kernel

private theorem coverage_row2 (y : Fin 8) : coverageBlock 2 y := by
  fin_cases y <;> decide +kernel

private theorem coverage_row3 (y : Fin 8) : coverageBlock 3 y := by
  fin_cases y <;> decide +kernel

private theorem coverage_row4 (y : Fin 8) : coverageBlock 4 y := by
  fin_cases y <;> decide +kernel

private theorem coverage_row5 (y : Fin 8) : coverageBlock 5 y := by
  fin_cases y <;> decide +kernel

private theorem coverage_row6 (y : Fin 8) : coverageBlock 6 y := by
  fin_cases y <;> decide +kernel

private theorem coverage_row7 (y : Fin 8) : coverageBlock 7 y := by
  fin_cases y <;> decide +kernel

private theorem coverage_block (x y : Fin 8) : coverageBlock x y := by
  fin_cases x
  · exact coverage_row0 y
  · exact coverage_row1 y
  · exact coverage_row2 y
  · exact coverage_row3 y
  · exact coverage_row4 y
  · exact coverage_row5 y
  · exact coverage_row6 y
  · exact coverage_row7 y

private theorem coverage_of_lt {c : Nat} (bound : c < 4096) : coverageCheck c = true := by
  let x : Fin 8 := ⟨c / 512, by omega⟩
  let y : Fin 8 := ⟨c % 512 / 64, by omega⟩
  apply List.all_eq_true.mp (coverage_block x y) c
  apply List.mem_range'.mpr
  refine ⟨c % 64, Nat.mod_lt _ (by decide), ?_⟩
  simp only [x, y, Nat.one_mul]
  omega

/-- If all four axes have an eligible triple, some axis only has eligible triples
with passive outside signs in at least one of the two endpoint orders. -/
theorem exists_axis_all_eligible_passive (s : StrictSignPattern)
    (diagonal : ∀ i, s i i = false) (mixed : rowColumnScreen s = true)
    (negativePair : ∃ i j, i ≠ j ∧ s i j = false ∧ s j i = false)
    (covers : ∀ h, ∃ p r o, eligibleAxisTriple s p h r o = true) :
    ∃ h, ∀ p r o, eligibleAxisTriple s p h r o = true →
      passiveAxisTriple s p h r o = true ∨ passiveAxisTriple s r h p o = true := by
  have check := coverage_of_lt (codeOfPattern_lt s)
  unfold coverageCheck at check
  rw [patternOfCode_codeOfPattern s diagonal] at check
  have pair : hasReciprocalNegative s = true := by
    obtain ⟨i, j, different, ij, ji⟩ := negativePair
    exact List.any_eq_true.mpr ⟨i, mem_players i, List.any_eq_true.mpr
      ⟨j, mem_players j, by simp [negative, different, Ne.symm different, ij, ji]⟩⟩
  have allAxes : coversAxes s = true := by
    apply List.all_eq_true.mpr
    intro h _
    obtain ⟨p, r, o, hp⟩ := covers h
    exact List.any_eq_true.mpr ⟨p, mem_players p, List.any_eq_true.mpr
      ⟨r, mem_players r, List.any_eq_true.mpr ⟨o, mem_players o, hp⟩⟩⟩
  simp only [mixed, pair, allAxes, Bool.and_self, Bool.not_true, Bool.false_or] at check
  obtain ⟨h, _, all⟩ := List.any_eq_true.mp check
  refine ⟨h, fun p r o eligible => ?_⟩
  have hp := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp all p (mem_players p)) r (mem_players r)) o (mem_players o)
  simpa [eligible, Bool.or_eq_true] using hp

end GameTheory.FinFourSingletonSignCensus
