/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import Research.Quitting.FinFourExpandingSingletonWord
import MathUE.SignedFourCycleLargerEigenvalue

/-! # The four-step column orbit of a labeled Hamiltonian sign pattern -/

noncomputable section

namespace GameTheory.FinFourHamiltonianColumnOrbit

open QuittingLCPClassification Matrix

private abbrev Reward := {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)

/-- The forward negative-ring labeling, with the sign of the second opposite
entry represented by the sign of the parameter named f. -/
def hamiltonianMatrix (a b c d e f g h : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, a, e, -1; -1, 0, b, g; -f, -1, 0, c; d, -h, -1, 0]

structure HamiltonianCoefficients where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  h : ℝ

namespace HamiltonianCoefficients

variable (p : HamiltonianCoefficients)

def matrix : Matrix (Fin 4) (Fin 4) ℝ :=
  hamiltonianMatrix p.a p.b p.c p.d p.e p.f p.g p.h

def upperRight : ℝ := p.g * p.a - p.h * (p.b + p.g * p.e)

def upperLeft : ℝ := p.d * (p.b + p.g * p.e) - p.f * p.upperRight

def lowerRight : ℝ := p.c * (p.a - p.e * p.h)

def lowerLeft : ℝ := p.c * (p.e * (p.d + p.h * p.f) - p.a * p.f)

def characteristic (z : ℝ) : ℝ :=
  (z - p.upperLeft) * (z - p.lowerRight) - p.upperRight * p.lowerLeft

private def discriminant : ℝ :=
  (p.upperLeft - p.lowerRight)^2 + 4 * p.upperRight * p.lowerLeft

def small : ℝ := (p.upperLeft + p.lowerRight - Real.sqrt p.discriminant) / 2

def large : ℝ := (p.upperLeft + p.lowerRight + Real.sqrt p.discriminant) / 2

theorem determinant : p.matrix.det = -p.characteristic 1 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num [matrix, hamiltonianMatrix, Fin.succAbove]
  unfold characteristic upperLeft upperRight lowerLeft lowerRight
  ring

theorem spectral (detPositive : 0 < p.matrix.det) :
    p.small < 1 ∧ 1 < p.large ∧
      ∀ z, p.characteristic z = (z - p.small) * (z - p.large) := by
  have atOne : p.characteristic 1 < 0 := by rw [p.determinant] at detPositive; linarith
  have id : p.discriminant =
      (p.upperLeft + p.lowerRight - 2)^2 - 4 * p.characteristic 1 := by
    unfold discriminant characteristic
    ring
  have discPositive : 0 < p.discriminant := by
    rw [id]
    nlinarith only [atOne, sq_nonneg (p.upperLeft + p.lowerRight - 2)]
  have square := Real.sq_sqrt discPositive.le
  have sqrtNonnegative := Real.sqrt_nonneg p.discriminant
  have lower : -(Real.sqrt p.discriminant) < p.upperLeft + p.lowerRight - 2 := by
    by_contra! h
    nlinarith only [h, atOne, id, square, sqrtNonnegative]
  have upper : p.upperLeft + p.lowerRight - 2 < Real.sqrt p.discriminant := by
    by_contra! h
    nlinarith only [h, atOne, id, square, sqrtNonnegative]
  refine ⟨?_, ?_, fun z => ?_⟩
  · unfold small
    linarith only [upper]
  · unfold large
    linarith only [lower]
  · unfold characteristic small large
    unfold discriminant at square ⊢
    linear_combination (1 / 4 : ℝ) * square

theorem characteristic_large (detPositive : 0 < p.matrix.det) :
    p.characteristic p.large = 0 := by
  rw [(p.spectral detPositive).2.2, sub_self, mul_zero]

theorem large_lt_of_one_lt_of_char_pos (detPositive : 0 < p.matrix.det)
    {z : ℝ} (lower : 1 < z) (char : 0 < p.characteristic z) : p.large < z := by
  have spectrum := p.spectral detPositive
  rw [spectrum.2.2] at char
  exact sub_pos.mp (pos_of_mul_pos_right char (sub_pos.mpr (spectrum.1.trans lower)).le)

theorem eigen_of_lower {r : ℝ} (detPositive : 0 < p.matrix.det)
    (separated : p.lowerRight < p.large)
    (lower : p.lowerLeft + p.lowerRight * r = p.large * r) :
    p.upperLeft + p.upperRight * r = p.large := by
  have factor :
      (p.large - p.lowerRight) * (p.upperLeft + p.upperRight * r - p.large) = 0 := by
    have char := p.characteristic_large detPositive
    unfold characteristic at char
    linear_combination -char - p.upperRight * lower
  exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_left (sub_pos.mpr separated).ne')

theorem eigen_of_upper {r : ℝ} (detPositive : 0 < p.matrix.det)
    (nonzero : p.upperRight ≠ 0) (upper : p.upperLeft + p.upperRight * r = p.large) :
    p.lowerLeft + p.lowerRight * r = p.large * r := by
  have factor :
      p.upperRight * (p.lowerLeft + p.lowerRight * r - p.large * r) = 0 := by
    have char := p.characteristic_large detPositive
    unfold characteristic at char
    linear_combination -char - (p.large - p.lowerRight) * upper
  exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_left nonzero)

end HamiltonianCoefficients

/-- A legal positive eigenvector ratio gives a uniform payoff for the actual
row-scaled singleton table. All rewards outside the singleton comparisons are free. -/
theorem exists_uniformPayoff_of_hamiltonian_ratio (reward : Reward)
    (p : HamiltonianCoefficients) (scale : Fin 4 → ℝ) (scalePos : ∀ i, 0 < scale i)
    (actual : quittingSingletonMatrix reward = Matrix.diagonal scale * p.matrix)
    (apos : 0 < p.a) (bpos : 0 < p.b) (dpos : 0 < p.d)
    (epos : 0 < p.e) (hpos : 0 < p.h)
    (detPositive : 0 < p.matrix.det) (r : ℝ) (rpos : 0 < r)
    (lower : p.f < r) (upper : r < p.f + p.d / p.h)
    (eigenFirst : p.upperLeft + p.upperRight * r = p.large)
    (eigenSecond : p.lowerLeft + p.lowerRight * r = p.large * r) :
    ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target := by
  let t1 := r - p.f
  let t2 := p.d - p.h * t1
  let t3 := p.a * t1 + p.e * t2
  have t1Pos : 0 < t1 := sub_pos.mpr lower
  have t2Pos : 0 < t2 := by
    have bound : t1 < p.d / p.h := by dsimp [t1]; linarith only [upper]
    dsimp only [t2]
    exact sub_pos.mpr (by rw [mul_comm]; exact (lt_div_iff₀ hpos).mp bound)
  have t3Pos : 0 < t3 := add_pos (mul_pos apos t1Pos) (mul_pos epos t2Pos)
  have growth := (p.spectral detPositive).2.1
  let orbit : Fin 5 → Fin 4 → ℝ :=
    ![![0, 1, r, 0], ![0, 0, t1, p.d], ![p.a * t1, 0, 0, t2],
      ![t3, p.b * t2, 0, 0], ![0, p.large, p.large * r, 0]]
  refine exists_uniformPayoff_of_expandingSingletonWord reward
    (fun j i => scale i * orbit j i) ![1, t1, t2, t3] p.large growth ?_ ?_ ?_ ?_ ?_
  · intro j
    fin_cases j
    · norm_num
    · exact t1Pos
    · exact t2Pos
    · exact t3Pos
  · intro j i
    have sp := (scalePos i).le
    have lp : 0 < p.large := zero_lt_one.trans growth
    fin_cases j <;> fin_cases i <;> simp [orbit] at sp ⊢ <;> positivity
  · intro j
    fin_cases j <;> simp [orbit]
  · intro j i
    rw [actual, Matrix.diagonal_mul]
    fin_cases j <;> fin_cases i <;>
      simp [orbit, HamiltonianCoefficients.matrix, hamiltonianMatrix] <;>
      dsimp only [t1, t2, t3] <;> ring_nf
    · unfold HamiltonianCoefficients.upperLeft HamiltonianCoefficients.upperRight at eigenFirst
      linear_combination -(scale 1) * eigenFirst
    · unfold HamiltonianCoefficients.lowerLeft HamiltonianCoefficients.lowerRight at eigenSecond
      linear_combination -(scale 2) * eigenSecond
  · intro i
    fin_cases i <;> simp [orbit] <;> ring

namespace HamiltonianCoefficients

theorem exists_expanding_ratio_of_axis_one (p : HamiltonianCoefficients)
    (apos : 0 < p.a) (cpos : 0 < p.c) (dpos : 0 < p.d) (hpos : 0 < p.h)
    (detPositive : 0 < p.matrix.det)
    (lowerRightSmall : p.lowerRight < 1)
    (upperRoom : p.a * p.c * p.d < p.d + p.h * p.f)
    (lowerLeftPositive : 0 < p.lowerLeft)
    (lowerRoom : p.f < 0 ∨
      (0 < p.f ∧ p.f < p.c * p.d * p.e ∧ p.b * p.f + p.e * p.f * p.g < p.c * p.e)) :
    ∃ r : ℝ, 0 < r ∧ p.f < r ∧ r < p.f + p.d / p.h ∧
      p.upperLeft + p.upperRight * r = p.large ∧
      p.lowerLeft + p.lowerRight * r = p.large * r := by
  have growth := (p.spectral detPositive).2.1
  have separated := lowerRightSmall.trans growth
  have den := sub_pos.mpr separated
  let r := p.lowerLeft / (p.large - p.lowerRight)
  have rpos : 0 < r := div_pos lowerLeftPositive den
  let limit := p.f + p.d / p.h
  have outsidePos : 0 < p.d + p.h * p.f :=
    (mul_pos (mul_pos apos cpos) dpos).trans upperRoom
  have hLim : p.h * limit = p.d + p.h * p.f := by
    dsimp [limit]
    field_simp [hpos.ne']
    ring
  have limitPos : 0 < limit := by
    apply pos_of_mul_pos_right _ hpos.le
    rwa [hLim]
  have bound : p.lowerLeft < (1 - p.lowerRight) * limit := by
    apply lt_of_mul_lt_mul_left _ hpos.le
    have identity : p.h * ((1 - p.lowerRight) * limit) - p.h * p.lowerLeft =
        p.d + p.h * p.f - p.a * p.c * p.d := by
      rw [mul_left_comm p.h (1 - p.lowerRight) limit, hLim]
      unfold lowerRight lowerLeft
      ring
    linarith only [identity, upperRoom]
  have upper : r < limit := by
    apply (div_lt_iff₀ den).mpr
    rw [mul_comm limit]
    exact bound.trans (mul_lt_mul_of_pos_right (by linarith only [growth]) limitPos)
  have lower : p.f < r := by
    rcases lowerRoom with fneg | ⟨fpos, gap, passive⟩
    · exact fneg.trans rpos
    · let ell := p.c * p.d * p.e / p.f
      have ellGt : 1 < ell := (lt_div_iff₀ fpos).mpr (by simpa using gap)
      have eqEll : ell = p.lowerRight + p.lowerLeft / p.f := by
        unfold lowerRight lowerLeft
        dsimp [ell]
        field_simp [fpos.ne']
        ring
      have aAtF : p.upperLeft + p.upperRight * p.f < ell := by
        unfold upperLeft
        apply (lt_div_iff₀ fpos).mpr
        linarith only [show
          (p.d * (p.b + p.g * p.e) - p.f * p.upperRight + p.upperRight * p.f) * p.f -
            p.c * p.d * p.e =
          p.d * (p.b * p.f + p.e * p.f * p.g - p.c * p.e) by ring,
          show p.d * (p.b * p.f + p.e * p.f * p.g - p.c * p.e) < 0 from
            mul_neg_of_pos_of_neg dpos (sub_neg.mpr passive)]
      have char : 0 < p.characteristic ell := by
        have eqChar : p.characteristic ell =
            (p.lowerLeft / p.f) * (ell - (p.upperLeft + p.upperRight * p.f)) := by
          unfold characteristic
          field_simp [fpos.ne'] at eqEll ⊢
          linear_combination (ell - p.upperLeft) * eqEll
        rw [eqChar]
        exact mul_pos (div_pos lowerLeftPositive fpos) (sub_pos.mpr aAtF)
      have largeLt := p.large_lt_of_one_lt_of_char_pos detPositive ellGt char
      dsimp [r]
      apply (lt_div_iff₀ den).mpr
      have hp := mul_lt_mul_of_pos_left (sub_lt_sub_right largeLt p.lowerRight) fpos
      have ratio : p.lowerLeft / p.f = ell - p.lowerRight := by linarith only [eqEll]
      have cleared := (div_eq_iff fpos.ne').mp ratio
      linarith only [hp, cleared]
  have eigenLower : p.lowerLeft + p.lowerRight * r = p.large * r := by
    dsimp [r]
    field_simp [den.ne']
    ring
  exact ⟨r, rpos, lower, upper, p.eigen_of_lower detPositive separated eigenLower, eigenLower⟩

theorem exists_expanding_ratio_of_axis_two (p : HamiltonianCoefficients)
    (fpos : 0 < p.f) (gpos : 0 < p.g) (hpos : 0 < p.h)
    (detPositive : 0 < p.matrix.det) (upperRightPositive : 0 < p.upperRight)
    (lowerRoom : p.d * (p.b + p.g * p.e) < 1)
    (gap : p.h < p.a * p.d * p.g)
    (upperRoom : p.c * p.h < p.g * (p.d + p.h * p.f)) :
    ∃ r : ℝ, 0 < r ∧ p.f < r ∧ r < p.f + p.d / p.h ∧
      p.upperLeft + p.upperRight * r = p.large ∧
      p.lowerLeft + p.lowerRight * r = p.large * r := by
  have growth := (p.spectral detPositive).2.1
  let r := (p.large - p.upperLeft) / p.upperRight
  have lower : p.f < r := by
    apply (lt_div_iff₀ upperRightPositive).mpr
    unfold upperLeft
    linarith only [lowerRoom, growth]
  let limit := p.f + p.d / p.h
  let ell := p.a * p.d * p.g / p.h
  have ellGt : 1 < ell := (lt_div_iff₀ hpos).mpr (by simpa using gap)
  have eqEll : ell = p.upperLeft + p.upperRight * limit := by
    unfold upperLeft upperRight
    dsimp [ell, limit]
    field_simp [hpos.ne']
    ring
  have valueAtLimit : p.lowerLeft + p.lowerRight * limit = (p.c / p.g) * ell := by
    unfold lowerLeft lowerRight
    dsimp [ell, limit]
    field_simp [hpos.ne', gpos.ne']
    ring
  have window : p.c / p.g < limit := by
    apply (div_lt_iff₀ gpos).mpr
    apply lt_of_mul_lt_mul_left _ hpos.le
    have hLim : p.h * (limit * p.g) = p.g * (p.d + p.h * p.f) := by
      dsimp [limit]
      field_simp [hpos.ne']
      ring
    rw [hLim, mul_comm p.h]
    exact upperRoom
  have char : 0 < p.characteristic ell := by
    have identity : p.characteristic ell = p.upperRight * ell * (limit - p.c / p.g) := by
      unfold characteristic
      linear_combination (ell - p.lowerRight) * eqEll - p.upperRight * valueAtLimit
    rw [identity]
    exact mul_pos (mul_pos upperRightPositive (zero_lt_one.trans ellGt)) (sub_pos.mpr window)
  have largeLt := p.large_lt_of_one_lt_of_char_pos detPositive ellGt char
  have upper : r < limit := by
    apply (div_lt_iff₀ upperRightPositive).mpr
    linarith only [largeLt, eqEll]
  have eigenUpper : p.upperLeft + p.upperRight * r = p.large := by
    dsimp [r]
    field_simp [upperRightPositive.ne']
    ring
  exact ⟨r, fpos.trans lower, lower, upper, eigenUpper,
    p.eigen_of_upper detPositive upperRightPositive.ne' eigenUpper⟩

end HamiltonianCoefficients

end GameTheory.FinFourHamiltonianColumnOrbit
