/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import UniformEquilibrium.Quitting.Classification.LCP.QuittingRewardAdapter
import UniformEquilibrium.Quitting.Cycles.BalancedSingletonCertificate

/-! # Compile an expanding four-step singleton-column orbit -/

noncomputable section

namespace GameTheory

open QuittingLCPClassification

private abbrev Reward := {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)

private def wordPrefix (step : Fin 4 → ℝ) : Fin 5 → ℝ :=
  ![0, step 0, step 0 + step 1, step 0 + step 1 + step 2, step 0 + step 1 + step 2 + step 3]

private theorem wordPrefix_nonneg {step : Fin 4 → ℝ} (positive : ∀ j, 0 < step j)
    (j : Fin 5) : 0 ≤ wordPrefix step j := by
  have p0 := (positive 0).le
  have p1 := (positive 1).le
  have p2 := (positive 2).le
  have p3 := (positive 3).le
  fin_cases j <;> simp [wordPrefix] <;> positivity

private theorem wordPrefix_succ (step : Fin 4 → ℝ) (j : Fin 4) :
    wordPrefix step j.succ = wordPrefix step j.castSucc + step j := by
  fin_cases j <;> simp [wordPrefix]

/-- Four legal comparison-column moves in owner order whose endpoint is a
strict dilation of their starting vector yield a uniform payoff. -/
theorem exists_uniformPayoff_of_expandingSingletonWord (reward : Reward)
    (value : Fin 5 → Payoff (Fin 4)) (step : Fin 4 → ℝ) (growth : ℝ)
    (expanding : 1 < growth) (positive : ∀ j, 0 < step j)
    (floor : ∀ j i, 0 ≤ value j i)
    (active : ∀ j : Fin 4, value j.castSucc j = 0)
    (move : ∀ (j : Fin 4) i, value j.succ i =
      value j.castSucc i + step j * quittingSingletonMatrix reward i j)
    (closes : ∀ i, value 4 i = growth * value 0 i) :
    ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target := by
  let total := wordPrefix step 4
  have totalPositive : 0 < total := by
    have p0 := positive 0
    have p1 := positive 1
    have p2 := positive 2
    have p3 := positive 3
    simp [total, wordPrefix]
    positivity
  let scale := (growth - 1) / total
  have scalePositive : 0 < scale := div_pos (sub_pos.mpr expanding) totalPositive
  let denominator := fun j : Fin 5 => 1 + scale * wordPrefix step j
  have denominatorPositive (j : Fin 5) : 0 < denominator j :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg scalePositive.le (wordPrefix_nonneg positive j))
  have nextDenominator (j : Fin 4) :
      denominator j.succ = denominator j.castSucc + scale * step j := by
    simp [denominator, wordPrefix_succ, mul_add, add_assoc]
  let hazard := fun j : Fin 4 => (scale * step j) / denominator j.succ
  have hazardPositive (j : Fin 4) : 0 < hazard j :=
    div_pos (mul_pos scalePositive (positive j)) (denominatorPositive j.succ)
  have hazardSmall (j : Fin 4) : hazard j < 1 := by
    apply (div_lt_one (denominatorPositive j.succ)).mpr
    rw [nextDenominator]
    linarith [denominatorPositive j.castSucc]
  let own (i : Fin 4) := quittingSoloReward reward i i
  let normalized := fun (j : Fin 5) i => own i + scale * value j i / denominator j
  have comparison (i j : Fin 4) :
      quittingSingletonMatrix reward i j = quittingSoloReward reward j i - own i := rfl
  have arcs (j : Fin 4) : normalized j.succ =
      quittingSingletonArcPayoff (hazard j) (quittingSoloReward reward j)
        (normalized j.castSucc) := by
    funext i
    simp only [normalized, quittingSingletonArcPayoff, hazard, move, comparison]
    rw [nextDenominator]
    have nextNe : denominator j.castSucc + scale * step j ≠ 0 := by
      rw [← nextDenominator]
      exact (denominatorPositive j.succ).ne'
    field_simp [(denominatorPositive j.castSucc).ne', nextNe]
    ring
  have startEnd : normalized 4 = normalized 0 := by
    have atZero : denominator 0 = 1 := by simp [denominator, wordPrefix]
    have atFour : denominator 4 = growth := by
      change 1 + (growth - 1) / total * total = growth
      rw [div_mul_cancel₀ _ totalPositive.ne']
      ring
    have growthNe := (zero_lt_one.trans expanding).ne'
    funext i
    simp only [normalized, closes, atZero, atFour, div_one]
    field_simp [growthNe]
  have activeNormalized (j : Fin 4) : normalized j.succ j = own j := by
    simp [normalized, move, active, quittingSingletonMatrix]
  have floorNormalized (j : Fin 5) (i : Fin 4) : own i ≤ normalized j i :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg scalePositive.le (floor j i))
      (denominatorPositive j).le)
  let owner : Fin 4 → Fin 4 := ![3, 2, 1, 0]
  let coarse : Fin 4 → Payoff (Fin 4) :=
    ![normalized 4, normalized 3, normalized 2, normalized 1]
  let certificate : BalancedSingletonCycleCertificate (L := 4) reward := {
    owner := owner
    hazard := hazard ∘ owner
    coarse := coarse
    initial := 0
    hazard_nonneg := fun _ => (hazardPositive _).le
    hazard_lt_one := fun _ => hazardSmall _
    arc := by
      intro phase
      fin_cases phase
      · exact arcs 3
      · exact arcs 2
      · exact arcs 1
      · change normalized 1 =
          quittingSingletonArcPayoff (hazard 0) (quittingSoloReward reward 0) (normalized 4)
        rw [startEnd]
        exact arcs 0
    active := by
      intro phase
      fin_cases phase
      · exact activeNormalized 3
      · exact activeNormalized 2
      · exact activeNormalized 1
      · exact activeNormalized 0
    soloFloor := by
      intro phase i
      fin_cases phase
      · exact floorNormalized 4 i
      · exact floorNormalized 3 i
      · exact floorNormalized 2 i
      · exact floorNormalized 1 i
    opponentDivergence := by
      intro i
      by_cases same : i = 3
      · subst i
        exact ⟨1, by decide, hazardPositive 2⟩
      · exact ⟨0, same, hazardPositive 3⟩ }
  exact ⟨certificate.coarse 0, certificate.isUniformEquilibriumPayoff⟩

end GameTheory
