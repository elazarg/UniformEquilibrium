/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import Research.Quitting.E3Preconditioner

/-! # Center secants computed in integer units -/

noncomputable section

namespace GameTheory.E3PeriodicSupport

open PeriodicSupport QuittingFinFourEndpointRows Math.Finset

def scale : ℤ := 10 ^ 16

def twiceReward : Fin 15 → Fin 4 → ℤ :=
  ![![2, 10, 0, 0], ![8, 2, 0, 0], ![2, 2, 2, 2], ![0, 0, 2, 8],
    ![2, -5, 2, 4], ![0, 2, 2, 2], ![16, -8, 0, 0], ![0, 0, 8, 2],
    ![2, 0, 2, 2], ![4, 2, 32, 2], ![0, 14, 0, 0], ![2, 2, 2, 2],
    ![0, 0, 0, 8], ![0, 0, 34, 0], ![-2, -2, -2, -2]]

def seedInt : Fin 4 → Fin 4 → ℤ :=
  ![![0, 4401973263933020, 961865992576691, 2864997153922470],
    ![5012297143562820, 0, 2549658644796770, 2045575357707460],
    ![1422605956592910, 1756275483808200, 4159583931489510, 0],
    ![958439550570149, 6869246645592580, 2880548013345690, 415993759179618]]

def priceInt : Fin 4 → Fin 4 → ℤ :=
  ![![17210528176726071, 9724425666881272, 30178625396497472, 9576589161719125],
    ![9478448110563780, 14652309679130940, 8974696847762041, 13833894022712543],
    ![15113762697202356, 7041275561057433, 9750151203531631, 16660855724885588],
    ![22869256503803659, 8716008581127268, 13435647385518637, 7622209196295751]]

def intCenter : Coord active → ℤ
  | .inl a => seedInt a.val.1 a.val.2
  | .inr (t, i) => priceInt t i

def intMass (q : Fin 4 → ℤ) (i : Fin 4) (S : Finset (Fin 4)) : ℤ :=
  ((List.finRange 4).map fun k =>
    if k = i then scale else if k ∈ S then q k else scale - q k).prod

def intRow (x : Coord active → ℤ) (t i : Fin 4) (quit : Bool) : ℤ :=
  let q := fun j => if h : (t, j) ∈ active then x (.inl ⟨(t, j), h⟩) else 0
  let terminal := ((List.finRange 15).map fun r =>
    if decide (i ∈ finFourCoalitionOfRow r) = quit then
      intMass q i (finFourCoalitionOfRow r) * twiceReward r i else 0).sum
  let tail := if quit then 0 else intMass q i ∅ * (2 * x (.inr (finRotate 4 t, i)))
  x (.inr (t, i)) * (2 * scale ^ 4) - (terminal * scale + tail)

def intProbe (r c : Fin 29) (bit : ℤ) : ℤ :=
  let x := Function.update intCenter (slot c) (bit * scale)
  match slot r with
  | .inl a => intRow x a.val.1 a.val.2 true
  | .inr (t, i) => intRow x t i false
/-- One scalar equation, with a flag for a forced Quit. -/
def row (x : Coord active → ℝ) (t i : Fin 4) (quit : Bool) : ℝ :=
  let terminal := ∑ r : Fin 15,
    if decide (i ∈ finFourCoalitionOfRow r) = quit then
      opponentCoalitionMass (hazard x t) i (finFourCoalitionOfRow r) * rows r i else 0
  let tail := if quit then 0 else
    opponentCoalitionMass (hazard x t) i ∅ * value x (finRotate 4 t) i
  value x t i - (terminal + tail)

theorem row_quit (x : Coord active → ℝ) (a : ↥active) :
    PeriodicSupport.residual reward x (.inl a) = row x a.val.1 a.val.2 true := by
  rw [PeriodicSupport.residual, margin, sigmaValue_eq_pureQuitEndpointRowSum]
  simp [row, pureQuitEndpointRowSum, weight_row]

theorem row_wait (x : Coord active → ℝ) (t i : Fin 4) :
    PeriodicSupport.residual reward x (.inr (t, i)) = row x t i false := by
  rw [PeriodicSupport.residual, gammaValue, excludedValue_eq_excludedEndpointRowSum]
  have hb : continueMassExcl (hazard x t) i = opponentCoalitionMass (hazard x t) i ∅ := by
    rw [opponentCoalitionMass_eq_products_of_not_mem _ _ _ (by simp)]
    simp [continueMassExcl]
  simp [row, excludedEndpointRowSum, weight_row, hb]

theorem twiceReward_eq (r : Fin 15) (i : Fin 4) :
    (twiceReward r i : ℝ) = 2 * rows r i := by
  fin_cases r <;> fin_cases i <;> norm_num [twiceReward, rows]

theorem intCenter_eq (c : Coord active) : (intCenter c : ℝ) = scale * center c := by
  rcases c with (⟨⟨t, i⟩, _⟩ | ⟨t, i⟩)
  all_goals fin_cases t <;> fin_cases i <;>
    norm_num [intCenter, scale, center, priceInt, seedInt, price, seed]

theorem intMass_eq (q : Fin 4 → ℤ) (y : Fin 4 → ℝ) (hq : ∀ k, (q k : ℝ) = scale * y k)
    (i : Fin 4) (S : Finset (Fin 4)) :
    (intMass q i S : ℝ) = (scale : ℝ) ^ 4 * opponentCoalitionMass y i S := by
  rw [intMass, ← List.ofFn_eq_map, List.prod_ofFn, Int.cast_prod, opponentCoalitionMass]
  rw [show (scale : ℝ) ^ 4 = ∏ _k : Fin 4, (scale : ℝ) by simp, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  split_ifs <;> simp [hq]
  ring

theorem intRow_eq (x : Coord active → ℤ) (y : Coord active → ℝ)
    (hx : ∀ c, (x c : ℝ) = scale * y c) (t i : Fin 4) (quit : Bool) :
    (intRow x t i quit : ℝ) = 2 * (scale : ℝ) ^ 5 * row y t i quit := by
  let q := fun j => if h : (t, j) ∈ active then x (.inl ⟨(t, j), h⟩) else 0
  have hq (k : Fin 4) : (q k : ℝ) = scale * hazard y t k := by
    simp only [q, hazard]
    split <;> simp [hx]
  have hterm :
      ((((List.finRange 15).map fun r =>
        if decide (i ∈ finFourCoalitionOfRow r) = quit then
          intMass q i (finFourCoalitionOfRow r) * twiceReward r i else 0).sum : ℤ) : ℝ) =
      2 * (scale : ℝ) ^ 4 * ∑ r : Fin 15,
        if decide (i ∈ finFourCoalitionOfRow r) = quit then
          opponentCoalitionMass (hazard y t) i (finFourCoalitionOfRow r) * rows r i else 0 := by
    rw [← List.ofFn_eq_map, List.sum_ofFn, Int.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    split
    · rw [Int.cast_mul, intMass_eq q _ hq, twiceReward_eq]
      ring
    · simp
  unfold intRow row
  dsimp only
  rw [Int.cast_sub, Int.cast_add, Int.cast_mul _ scale, hterm]
  split <;> push_cast <;> simp only [hx, value]
  · ring
  · rw [intMass_eq q _ hq]; ring

theorem intProbe_eq (r c : Fin 29) (b : ℤ) :
    (intProbe r c b : ℝ) = 2 * (scale : ℝ)^5 *
      PeriodicSupport.residual reward (Function.update center (chart c) b) (chart r) := by
  change _ = _ * PeriodicSupport.residual reward
    (Function.update center (slot c) b) (slot r)
  have hx (k : Coord active) :
      (Function.update intCenter (slot c) (b * scale) k : ℝ) =
        scale * Function.update center (slot c) (b : ℝ) k := by
    by_cases h : k = slot c
    · simp [h, mul_comm]
    · simp [h, intCenter_eq]
  unfold intProbe
  dsimp only
  rcases slot r with (a | ⟨t, i⟩)
  · rw [row_quit]
    exact intRow_eq _ _ hx _ _ _
  · rw [row_wait]
    exact intRow_eq _ _ hx _ _ _


theorem secants_close :
    ∀ r c : Fin 29,
      |4096 * (intProbe r c 1 - intProbe r c 0) -
        linearData r c * (2 * scale ^ 5)| ≤ scale ^ 5 := by decide +kernel

end GameTheory.E3PeriodicSupport
