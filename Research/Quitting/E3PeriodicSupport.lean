/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import Research.Quitting.PeriodicSupportResidual
import UniformEquilibrium.Quitting.Root.FinFourEndpointRowSum

/-! # Four-phase endpoint system on the E3 table

Rows are in increasing binary coalition mask order. The rational center fixes
the box used in `E3Exact`, where the derivative bound and `exists_exact`
certify a genuine periodic solution.
-/

noncomputable section

namespace GameTheory.E3PeriodicSupport

open PeriodicSupport QuittingFinFourEndpointRows Math.Finset Metric
open scoped NNReal

def rows : Fin 15 → Fin 4 → ℝ :=
  ![![1, 5, 0, 0], ![4, 1, 0, 0], ![1, 1, 1, 1], ![0, 0, 1, 4],
    ![1, -5/2, 1, 2], ![0, 1, 1, 1], ![8, -4, 0, 0], ![0, 0, 4, 1],
    ![1, 0, 1, 1], ![2, 1, 16, 1], ![0, 7, 0, 0], ![1, 1, 1, 1],
    ![0, 0, 0, 4], ![0, 0, 17, 0], ![-1, -1, -1, -1]]

def reward (terminal : {S : Finset (Fin 4) // S.Nonempty}) : Payoff (Fin 4) :=
  rows (finFourCoalitionRowEquiv.symm terminal)

theorem weight_row (r : Fin 15) (i : Fin 4) :
    weightOfReward reward (finFourCoalitionOfRow r) i = rows r i := by
  rw [show finFourCoalitionOfRow r = (finFourCoalitionRowEquiv r).1 from rfl]
  simp [weightOfReward, reward, (finFourCoalitionRowEquiv r).property]

theorem reward_bound (terminal : {S : Finset (Fin 4) // S.Nonempty}) (i : Fin 4) :
    |reward terminal i| ≤ 18 := by
  unfold reward
  generalize finFourCoalitionRowEquiv.symm terminal = r
  fin_cases r <;> fin_cases i <;> norm_num [rows]

/-- Masks 14, 13, 7, 15 in play order. -/
def active : Finset (Fin 4 × Fin 4) :=
  ({(0, 0), (1, 1), (2, 3)} : Finset (Fin 4 × Fin 4))ᶜ

theorem cover : ∀ i : Fin 4, ∃ t j, (t, j) ∈ active ∧ j ≠ i := by decide

theorem coordinate_count : Fintype.card (Coord active) = 29 := by
  unfold Coord
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin]
  decide

def seed : Fin 4 → Fin 4 → ℝ :=
  ![![0, 4401973263933020, 961865992576691, 2864997153922470],
    ![5012297143562820, 0, 2549658644796770, 2045575357707460],
    ![1422605956592910, 1756275483808200, 4159583931489510, 0],
    ![958439550570149, 6869246645592580, 2880548013345690, 415993759179618]]

def price : Fin 4 → Fin 4 → ℝ :=
  ![![17210528176726071, 9724425666881272, 30178625396497472, 9576589161719125],
    ![9478448110563780, 14652309679130940, 8974696847762041, 13833894022712543],
    ![15113762697202356, 7041275561057433, 9750151203531631, 16660855724885588],
    ![22869256503803659, 8716008581127268, 13435647385518637, 7622209196295751]]

def center : Coord active → ℝ
  | .inl a => seed a.val.1 a.val.2 / 10^16
  | .inr (t, i) => price t i / 10^16

theorem center_hazard (t i : Fin 4) : hazard center t i = seed t i / 10^16 := by
  fin_cases t <;> fin_cases i <;> norm_num [hazard, active, center, seed]

theorem interior (a : ↥active) :
    1 / 10^5 < center (.inl a) ∧ center (.inl a) + 1 / 10^5 ≤ 1 := by
  rcases a with ⟨⟨t, i⟩, ha⟩
  fin_cases t <;> fin_cases i <;> simp [active] at ha <;> norm_num [center, seed]

private theorem blank_eq (t i : Fin 4) :
    continueMassExcl (hazard center t) i = opponentCoalitionMass (hazard center t) i ∅ := by
  rw [opponentCoalitionMass_eq_products_of_not_mem _ _ _ (by simp)]
  simp [continueMassExcl]

private theorem rotate_eq (t : Fin 4) : finRotate 4 t = ![1, 2, 3, 0] t := by
  fin_cases t <;> decide

theorem center_continue_bounds (t i : Fin 4) :
    |PeriodicSupport.residual reward center (.inr (t, i))| ≤ 69 / 10^16 := by
  rw [PeriodicSupport.residual, gammaValue, excludedValue_eq_excludedEndpointRowSum, blank_eq,
    rotate_eq]
  simp only [excludedEndpointRowSum, Fin.sum_univ_succ, weight_row]
  fin_cases t <;> fin_cases i
  all_goals
    simp +decide [opponentCoalitionMass, finFourCoalitionOfRow, Fin.prod_univ_succ,
      center_hazard]
    norm_num [rows, seed, value, center, price]

theorem center_quit_bounds (t i : Fin 4) :
    if (t, i) ∈ active then |margin reward center t i| ≤ 69 / 10^16
    else 59 / 100 ≤ margin reward center t i := by
  fin_cases t <;> fin_cases i
  all_goals
    rw [margin, sigmaValue_eq_pureQuitEndpointRowSum]
    simp only [pureQuitEndpointRowSum, Fin.sum_univ_succ, weight_row]
    simp +decide [opponentCoalitionMass, finFourCoalitionOfRow, Fin.prod_univ_succ,
      center_hazard]
    norm_num [rows, seed, value, center, price, active]

/-- A verified bound in the exact 29-dimensional norm of the residual. -/
theorem center_residual : ‖PeriodicSupport.residual reward center‖ ≤ 69 / 10^16 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 69 / 10^16)]
  rintro (⟨⟨t, i⟩, ha⟩ | ⟨t, i⟩)
  · have h := center_quit_bounds t i
    rw [ite_eq_left ha] at h
    exact h
  · exact center_continue_bounds t i

theorem center_unit (t i : Fin 4) : hazard center t i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold hazard
  split
  · rename_i h
    have hu := interior ⟨(t, i), h⟩
    constructor <;> linarith only [hu.1, hu.2]
  · exact ⟨le_rfl, zero_le_one⟩

end GameTheory.E3PeriodicSupport
