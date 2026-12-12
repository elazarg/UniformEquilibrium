/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import Research.Quitting.E3PeriodicSupport
import UniformEquilibrium.Quitting.Cycles.CyclicGreenDebt
import UniformEquilibrium.Quitting.Cycles.PeriodicFiniteHorizonRate

/-! # E3 periodic terminal estimates and a contraction criterion

The rational center itself gives an unconditional terminal error estimate.
The theorem `exists_exact_of_jacobian_bound` transfers a derivative estimate
to an exact equilibrium nearby. The module `E3Exact` verifies that estimate.
-/

noncomputable section

namespace GameTheory.E3PeriodicSupport

open PeriodicSupport Metric
open scoped NNReal

def cycle := quittingBlockCycle (hazard center)
  (fun t i => (center_unit t i).1) (fun t i => (center_unit t i).2)

private theorem atoms :
    1 / 4 ≤ quittingRootCoalitionMass (cycle 0) {1} ∧
    1 / 4 ≤ quittingRootCoalitionMass (cycle 1) {0} := by
  simp only [quittingRootCoalitionMass, Math.PMFProduct.coalitionMass, Finset.prod_singleton,
    show ({1} : Finset (Fin 4))ᶜ = {0, 2, 3} by decide,
    show ({0} : Finset (Fin 4))ᶜ = {1, 2, 3} by decide]
  norm_num +decide [quittingRootQuitRates, cycle, center_hazard, seed]

def atomCover : QuittingCyclicOpponentAtomCover cycle where
  floor _ := 1 / 4
  markedPhase i := if i = 1 then 1 else 0
  coalition i := if i = 1 then {0} else {1}
  floor_pos _ := by norm_num
  coalition_nonempty i := by split <;> simp
  excludes i := by split <;> simp_all
  floor_le_mass i := by
    by_cases h : i = 1
    · simpa only [h, ite_true] using atoms.2
    · simpa only [ite_eq_right h] using atoms.1

private theorem endpoint_bounds (t i : Fin 4) :
    let v := value center t i
    let u := value center (finRotate 4 t)
    let q := quittingRootQuitPayoff reward u (cycle t) i
    let c := quittingRootContinuePayoff reward u (cycle t) i
    let w := quittingRootSuccessorPayoff reward u (cycle t) i
    let d : ℝ := 69 / 10^16
    |v - w| ≤ d ∧ q ≤ w + 2*d ∧ c ≤ w + 2*d := by
  dsimp only
  rw [cycle, quittingRootSuccessorPayoff_eq_endpointMix, quittingBlockCycle_true,
    quittingBlockCycle_false, quittingRootQuitPayoff_eq_sigmaValue,
    quittingRootContinuePayoff_eq_gammaValue, hazardOfRoot_quittingBlockCycle]
  have hq := center_quit_bounds t i
  have hc := abs_le.mp (center_continue_bounds t i)
  rw [PeriodicSupport.residual] at hc
  unfold margin at hq
  obtain ⟨h0, h1⟩ := center_unit t i
  by_cases ha : (t, i) ∈ active
  · rw [ite_eq_left ha, abs_le] at hq
    have hq0 := mul_le_mul_of_nonneg_left hq.1 h0
    have hq1 := mul_le_mul_of_nonneg_left hq.2 h0
    have hc0 := mul_le_mul_of_nonneg_left hc.1 (sub_nonneg.mpr h1)
    have hc1 := mul_le_mul_of_nonneg_left hc.2 (sub_nonneg.mpr h1)
    rw [abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      linarith only [hq.1, hc.1, hq0, hq1, hc0, hc1]
  · rw [ite_eq_right ha] at hq
    rw [show hazard center t i = 0 by simp [hazard, ha], zero_mul, sub_zero,
      one_mul, zero_add, abs_le]
    exact ⟨hc, by linarith only [hq, hc.2], by linarith⟩

/-- A concrete rational profile, with uniform estimates over all four
entry phases and all unilateral behavioral replacements. This finite
error bound alone does not imply uniform-equilibrium payoff existence. -/
theorem center_profile (phase : Fin 4) :
    ‖value center phase -
      quittingTerminalPayoff reward (quittingCyclicBehaviorProfile reward cycle phase)‖ ≤
        2 / 10^13 ∧
    (quittingGame reward).IsεAsymptoticNash (quittingTerminalPayoff reward)
      (2 / 10^12) (quittingCyclicBehaviorProfile reward cycle phase) := by
  have h := quittingCyclic_norm_attachment_and_terminalDebt_le
    reward cycle atomCover (value center)
    (by norm_num : (0 : ℝ) ≤ 2 * (69 / 10^16))
    (by norm_num : (0 : ℝ) ≤ 69 / 10^16)
    (fun t i => (endpoint_bounds t i).1)
    (fun t => by
      rw [← isεQuittingRootEndpointNash_iff_isεQuittingRootNash,
        isεQuittingRootEndpointNash_iff_purePayoff_le]
      exact fun i => (endpoint_bounds t i).2) phase
  obtain ⟨i, hmax⟩ := atomCover.exists_floor_eq_maxFloor
  rw [← hmax] at h
  constructor
  · rw [quittingTerminalPayoff_cyclicBehaviorProfile]
    exact h.1.trans (by norm_num [atomCover])
  · intro who deviation
    have hd : quittingTerminalDeviationDebt reward
        (quittingCyclicBehaviorProfile reward cycle phase) who ≤ 2 / 10^12 :=
      (h.2 who).trans (by norm_num [atomCover])
    exact (quittingTerminalPayoff_update_le_continuationBestResponseValue
      reward _ who deviation).trans (sub_le_iff_le_add'.mp hd)

/-- Opponents absorb with probability at least nine tenths in one tour,
even when the tested player never acts. -/
theorem rival_survival (i : Fin 4) :
    (∏ t, quittingStationaryFixedOpponentsContinueMass (cycle t) i) ≤ 1 / 10 := by
  rw [cycle, prod_quittingStationaryFixedOpponentsContinueMass_quittingBlockCycle]
  fin_cases i <;>
    norm_num +decide [quittingBlockDeletedHazard, Math.PMFProduct.continueMass,
      Fin.prod_univ_succ, Function.update, center_hazard, seed]

/-- At each positive horizon the rational profile incurs an additional
uniform error of at most `160 / T` against all behavioral replacements. -/
theorem center_horizon (phase : Fin 4) (T : ℕ) (hT : 0 < T) :
    (quittingGame reward).IsεHorizonNash none T (2 / 10^12 + 160 / T)
      (quittingCyclicBehaviorProfile reward cycle phase) := by
  let profile := quittingCyclicBehaviorProfile reward cycle phase
  have hcost (i : Fin 4) :
      18 * quittingOpponentLiveCesaro reward profile i T ≤ 80 / T := by
    have hsurv := rival_survival i
    have hlt := hsurv.trans_lt (by norm_num : (1 : ℝ) / 10 < 1)
    have h := quittingOpponentLiveCesaro_cyclicBehaviorProfile_le reward cycle phase i T hlt
    apply (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 18)).trans
    rw [← mul_div_assoc, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (div_le_iff₀ (sub_pos.mpr hlt)).mpr
    push_cast
    linarith only [hsurv]
  rw [show (2 : ℝ) / 10^12 + 160 / T = 2 / 10^12 + 80 / T + 80 / T by ring]
  apply (center_profile phase).2.isεHorizonNash_of_explicitBounds
  · intro i
    exact (abs_finiteAveragePayoff_sub_terminal_le_opponentLiveCesaro reward profile i T
      hT 18 (by norm_num) (fun S => reward_bound S i)).trans (hcost i)
  · intro i deviation
    have h := abs_finiteAveragePayoff_update_sub_terminal_le_opponentLiveCesaro
      reward profile i deviation T hT 18 (fun S => reward_bound S i)
    exact sub_le_iff_le_add'.mp ((abs_le.mp h).2.trans (hcost i))

/-- A sufficient numerical condition for an exact solution in the
radius `10⁻⁹` box. An approximate inverse is enough. The norm of the center
correction, support, quiet comparisons and all semantic conditions follow
from the verified data. -/
theorem exists_exact_of_jacobian_bound
    (P : (Coord active → ℝ) →L[ℝ] (Coord active → ℝ))
    (hP : ‖P‖ ≤ 35)
    (hjac : ∀ x ∈ closedBall center (1 / 10^9),
      ‖1 - P.comp (fderiv ℝ (PeriodicSupport.residual reward) x)‖ ≤ 1 / 2) :
    ∃ x ∈ closedBall center (1 / 10^9), PeriodicSupport.residual reward x = 0 ∧
      ∃ roots : Fin 4 → Fin 4 → PMF Bool,
        (∀ t i, (roots t i true).toReal = hazard x t i) ∧
        ∀ phase, quittingTerminalPayoff reward
            (quittingCyclicBehaviorProfile reward roots phase) = value x phase ∧
          (quittingGame reward).IsεAsymptoticNash (quittingTerminalPayoff reward) 0
            (quittingCyclicBehaviorProfile reward roots phase) ∧
          (quittingGame reward).IsUniformEquilibriumPayoff none (value x phase) := by
  apply exists_equilibrium_of_preconditioned_bounds reward center (1 / 10^9) 18 P
    (1 / 2) (by norm_num) (by norm_num) reward_bound cover
  · intro a
    have h := interior a
    constructor <;> linarith only [h.1, h.2]
  · intro t i hi
    have h := center_quit_bounds t i
    rw [ite_eq_right hi] at h
    exact le_trans (by norm_num) h
  · intro x hx
    simpa using hjac x hx
  · apply (P.le_opNorm _).trans
    exact (mul_le_mul hP center_residual (norm_nonneg _) (by norm_num)).trans (by norm_num)

end GameTheory.E3PeriodicSupport
