/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import MathUE.KrawczykBridge
import Mathlib.Analysis.Calculus.MeanValue
import UniformEquilibrium.Quitting.Cycles.PeriodThreeClearedGap
import UniformEquilibrium.Quitting.Root.EndpointOpponentStability

/-!
# Sparse endpoint equations for periodic quitting profiles

Use one unknown per active hazard and one per phase and recipient. The equations
price every Continue action and only the active Quit actions. Quiet slots carry
inequalities. Opponent coverage of the support supplies absorption even after
any one player deviates. A contraction certificate in these coordinates can
therefore select a true local root and a uniform payoff at every phase.
-/

noncomputable section

namespace GameTheory.PeriodicSupport

open Metric Math.PMFProduct _root_.Math.Probability Math.ProbabilityMassFunction
open scoped NNReal

variable {ι : Type} {m : ℕ}

/-- The first summand indexes active hazards and the second indexes all values. -/
abbrev Coord (active : Finset (Fin (m + 1) × ι)) :=
  ↥active ⊕ (Fin (m + 1) × ι)

variable {active : Finset (Fin (m + 1) × ι)}

def value (x : Coord active → ℝ) (t : Fin (m + 1)) (i : ι) : ℝ :=
  x (.inr (t, i))

variable [DecidableEq ι]

def hazard (x : Coord active → ℝ) (t : Fin (m + 1)) (i : ι) : ℝ :=
  if h : (t, i) ∈ active then x (.inl ⟨(t, i), h⟩) else 0

variable [Fintype ι]
variable (reward : {S : Finset ι // S.Nonempty} → Payoff ι)

/-- The Quit margin is required to vanish on active slots only. -/
def margin (x : Coord active → ℝ) (t : Fin (m + 1)) (i : ι) : ℝ :=
  value x t i - sigmaValue (weightOfReward reward) (hazard x t) i

/-- Polynomial equations on the full ambient space, without clipping hazards. -/
def residual (x : Coord active → ℝ) : Coord active → ℝ
  | .inl a => margin reward x a.val.1 a.val.2
  | .inr (t, i) => value x t i -
      gammaValue (weightOfReward reward) (hazard x t) i (value x (finRotate (m + 1) t) i)

omit [Fintype ι] in
@[fun_prop] private theorem differentiable_hazard (t : Fin (m + 1)) (i : ι) :
    Differentiable ℝ (fun x : Coord active → ℝ => hazard x t i) := by
  unfold hazard
  split_ifs <;> fun_prop

theorem differentiable_residual :
    Differentiable ℝ (residual (active := active) reward) := by
  apply differentiable_pi.mpr
  rintro (a | ⟨t, i⟩)
  · change Differentiable ℝ (fun x : Coord active → ℝ => margin reward x a.val.1 a.val.2)
    unfold margin value sigmaValue
    fun_prop
  · change Differentiable ℝ (fun x : Coord active → ℝ => value x t i -
      gammaValue (weightOfReward reward) (hazard x t) i (value x (finRotate (m + 1) t) i))
    unfold gammaValue excludedValue continueMassExcl value
    fun_prop

/-- A root gives a literal periodic profile with the declared probabilities
and values, for every starting phase. No sign restriction is placed on rewards. -/
theorem compile
    (x : Coord active → ℝ)
    (hcover : ∀ i : ι, ∃ t j, (t, j) ∈ active ∧ j ≠ i)
    (hunit : ∀ a : ↥active, x (.inl a) ∈ Set.Ioc (0 : ℝ) 1)
    (hquiet : ∀ t i, (t, i) ∉ active → 0 ≤ margin reward x t i)
    (hroot : residual reward x = 0) :
    ∃ cycle : Fin (m + 1) → ι → PMF Bool,
      (∀ t i, (cycle t i true).toReal = hazard x t i) ∧
      ∀ phase, quittingTerminalPayoff reward
          (quittingCyclicBehaviorProfile reward cycle phase) = value x phase ∧
        (quittingGame reward).IsεAsymptoticNash (quittingTerminalPayoff reward) 0
          (quittingCyclicBehaviorProfile reward cycle phase) ∧
        (quittingGame reward).IsUniformEquilibriumPayoff none (value x phase) := by
  have hu (t : Fin (m + 1)) (i : ι) : hazard x t i ∈ Set.Icc (0 : ℝ) 1 := by
    unfold hazard
    split
    · rename_i h
      exact ⟨(hunit ⟨_, h⟩).1.le, (hunit ⟨_, h⟩).2⟩
    · exact ⟨le_rfl, zero_le_one⟩
  let cycle := quittingBlockCycle (hazard x) (fun t i => (hu t i).1) (fun t i => (hu t i).2)
  have hcontracts (i : ι) :
      (∏ t, quittingStationaryFixedOpponentsContinueMass (cycle t) i) < 1 := by
    obtain ⟨t, j, ha, hne⟩ := hcover i
    apply prod_fixedOpponentsContinueMass_quittingBlockCycle_lt_one_of_pos _ _ i j t hne
    rw [hazard, dite_eq_left ha]
    exact (hunit _).1
  have hc (t : Fin (m + 1)) (i : ι) :
      quittingRootContinuePayoff reward (value x (finRotate (m + 1) t)) (cycle t) i =
        value x t i := by
    rw [quittingRootContinuePayoff_eq_gammaValue, hazardOfRoot_quittingBlockCycle]
    exact (sub_eq_zero.mp (congrFun hroot (.inr (t, i)))).symm
  have hq (t : Fin (m + 1)) (i : ι) :
      margin reward x t i = value x t i -
        quittingRootQuitPayoff reward (value x (finRotate (m + 1) t)) (cycle t) i := by
    rw [quittingRootQuitPayoff_eq_sigmaValue, hazardOfRoot_quittingBlockCycle]
    rfl
  have ha (t : Fin (m + 1)) (i : ι) (h : (t, i) ∈ active) : margin reward x t i = 0 :=
    congrFun hroot (.inl ⟨_, h⟩)
  have hpolicy (t : Fin (m + 1)) :
      value x t = quittingRootSuccessorPayoff reward (value x (finRotate (m + 1) t))
        (cycle t) := by
    funext i
    rw [quittingRootSuccessorPayoff_eq_endpointMix, hc, quittingBlockCycle_true,
      quittingBlockCycle_false]
    by_cases h : (t, i) ∈ active
    · rw [← sub_eq_zero.mp ((hq t i).symm.trans (ha t i h))]
      ring
    · simp [hazard, h]
  have hnash (t : Fin (m + 1)) :
      IsεQuittingRootNash reward (value x (finRotate (m + 1) t)) 0 (cycle t) := by
    rw [← isZeroQuittingRootEndpointNash_iff_isZeroQuittingRootNash,
      isεQuittingRootEndpointNash_iff_purePayoff_le, ← hpolicy]
    intro i
    rw [hc, add_zero]
    refine ⟨sub_nonneg.mp ?_, le_rfl⟩
    rw [← hq]
    by_cases h : (t, i) ∈ active
    · exact (ha t i h).ge
    · exact hquiet t i h
  have hv := eq_quittingCyclicTerminalValue_of_rootSuccessorPayoff
    reward cycle (value x) hpolicy hcontracts
  refine ⟨cycle, fun t i => quittingBlockCycle_true _ _ t i, fun phase => ⟨?_, ?_, ?_⟩⟩
  · funext i
    rw [quittingTerminalPayoff_cyclicBehaviorProfile, ← hv]
  · exact isZeroAsymptoticNash_quittingCyclicBehaviorProfile_of_certificate
      reward cycle (value x) phase hpolicy hnash hcontracts
  · rw [hv]
    exact isUniformEquilibriumPayoff_quittingCyclicTerminalValue_of_certificate
      reward cycle (value x) phase hpolicy hnash hcontracts

/-- Derive the quiet inequality on an entire ball from one center test. Only
opponents' hazards enter the Quit offer. -/
theorem margin_nonneg_of_center
    (center x : Coord active → ℝ) (t : Fin (m + 1)) (i : ι)
    {bound radius : ℝ}
    (hbound : ∀ terminal j, |reward terminal j| ≤ bound)
    (hx : x ∈ closedBall center radius)
    (hunit : ∀ y ∈ closedBall center radius, ∀ u j, hazard y u j ∈ Set.Icc (0 : ℝ) 1)
    (hmargin : radius + 2 * bound * (((Fintype.card ι - 1 : ℕ) : ℝ) * radius) ≤
      margin reward center t i) :
    0 ≤ margin reward x t i := by
  have hr := (dist_nonneg (x := x) (y := center)).trans (mem_closedBall.mp hx)
  have hb := (abs_nonneg _).trans (hbound (quittingSingletonTerminal i) i)
  have hcoord (a : Coord active) : |x a - center a| ≤ radius := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist x center a).trans (mem_closedBall.mp hx)
  have hxc := hunit x hx
  have hcc := hunit center (mem_closedBall_self hr)
  let first := quittingBlockCycle (hazard x)
    (fun u j => (hxc u j).1) (fun u j => (hxc u j).2) t
  let second := quittingBlockCycle (hazard center)
    (fun u j => (hcc u j).1) (fun u j => (hcc u j).2) t
  have htv : quittingRootOpponentTVSum first second i ≤
      ((Fintype.card ι - 1 : ℕ) : ℝ) * radius := by
    unfold quittingRootOpponentTVSum
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase i, radius := by
        apply Finset.sum_le_sum
        intro j _
        rw [pmfTV_bool_eq_abs_apply_true, quittingBlockCycle_true, quittingBlockCycle_true]
        by_cases h : (t, j) ∈ active
        · simpa only [hazard, dite_eq_left h] using hcoord (.inl ⟨_, h⟩)
        · simpa [hazard, h] using hr
      _ = _ := by simp [Finset.card_erase_of_mem]
  have hquit := (abs_quittingRootQuitPayoff_sub_le_opponentTVSum
    reward 0 first second i hbound (fun _ => by simpa using hb)).trans
      (mul_le_mul_of_nonneg_left htv (by positivity))
  rw [quittingRootQuitPayoff_eq_sigmaValue, quittingRootQuitPayoff_eq_sigmaValue,
    hazardOfRoot_quittingBlockCycle, hazardOfRoot_quittingBlockCycle] at hquit
  have hv : |value x t i - value center t i| ≤ radius := hcoord (.inr (t, i))
  unfold margin at hmargin ⊢
  linarith only [hmargin, (abs_le.mp hquit).2, (abs_le.mp hv).1]

/-- A square preconditioner can be rounded. Bounding the derivative of the
step below one proves its injectivity without a determinant calculation.
The only full-box estimate concerns the derivative of the step. -/
theorem exists_equilibrium_of_preconditioned_bounds
    (center : Coord active → ℝ) (radius : ℝ) (bound : ℝ)
    (P : (Coord active → ℝ) →L[ℝ] (Coord active → ℝ)) (c : ℝ≥0)
    (hr : 0 ≤ radius) (hc : c < 1)
    (hbound : ∀ terminal j, |reward terminal j| ≤ bound)
    (hcover : ∀ i : ι, ∃ t j, (t, j) ∈ active ∧ j ≠ i)
    (hinterior : ∀ a : ↥active, radius < center (.inl a) ∧ center (.inl a) + radius ≤ 1)
    (hquiet : ∀ t i, (t, i) ∉ active →
      radius + 2 * bound * (((Fintype.card ι - 1 : ℕ) : ℝ) * radius) ≤
        margin reward center t i)
    (hjac : ∀ x ∈ closedBall center radius,
      ‖1 - P.comp (fderiv ℝ (residual reward) x)‖ ≤ (c : ℝ))
    (hcorr : ‖P (residual reward center)‖ ≤ (1 - (c : ℝ)) * radius) :
    ∃ x ∈ closedBall center radius, residual reward x = 0 ∧
      ∃ cycle : Fin (m + 1) → ι → PMF Bool,
        (∀ t i, (cycle t i true).toReal = hazard x t i) ∧
        ∀ phase, quittingTerminalPayoff reward
            (quittingCyclicBehaviorProfile reward cycle phase) = value x phase ∧
          (quittingGame reward).IsεAsymptoticNash (quittingTerminalPayoff reward) 0
            (quittingCyclicBehaviorProfile reward cycle phase) ∧
          (quittingGame reward).IsUniformEquilibriumPayoff none (value x phase) := by
  have hinj := Math.preconditioner_injective_of_norm_one_sub_comp_lt_one P
    (fderiv ℝ (residual reward) center)
    ((hjac center (mem_closedBall_self hr)).trans_lt (by exact_mod_cast hc))
  have hlip : LipschitzOnWith c (fun x => x - P (residual reward x))
      (closedBall center radius) := by
    apply (convex_closedBall center radius).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (f' := fun x => 1 - P.comp (fderiv ℝ (residual reward) x))
    · intro x _
      exact ((hasFDerivAt_id x).sub
        (P.hasFDerivAt.comp x (differentiable_residual reward x).hasFDerivAt)).hasFDerivWithinAt
    · intro x hx
      exact_mod_cast hjac x hx
  obtain ⟨x, hx, hzero⟩ := Math.exists_zero_in_closedBall_of_preconditioned_contraction
    (residual reward) P.toLinearMap center radius c hr hc hinj hlip hcorr
  have hu (y : Coord active → ℝ) (hy : y ∈ closedBall center radius) (a : ↥active) :
      y (.inl a) ∈ Set.Ioc (0 : ℝ) 1 := by
    have h := (dist_le_pi_dist y center (.inl a)).trans (mem_closedBall.mp hy)
    rw [Real.dist_eq, abs_le] at h
    obtain ⟨hlo, hhi⟩ := hinterior a
    constructor <;> linarith only [h.1, h.2, hlo, hhi]
  refine ⟨x, hx, hzero, compile reward x hcover (hu x hx) ?_ hzero⟩
  intro t i hi
  apply margin_nonneg_of_center reward center x t i hbound hx _ (hquiet t i hi)
  intro y hy u j
  unfold hazard
  split
  · rename_i h
    exact ⟨(hu y hy ⟨_, h⟩).1.le, (hu y hy ⟨_, h⟩).2⟩
  · exact ⟨le_rfl, zero_le_one⟩

end GameTheory.PeriodicSupport
