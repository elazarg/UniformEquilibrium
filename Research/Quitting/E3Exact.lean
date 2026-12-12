/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import Research.Quitting.E3Derivative
import Research.Quitting.E3Operator
import Research.Quitting.E3PeriodicProfile

/-! # An exact periodic equilibrium for the E3 table -/

noncomputable section

namespace GameTheory.E3PeriodicSupport

open PeriodicSupport QuittingFinFourEndpointRows Math.Finset Function Metric

def inRange (x : Point) : Prop :=
  (∀ t i, hazard x t i ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ t i, |value x t i| ≤ 18)

private theorem near (x : Point) (hx : x ∈ closedBall center (1 / 10^9))
    (k : Coord active) : |x k - center k| ≤ 1 / 10^9 := by
  rw [mem_closedBall, dist_eq_norm] at hx
  exact (norm_le_pi_norm (x - center) k).trans hx

theorem probe_range (x : Point) (hx : x ∈ closedBall center (1 / 10^9))
    (c : Coord active) (b : ℝ) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    inRange (update x c b) := by
  constructor
  · intro t i
    unfold hazard
    split
    · rename_i h
      let a : ↥active := ⟨(t, i), h⟩
      by_cases he : Sum.inl a = c
      · rw [he, update_self]
        exact hb
      rw [update_of_ne he]
      have hv := abs_le.mp (near x hx (.inl a))
      have hi := interior a
      change x (.inl a) ∈ Set.Icc (0 : ℝ) 1
      constructor <;> linarith only [hv.1, hv.2, hi.1, hi.2]
    · exact ⟨le_rfl, zero_le_one⟩
  · intro t i
    unfold value
    by_cases he : Sum.inr (t, i) = c
    · rw [he, update_self, abs_of_nonneg hb.1]
      exact hb.2.trans (by norm_num)
    rw [update_of_ne he]
    have hc : |center (.inr (t, i))| ≤ 4 := by
      fin_cases t <;> fin_cases i <;> norm_num [center, price]
    have hv := abs_le.mp (near x hx (.inr (t, i)))
    rw [abs_le] at hc ⊢
    constructor <;> linarith only [hc.1, hc.2, hv.1, hv.2]

private theorem mass_bounds (x y : Point) (hx : inRange x) (hy : inRange y)
    (hd : ∀ c, |x c - y c| ≤ 1 / 10^9) (t i : Fin 4) (S : Finset (Fin 4)) :
    |opponentCoalitionMass (hazard x t) i S| ≤ 1 ∧
    |opponentCoalitionMass (hazard x t) i S - opponentCoalitionMass (hazard y t) i S| ≤
      4 / 10^9 := by
  let f := fun (z : Point) (j : Fin 4) =>
    if j = i then (1 : ℝ) else if j ∈ S then hazard z t j else 1 - hazard z t j
  have hunit (z : Point) (hz : inRange z) (j : Fin 4) : f z j ∈ Set.Icc (0 : ℝ) 1 := by
    have h := hz.1 t j
    unfold f
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact h
    · constructor <;> linarith only [h.1, h.2]
  have hnear (j : Fin 4) : |hazard x t j - hazard y t j| ≤ 1 / 10^9 := by
    unfold hazard
    split
    · exact hd _
    · norm_num
  constructor
  · change |∏ j, f x j| ≤ 1
    rw [abs_of_nonneg (Finset.prod_nonneg (fun j _ => (hunit x hx j).1))]
    exact Finset.prod_le_one₀ (fun j _ => (hunit x hx j).1) (fun j _ => (hunit x hx j).2)
  · refine (_root_.Math.abs_prod_sub_prod_le_sum_abs Finset.univ (f x) (f y)
      (fun j _ => (hunit x hx j).1) (fun j _ => (hunit x hx j).2)
      (fun j _ => (hunit y hy j).1) (fun j _ => (hunit y hy j).2)).trans ?_
    calc
      _ ≤ ∑ _j : Fin 4, (1 : ℝ) / 10^9 := by
        apply Finset.sum_le_sum
        intro j _
        unfold f
        split_ifs
        · norm_num
        · exact hnear j
        · rw [sub_sub_sub_cancel_left, abs_sub_comm]
          exact hnear j
      _ = _ := by norm_num

private theorem row_close (x y : Point) (hx : inRange x) (hy : inRange y)
    (hd : ∀ c, |x c - y c| ≤ 1 / 10^9) (t i : Fin 4) (quit : Bool) :
    |row x t i quit - row y t i quit| ≤ 1200 / 10^9 := by
  let term := fun (z : Point) (r : Fin 15) =>
    if decide (i ∈ finFourCoalitionOfRow r) = quit then
      opponentCoalitionMass (hazard z t) i (finFourCoalitionOfRow r) * rows r i else 0
  have hterm (r : Fin 15) : |term x r - term y r| ≤ 72 / 10^9 := by
    unfold term
    split
    · rw [← sub_mul, abs_mul]
      have hr : |rows r i| ≤ 18 := by
        simpa [reward] using reward_bound (finFourCoalitionRowEquiv r) i
      exact (mul_le_mul (mass_bounds x y hx hy hd t i _).2 hr (abs_nonneg _)
        (by norm_num)).trans (by norm_num)
    · norm_num
  have hterminal : |∑ r, term x r - ∑ r, term y r| ≤ 1080 / 10^9 := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun r _ => hterm r)).trans (by norm_num))
  let tail := fun z : Point => if quit then 0 else
    opponentCoalitionMass (hazard z t) i ∅ * value z (finRotate 4 t) i
  have htail : |tail x - tail y| ≤ 73 / 10^9 := by
    unfold tail
    split
    · norm_num
    · have hblank := mass_bounds x y hx hy hd t i ∅
      have ht : |value x (finRotate 4 t) i - value y (finRotate 4 t) i| ≤ 1 / 10^9 := hd _
      rw [show ∀ a b c d : ℝ, a * b - c * d = a * (b - d) + (a - c) * d from
        fun _ _ _ _ => by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact (add_le_add
        (mul_le_mul hblank.1 ht (abs_nonneg _) (by norm_num))
        (mul_le_mul hblank.2 (hy.2 _ _) (abs_nonneg _) (by norm_num))).trans (by norm_num)
  change |value x t i - (∑ r, term x r + tail x) -
    (value y t i - (∑ r, term y r + tail y))| ≤ _
  have hv : |value x t i - value y t i| ≤ 1 / 10^9 := hd _
  rw [abs_le] at hv hterminal htail ⊢
  constructor <;> linarith

private theorem probe_close (x : Point) (hx : x ∈ closedBall center (1 / 10^9))
    (c r : Coord active) (b : ℝ) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |PeriodicSupport.residual reward (update x c b) r -
      PeriodicSupport.residual reward (update center c b) r| ≤ 1200 / 10^9 := by
  have hd (k : Coord active) : |update x c b k - update center c b k| ≤ 1 / 10^9 := by
    by_cases h : k = c
    · norm_num [h]
    · rw [update_of_ne h, update_of_ne h]
      exact near x hx k
  have hr := row_close _ _ (probe_range x hx c b hb)
    (probe_range center (mem_closedBall_self (by norm_num)) c b hb) hd
  rcases r with (a | ⟨t, i⟩)
  · rw [row_quit, row_quit]
    exact hr _ _ _
  · rw [row_wait, row_wait]
    exact hr _ _ _

private theorem secants_real (r c : Fin 29) :
    |(fderiv ℝ (PeriodicSupport.residual reward) center) (basis c) (chart r) -
      (linearData r c : ℝ) / 4096| ≤ 1 / 8192 := by
  have h : |4096 * ((intProbe r c 1 : ℝ) - intProbe r c 0) -
      linearData r c * (2 * (scale : ℝ)^5)| ≤ (scale : ℝ)^5 := by
    exact_mod_cast secants_close r c
  rw [intProbe_eq, intProbe_eq, Int.cast_one, Int.cast_zero] at h
  unfold basis
  rw [derivative_eq, Pi.sub_apply]
  norm_num [scale, abs_le] at h ⊢
  constructor <;> linarith only [h.1, h.2]

theorem derivative_close (x : Point) (hx : x ∈ closedBall center (1 / 10^9)) :
    ‖fderiv ℝ (PeriodicSupport.residual reward) x - op linearData‖ ≤ 1 / 100 := by
  refine op_le _ _ (by norm_num) fun r => ?_
  calc
    _ ≤ ∑ _c : Fin 29, (1 : ℝ) / 8000 := by
      apply Finset.sum_le_sum
      intro c _
      have hz := probe_close x hx (chart c) (chart r) 0 ⟨le_rfl, zero_le_one⟩
      have ho := probe_close x hx (chart c) (chart r) 1 ⟨zero_le_one, le_rfl⟩
      have hc := secants_real r c
      rw [sub_apply, Pi.sub_apply, op_basis]
      unfold basis at hc ⊢
      rw [derivative_eq, Pi.sub_apply, abs_le] at hc ⊢
      rw [abs_le] at hz ho
      constructor <;> linarith only [hz.1, hz.2, ho.1, ho.2, hc.1, hc.2]
    _ ≤ _ := by norm_num

theorem jacobian_bound (x : Point) (hx : x ∈ closedBall center (1 / 10^9)) :
    ‖1 - (op inverseData).comp (fderiv ℝ (PeriodicSupport.residual reward) x)‖ ≤ 1 / 2 := by
  let P := op inverseData
  let B := op linearData
  let J : Operator := fderiv ℝ (PeriodicSupport.residual reward) x
  have he : (1 - P.comp J : Operator) = (1 - P.comp B) - P.comp (J - B) := by
    ext v k
    simp
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add op_estimate_bound
    ((P.opNorm_comp_le (J - B)).trans
      (mul_le_mul op_inverse_bound (derivative_close x hx)
        (norm_nonneg _) (by norm_num)))).trans ?_)
  norm_num

/-- A single exact four-phase profile delivers a uniform payoff at each phase. -/
theorem exists_exact :
    ∃ x ∈ closedBall center (1 / 10^9), PeriodicSupport.residual reward x = 0 ∧
      ∃ roots : Fin 4 → Fin 4 → PMF Bool,
        (∀ t i, (roots t i true).toReal = hazard x t i) ∧
        ∀ phase, quittingTerminalPayoff reward
            (quittingCyclicBehaviorProfile reward roots phase) = value x phase ∧
          (quittingGame reward).IsεAsymptoticNash (quittingTerminalPayoff reward) 0
            (quittingCyclicBehaviorProfile reward roots phase) ∧
          (quittingGame reward).IsUniformEquilibriumPayoff none (value x phase) := by
  exact exists_exact_of_jacobian_bound _ op_inverse_bound jacobian_bound

end GameTheory.E3PeriodicSupport
