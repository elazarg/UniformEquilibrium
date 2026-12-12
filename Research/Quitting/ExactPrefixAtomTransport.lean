/-
Copyright (c) 2026 GameTheory contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: GameTheory contributors
-/

import UniformEquilibrium.Quitting.Root.FiniteWordSemanticSplice
import UniformEquilibrium.Quitting.Root.LiteralRootStackSurvival
import UniformEquilibrium.Diagnostics.Quitting.TerminalSemanticPositiveSlopeRectangle
import UniformEquilibrium.Diagnostics.Quitting.TerminalSemanticResetIncidenceReturn

/-!
# Exact transport of terminal atoms through a common literal prefix

The exact-prefix chronology and the stopping-law atom decoder meet through a
simple affine identity.  If the same finite root word is placed in front of
every endpoint of a payoff difference or four-profile rectangle, all fresh
prefix absorption cancels.  The old terminal atom is multiplied by exactly
the joint survival of the word.

Thus the multi-active conclusion that joint survival tends to one really does
preserve the fixed literal atom through the exact prefix stack.  This is a
terminal-law transport statement; it does not assert that the same roots stay
exact Nash after changing the suffix endpoint.
-/

noncomputable section

namespace GameTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A common literal root stack scales the difference of two old outcome-law
coordinates by exactly its joint survival. -/
theorem quittingTerminalOutcomeMass_literalRootStack_sub_eq
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι)
    (roots : List (ι → PMF Bool))
    (first second : (quittingGame reward).BehaviorProfile)
    (outcome : QuittingTerminalOutcome ι) :
    quittingTerminalOutcomeMass reward
          (quittingLiteralRootStackProfile reward roots first) outcome -
        quittingTerminalOutcomeMass reward
          (quittingLiteralRootStackProfile reward roots second) outcome =
      quittingLiteralRootStackJointSurvival roots *
        (quittingTerminalOutcomeMass reward first outcome -
          quittingTerminalOutcomeMass reward second outcome) := by
  induction roots with
  | nil => simp [quittingLiteralRootStackJointSurvival]
  | cons root roots ih =>
      simp only [quittingLiteralRootStackProfile_cons,
        quittingTerminalOutcomeMass_rootThenContinuation]
      cases outcome <;>
        simp only [quittingLiteralRootStackJointSurvival, List.map_cons,
          List.prod_cons] at ih ⊢ <;>
        linear_combination (quittingStationaryContinueMass root) * ih

/-- The same cancellation holds for a four-law rectangle. -/
theorem quittingTerminalOutcomeMass_literalRootStack_rectangle_eq
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι)
    (roots : List (ι → PMF Bool))
    (x00 x01 x10 x11 : (quittingGame reward).BehaviorProfile)
    (outcome : QuittingTerminalOutcome ι) :
    quittingTerminalOutcomeMass reward
          (quittingLiteralRootStackProfile reward roots x11) outcome -
        quittingTerminalOutcomeMass reward
          (quittingLiteralRootStackProfile reward roots x10) outcome -
        quittingTerminalOutcomeMass reward
          (quittingLiteralRootStackProfile reward roots x01) outcome +
        quittingTerminalOutcomeMass reward
          (quittingLiteralRootStackProfile reward roots x00) outcome =
      quittingLiteralRootStackJointSurvival roots *
        (quittingTerminalOutcomeMass reward x11 outcome -
          quittingTerminalOutcomeMass reward x10 outcome -
          quittingTerminalOutcomeMass reward x01 outcome +
          quittingTerminalOutcomeMass reward x00 outcome) := by
  induction roots with
  | nil => simp [quittingLiteralRootStackJointSurvival]
  | cons root roots ih =>
      simp only [quittingLiteralRootStackProfile_cons,
        quittingTerminalOutcomeMass_rootThenContinuation]
      cases outcome <;>
        simp only [quittingLiteralRootStackJointSurvival, List.map_cons,
          List.prod_cons] at ih ⊢ <;>
        linear_combination (quittingStationaryContinueMass root) * ih

/-- **Common-prefix atom transport.**  Both two-profile payoff atoms and
four-profile rectangle atoms are transported exactly by the joint-survival
factor of a common literal root stack. -/
theorem quittingTerminalAtoms_literalRootStack_eq_jointSurvival_mul
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι)
    (roots : List (ι → PMF Bool))
    (x00 x01 x10 x11 : (quittingGame reward).BehaviorProfile)
    (observer : ι) (outcome : QuittingTerminalOutcome ι) :
    quittingTerminalPayoffDifferenceAtom reward
          (quittingLiteralRootStackProfile reward roots x00)
          (quittingLiteralRootStackProfile reward roots x01)
          observer outcome =
        quittingLiteralRootStackJointSurvival roots *
          quittingTerminalPayoffDifferenceAtom reward x00 x01 observer
            outcome ∧
      quittingTerminalPayoffRectangleAtom reward
          (quittingLiteralRootStackProfile reward roots x00)
          (quittingLiteralRootStackProfile reward roots x01)
          (quittingLiteralRootStackProfile reward roots x10)
          (quittingLiteralRootStackProfile reward roots x11)
          observer outcome =
        quittingLiteralRootStackJointSurvival roots *
          quittingTerminalPayoffRectangleAtom reward x00 x01 x10 x11
            observer outcome := by
  constructor
  · unfold quittingTerminalPayoffDifferenceAtom
    rw [quittingTerminalOutcomeMass_literalRootStack_sub_eq]
    ring
  · unfold quittingTerminalPayoffRectangleAtom
    rw [quittingTerminalOutcomeMass_literalRootStack_rectangle_eq]
    ring

omit [DecidableEq ι] in
/-- The joint Never probability factors across a literal finite cut. -/
theorem quittingLiveMassLimit_literalRootStack
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι)
    (roots : List (ι → PMF Bool)) (tail : (quittingGame reward).BehaviorProfile) :
    quittingLiveMassLimit reward (quittingLiteralRootStackProfile reward roots tail) =
      quittingLiteralRootStackJointSurvival roots * quittingLiveMassLimit reward tail := by
  induction roots with
  | nil => simp [quittingLiteralRootStackProfile, quittingLiteralRootStackJointSurvival]
  | cons root roots ih =>
    rw [quittingLiteralRootStackProfile_cons, quittingLiveMassLimit_rootThenContinuation, ih]
    simp [quittingLiteralRootStackJointSurvival, mul_assoc]

/-- A uniform quadratic price floor bounds the signed payoff gain of replacing an actual
suffix. The original root's excess debt remains explicit at finite rank. -/
theorem quittingLiteralRootStack_quadraticPrice_graft_le
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι)
    (roots : List (ι → PMF Bool)) (old fresh : (quittingGame reward).BehaviorProfile)
    (m c v : ℝ) (floor : ∀ p, m + c * (quittingLiveMassLimit reward p - v)^2 ≤
      quittingTerminalDebtSum reward p) :
    c * (quittingLiteralRootStackJointSurvival roots * quittingLiveMassLimit reward fresh - v)^2 +
        quittingLiteralRootStackJointSurvival roots *
          (∑ i, (quittingTerminalPayoff reward fresh i - quittingTerminalPayoff reward old i)) ≤
      quittingTerminalDebtSum reward (quittingLiteralRootStackProfile reward roots old) - m +
        ∑ i, quittingLiteralRootStackOpponentSurvival roots i *
          max 0 (quittingContinuationBestResponseValue reward fresh i -
            quittingContinuationBestResponseValue reward old i) := by
  let stack := quittingLiteralRootStackProfile reward roots
  have hcoord (i : ι) :
      quittingTerminalDeviationDebt reward (stack fresh) i +
          quittingLiteralRootStackJointSurvival roots *
            (quittingTerminalPayoff reward fresh i - quittingTerminalPayoff reward old i) ≤
        quittingTerminalDeviationDebt reward (stack old) i +
          quittingLiteralRootStackOpponentSurvival roots i *
            max 0 (quittingContinuationBestResponseValue reward fresh i -
              quittingContinuationBestResponseValue reward old i) := by
    have hc := quittingFiniteRootWordCap_sub_le_opponentSurvival_mul_posPart reward roots i
      (quittingContinuationBestResponseValue reward fresh i)
      (quittingContinuationBestResponseValue reward old i)
    have hp := quittingFiniteRootWordPayoff_sub_eq_jointSurvival_mul reward roots
      (quittingTerminalPayoff reward fresh) (quittingTerminalPayoff reward old) i
    unfold quittingTerminalDeviationDebt stack
    simp only [quittingContinuationBestResponseValue_literalRootStack_eq_capFold,
      quittingTerminalPayoff_literalRootStack_eq_wordPayoff]
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hcoord i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hfloor := floor (stack fresh)
  dsimp only [stack] at hfloor hsum
  rw [quittingLiveMassLimit_literalRootStack] at hfloor
  unfold quittingTerminalDebtSum at hfloor ⊢
  linarith


open Filter
open scoped Topology

/-- A limiting cut record realized by actual finite prefixes and behavioral tails on one table.
The original whole-profile debt converges to the specified level. -/
structure QuittingPooledPhysicalCut
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι) (m : ℝ) where
  roots : ℕ → List (ι → PMF Bool)
  tail : ℕ → (quittingGame reward).BehaviorProfile
  reach : ℝ
  never : ℝ
  assigned : ℝ
  cap : ι → ℝ
  reach_lim : Tendsto (fun n ↦ quittingLiteralRootStackJointSurvival (roots n)) atTop (𝓝 reach)
  never_lim : Tendsto (fun n ↦ quittingLiveMassLimit reward (tail n)) atTop (𝓝 never)
  assigned_lim : Tendsto (fun n ↦ ∑ i, quittingTerminalPayoff reward (tail n) i) atTop (𝓝 assigned)
  cap_lim : ∀ i, Tendsto (fun n ↦ quittingContinuationBestResponseValue reward (tail n) i)
    atTop (𝓝 (cap i))
  debt_lim : Tendsto (fun n ↦ quittingTerminalDebtSum reward
    (quittingLiteralRootStackProfile reward (roots n) (tail n))) atTop (𝓝 m)

namespace QuittingPooledPhysicalCut

variable {reward : {S : Finset ι // S.Nonempty} → Payoff ι} {m c v : ℝ}

/-- Passage to limits for two independently realized cuts, using the unit bound on rival reach. -/
theorem graft_le (x y : QuittingPooledPhysicalCut reward m)
    (floor : ∀ p, m + c * (quittingLiveMassLimit reward p - v)^2 ≤
      quittingTerminalDebtSum reward p) :
    c * (x.reach * y.never - v)^2 + x.reach * (y.assigned - x.assigned) ≤
      ∑ i, max 0 (y.cap i - x.cap i) := by
  have hleft := (tendsto_const_nhds (x := c) |>.mul
    (((x.reach_lim.mul y.never_lim).sub_const v).pow 2)).add
      (x.reach_lim.mul (y.assigned_lim.sub x.assigned_lim))
  have hright := (x.debt_lim.sub_const m).add
    (tendsto_finsetSum Finset.univ (fun i _ ↦
      (tendsto_const_nhds (x := (0 : ℝ))).max ((y.cap_lim i).sub (x.cap_lim i))))
  simpa only [sub_self, zero_add] using le_of_tendsto_of_tendsto' hleft hright (fun n ↦ by
    have h := quittingLiteralRootStack_quadraticPrice_graft_le reward (x.roots n)
      (x.tail n) (y.tail n) m c v floor
    simp only [Finset.sum_sub_distrib] at h
    refine h.trans (add_le_add le_rfl (Finset.sum_le_sum (fun i _ ↦ ?_)))
    exact mul_le_of_le_one_left (le_max_left _ _)
      (quittingLiteralRootStackOpponentSurvival_le_one _ _))

/-- At positive price curvature every realizing sequence has the same root Never mass. -/
theorem reach_mul_never (x : QuittingPooledPhysicalCut reward m) (hc : 0 < c)
    (floor : ∀ p, m + c * (quittingLiveMassLimit reward p - v)^2 ≤
      quittingTerminalDebtSum reward p) : x.reach * x.never = v := by
  have h := x.graft_le x floor
  simp only [sub_self, mul_zero, add_zero, max_self, Finset.sum_const_zero] at h
  have hz := nonpos_of_mul_nonpos_right h hc
  nlinarith [sq_nonneg (x.reach * x.never - v)]

/-- On a positive-Never price floor equal cap vectors force equal aggregate assigned payoffs
and equal conditional Never masses, even for cuts from unrelated sequences. -/
theorem assigned_never_eq_of_cap_eq (x y : QuittingPooledPhysicalCut reward m)
    (hc : 0 < c) (hv : 0 < v)
    (floor : ∀ p, m + c * (quittingLiveMassLimit reward p - v)^2 ≤
      quittingTerminalDebtSum reward p) (heq : x.cap = y.cap) :
    x.assigned = y.assigned ∧ x.never = y.never := by
  have reach_pos (z : QuittingPooledPhysicalCut reward m) : 0 < z.reach := by
    have h := le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := (0 : ℝ))) z.reach_lim
      (fun n ↦ quittingLiteralRootStackJointSurvival_nonneg (z.roots n))
    exact lt_of_le_of_ne h (fun he ↦ by
      have hprod := z.reach_mul_never hc floor
      rw [← he, zero_mul] at hprod
      linarith)
  have directed (a b : QuittingPooledPhysicalCut reward m) (hab : a.cap = b.cap) :
      c * (a.reach * b.never - v)^2 + a.reach * (b.assigned - a.assigned) ≤ 0 := by
    simpa only [hab, sub_self, max_self, Finset.sum_const_zero] using a.graft_le b floor
  have order (a b : QuittingPooledPhysicalCut reward m) (hab : a.cap = b.cap) :
      b.assigned ≤ a.assigned := by
    have h := directed a b hab
    have hmul : a.reach * (b.assigned - a.assigned) ≤ 0 := by
      linarith [mul_nonneg hc.le (sq_nonneg (a.reach * b.never - v))]
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hmul (reach_pos a))
  have ha := le_antisymm (order y x heq.symm) (order x y heq)
  refine ⟨ha, ?_⟩
  have h := directed x y heq
  rw [ha, sub_self, mul_zero, add_zero] at h
  have hz := nonpos_of_mul_nonpos_right h hc
  have hh : x.reach * y.never = v := by nlinarith [sq_nonneg (x.reach * y.never - v)]
  exact mul_left_cancel₀ (reach_pos x).ne' ((x.reach_mul_never hc floor).trans hh.symm)

/-- The squared difference of the two conditional Never probabilities is bounded by the
coordinatewise cap distance, with the same constant for all pooled cut records. -/
theorem never_modulus (x y : QuittingPooledPhysicalCut reward m) (hc : 0 < c) (hv : 0 < v)
    (floor : ∀ p, m + c * (quittingLiveMassLimit reward p - v)^2 ≤
      quittingTerminalDebtSum reward p) :
    2 * c * v^2 * (y.never - x.never)^2 ≤ ∑ i, |y.cap i - x.cap i| := by
  have side (a b : QuittingPooledPhysicalCut reward m) :
      c * v^2 * (b.never - a.never)^2 + v * (b.assigned - a.assigned) ≤
        ∑ i, max 0 (b.cap i - a.cap i) := by
    have hprod := a.reach_mul_never hc floor
    have hnever : a.never ≤ 1 := le_of_tendsto_of_tendsto' a.never_lim tendsto_const_nhds
      (fun n ↦ (quittingLiveMassLimit_le reward (a.tail n) 0).trans
        (quittingLiveMass_le_one reward (a.tail n) 0))
    have hr : 0 ≤ a.reach := le_of_tendsto_of_tendsto' tendsto_const_nhds a.reach_lim
      (fun n ↦ quittingLiteralRootStackJointSurvival_nonneg (a.roots n))
    have hvr : v ≤ a.reach := hprod ▸ mul_le_of_le_one_right hr hnever
    have hh := a.graft_le b floor
    rw [show a.reach * b.never - v = a.reach * (b.never - a.never) by
      rw [mul_sub, hprod]] at hh
    apply le_of_mul_le_mul_left _ (hv.trans_le hvr)
    calc
      _ ≤ v * (c * (a.reach * (b.never - a.never))^2 +
          a.reach * (b.assigned - a.assigned)) := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hvr)
          (mul_nonneg (mul_nonneg (mul_nonneg hr hv.le) hc.le)
            (sq_nonneg (b.never - a.never)))]
      _ ≤ v * ∑ i, max 0 (b.cap i - a.cap i) := mul_le_mul_of_nonneg_left hh hv.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hvr (Finset.sum_nonneg fun i _ ↦ le_max_left _ _)
  have h := add_le_add (side x y) (side y x)
  rw [← Finset.sum_add_distrib] at h
  have habs (i : ι) : max 0 (y.cap i - x.cap i) + max 0 (x.cap i - y.cap i) =
      |y.cap i - x.cap i| := by
    rcases le_total (x.cap i) (y.cap i) with hi | hi
    · simp [max_eq_right (sub_nonneg.mpr hi), max_eq_left (sub_nonpos.mpr hi),
        abs_of_nonneg (sub_nonneg.mpr hi)]
    · simp [max_eq_left (sub_nonpos.mpr hi), max_eq_right (sub_nonneg.mpr hi),
        abs_of_nonpos (sub_nonpos.mpr hi)]
  simp only [habs] at h
  linarith

end QuittingPooledPhysicalCut

end GameTheory
