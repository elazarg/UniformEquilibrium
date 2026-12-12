/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import UniformEquilibrium.Quitting.Classification.FinitePlayer.PotentialExclusion
import UniformEquilibrium.Quitting.Classification.PlayerReindex
import UniformEquilibrium.Quitting.Conjecture.Basic
import UniformEquilibrium.Quitting.Projective.EndpointLimit
import UniformEquilibrium.Quitting.Projective.FiniteFailurePotential
import UniformEquilibrium.Quitting.RewardBound

/-! # Uniform equilibrium for finite quitting games -/

noncomputable section

namespace GameTheory

open StochasticGame

namespace RestrictedPath

open scoped ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : {S : Finset ι // S.Nonempty} → Payoff ι) (M ρ : ℝ)

/-- Bounded weights at one tolerance give smooth descent on the inner box. -/
theorem smooth (hr : ∀ S i, |r S i| ≤ M) (hρ : 0 < ρ)
    (h : ∃ L : ℝ, ∀ x y, ∀ p : (steps r M ρ).Path x y, p.chargeSum ≤ L) :
    ∃ H : Payoff ι → ℝ, ContDiff ℝ ∞ H ∧
      ∀ x ∈ quittingRestrictedBox r (M + 1), ∀ q, IsεQuittingRootNash r x 0 q →
        H (quittingRootSuccessorPayoff r x q) + quittingRootAbsorptionMass q ≤ H x := by
  apply RestrictedPath.exists_smoothPotential_of_finiteBudget (floor := pathFloor r M ρ)
    (fun S i => (hr S i).trans (lt_add_one M).le) hρ
  · intro x hx i
    exact ((def_path_state r M ρ x).mpr
      ⟨fun j => (hx.1 j).trans (lt_add_one _).le, hx.2⟩ i).2
  · obtain ⟨L, hL⟩ := h
    refine ⟨L, ?_⟩
    rintro _ ⟨x, y, p, rfl⟩
    exact hL x y p

/-- A positive solo reward forces unbounded path weights at every tolerance. -/
theorem unbounded_paths {n : ℕ} [NeZero n]
    (reward : {S : Finset (Fin n) // S.Nonempty} → Payoff (Fin n))
    (hr : ∀ S i, |reward S i| ≤ M) (hpos : ∃ j, 0 < QuittingNormal.solo reward j)
    (hρ : 0 < ρ) (L : ℝ) :
    ∃ x y, ∃ p : (steps reward M ρ).Path x y, L < p.chargeSum := by
  by_contra! hb
  obtain ⟨H, hH, hd⟩ := smooth reward M ρ hr hρ ⟨L, hb⟩
  exact QuittingFinite.no_exactRootPotential reward hr hpos (hH.of_le (by norm_num)) hd

end RestrictedPath

private theorem quittingGame_exists_uniformEquilibriumPayoff_fin {n : ℕ} [NeZero n]
    (reward : {S : Finset (Fin n) // S.Nonempty} → Payoff (Fin n)) :
    quittingUniformEquilibriumPayoffConjecture reward := by
  classical
  by_cases hzero : IsQuittingZeroSolo reward
  · exact exists_uniformEquilibriumPayoff_of_zeroSolo reward hzero
  have hpos : ∃ j, 0 < QuittingNormal.solo reward j := by
    simpa only [IsQuittingZeroSolo, not_forall, not_le, QuittingNormal.solo] using hzero
  let M := max 1 (quittingRewardBound reward)
  have hr : ∀ t i, |reward t i| ≤ M :=
    fun t i => (abs_reward_le_quittingRewardBound reward t i).trans (le_max_right _ _)
  exact RestrictedPath.exists_uniformEquilibriumPayoff_of_paths (le_max_left _ _) hr
    (fun ρ => RestrictedPath.unbounded_paths M ρ reward hr hpos)

/-- Every finite quitting game has a uniform-equilibrium payoff. -/
theorem quittingGame_exists_uniformEquilibriumPayoff
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι) :
    quittingUniformEquilibriumPayoffConjecture reward := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hempty =>
    exact exists_uniformEquilibriumPayoff_of_zeroSolo reward (fun i => (hempty.false i).elim)
  | inr hnonempty =>
    let : Nonempty ι := hnonempty
    let : NeZero (Fintype.card ι) := ⟨ne_of_gt Fintype.card_pos⟩
    let e := Fintype.equivFin ι
    exact quittingGame_exists_uniformEquilibriumPayoff_of_reindex e reward
      (quittingGame_exists_uniformEquilibriumPayoff_fin (quittingRewardReindex e reward))

/-- The same uniform payoff is approximated in sup norm at all sufficiently long
horizons, with a bound on gains from every unilateral behavioral deviation. -/
theorem quittingGame_exists_uniformEquilibriumPayoff_explicit
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι) :
    ∃ v : Payoff ι, ∀ ε : ℝ, 0 < ε →
      ∃ (σ : (quittingGame reward).BehaviorProfile) (T₀ : ℕ), 1 ≤ T₀ ∧
        ∀ T : ℕ, T₀ ≤ T →
          ‖(quittingGame reward).finiteAveragePayoff none T σ - v‖ ≤ ε ∧
          ∀ i (τ : (quittingGame reward).BehaviorStrategy i),
            (quittingGame reward).finiteAveragePayoff none T (Function.update σ i τ) i ≤
              (quittingGame reward).finiteAveragePayoff none T σ i + ε := by
  obtain ⟨v, hv⟩ := quittingGame_exists_uniformEquilibriumPayoff reward
  refine ⟨v, fun ε hε => ?_⟩
  obtain ⟨σ, t, hσ⟩ := hv ε hε
  refine ⟨σ, max 1 t, le_max_left _ _, fun T hT => ?_⟩
  obtain ⟨hnash, htarget⟩ := hσ T ((le_max_right 1 t).trans hT)
  refine ⟨(pi_norm_le_iff_of_nonneg hε.le).mpr fun i => ?_, hnash⟩
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using htarget i

end GameTheory
