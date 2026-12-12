/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import UniformEquilibrium.Quitting.Classification.FinitePlayer.PotentialExclusion
import UniformEquilibrium.Quitting.Classification.PlayerReindex
import UniformEquilibrium.Quitting.Conjecture.Basic
import UniformEquilibrium.Quitting.Projective.FiniteFailurePotential
import UniformEquilibrium.Quitting.RewardBound

/-! # Uniform equilibrium for finite quitting games -/

noncomputable section

namespace GameTheory

open StochasticGame

private theorem quittingGame_exists_uniformEquilibriumPayoff_fin {n : ℕ} [NeZero n]
    (reward : {S : Finset (Fin n) // S.Nonempty} → Payoff (Fin n)) :
    quittingUniformEquilibriumPayoffConjecture reward := by
  classical
  by_cases hzero : IsQuittingZeroSolo reward
  · exact exists_uniformEquilibriumPayoff_of_zeroSolo reward hzero
  have hpos : ∃ j, 0 < QuittingNormal.solo reward j := by
    simpa only [IsQuittingZeroSolo, not_forall, not_le, QuittingNormal.solo] using hzero
  by_contra hfail
  have hr := abs_reward_le_quittingRewardBound reward
  obtain ⟨H, hH, hpotential⟩ :=
    exists_restrictedExactRootPotential_of_failure reward (quittingRewardBound reward) hr hfail
  exact QuittingFinite.no_exactRootPotential reward hr hpos hH hpotential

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
