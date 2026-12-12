/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import UniformEquilibrium.Quitting.Classification.NormalPlayer.PotentialExclusion
import UniformEquilibrium.Quitting.Classification.NormalPlayer.Reindex
import UniformEquilibrium.Quitting.Classification.PlayerReindex
import UniformEquilibrium.Quitting.Projective.NormalFailurePotential
import UniformEquilibrium.Quitting.RewardBound

/-!
# Uniform equilibrium for finite quitting games with all players normal

Failure of uniform-payoff existence gives a smooth potential decreasing by the
absorption charge along exact Nash transitions. The hazard degree obstruction
excludes this potential for every positive number of players.
-/

noncomputable section

namespace GameTheory

open StochasticGame

/-- A quitting game indexed by a nonempty `Fin n` has a uniform-equilibrium
payoff if every player is punishment-normal. -/
theorem quittingGame_exists_uniformEquilibriumPayoff_fin_of_all_normal
    {n : ℕ} [NeZero n]
    (reward : {S : Finset (Fin n) // S.Nonempty} → Payoff (Fin n))
    (hnormal : ∀ i, IsQuittingNormalPlayer reward i) :
    ∃ payoff : Payoff (Fin n),
      (quittingGame reward).IsUniformEquilibriumPayoff none payoff := by
  by_contra hfail
  obtain ⟨H, hH, hpotential⟩ := exists_exactRootPotential_of_normal_failure
    reward (quittingRewardBound reward) (abs_reward_le_quittingRewardBound reward) hnormal hfail
  exact QuittingNormal.no_exactRootPotential reward
    (abs_reward_le_quittingRewardBound reward) hH hpotential

/-- Every finite nonempty quitting game whose players all have solo payoffs at
least their behavioral punishment values has a uniform-equilibrium payoff. -/
theorem quittingGame_exists_uniformEquilibriumPayoff_of_all_normal
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι)
    (hnormal : ∀ i, IsQuittingNormalPlayer reward i) :
    ∃ payoff : Payoff ι,
      (quittingGame reward).IsUniformEquilibriumPayoff none payoff := by
  let e := Fintype.equivFin ι
  let : NeZero (Fintype.card ι) := ⟨ne_of_gt Fintype.card_pos⟩
  apply quittingGame_exists_uniformEquilibriumPayoff_of_reindex e reward
  apply quittingGame_exists_uniformEquilibriumPayoff_fin_of_all_normal
  intro j
  obtain ⟨i, rfl⟩ := e.surjective j
  exact (isQuittingNormalPlayer_reindex_iff e reward i).mpr (hnormal i)

end GameTheory
