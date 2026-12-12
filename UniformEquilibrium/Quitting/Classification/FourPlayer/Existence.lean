/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import UniformEquilibrium.Quitting.Classification.LCP.NormalCorePunishmentNormal
import UniformEquilibrium.Quitting.Classification.LCP.ThreeCore.AmbientCarrierElimination
import UniformEquilibrium.Quitting.Classification.NormalPlayer.Existence

/-!
# Uniform equilibrium for signed four-player quitting games

Failure of uniform-payoff existence forces the normal core to contain every
player. Every core member is punishment-normal, so the existence theorem for
finite quitting games with all players normal gives a contradiction.
-/

noncomputable section

namespace GameTheory

open StochasticGame ThreeCoreAmbientCarrierElimination

namespace FourPlayer

/-- A continuously differentiable potential cannot pay the absorption charge of every
exact Nash root on the signed box of radius `M + 1` when `M` bounds the rewards. -/
theorem no_exactRootPotential
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)) {M : ℝ}
    (hr : ∀ t i, |reward t i| ≤ M) {H : Payoff (Fin 4) → ℝ}
    (hH : ContDiff ℝ 1 H) (hpotential : IsQuittingFullExactRootPotential reward (M + 1) H) :
    False :=
  QuittingNormal.no_exactRootPotential reward hr hH hpotential

end FourPlayer

/-- Every four-player quitting game with arbitrary real terminal rewards has an
ordinary uniform-equilibrium payoff. -/
theorem quittingGame_exists_uniformEquilibriumPayoff_fourPlayer
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)) :
    ∃ payoff : Payoff (Fin 4),
      (quittingGame reward).IsUniformEquilibriumPayoff none payoff := by
  by_contra hfail
  have hcore := normalCore_eq_univ_of_fourPlayer_not_exists_uniformEquilibriumPayoff
      reward (by simp) hfail
  have hnormal := QuittingLCPClassification.all_punishmentNormal_of_normalCore_eq_univ reward hcore
  exact hfail (quittingGame_exists_uniformEquilibriumPayoff_of_all_normal reward hnormal)

end GameTheory
