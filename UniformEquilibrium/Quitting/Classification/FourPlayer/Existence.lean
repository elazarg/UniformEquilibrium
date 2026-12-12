/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import MathUE.Interval.RationalPolynomialRegularity
import MathUE.Topology.CriticalLevelDegree
import UniformEquilibrium.Quitting.Classification.FourPlayer.HazardField
import UniformEquilibrium.Quitting.Classification.FourPlayer.Passage
import UniformEquilibrium.Quitting.Classification.LCP.NormalCorePunishmentNormal
import UniformEquilibrium.Quitting.Classification.LCP.ThreeCore.AmbientCarrierElimination
import UniformEquilibrium.Quitting.Projective.PolynomialForwardCertificateCharacterization
import UniformEquilibrium.Quitting.Punishment.ZeroSoloDisjunct
import UniformEquilibrium.Quitting.RewardBound

/-!
# Uniform equilibrium for signed four-player quitting games

Failure of uniform-payoff existence supplies a continuously differentiable potential
that decreases by the absorption probability on each exact one-stage Nash transition.
The local singleton-face descent and the degree of the hazard residual contradict
the existence of this potential on the signed continuation box.
-/

noncomputable section

namespace GameTheory

open StochasticGame

namespace FourPlayer

open ThreeCoreAmbientCarrierElimination

private theorem exists_exactRootPotential_of_failure (r : Table) (M : ℝ)
    (hr : ∀ t i, |r t i| ≤ M)
    (hfail : ¬∃ payoff : State, (quittingGame r).IsUniformEquilibriumPayoff none payoff) :
    ∃ H, ContDiff ℝ 1 H ∧ IsQuittingFullExactRootPotential r (M + 1) H := by
  have hcore :=
    normalCore_eq_univ_of_fourPlayer_not_exists_uniformEquilibriumPayoff
      r (by simp [Player]) hfail
  have hnormal := QuittingLCPClassification.all_punishmentNormal_of_normalCore_eq_univ r hcore
  have hpositive : ∃ i, 0 < r (quittingSingletonTerminal i) i := by
    by_contra! h
    exact hfail (exists_uniformEquilibriumPayoff_of_zeroSolo r h)
  obtain ⟨_, tolerance, htolerance, _, polynomial, hpolynomial⟩ :=
    (quittingGame_not_exists_uniformEquilibriumPayoff_iff_noSureRoot_and_rationalPotential
      r M hr hnormal hpositive).mp hfail
  let H : State → ℝ := fun x => Math.Interval.RationalPolynomial.evalReal x polynomial
  refine ⟨H, Math.Interval.RationalPolynomial.contDiff_evalReal polynomial 1, ?_⟩
  exact isQuittingFullExactRootPotential_add_one_of_robust_add_two r
    (by exact_mod_cast htolerance.le : 0 ≤ (tolerance : ℝ)) hr H hpolynomial

/-- A continuously differentiable potential cannot pay the absorption charge of every
exact Nash root on the signed box of radius `M + 1` when `M` bounds the rewards. -/
theorem no_exactRootPotential (r : Table) {M : ℝ}
    (hr : ∀ t i, |r t i| ≤ M) {H : State → ℝ}
    (hH : ContDiff ℝ 1 H) (hpotential : IsQuittingFullExactRootPotential r (M + 1) H) :
    False := by
  obtain ⟨η, γ, hη, hγ, hmin, hpass⟩ := exists_uniform_passage r hr hH hpotential
  apply Math.Topology.CriticalLevel.no_potential (signedBox M) H (soloMargin r)
    (hazardResidual r) (hazardOutput r) hazardCharge η γ
    isCompact_Icc (convex_Icc _ _) hH.continuous (continuous_soloMargin r)
    (continuous_hazardResidual r) (continuous_hazardOutput r)
    ?_ ?_ ?_ ?_ (fun x _ => hazardOutput_blank r x) ?_ ?_ hη hγ hmin hpass
    (hazardCharge_uniform_lower_bound r M)
  · obtain ⟨i, hi⟩ := exists_eq_soloMargin r (solo r)
    exact ⟨solo r, solo_mem_signedBox r hr, by simp [← hi]⟩
  · intro x q
    change q - hazardResidual r x q ∈ hazardCube
    rw [hazardResidual, sub_sub_cancel]
    exact hazardSelfMap_mem_cube r x q
  · intro x _ hmargin hblank
    have hsolo := (hazardResidual_blank_iff r x).mp hblank
    exact hmargin.not_ge ((le_soloMargin_iff r).mpr fun i => sub_nonneg.mpr (hsolo i))
  · intro x _ hmargin
    apply hazardResidual_eventually_eq_snd r
    intro i
    exact sub_pos.mp (hmargin.trans_le ((le_soloMargin_iff r).mp le_rfl i))
  · intro x _ q hq hnonzero
    exact hazardCharge_pos r hq hnonzero
  · intro x hx q hq
    exact ⟨hazardOutput_mem_signedBox r hr hx (hazardResidual_zero_mem_cube r hq),
      hazardPotential_descent r hpotential hx hq⟩

end FourPlayer

/-- Every four-player quitting game with arbitrary real terminal rewards has an
ordinary uniform-equilibrium payoff. -/
theorem quittingGame_exists_uniformEquilibriumPayoff_fourPlayer
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)) :
    ∃ payoff : Payoff (Fin 4),
      (quittingGame reward).IsUniformEquilibriumPayoff none payoff := by
  by_contra hfail
  let M := quittingRewardBound reward
  have hr : ∀ t i, |reward t i| ≤ M := abs_reward_le_quittingRewardBound reward
  obtain ⟨H, hH, hpotential⟩ := FourPlayer.exists_exactRootPotential_of_failure reward M hr hfail
  exact FourPlayer.no_exactRootPotential reward hr hH hpotential

end GameTheory
