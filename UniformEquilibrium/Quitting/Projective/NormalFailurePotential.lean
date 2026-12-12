import UniformEquilibrium.Quitting.Projective.ExactRootPotentialRestriction
import UniformEquilibrium.Quitting.Projective.RobustCapacityFromPacketFailure
import UniformEquilibrium.Quitting.Projective.RobustChargedRelationSmoothing
import UniformEquilibrium.Quitting.Punishment.ZeroSoloDisjunct

/-! # Smooth descent forced by failure of uniform equilibrium in normal quitting games -/

namespace GameTheory

/-- If all players are normal, failure of uniform equilibrium bounds the capacity
of the robust relation. Its smoothed capacity pays the absorption charge of every
exact root in the smaller box. -/
theorem exists_exactRootPotential_of_normal_failure
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι) (M : ℝ)
    (hreward : ∀ t i, |reward t i| ≤ M)
    (hnormal : ∀ i, IsQuittingNormalPlayer reward i)
    (hfail : ¬ ∃ payoff : Payoff ι, (quittingGame reward).IsUniformEquilibriumPayoff none payoff) :
    ∃ H, ContDiff ℝ 1 H ∧ IsQuittingFullExactRootPotential reward (M + 1) H := by
  have hM : 0 < M := by
    by_contra! h
    exact hfail (exists_uniformEquilibriumPayoff_of_zeroSolo reward
      fun i => (le_abs_self _).trans ((hreward _ i).trans h))
  obtain ⟨ε, hε, hεmax, hbudget⟩ :=
    exists_positiveRationalTolerance_hasFiniteRobustBudget_of_noUniformPayoff
      reward M hM hreward hnormal hfail
  rw [show M + 3 = M + 2 + 1 by ring] at hbudget
  let H := quittingRobustSmoothedCapacity reward ε (M + 2) hε
  refine ⟨H, (contDiff_quittingRobustSmoothedCapacity hε hbudget).of_le (by norm_num), ?_⟩
  apply isQuittingFullExactRootPotential_add_one_of_robust_add_two reward
    (show 0 ≤ (ε : ℝ) / 4 by positivity) hreward H
  intro edge
  have h := quittingRobustChargedEdge_charge_add_smoothedCapacity_target_le_source
    hε hεmax hbudget edge
  rw [add_comm] at h
  exact h

end GameTheory
