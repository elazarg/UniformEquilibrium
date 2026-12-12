/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import MathUE.Topology.CriticalLevelDegree
import UniformEquilibrium.Quitting.Classification.NormalPlayer.HazardField
import UniformEquilibrium.Quitting.Classification.NormalPlayer.Passage

/-! # Exclusion of continuously differentiable exact root potentials -/

noncomputable section

namespace GameTheory.QuittingNormal

open Filter Topology

variable {n : ℕ}

theorem sub_hazardResidual_mem_cube (r : Table n) (x q : State n) :
    q - hazardResidual r x q ∈ hazardCube := by
  rw [hazardResidual, sub_sub_cancel]
  exact hazardSelfMap_mem_cube r x q

theorem HasExactRootDrift.hazard {r : Table n} {K : Set (State n)} {H : State n → ℝ}
    (hpotential : HasExactRootDrift r K H) {x q : State n} (hx : x ∈ K)
    (hq : hazardResidual r x q = 0) : H (hazardOutput r x q) + hazardCharge q ≤ H x := by
  have hc := hazardResidual_zero_mem_cube r hq
  unfold hazardOutput
  rw [quittingHazardBellmanPayoff_eq_rootSuccessorPayoff r q x hc.1 hc.2,
    hazardCharge_eq_absorptionMass q hc]
  exact hpotential x hx _ ((hazardResidual_eq_zero_iff_isZeroNash r x q hc).mp hq)

variable [NeZero n]

theorem hazardResidual_blank_ne_of_neg (r : Table n) {x : State n}
    (hmargin : soloMargin r x < 0) : hazardResidual r x 0 ≠ 0 := by
  intro hblank
  have hsolo := (hazardResidual_blank_iff r x).mp hblank
  exact hmargin.not_ge ((le_soloMargin_iff r).mpr fun i => sub_nonneg.mpr (hsolo i))

theorem hazardResidual_eq_snd_of_pos (r : Table n) {x : State n}
    (hmargin : 0 < soloMargin r x) :
    ∀ᶠ p : State n × State n in 𝓝 (x, 0), hazardResidual r p.1 p.2 = p.2 := by
  apply hazardResidual_eventually_eq_snd r
  intro i
  exact sub_pos.mp (hmargin.trans_le ((le_soloMargin_iff r).mp le_rfl i))

/-- The degree argument only needs a box admitting uniform passage, closed under
Nash outputs and containing a point of nonpositive solo margin. -/
theorem no_exactRootPotential_on (r : Table n) {M : ℝ} (hr : ∀ t i, |r t i| ≤ M)
    {K : Set (State n)} (hK : PassageBox r M K)
    (hanchor : ∃ x ∈ K, soloMargin r x ≤ 0)
    (hclosed : ∀ x ∈ K, ∀ q, hazardResidual r x q = 0 → hazardOutput r x q ∈ K)
    {H : State n → ℝ} (hH : ContDiff ℝ 1 H) (hpotential : HasExactRootDrift r K H) :
    False := by
  obtain ⟨η, γ, hη, hγ, hmin, hpass⟩ := exists_uniform_passage_on r hr hK hH hpotential
  refine Math.Topology.CriticalLevel.no_potential K H (soloMargin r)
    (hazardResidual r) (hazardOutput r) hazardCharge η γ
    hK.compact hK.convex hH.continuous (continuous_soloMargin r)
    (continuous_hazardResidual r) (continuous_hazardOutput r)
    hanchor (sub_hazardResidual_mem_cube r) (fun _ _ => hazardResidual_blank_ne_of_neg r)
    (fun _ _ => hazardResidual_eq_snd_of_pos r) (fun x _ => hazardOutput_blank r x)
    (fun _ _ _ hq => hazardCharge_pos r hq)
    (fun x hx q hq => ⟨hclosed x hx q hq, hpotential.hazard hx hq⟩) hη hγ hmin ?_ ?_
  · intro x hx hm
    obtain ⟨b, y, hxb, hby, hy⟩ := hpass x hx hm
    exact ⟨b, y, hxb, hby, hy.le⟩
  · intro ξ hξ
    obtain ⟨δ, hδ, hd⟩ := hazardCharge_uniform_lower_bound r M ξ hξ
    exact ⟨δ, hδ, fun x hx => hd x (hK.subset hx)⟩

/-- A continuously differentiable potential cannot pay the absorption charge of every
exact Nash root on the signed box of radius `M + 1` when `M` bounds the rewards. -/
theorem no_exactRootPotential (r : Table n) {M : ℝ}
    (hr : ∀ t i, |r t i| ≤ M) {H : State n → ℝ}
    (hH : ContDiff ℝ 1 H) (hpotential : IsQuittingFullExactRootPotential r (M + 1) H) :
    False := by
  refine no_exactRootPotential_on r hr (signedBox_passageBox r hr) ?_ ?_ hH
    (fun x hx => hpotential x (mem_signedBox_iff.mp hx))
  · obtain ⟨i, hi⟩ := exists_eq_soloMargin r (solo r)
    exact ⟨solo r, solo_mem_signedBox r hr, by simp [← hi]⟩
  · intro x hx q hq
    exact hazardOutput_mem_signedBox r hr hx (hazardResidual_zero_mem_cube r hq)

end GameTheory.QuittingNormal
