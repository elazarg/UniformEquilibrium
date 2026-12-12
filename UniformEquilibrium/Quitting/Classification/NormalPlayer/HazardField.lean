/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import UniformEquilibrium.Quitting.Classification.NormalPlayer.SignedBox
import UniformEquilibrium.Quitting.Projective.ExactRootPotentialRestriction
import UniformEquilibrium.Quitting.Cycles.EndogenousInteriorCyclicBlock
import UniformEquilibrium.Quitting.Root.BoundedEndpoint
import UniformEquilibrium.Quitting.Root.FullClippedEndpointMap
import UniformEquilibrium.Quitting.Root.TerminalSemanticPair

/-! # Exact Nash field in ambient hazard coordinates -/

noncomputable section

namespace GameTheory.QuittingNormal

open Set Filter Topology

variable {n : ℕ}

def hazardCube : Set (State n) := Icc (fun _ => 0) (fun _ => 1)

variable (r : Table n)

private def clipInput (x q : State n) (i : Fin n) : ℝ :=
  q i + gainValue (weightOfReward r) q i (x i)

def hazardSelfMap (x q : State n) : State n :=
  fun i => min 1 (max 0 (clipInput r x q i))

def hazardResidual (x q : State n) : State n :=
  q - hazardSelfMap r x q

def hazardOutput (x q : State n) : State n :=
  quittingHazardBellmanPayoff r q x

def hazardCharge (q : State n) : ℝ :=
  1 - ∏ i, (1 - q i)

private theorem continuous_clipInput (i : Fin n) :
    Continuous (fun p : State n × State n => clipInput r p.1 p.2 i) := by
  unfold clipInput gainValue gammaValue
  exact ((continuous_apply i).comp continuous_snd).add
    (((continuous_sigmaValue (weightOfReward r) i).comp continuous_snd).sub
      (((continuous_excludedValue (weightOfReward r) i).comp continuous_snd).add
        (((continuous_continueMassExcl i).comp continuous_snd).mul
          ((continuous_apply i).comp continuous_fst))))

theorem continuous_hazardSelfMap :
    Continuous (fun p : State n × State n => hazardSelfMap r p.1 p.2) :=
  continuous_pi fun i => continuous_const.min (continuous_const.max (continuous_clipInput r i))

theorem continuous_hazardResidual :
    Continuous (fun p : State n × State n => hazardResidual r p.1 p.2) :=
  continuous_snd.sub (continuous_hazardSelfMap r)

theorem continuous_hazardOutput :
    Continuous (fun p : State n × State n => hazardOutput r p.1 p.2) := by
  apply continuous_pi
  intro i
  have hq : Continuous (fun p : State n × State n => p.2 i) :=
    (continuous_apply i).comp continuous_snd
  have hx : Continuous (fun p : State n × State n => p.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hs := (continuous_sigmaValue (weightOfReward r) i).comp
    (continuous_snd : Continuous (Prod.snd : State n × State n → State n))
  have he := (continuous_excludedValue (weightOfReward r) i).comp
    (continuous_snd : Continuous (Prod.snd : State n × State n → State n))
  have hc := (continuous_continueMassExcl i).comp
    (continuous_snd : Continuous (Prod.snd : State n × State n → State n))
  unfold hazardOutput quittingHazardBellmanPayoff gammaValue
  exact (hq.mul hs).add ((continuous_const.sub hq).mul (he.add (hc.mul hx)))

theorem continuous_hazardCharge : Continuous (hazardCharge (n := n)) := by
  have hp : Continuous (fun q : State n => ∏ i, (1 - q i)) := by
    apply continuous_finsetProd _
    intro i _
    exact continuous_const.sub (continuous_apply i)
  exact continuous_const.sub hp

theorem hazardSelfMap_mem_cube (x q : State n) : hazardSelfMap r x q ∈ hazardCube :=
  ⟨fun _ => le_min zero_le_one (le_max_left _ _), fun _ => min_le_left _ _⟩

theorem hazardResidual_zero_mem_cube {x q : State n} (h : hazardResidual r x q = 0) :
    q ∈ hazardCube :=
  (sub_eq_zero.mp h).symm ▸ hazardSelfMap_mem_cube r x q

theorem hazardResidual_eq_zero_iff_isZeroNash (x q : State n) (hq : q ∈ hazardCube) :
    hazardResidual r x q = 0 ↔ IsεQuittingRootNash r x 0 (rootOfHazard q hq.1 hq.2) := by
  have heq : hazardSelfMap r x q = quittingFullClippedEndpointMap r x q := by
    funext i
    have hi := quittingRealHazardEndpointGap_hazardOfRoot r x (rootOfHazard q hq.1 hq.2) i
    rw [quittingRootEndpointDifference_eq_gainValue, hazardOfRoot_rootOfHazard] at hi
    simp [hazardSelfMap, clipInput, quittingFullClippedEndpointMap, hi]
  rw [hazardResidual, sub_eq_zero, eq_comm, heq]
  exact quittingFullClippedEndpointMap_eq_self_iff_isZeroNash_rootOfHazard r x q hq.1 hq.2

theorem hazardOutput_mem_signedBox {M : ℝ} (hr : ∀ t i, |r t i| ≤ M)
    {x q : State n} (hx : x ∈ signedBox M) (hq : q ∈ hazardCube) :
    hazardOutput r x q ∈ signedBox M := by
  unfold hazardOutput
  rw [quittingHazardBellmanPayoff_eq_rootSuccessorPayoff r q x hq.1 hq.2]
  exact mem_signedBox_iff.mpr fun i =>
    abs_quittingRootSuccessorPayoff_le_bound r x _ i
      (fun t j => (hr t j).trans (lt_add_one M).le) (mem_signedBox_iff.mp hx)

theorem hazardCharge_eq_absorptionMass (q : State n) (hq : q ∈ hazardCube) :
    hazardCharge q = quittingRootAbsorptionMass (rootOfHazard q hq.1 hq.2) := by
  classical
  rw [hazardCharge, quittingRootAbsorptionMass,
    quittingStationaryContinueMass_eq_prod_continueProbability]
  simp [rootOfHazard]

theorem hazardPotential_descent {M : ℝ} {H : State n → ℝ}
    (hH : IsQuittingFullExactRootPotential r (M + 1) H)
    {x q : State n} (hx : x ∈ signedBox M) (hzero : hazardResidual r x q = 0) :
    H (hazardOutput r x q) + hazardCharge q ≤ H x := by
  have hq := hazardResidual_zero_mem_cube r hzero
  unfold hazardOutput
  rw [quittingHazardBellmanPayoff_eq_rootSuccessorPayoff r q x hq.1 hq.2,
    hazardCharge_eq_absorptionMass q hq]
  exact hH x (mem_signedBox_iff.mp hx) _
    ((hazardResidual_eq_zero_iff_isZeroNash r x q hq).mp hzero)

private theorem blank_mem_hazardCube : (0 : State n) ∈ hazardCube :=
  ⟨fun _ => le_rfl, fun _ => zero_le_one⟩

private theorem hazardOfRoot_allContinue :
    hazardOfRoot (quittingAllContinueRoot : Fin n → PMF Bool) = 0 := by
  funext i
  simp [hazardOfRoot, quittingAllContinueRoot]

private theorem rootOfHazard_blank :
    rootOfHazard 0 (blank_mem_hazardCube (n := n)).1 blank_mem_hazardCube.2 =
      (quittingAllContinueRoot : Fin n → PMF Bool) := by
  funext i
  exact quittingHazardCoin_eq_pure_false_of_quitMass_zero
    (blank_mem_hazardCube.1 i) (blank_mem_hazardCube.2 i) (by simp)

theorem hazardResidual_blank_iff (x : State n) :
    hazardResidual r x 0 = 0 ↔ ∀ i, solo r i ≤ x i := by
  rw [hazardResidual_eq_zero_iff_isZeroNash r x 0 blank_mem_hazardCube, rootOfHazard_blank]
  exact isZeroQuittingRootNash_allContinue_iff_singleton_le r x

@[simp] theorem hazardOutput_blank (x : State n) : hazardOutput r x 0 = x := by
  unfold hazardOutput
  rw [quittingHazardBellmanPayoff_eq_rootSuccessorPayoff r 0 x
    blank_mem_hazardCube.1 blank_mem_hazardCube.2, rootOfHazard_blank]
  exact quittingRootSuccessorPayoff_allContinueRoot_eq r x

@[simp] theorem hazardCharge_blank : hazardCharge (n := n) 0 = 0 := by simp [hazardCharge]

private theorem clipInput_blank (x : State n) (i : Fin n) : clipInput r x 0 i = solo r i - x i := by
  have he := quittingRootEndpointDifference_eq_gainValue r x
    (quittingAllContinueRoot : Fin n → PMF Bool) i
  rw [hazardOfRoot_allContinue, quittingRootEndpointDifference,
    quittingRootQuitPayoff_allContinueRoot, quittingRootContinuePayoff_allContinueRoot] at he
  simpa [clipInput, solo] using he.symm

theorem hazardResidual_eventually_eq_snd {x : State n} (hx : ∀ i, solo r i < x i) :
    ∀ᶠ p : State n × State n in 𝓝 (x, 0), hazardResidual r p.1 p.2 = p.2 := by
  have hi (i : Fin n) :
      ∀ᶠ p : State n × State n in 𝓝 (x, 0), clipInput r p.1 p.2 i < 0 := by
    apply (continuous_clipInput r i).continuousAt.eventually_lt continuousAt_const
    exact (clipInput_blank r x i).trans_lt (sub_neg.mpr (hx i))
  filter_upwards [eventually_all.mpr hi] with p hp
  have hz : hazardSelfMap r p.1 p.2 = 0 := by
    funext i
    simp [hazardSelfMap, max_eq_left (hp i).le]
  simp [hazardResidual, hz]

theorem hazardCharge_pos {x q : State n} (hz : hazardResidual r x q = 0) (hn : q ≠ 0) :
    0 < hazardCharge q := by
  have hq := hazardResidual_zero_mem_cube r hz
  rw [hazardCharge_eq_absorptionMass q hq]
  apply (quittingRootAbsorptionMass_pos_iff_exists_quitProbability_pos _).mpr
  obtain ⟨i, hi⟩ : ∃ i, q i ≠ 0 := by
    by_contra! he
    exact hn (funext he)
  refine ⟨i, ?_⟩
  change 0 < hazardOfRoot (rootOfHazard q hq.1 hq.2) i
  rw [hazardOfRoot_rootOfHazard]
  exact lt_of_le_of_ne (hq.1 i) (Ne.symm hi)

variable [NeZero n]

/-- A nonblank zero has at least one nonnegative unclipped input. Above a fixed
solo margin, this closed test excludes every blank, so compactness gives a
uniform positive absorption bound. -/
theorem hazardCharge_uniform_lower_bound (M : ℝ) (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ signedBox M, ξ ≤ soloMargin r x →
      ∀ q, hazardResidual r x q = 0 → q ≠ 0 → δ ≤ hazardCharge q := by
  let S := {x ∈ signedBox M | ξ ≤ soloMargin r x}
  let A := ⋃ i : Fin n, {p : State n × State n | 0 ≤ clipInput r p.1 p.2 i}
  let Z := {p : State n × State n | hazardResidual r p.1 p.2 = 0}
  have hS : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_soloMargin r))
  have hA : IsClosed A :=
    isClosed_iUnion_of_finite fun i => isClosed_le continuous_const (continuous_clipInput r i)
  have hZ : IsClosed Z := isClosed_eq (continuous_hazardResidual r) continuous_const
  have hc : IsCompact ((S ×ˢ hazardCube) ∩ A ∩ Z) :=
    (((hS.prod isCompact_Icc).inter_right hA).inter_right hZ)
  have hpositive (p : State n × State n) (hp : p ∈ (S ×ˢ hazardCube) ∩ A ∩ Z) :
      0 < hazardCharge p.2 := by
    apply hazardCharge_pos r hp.2
    intro he
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp.1.2
    have hxi := (le_soloMargin_iff r).mp hp.1.1.1.2 i
    change 0 ≤ clipInput r p.1 p.2 i at hi
    rw [he, clipInput_blank] at hi
    linarith
  obtain ⟨δ, hδ, hbound⟩ := hc.exists_forall_le'
    (continuous_hazardCharge.comp continuous_snd).continuousOn hpositive
  refine ⟨δ, hδ, fun x hx hm q hz hn => hbound (x, q) ⟨⟨⟨⟨hx, hm⟩,
    hazardResidual_zero_mem_cube r hz⟩, ?_⟩, hz⟩⟩
  by_contra ha
  have hle (i : Fin n) : clipInput r x q i ≤ 0 :=
    (lt_of_not_ge fun hi => ha (mem_iUnion.mpr ⟨i, hi⟩)).le
  have he : hazardSelfMap r x q = 0 := by
    funext i
    simp [hazardSelfMap, max_eq_left (hle i)]
  exact hn ((sub_eq_zero.mp hz).trans he)

end GameTheory.QuittingNormal
