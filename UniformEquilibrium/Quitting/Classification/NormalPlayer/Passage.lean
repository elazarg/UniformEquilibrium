/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import UniformEquilibrium.Quitting.Classification.NormalPlayer.SignedBox
import UniformEquilibrium.Quitting.Projective.FullExactRootPotentialFaceDrift
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Uniform descent to the solo boundary -/

noncomputable section

namespace GameTheory.QuittingNormal

open Set Filter Topology AffineMap

variable {n : ℕ}

/-- A compact convex part of the signed box with coordinate lower bounds.
Only coordinates that can approach their own solo payoff need to admit both
the solo column and the operation of lowering to that payoff. -/
structure PassageBox (r : Table n) (M : ℝ) (K : Set (State n)) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  subset : K ⊆ signedBox M
  upper : ∀ x ∈ K, ∀ y ∈ signedBox M, x ≤ y → y ∈ K
  strip : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ∀ i, x i - solo r i ≤ ε →
    quittingSoloReward r i ∈ K ∧ ∀ z ∈ K, Function.update z i (solo r i) ∈ K

def HasExactRootDrift (r : Table n) (K : Set (State n)) (H : State n → ℝ) : Prop :=
  ∀ x ∈ K, ∀ root, IsεQuittingRootNash r x 0 root →
    H (quittingRootSuccessorPayoff r x root) + quittingRootAbsorptionMass root ≤ H x

private theorem soloColumn_mem (r : Table n) {M : ℝ}
    (hr : ∀ t i, |r t i| ≤ M) (i : Fin n) :
    quittingSoloReward r i ∈ signedBox M :=
  mem_signedBox_iff.mpr fun j => (hr (quittingSingletonTerminal i) j).trans (lt_add_one M).le

private theorem update_solo_mem (r : Table n) {M : ℝ} (hr : ∀ t i, |r t i| ≤ M)
    {x : State n} (hx : x ∈ signedBox M) (i : Fin n) :
    Function.update x i (solo r i) ∈ signedBox M := by
  apply mem_signedBox_iff.mpr
  intro j
  by_cases hij : j = i
  · subst j
    simpa using mem_signedBox_iff.mp (solo_mem_signedBox r hr) i
  · simpa only [Function.update_of_ne hij] using mem_signedBox_iff.mp hx j

private theorem dist_update_le (x : State n) (i : Fin n) (a : ℝ) :
    dist x (Function.update x i a) ≤ |x i - a| := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (abs_nonneg _)]
  intro j
  by_cases hij : j = i
  · subst j
    simp [Real.norm_eq_abs]
  · simp [Function.update_of_ne hij]

theorem signedBox_passageBox (r : Table n) {M : ℝ} (hr : ∀ t i, |r t i| ≤ M) :
    PassageBox r M (signedBox M) where
  compact := isCompact_Icc
  convex := convex_Icc _ _
  subset := Set.Subset.rfl
  upper _ _ _ hy _ := hy
  strip := ⟨1, zero_lt_one, fun _ _ i _ =>
    ⟨soloColumn_mem r hr i, fun _ hz => update_solo_mem r hr hz i⟩⟩

variable {K : Set (State n)}

private theorem lineMap_mem_box (hc : Convex ℝ K) {x y : State n} (hx : x ∈ K)
    (hy : y ∈ K) {u : ℝ} (hu : u ∈ Icc 0 1) :
    lineMap x y u ∈ K :=
  hc.segment_subset hx hy (lineMap_mem_segment ℝ x y hu)

private theorem dist_lineMap_le (x y : State n) {u : ℝ} (hu : 0 ≤ u) :
    dist (lineMap x y u) x = u * ‖y - x‖ := by
  rw [dist_eq_norm, lineMap_apply_module', add_sub_cancel_right, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hu]

private def rayDerivative (r : Table n) (H : State n → ℝ) (i : Fin n)
    (p : State n × ℝ) : ℝ :=
  fderiv ℝ H (lineMap p.1 (quittingSoloReward r i) p.2) (quittingSoloReward r i - p.1)

private theorem continuous_rayDerivative (r : Table n) {H : State n → ℝ}
    (hCd : ContDiff ℝ 1 H) (i : Fin n) :
    Continuous (rayDerivative r H i) := by
  have hline : Continuous (fun p : State n × ℝ =>
      lineMap p.1 (quittingSoloReward r i) p.2) := by
    simp only [lineMap_apply_module']
    fun_prop
  exact ((hCd.continuous_fderiv one_ne_zero).comp hline).clm_apply
    (continuous_const.sub continuous_fst)

private theorem rayDerivative_face (r : Table n) {M : ℝ} (hr : ∀ t i, |r t i| ≤ M)
    (hK : PassageBox r M K) {H : State n → ℝ} (hCd : ContDiff ℝ 1 H)
    (hPot : HasExactRootDrift r K H)
    {x : State n} (hx : x ∈ K) (hsolo : ∀ i, solo r i ≤ x i)
    (i : Fin n) (hi : x i = solo r i) :
    rayDerivative r H i (x, 0) ≤ -1 := by
  have hh := quittingSingletonFace_drift_of_upperCone (reward := r) hr (lt_add_one M) x i
    (fun j => ⟨hsolo j, (hK.subset hx).2 j⟩) hi (fderiv ℝ H x)
    (hCd.differentiable one_ne_zero x).hasFDerivAt
    (fun y hxy hy => hPot y (hK.upper x hx y (mem_signedBox_iff.mpr hy) hxy))
  unfold rayDerivative
  simp only [lineMap_apply_zero]
  rwa [← neg_sub, map_neg, neg_le_neg_iff]

/-- Uniform derivative bound along the initial part of each singleton segment. -/
private theorem exists_rayDerivative_bound [NeZero n] (r : Table n) {M : ℝ}
    (hr : ∀ t i, |r t i| ≤ M)
    (hK : PassageBox r M K) {H : State n → ℝ} (hCd : ContDiff ℝ 1 H)
    (hPot : HasExactRootDrift r K H) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ x ∈ K, (∀ j, solo r j ≤ x j) →
      ∀ i, x i - solo r i ≤ ρ → quittingSoloReward r i ∈ K ∧
        (∀ z ∈ K, Function.update z i (solo r i) ∈ K) ∧
        ∀ u ∈ Icc 0 ρ, rayDerivative r H i (x, u) ≤ -(1 / 2) := by
  obtain ⟨ε, hε, hstrip⟩ := hK.strip
  let S : Set (State n × ℝ) := K ×ˢ Icc 0 1
  have hc : IsCompact S := hK.compact.prod isCompact_Icc
  have hm (i : Fin n) : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ S, ∀ q ∈ S, dist p q < δ →
      dist (rayDerivative r H i p) (rayDerivative r H i q) < 1 / 2 :=
    Metric.uniformContinuousOn_iff.mp
      (hc.uniformContinuousOn_of_continuous (continuous_rayDerivative r hCd i).continuousOn)
      _ (by norm_num)
  choose δ hδ hclose using hm
  let d := Finset.univ.inf' Finset.univ_nonempty δ
  have hd : 0 < d := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty δ
    change 0 < Finset.univ.inf' Finset.univ_nonempty δ
    rw [hi]
    exact hδ i
  let ρ := min (min 1 ε) (d / 2)
  have hρ : 0 < ρ := lt_min (lt_min zero_lt_one hε) (half_pos hd)
  have hρ₁ : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hρδ (i : Fin n) : ρ < δ i :=
    ((min_le_right (min 1 ε) (d / 2)).trans_lt (half_lt_self hd)).trans_le
      (Finset.inf'_le δ (Finset.mem_univ i))
  refine ⟨ρ, hρ, hρ₁, fun x hx hs i hi => ?_⟩
  obtain ⟨hcol, hupdate⟩ := hstrip x hx i (hi.trans
    ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨hcol, hupdate, fun u hu => ?_⟩
  let y := Function.update x i (solo r i)
  have hy : y ∈ K := hupdate x hx
  have hyi : y i = solo r i := Function.update_self _ _ _
  have hys (j : Fin n) : solo r j ≤ y j := by
    by_cases hj : j = i
    · rw [hj, hyi]
    · simpa only [y, Function.update_of_ne hj] using hs j
  have hxy : dist (x, u) (y, (0 : ℝ)) ≤ ρ := by
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
    exact ⟨(dist_update_le x i _).trans (by rwa [abs_of_nonneg (sub_nonneg.mpr (hs i))]),
      hu.2⟩
  have hclose' := hclose i (x, u) ⟨hx, hu.1, hu.2.trans hρ₁⟩
    (y, 0) ⟨hy, le_rfl, zero_le_one⟩ (hxy.trans_lt (hρδ i))
  rw [Real.dist_eq] at hclose'
  have hface := rayDerivative_face r hr hK hCd hPot hy hys i hyi
  linarith [(abs_lt.mp hclose').2]

private theorem ray_descent (r : Table n) {H : State n → ℝ} (hCd : ContDiff ℝ 1 H)
    (x : State n) (i : Fin n) {ρ : ℝ}
    (hD : ∀ u ∈ Icc 0 ρ, rayDerivative r H i (x, u) ≤ -(1 / 2))
    {u v : ℝ} (hu : u ∈ Icc 0 ρ) (hv : v ∈ Icc 0 ρ) (huv : u ≤ v) :
    H (lineMap x (quittingSoloReward r i) v) + (v - u) / 2 ≤
      H (lineMap x (quittingSoloReward r i) u) := by
  let f : ℝ → ℝ := H ∘ lineMap x (quittingSoloReward r i)
  have hder (t : ℝ) : HasDerivAt f (rayDerivative r H i (x, t)) t :=
    ((hCd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
      hasDerivAt_lineMap)
  have hdiff : Differentiable ℝ f := fun t => (hder t).differentiableAt
  have hh := (convex_Icc (0 : ℝ) ρ).image_sub_le_mul_sub_of_deriv_le
    hdiff.continuous.continuousOn hdiff.differentiableOn
    (fun t ht => (hder t).deriv ▸ hD t (interior_subset ht)) u hu v hv huv
  change f v + (v - u) / 2 ≤ f u
  linarith

private theorem not_localMin_of_ray_descent (r : Table n) (hc : Convex ℝ K)
    {H : State n → ℝ} (hCd : ContDiff ℝ 1 H)
    {x : State n} (hx : x ∈ K) (i : Fin n) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hcol : quittingSoloReward r i ∈ K)
    (hD : ∀ u ∈ Icc 0 ρ, rayDerivative r H i (x, u) ≤ -(1 / 2)) :
    ¬IsLocalMinOn H K x := by
  intro hmin
  let path : ℝ → State n := lineMap x (quittingSoloReward r i)
  have hp : Continuous path := lineMap_continuous
  have hz : path 0 = x := lineMap_apply_zero _ _
  have hlim : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝[K] x) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hz ▸ hp.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ)] with u hu h
    exact lineMap_mem_box hc hx hcol ⟨hu.le, h.le.trans hρ₁⟩
  have hpos : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  have hsmall : ∀ᶠ u : ℝ in 𝓝[>] 0, u < ρ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ)
  obtain ⟨u, hu, hsmall, hHu⟩ := (hpos.and (hsmall.and (hlim.eventually hmin))).exists
  have hdrop := ray_descent r hCd x i hD ⟨le_rfl, hρ.le⟩ ⟨hu.le, hsmall.le⟩ hu.le
  rw [lineMap_apply_zero, sub_zero] at hdrop
  change H (path u) + u / 2 ≤ H x at hdrop
  exact (not_le_of_gt (by linarith : H x > H (path u))) hHu

private theorem joined_interval_image {a b : ℝ} (hab : a ≤ b) {f : ℝ → State n}
    (hf : Continuous f) {S : Set (State n)} (h : ∀ u ∈ Icc a b, f u ∈ S) :
    JoinedIn S (f a) (f b) := by
  have hp : JoinedIn (Icc a b) a b := JoinedIn.of_segment_subset
    ((convex_Icc a b).segment_subset ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩)
  exact (hp.map hf.continuousOn).mono (image_subset_iff.mpr h)

private theorem shorten_margin [NeZero n] (r : Table n) (hc : Convex ℝ K)
    {H : State n → ℝ} {ρ η : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hη : 0 < η)
    (hclose : ∀ y ∈ K, ∀ z ∈ K, dist y z ≤ η →
      H z < H y + ρ / 4)
    {x : State n} (hx : x ∈ K) (i : Fin n) (hi : x i - solo r i = η)
    (hcol : quittingSoloReward r i ∈ K) (hupdate : ∀ z ∈ K, Function.update z i (solo r i) ∈ K)
    (hd : H (lineMap x (quittingSoloReward r i) ρ) + ρ / 2 ≤ H x) :
    ∃ y, JoinedIn {w | w ∈ K ∧ H w ≤ H x - ρ / 4}
      (lineMap x (quittingSoloReward r i) ρ) y ∧ soloMargin r y ≤ 0 := by
  let z := lineMap x (quittingSoloReward r i) ρ
  let y := Function.update z i (solo r i)
  have hz : z ∈ K := lineMap_mem_box hc hx hcol ⟨hρ.le, hρ₁⟩
  have hy : y ∈ K := hupdate z hz
  have heq : z i - solo r i = (1 - ρ) * η := by
    have hcol : quittingSoloReward r i i = solo r i := rfl
    simp only [z, lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcol]
    rw [← hi]
    ring
  have hdist : dist z y ≤ η := by
    refine (dist_update_le z i _).trans ?_
    rw [heq, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hρ₁) hη.le)]
    exact mul_le_of_le_one_left hη.le (sub_le_self _ hρ.le)
  refine ⟨y, JoinedIn.of_segment_subset ?_, ?_⟩
  · intro w hw
    have hwK := hc.segment_subset hz hy hw
    have hwη : w ∈ Metric.closedBall z η :=
      (convex_closedBall z η).segment_subset (Metric.mem_closedBall_self hη.le)
        (Metric.mem_closedBall.mpr ((dist_comm y z).trans_le hdist)) hw
    have hlt := hclose z hz w hwK (by rw [dist_comm]; exact Metric.mem_closedBall.mp hwη)
    change H z + ρ / 2 ≤ H x at hd
    exact ⟨hwK, by linarith⟩
  · have hm := (le_soloMargin_iff r (x := y)).mp le_rfl i
    simpa [y] using hm

/-- The uniform strip excludes local minima of nonnegative margin. Each point at the
outer edge of the strip has a path of nonincreasing upper bound to a marked point,
then a path with a fixed strict drop to a point of nonpositive margin. -/
theorem exists_uniform_passage_on [NeZero n] (r : Table n) {M : ℝ}
    (hr : ∀ t i, |r t i| ≤ M)
    (hK : PassageBox r M K) {H : State n → ℝ} (hCd : ContDiff ℝ 1 H)
    (hPot : HasExactRootDrift r K H) :
    ∃ η γ : ℝ, 0 < η ∧ 0 < γ ∧
      (∀ z ∈ K, IsLocalMinOn H K z →
        0 ≤ soloMargin r z → η < soloMargin r z) ∧
      ∀ x ∈ K, soloMargin r x = η → ∃ b y,
        JoinedIn {w | w ∈ K ∧ η / 2 ≤ soloMargin r w ∧ H w ≤ H x} x b ∧
        JoinedIn {w | w ∈ K ∧ H w ≤ H x - γ} b y ∧ soloMargin r y ≤ 0 := by
  obtain ⟨ρ, hρ, hρ₁, hD⟩ := exists_rayDerivative_bound r hr hK hCd hPot
  obtain ⟨d, hd, hdist⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.compact.uniformContinuousOn_of_continuous
      hCd.continuous.continuousOn)
    (ρ / 4) (by positivity)
  let η := min ρ (d / 2)
  have hη : 0 < η := lt_min hρ (half_pos hd)
  have hηρ : η ≤ ρ := min_le_left _ _
  have hηd : η < d := (min_le_right ρ _).trans_lt (half_lt_self hd)
  have hclose (y : State n) (hy : y ∈ K) (z : State n) (hz : z ∈ K)
      (hyz : dist y z ≤ η) : H z < H y + ρ / 4 := by
    have hlt := hdist y hy z hz (hyz.trans_lt hηd)
    rw [Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).1]
  have hdec (x : State n) (hx : x ∈ K) (hm : 0 ≤ soloMargin r x)
      (i : Fin n) (hi : x i - solo r i ≤ ρ) (u : ℝ) (hu : u ∈ Icc 0 ρ) :
      H (lineMap x (quittingSoloReward r i) u) + u / 2 ≤ H x := by
    have hs := fun j => sub_nonneg.mp ((le_soloMargin_iff r).mp hm j)
    simpa using ray_descent r hCd x i (hD x hx hs i hi).2.2 ⟨le_rfl, hρ.le⟩ hu hu.1
  have hM : 0 ≤ M := (abs_nonneg _).trans (hr (quittingSingletonTerminal 0) 0)
  let D := 2 * (M + 1)
  have hDp : 0 < D := by unfold D; positivity
  let v := min (ρ / 2) (η / 2 / D)
  have hv : 0 < v := lt_min (half_pos hρ) (div_pos (half_pos hη) hDp)
  have hvρ : v ≤ ρ / 2 := min_le_left _ _
  have hvρ' : v ≤ ρ := hvρ.trans (half_le_self hρ.le)
  have hvD : v * D ≤ η / 2 := (le_div_iff₀ hDp).mp (min_le_right _ _)
  refine ⟨η, v / 2, hη, half_pos hv, ?_, ?_⟩
  · intro z hz hzmin hm
    by_contra! hle
    obtain ⟨i, hi⟩ := exists_eq_soloMargin r z
    have hs := fun j => sub_nonneg.mp ((le_soloMargin_iff r).mp hm j)
    obtain ⟨hcol, _, hder⟩ := hD z hz hs i (hi.trans_le (hle.trans hηρ))
    exact not_localMin_of_ray_descent r hK.convex hCd hz i hρ hρ₁ hcol hder hzmin
  · intro x hx hmx
    obtain ⟨i, hi⟩ := exists_eq_soloMargin r x
    rw [hmx] at hi
    let y := quittingSoloReward r i
    let f := fun u : ℝ => lineMap x y u
    have hf : Continuous f := lineMap_continuous
    have hs := fun j => sub_nonneg.mp ((le_soloMargin_iff r).mp (hη.le.trans_eq hmx.symm) j)
    obtain ⟨hy, hupdate, _⟩ := hD x hx hs i (hi.trans_le hηρ)
    have hmem (u : ℝ) (hu : u ∈ Icc 0 ρ) : f u ∈ K :=
      lineMap_mem_box hK.convex hx hy ⟨hu.1, hu.2.trans hρ₁⟩
    have hd' := hdec x hx (hη.le.trans_eq hmx.symm) i (hi.trans_le hηρ)
    obtain ⟨a, ha, hma⟩ := shorten_margin r hK.convex hρ hρ₁ hη hclose hx i hi hy hupdate
      (hd' ρ ⟨hρ.le, le_rfl⟩)
    refine ⟨f v, a, ?_, ?_, hma⟩
    · have hf0 : f 0 = x := lineMap_apply_zero _ _
      suffices JoinedIn {w | w ∈ K ∧ η / 2 ≤ soloMargin r w ∧ H w ≤ H x}
          (f 0) (f v) by rwa [hf0] at this
      apply joined_interval_image hv.le hf
      intro u hu
      have huρ : u ∈ Icc (0 : ℝ) ρ := ⟨hu.1, hu.2.trans hvρ'⟩
      refine ⟨hmem u huρ, (le_soloMargin_iff r).mpr ?_,
        (le_add_of_nonneg_right (div_nonneg hu.1 zero_le_two)).trans (hd' u huρ)⟩
      intro j
      have hbound (w : State n) (hw : w ∈ K) : ‖w‖ ≤ M + 1 :=
        (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ M + 1)).mpr fun k => by
          simpa only [Real.norm_eq_abs] using mem_signedBox_iff.mp (hK.subset hw) k
      have hnorm : ‖y - x‖ ≤ D := (norm_sub_le _ _).trans
        ((add_le_add (hbound y hy) (hbound x hx)).trans_eq (two_mul _).symm)
      have hdist' : dist (f u) x ≤ η / 2 := by
        rw [show f u = lineMap x y u from rfl, dist_lineMap_le x y hu.1]
        exact (mul_le_mul hu.2 hnorm (norm_nonneg _) hv.le).trans hvD
      have hj := (le_soloMargin_iff r).mp hmx.ge j
      have hj' := (dist_le_pi_dist (f u) x j).trans hdist'
      rw [Real.dist_eq] at hj'
      linarith [(abs_le.mp hj').1]
    · have hpath : JoinedIn {w | w ∈ K ∧ H w ≤ H x - v / 2} (f v) (f ρ) := by
        apply joined_interval_image hvρ' hf
        intro u hu
        have huρ : u ∈ Icc (0 : ℝ) ρ := ⟨hv.le.trans hu.1, hu.2⟩
        refine ⟨hmem u huρ, le_sub_iff_add_le.mpr ?_⟩
        exact (add_le_add_right (div_le_div_of_nonneg_right hu.1 (by norm_num : (0 : ℝ) ≤ 2))
          _).trans (hd' u huρ)
      exact hpath.trans (ha.mono fun _ hw => ⟨hw.1, hw.2.trans
        (sub_le_sub_left (by linarith : v / 2 ≤ ρ / 4) _)⟩)

theorem exists_uniform_passage [NeZero n] (r : Table n) {M : ℝ}
    (hr : ∀ t i, |r t i| ≤ M)
    {H : State n → ℝ} (hCd : ContDiff ℝ 1 H)
    (hPot : IsQuittingFullExactRootPotential r (M + 1) H) :
    ∃ η γ : ℝ, 0 < η ∧ 0 < γ ∧
      (∀ z ∈ signedBox M, IsLocalMinOn H (signedBox M) z →
        0 ≤ soloMargin r z → η < soloMargin r z) ∧
      ∀ x ∈ signedBox M, soloMargin r x = η → ∃ b y,
        JoinedIn {w | w ∈ signedBox M ∧ η / 2 ≤ soloMargin r w ∧ H w ≤ H x} x b ∧
        JoinedIn {w | w ∈ signedBox M ∧ H w ≤ H x - γ} b y ∧ soloMargin r y ≤ 0 :=
  exists_uniform_passage_on r hr (signedBox_passageBox r hr) hCd
    (fun x hx => hPot x (mem_signedBox_iff.mp hx))

end GameTheory.QuittingNormal
