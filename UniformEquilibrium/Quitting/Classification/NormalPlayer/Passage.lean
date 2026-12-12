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
the solo column and a unit of slack below that payoff. -/
structure PassageBox (r : Table n) (M : ℝ) (K : Set (State n)) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  subset : K ⊆ signedBox M
  upper : ∀ x ∈ K, ∀ y ∈ signedBox M, x ≤ y → y ∈ K
  strip : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ∀ i, x i - solo r i ≤ ε →
    quittingSoloReward r i ∈ K ∧ ∀ z ∈ K, ∀ τ ∈ Icc (0 : ℝ) 1,
      Function.update z i (solo r i - τ) ∈ K

def HasExactRootDrift (r : Table n) (K : Set (State n)) (H : State n → ℝ) : Prop :=
  ∀ x ∈ K, ∀ root, IsεQuittingRootNash r x 0 root →
    H (quittingRootSuccessorPayoff r x root) + quittingRootAbsorptionMass root ≤ H x

private theorem soloColumn_mem (r : Table n) {M : ℝ}
    (hr : ∀ t i, |r t i| ≤ M) (i : Fin n) :
    quittingSoloReward r i ∈ signedBox M :=
  mem_signedBox_iff.mpr fun j => (hr (quittingSingletonTerminal i) j).trans (lt_add_one M).le

theorem abs_solo_sub_le (r : Table n) {M : ℝ} (hr : ∀ t i, |r t i| ≤ M)
    (i : Fin n) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : |solo r i - τ| ≤ M + 1 :=
  (abs_sub _ _).trans (add_le_add (hr (quittingSingletonTerminal i) i)
    ((abs_of_nonneg hτ.1).trans_le hτ.2))

private theorem update_solo_mem (r : Table n) {M : ℝ} (hr : ∀ t i, |r t i| ≤ M)
    {x : State n} (hx : x ∈ signedBox M) (i : Fin n) :
    ∀ τ ∈ Icc (0 : ℝ) 1, Function.update x i (solo r i - τ) ∈ signedBox M := by
  intro τ hτ
  apply mem_signedBox_iff.mpr
  intro j
  by_cases hij : j = i
  · subst j
    rw [Function.update_self]
    exact abs_solo_sub_le r hr i hτ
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

/-- In untranslated coordinates the tilted column has own receipt `solo r i - τ`. -/
def tiltedColumn (r : Table n) (i : Fin n) (τ : ℝ) : State n :=
  Function.update (quittingSoloReward r i) i (solo r i - τ)

private theorem tiltedColumn_zero (r : Table n) (i : Fin n) :
    tiltedColumn r i 0 = quittingSoloReward r i := by
  unfold tiltedColumn
  rw [sub_zero, show solo r i = quittingSoloReward r i i from rfl, Function.update_eq_self]

private def rayDerivative (r : Table n) (H : State n → ℝ) (i : Fin n)
    (p : State n × ℝ × ℝ) : ℝ :=
  let y := tiltedColumn r i p.2.1
  fderiv ℝ H (lineMap p.1 y p.2.2) (y - p.1)

private theorem continuous_rayDerivative (r : Table n) {H : State n → ℝ}
    (hCd : ContDiff ℝ 1 H) (i : Fin n) :
    Continuous (rayDerivative r H i) := by
  have hy : Continuous (fun p : State n × ℝ × ℝ => tiltedColumn r i p.2.1) := by
    unfold tiltedColumn
    fun_prop
  have hline : Continuous (fun p : State n × ℝ × ℝ =>
      lineMap p.1 (tiltedColumn r i p.2.1) p.2.2) := by
    simp only [lineMap_apply_module']
    fun_prop
  exact ((hCd.continuous_fderiv one_ne_zero).comp hline).clm_apply (hy.sub continuous_fst)

private theorem rayDerivative_face (r : Table n) {M : ℝ} (hr : ∀ t i, |r t i| ≤ M)
    (hK : PassageBox r M K) {H : State n → ℝ} (hCd : ContDiff ℝ 1 H)
    (hPot : HasExactRootDrift r K H)
    {x : State n} (hx : x ∈ K) (hsolo : ∀ i, solo r i ≤ x i)
    (i : Fin n) (hi : x i = solo r i) :
    rayDerivative r H i (x, 0, 0) ≤ -1 := by
  have hh := quittingSingletonFace_drift_of_upperCone (reward := r) hr (lt_add_one M) x i
    (fun j => ⟨hsolo j, (hK.subset hx).2 j⟩) hi (fderiv ℝ H x)
    (hCd.differentiable one_ne_zero x).hasFDerivAt
    (fun y hxy hy => hPot y (hK.upper x hx y (mem_signedBox_iff.mpr hy) hxy))
  unfold rayDerivative
  simp only [lineMap_apply_zero, tiltedColumn_zero]
  rwa [← neg_sub, map_neg, neg_le_neg_iff]

/-- Choose a common tilt and segment length ρ by uniform continuity in all three
variables (starting point, tilt, time) near the untilted solo face. -/
private theorem exists_rayDerivative_bound [NeZero n] (r : Table n) {M : ℝ}
    (hr : ∀ t i, |r t i| ≤ M)
    (hK : PassageBox r M K) {H : State n → ℝ} (hCd : ContDiff ℝ 1 H)
    (hPot : HasExactRootDrift r K H) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ x ∈ K, (∀ j, solo r j ≤ x j) →
      ∀ i, x i - solo r i ≤ ρ → tiltedColumn r i ρ ∈ K ∧
        ∀ u ∈ Icc 0 ρ, rayDerivative r H i (x, ρ, u) ≤ -(1 / 2) := by
  obtain ⟨ε, hε, hstrip⟩ := hK.strip
  let S : Set (State n × ℝ × ℝ) := K ×ˢ Icc 0 1 ×ˢ Icc 0 1
  have hc : IsCompact S := hK.compact.prod (isCompact_Icc.prod isCompact_Icc)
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
  let ρ := min (min (1 / 2) ε) (d / 2)
  have hρ : 0 < ρ := lt_min (lt_min (half_pos zero_lt_one) hε) (half_pos hd)
  have hρ₁ : ρ < 1 :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self zero_lt_one)
  have hρδ (i : Fin n) : ρ < δ i :=
    ((min_le_right (min (1 / 2) ε) (d / 2)).trans_lt (half_lt_self hd)).trans_le
      (Finset.inf'_le δ (Finset.mem_univ i))
  refine ⟨ρ, hρ, hρ₁, fun x hx hs i hi => ?_⟩
  obtain ⟨hcol, hupdate⟩ := hstrip x hx i (hi.trans
    ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨hupdate _ hcol ρ ⟨hρ.le, hρ₁.le⟩, fun u hu => ?_⟩
  let y := Function.update x i (solo r i)
  have hy : y ∈ K := by
    simpa only [y, sub_zero] using hupdate x hx 0 ⟨le_rfl, zero_le_one⟩
  have hyi : y i = solo r i := Function.update_self _ _ _
  have hys (j : Fin n) : solo r j ≤ y j := by
    by_cases hj : j = i
    · rw [hj, hyi]
    · simpa only [y, Function.update_of_ne hj] using hs j
  have hxy : dist (x, ρ, u) (y, (0 : ℝ), (0 : ℝ)) ≤ ρ := by
    simp only [Prod.dist_eq, max_le_iff, Real.dist_eq, sub_zero, abs_of_nonneg hu.1,
      abs_of_pos hρ]
    exact ⟨(dist_update_le x i _).trans (by rwa [abs_of_nonneg (sub_nonneg.mpr (hs i))]),
      le_rfl, hu.2⟩
  have hclose' := hclose i (x, ρ, u) ⟨hx, ⟨hρ.le, hρ₁.le⟩, hu.1, hu.2.trans hρ₁.le⟩
    (y, 0, 0) ⟨hy, ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩ (hxy.trans_lt (hρδ i))
  rw [Real.dist_eq] at hclose'
  have hface := rayDerivative_face r hr hK hCd hPot hy hys i hyi
  linarith [(abs_lt.mp hclose').2]

private theorem ray_descent (r : Table n) {H : State n → ℝ} (hCd : ContDiff ℝ 1 H)
    (x : State n) (i : Fin n) {ρ : ℝ}
    (hD : ∀ u ∈ Icc 0 ρ, rayDerivative r H i (x, ρ, u) ≤ -(1 / 2))
    {u v : ℝ} (hu : u ∈ Icc 0 ρ) (hv : v ∈ Icc 0 ρ) (huv : u ≤ v) :
    H (lineMap x (tiltedColumn r i ρ) v) + (v - u) / 2 ≤
      H (lineMap x (tiltedColumn r i ρ) u) := by
  let f : ℝ → ℝ := H ∘ lineMap x (tiltedColumn r i ρ)
  have hder (t : ℝ) : HasDerivAt f (rayDerivative r H i (x, ρ, t)) t :=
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
    (hcol : tiltedColumn r i ρ ∈ K)
    (hD : ∀ u ∈ Icc 0 ρ, rayDerivative r H i (x, ρ, u) ≤ -(1 / 2)) :
    ¬IsLocalMinOn H K x := by
  intro hmin
  let path : ℝ → State n := lineMap x (tiltedColumn r i ρ)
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

/-- Stop at the first zero of the margin after the marked point. -/
private theorem first_zero [NeZero n] (r : Table n) {f : ℝ → State n} (hf : Continuous f)
    {v ρ : ℝ} (hvρ : v ≤ ρ) (hv : 0 < soloMargin r (f v)) (hρ : soloMargin r (f ρ) < 0) :
    ∃ t ∈ Icc v ρ, soloMargin r (f t) = 0 ∧
      ∀ u ∈ Ico v t, 0 < soloMargin r (f u) := by
  have hc := (continuous_soloMargin r).comp hf
  have hcompact := (isCompact_Icc (a := v) (b := ρ)).inter_right
    (isClosed_le hc (continuous_const (y := (0 : ℝ))))
  obtain ⟨t, ⟨ht, hle⟩, hfirst⟩ := hcompact.exists_isLeast ⟨ρ, ⟨hvρ, le_rfl⟩, hρ.le⟩
  have hpos (u) (hu : u ∈ Ico v t) : 0 < soloMargin r (f u) :=
    lt_of_not_ge fun h => hu.2.not_ge (hfirst ⟨⟨hu.1, hu.2.le.trans ht.2⟩, h⟩)
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' ht.1 hc.continuousOn ⟨hle, hv.le⟩
  have hut := le_antisymm hu.2 (hfirst ⟨⟨hu.1, hu.2.trans ht.2⟩, hu0.le⟩)
  exact ⟨t, ht, hut ▸ hu0, hpos⟩

/-- The uniform strip excludes local minima of nonnegative margin. Each point at the
outer edge of the strip has a path of nonincreasing upper bound to a marked point,
then a path with a fixed strict drop to the first point of zero margin on the tilted segment. -/
theorem exists_uniform_passage_on [NeZero n] (r : Table n) {M : ℝ}
    (hr : ∀ t i, |r t i| ≤ M)
    (hK : PassageBox r M K) {H : State n → ℝ} (hCd : ContDiff ℝ 1 H)
    (hPot : HasExactRootDrift r K H) :
    ∃ η γ : ℝ, 0 < η ∧ 0 < γ ∧
      (∀ z ∈ K, IsLocalMinOn H K z →
        0 ≤ soloMargin r z → η < soloMargin r z) ∧
      ∀ x ∈ K, soloMargin r x = η → ∃ b y,
        JoinedIn {w | w ∈ K ∧ η / 2 ≤ soloMargin r w ∧ H w ≤ H x} x b ∧
        JoinedIn {w | w ∈ K ∧ H w ≤ H x - γ} b y ∧ soloMargin r y = 0 := by
  obtain ⟨ρ, hρ, hρ₁, hD⟩ := exists_rayDerivative_bound r hr hK hCd hPot
  let η := ρ * ρ / 2
  have hη : 0 < η := by unfold η; positivity
  have hηρ : η ≤ ρ :=
    (half_le_self (mul_nonneg hρ.le hρ.le)).trans (mul_le_of_le_one_right hρ.le hρ₁.le)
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
    obtain ⟨hcol, hder⟩ := hD z hz hs i (hi.trans_le (hle.trans hηρ))
    exact not_localMin_of_ray_descent r hK.convex hCd hz i hρ hρ₁.le hcol hder hzmin
  · intro x hx hmx
    obtain ⟨i, hi⟩ := exists_eq_soloMargin r x
    rw [hmx] at hi
    let y := tiltedColumn r i ρ
    let f := fun u : ℝ => lineMap x y u
    have hf : Continuous f := lineMap_continuous
    have hs := fun j => sub_nonneg.mp ((le_soloMargin_iff r).mp (hη.le.trans_eq hmx.symm) j)
    obtain ⟨hy, hder⟩ := hD x hx hs i (hi.trans_le hηρ)
    have hmem (u : ℝ) (hu : u ∈ Icc 0 ρ) : f u ∈ K :=
      lineMap_mem_box hK.convex hx hy ⟨hu.1, hu.2.trans hρ₁.le⟩
    have hd' (u : ℝ) (hu : u ∈ Icc 0 ρ) : H (f u) + u / 2 ≤ H x := by
      simpa [f, y] using ray_descent r hCd x i hder ⟨le_rfl, hρ.le⟩ hu hu.1
    have hstart (u : ℝ) (hu : u ∈ Icc 0 v) : η / 2 ≤ soloMargin r (f u) := by
      apply (le_soloMargin_iff r).mpr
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
    have hend : soloMargin r (f ρ) < 0 := by
      refine lt_of_le_of_lt ((le_soloMargin_iff r).mp le_rfl i) ?_
      have hyi : y i = solo r i - ρ := Function.update_self _ _ _
      have he : f ρ i - solo r i = (1 - ρ) * η - ρ * ρ := by
        simp only [f, lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hyi]
        rw [← hi]
        ring
      rw [he]
      linarith [show η < ρ * ρ from half_lt_self (mul_pos hρ hρ), mul_pos hρ hη]
    obtain ⟨t, ht, ht0, _⟩ := first_zero r hf hvρ'
      ((half_pos hη).trans_le (hstart v ⟨hv.le, le_rfl⟩)) hend
    refine ⟨f v, f t, ?_, ?_, ht0⟩
    · have hf0 : f 0 = x := lineMap_apply_zero _ _
      suffices JoinedIn {w | w ∈ K ∧ η / 2 ≤ soloMargin r w ∧ H w ≤ H x}
          (f 0) (f v) by rwa [hf0] at this
      apply joined_interval_image hv.le hf
      intro u hu
      have huρ : u ∈ Icc (0 : ℝ) ρ := ⟨hu.1, hu.2.trans hvρ'⟩
      exact ⟨hmem u huρ, hstart u hu,
        (le_add_of_nonneg_right (div_nonneg hu.1 zero_le_two)).trans (hd' u huρ)⟩
    · apply joined_interval_image ht.1 hf
      intro u hu
      have huρ : u ∈ Icc (0 : ℝ) ρ := ⟨hv.le.trans hu.1, hu.2.trans ht.2⟩
      refine ⟨hmem u huρ, le_sub_iff_add_le.mpr ?_⟩
      exact (add_le_add_right (div_le_div_of_nonneg_right hu.1 (by norm_num : (0 : ℝ) ≤ 2))
        _).trans (hd' u huρ)

theorem exists_uniform_passage [NeZero n] (r : Table n) {M : ℝ}
    (hr : ∀ t i, |r t i| ≤ M)
    {H : State n → ℝ} (hCd : ContDiff ℝ 1 H)
    (hPot : IsQuittingFullExactRootPotential r (M + 1) H) :
    ∃ η γ : ℝ, 0 < η ∧ 0 < γ ∧
      (∀ z ∈ signedBox M, IsLocalMinOn H (signedBox M) z →
        0 ≤ soloMargin r z → η < soloMargin r z) ∧
      ∀ x ∈ signedBox M, soloMargin r x = η → ∃ b y,
        JoinedIn {w | w ∈ signedBox M ∧ η / 2 ≤ soloMargin r w ∧ H w ≤ H x} x b ∧
        JoinedIn {w | w ∈ signedBox M ∧ H w ≤ H x - γ} b y ∧ soloMargin r y = 0 :=
  exists_uniform_passage_on r hr (signedBox_passageBox r hr) hCd
    (fun x hx => hPot x (mem_signedBox_iff.mp hx))

end GameTheory.QuittingNormal
