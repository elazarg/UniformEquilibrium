/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import MathUE.Topology.AmbientDegreeSelfMapNormalization
import MathUE.Topology.AmbientDegreeHomotopyNormalization
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Transport of degree for a relatively clopen class of zeros

The selector is tested only on zeros. Excision removes any dependence on the
isolating open set, and compactness allows the same open set to be used near
a parameter. No finiteness or regularity of individual zeros is required.
-/

noncomputable section

namespace Math.Topology

open Set Filter _root_.Topology Metric

variable {n : ℕ}

local notation "E" => (Fin n → ℝ)

private def RealizesDegree (f : E → E) (A : Set E) (d : ℤ) : Prop :=
  ∃ (U : Set E) (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hc : ContinuousOn f (closure U)) (hz : ∀ q ∈ frontier U, f q ≠ 0),
    (∀ q, f q = 0 → (q ∈ U ↔ q ∈ A)) ∧ ambientDegree f U 0 ho hb hc hz = d

/-- The degree at zero of the part of the fiber selected by A. The arbitrary
fallback of zero for an unisolatable selection is never used in transport. -/
def selectedDegree (f : E → E) (A : Set E) : ℤ := by
  classical
  exact if h : ∃ d, RealizesDegree f A d then h.choose else 0

/-- Any open set isolating precisely the requested zeros computes the degree. -/
theorem selectedDegree_eq_ambientDegree (f : E → E) (A U : Set E)
    (ho : IsOpen U) (hb : Bornology.IsBounded U) (hc : ContinuousOn f (closure U))
    (hz : ∀ q ∈ frontier U, f q ≠ 0) (he : ∀ q, f q = 0 → (q ∈ U ↔ q ∈ A)) :
    selectedDegree f A = ambientDegree f U 0 ho hb hc hz := by
  have h : ∃ d, RealizesDegree f A d := ⟨_, U, ho, hb, hc, hz, he, rfl⟩
  unfold selectedDegree
  rw [dite_eq_left h]
  obtain ⟨V, vo, vb, vc, vz, ve, hv⟩ := h.choose_spec
  have eqV := ambientDegree_excision f V (V ∩ U) 0 vo vb vc vz (vo.inter ho)
    inter_subset_left (fun q hq h0 => ⟨hq, (he q h0).mpr ((ve q h0).mp hq)⟩)
  have eqU := ambientDegree_excision f U (V ∩ U) 0 ho hb hc hz (vo.inter ho)
    inter_subset_right (fun q hq h0 => ⟨(ve q h0).mpr ((he q h0).mp hq), hq⟩)
  exact hv.symm.trans (eqV.trans eqU.symm)

/-- The empty class has degree zero. -/
theorem selectedDegree_eq_zero (f : E → E) (A : Set E) (h : ∀ q ∈ A, f q ≠ 0) :
    selectedDegree f A = 0 := by
  unfold selectedDegree
  split
  · rename_i hd
    obtain ⟨U, ho, hb, hc, hz, he, hu⟩ := hd.choose_spec
    exact hu.symm.trans (ambientDegree_eq_zero_of_forall_ne f U 0 ho hb hc hz
      (fun q hq h0 => h q ((he q h0).mp hq) h0))
  · rfl

private def enlarged (n : ℕ) := Math.affineRootRegion (fun _ : Fin n => 1 / 2) 2

private theorem cube_enlarged : Icc (0 : E) 1 ⊆ enlarged n := by
  intro q hq i
  change 1 / 2 - 2 / 2 < q i ∧ q i < 1 / 2 + 2 / 2
  have hlo : 0 ≤ q i := hq.1 i
  have hhi : q i ≤ 1 := hq.2 i
  constructor <;> linarith

/-- Identity minus a cube-valued map has total degree one. -/
theorem selectedDegree_eq_one_of_total (f : E → E) (A : Set E)
    (hf : Continuous f) (hc : ∀ q, q - f q ∈ Icc 0 1)
    (h : ∀ q, f q = 0 → q ∈ A) : selectedDegree f A = 1 := by
  let g := fun q => q - f q
  have hg : Continuous g := continuous_id.sub hf
  have ho : IsOpen (enlarged n) := isOpen_affineRootRegion _ _
  have hb : Bornology.IsBounded (enlarged n) := isBounded_affineRootRegion _ _
  have hcl : closure (enlarged n) ⊆
      {q | ∀ i, (-2 : ℝ) < q i ∧ q i < 3} := by
    intro q hq i
    have ht := closure_affineRootRegion_subset (fun _ : Fin n => 1 / 2)
      (by norm_num : (0 : ℝ) < 2) hq i
    constructor <;> linarith [ht.1, ht.2]
  have ht : MapsTo g (Icc (fun _ => -2) (fun _ => 3)) (Icc (fun _ => -2) (fun _ => 3)) := by
    intro q _
    have hq : g q ∈ Icc (0 : E) 1 := hc q
    exact ⟨fun i => (show (-2 : ℝ) ≤ 0 by norm_num).trans (hq.1 i),
      fun i => (hq.2 i).trans (show (1 : ℝ) ≤ 3 by norm_num)⟩
  have hkeep : ∀ q ∈ Icc (fun _ => -2) (fun _ => 3), q = g q → q ∈ enlarged n := by
    intro q _ hq
    rw [hq]
    exact cube_enlarged (hc q)
  have hdeg := ambientDegree_of_selfMap_eq_one (fun _ => -2) (fun _ => 3)
    (fun _ => by norm_num) g hg ht _ ho hb hcl hkeep
  have he : (fun q => q - g q) = f := funext fun q => sub_sub_cancel q (f q)
  rw [← he]
  refine (selectedDegree_eq_ambientDegree _ _ _ ho hb (continuous_id.sub hg).continuousOn
    (selfMapField_ne_zero_on_frontier _ _ g _ ho hcl hkeep) ?_).trans hdeg
  intro q hq
  have hzero : f q = 0 := by rw [← he]; exact hq
  have hmem : q ∈ enlarged n := cube_enlarged (by simpa only [hzero, sub_zero] using hc q)
  exact iff_of_true hmem (h q hzero)

private theorem identity_region (f : E → E) (U : Set E) (ho : IsOpen U)
    (h0 : (0 : E) ∈ U) (hnear : ∀ᶠ q in 𝓝 (0 : E), f q = q) :
    ∃ V : Set E, IsOpen V ∧ (0 : E) ∈ V ∧ closure V ⊆ U ∧ EqOn f id (closure V) := by
  obtain ⟨V, ⟨hv, vo⟩, hsub⟩ := (hasBasis_opens_closure (0 : E)).mem_iff.mp
    (inter_mem (ho.mem_nhds h0) hnear)
  exact ⟨V, vo, hv, fun _ hq => (hsub hq).1, fun _ hq => (hsub hq).2⟩

private theorem identity_degree (f : E → E) (U : Set E)
    (ho : IsOpen U) (hb : Bornology.IsBounded U) (hf : Continuous f)
    (hz : ∀ q ∈ frontier U, f q ≠ 0) (h0 : (0 : E) ∈ U) (he : EqOn f id (closure U)) :
    ambientDegree f U 0 ho hb hf.continuousOn hz = 1 :=
  (ambientDegree_congr f id U 0 ho hb hf.continuousOn hz he).trans
    (ambientDegree_id_eq_one U 0 ho hb h0)

/-- An isolated blank with identity residual contributes one. -/
theorem selectedDegree_eq_one_of_blank (f : E → E) (A : Set E)
    (hf : Continuous f) (hnear : ∀ᶠ q in 𝓝 (0 : E), f q = q) (h0 : (0 : E) ∈ A)
    (h : ∀ q ∈ A, f q = 0 → q = 0) : selectedDegree f A = 1 := by
  have ho : IsOpen (enlarged n) := isOpen_affineRootRegion _ _
  obtain ⟨U, hu, hu0, hsub, he⟩ := identity_region f _ ho
    (cube_enlarged ⟨le_rfl, fun _ => zero_le_one⟩) hnear
  have hb : Bornology.IsBounded U :=
    (isBounded_affineRootRegion _ _).subset (subset_closure.trans hsub)
  have hz : ∀ q ∈ frontier U, f q ≠ 0 := by
    intro q hq hq0
    have heq : q = 0 := (he (frontier_subset_closure hq)).symm.trans hq0
    exact identity_ne_target_on_frontier U 0 hu hu0 q hq heq
  refine (selectedDegree_eq_ambientDegree f A U hu hb hf.continuousOn hz ?_).trans
    (identity_degree f U hu hb hf hz hu0 he)
  intro q hq
  constructor
  · intro hm
    have heq : q = 0 := (he (subset_closure hm)).symm.trans hq
    exact heq.symm ▸ h0
  · intro hm
    exact (h q hm hq).symm ▸ hu0

private theorem isClosed_selected (f : E → E) (A : Set E) (hf : Continuous f)
    (hs : ∀ q, f q = 0 → ∀ᶠ z in 𝓝 q, f z = 0 → (z ∈ A ↔ q ∈ A)) :
    IsClosed {q | f q = 0 ∧ q ∈ A} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro q hq
  by_cases h0 : f q = 0
  · filter_upwards [hs q h0] with p hp
    rintro ⟨hz, ha⟩
    exact hq ⟨h0, (hp hz).mp ha⟩
  · have ht : ∀ᶠ z in 𝓝 q, f z ≠ 0 := hf.continuousAt.eventually_ne h0
    filter_upwards [ht] with p hp
    exact fun hm => hp hm.1

private theorem exists_isolator (f : E → E) (A : Set E) (hf : Continuous f)
    (hb : ∀ q, f q = 0 → q ∈ Icc 0 1)
    (hs : ∀ q, f q = 0 → ∀ᶠ z in 𝓝 q, f z = 0 → (z ∈ A ↔ q ∈ A)) :
    ∃ U : Set E, IsOpen U ∧ Bornology.IsBounded U ∧ (∀ q ∈ frontier U, f q ≠ 0) ∧
      ∀ q, f q = 0 → (q ∈ U ↔ q ∈ A) := by
  have hc := isCompact_Icc.of_isClosed_subset (isClosed_selected f A hf hs)
    (fun q hq => hb q hq.1)
  have hw := isClosed_selected f Aᶜ hf fun q hq =>
    (hs q hq).mono fun _ hp hz => (hp hz).not
  have ho : IsOpen (enlarged n) := isOpen_affineRootRegion _ _
  obtain ⟨U, hu, hsub, hcl⟩ := hc.exists_isOpen_closure_subset
    ((ho.inter hw.isOpen_compl).mem_nhdsSet.mpr
      (fun q hq => ⟨cube_enlarged (hb q hq.1), fun hm => hm.2 hq.2⟩))
  have hm : ∀ q ∈ closure U, f q = 0 → q ∈ A := by
    intro q hq h0
    by_contra ha
    exact (hcl hq).2 ⟨h0, ha⟩
  have hbound : Bornology.IsBounded (enlarged n) := isBounded_affineRootRegion _ _
  refine ⟨U, hu, hbound.subset (fun q hq => (hcl (subset_closure hq)).1), ?_, ?_⟩
  · intro q hq h0
    rw [frontier, hu.interior_eq] at hq
    exact hq.2 (hsub ⟨h0, hm q hq.1 h0⟩)
  · intro q h0
    exact ⟨fun hq => hm q (subset_closure hq) h0, fun ha => hsub ⟨h0, ha⟩⟩

/-- Splitting off a blank with identity residual from a relatively clopen zero class. -/
theorem selectedDegree_add_blank (f : E → E) (A : Set E) (hf : Continuous f)
    (hb : ∀ q, f q = 0 → q ∈ Icc 0 1) (hnear : ∀ᶠ q in 𝓝 (0 : E), f q = q)
    (h0 : (0 : E) ∈ A)
    (hs : ∀ q, f q = 0 → ∀ᶠ z in 𝓝 q, f z = 0 → (z ∈ A ↔ q ∈ A)) :
    selectedDegree f A = 1 + selectedDegree f {q | q ≠ 0 ∧ q ∈ A} := by
  obtain ⟨U, uo, ub, uz, ue⟩ := exists_isolator f A hf hb hs
  obtain ⟨V, vo, v0, vsub, ve⟩ := identity_region f U uo
    ((ue 0 hnear.self_of_nhds).mpr h0) hnear
  let W := U \ closure V
  have wo : IsOpen W := uo.inter isClosed_closure.isOpen_compl
  have vu : V ⊆ U := subset_closure.trans vsub
  have wu : W ⊆ U := fun _ hq => hq.1
  have hd : Disjoint V W := disjoint_left.mpr fun _ hv hw => hw.2 (subset_closure hv)
  have hcover : ∀ q ∈ U, f q = 0 → q ∈ V ∪ W := by
    intro q hu hq
    by_cases hv : q ∈ closure V
    · have heq : q = 0 := (ve hv).symm.trans hq
      exact Or.inl (heq.symm ▸ v0)
    · exact Or.inr ⟨hu, hv⟩
  have we : ∀ q, f q = 0 → (q ∈ W ↔ q ≠ 0 ∧ q ∈ A) := by
    intro q hq
    exact ⟨fun hw => ⟨fun heq => hw.2 (heq.symm ▸ subset_closure v0), (ue q hq).mp hw.1⟩,
      fun hm => ⟨(ue q hq).mpr hm.2, fun hv => hm.1 ((ve hv).symm.trans hq)⟩⟩
  have hadd := ambientDegree_additive f U V W 0 uo ub hf.continuousOn uz vo wo vu wu hd hcover
  dsimp only at hadd
  rw [selectedDegree_eq_ambientDegree f A U uo ub hf.continuousOn uz ue, hadd]
  exact congrArg₂ (· + ·) (identity_degree f V vo (ub.subset vu) hf _ v0 ve)
    (selectedDegree_eq_ambientDegree f _ W wo (ub.subset wu) hf.continuousOn _ we).symm

private theorem eventually_isolates (F : E → E → E)
    (hf : Continuous (fun z : E × E => F z.1 z.2))
    (hbox : ∀ x q, F x q = 0 → q ∈ Icc 0 1)
    (S : Set E) (A : E → Set E) (x : E)
    (hs : ∀ q, F x q = 0 → ∀ᶠ z : E × E in 𝓝 (x, q),
      z.1 ∈ S → F z.1 z.2 = 0 → (z.2 ∈ A z.1 ↔ q ∈ A x))
    (U : Set E) (ho : IsOpen U) (hz : ∀ q ∈ frontier U, F x q ≠ 0)
    (he : ∀ q, F x q = 0 → (q ∈ U ↔ q ∈ A x)) :
    ∀ᶠ y in 𝓝 x, (∀ q ∈ frontier U, F y q ≠ 0) ∧
      (y ∈ S → ∀ q, F y q = 0 → (q ∈ U ↔ q ∈ A y)) := by
  have hall : ∀ᶠ y in 𝓝 x, ∀ q ∈ Icc (0 : E) 1, F y q = 0 →
      q ∉ frontier U ∧ (y ∈ S → (q ∈ U ↔ q ∈ A y)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro q _
    by_cases hq : F x q = 0
    · have hv : q ∉ frontier U := fun h => hz q h hq
      have hu : ∀ᶠ p in 𝓝 q, p ∈ U ↔ q ∈ U := by
        by_cases hm : q ∈ U
        · filter_upwards [ho.mem_nhds hm] with p hp
          exact iff_of_true hp hm
        · have hn : q ∈ (closure U)ᶜ :=
            fun h => hv ⟨h, fun hi => hm (interior_subset hi)⟩
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with p hp
          exact iff_of_false (fun h => hp (subset_closure h)) hm
      have ht : Tendsto Prod.snd (𝓝 (x, q)) (𝓝 q) := continuousAt_snd
      filter_upwards [ht.eventually hu, ht (isClosed_frontier.isOpen_compl.mem_nhds hv),
        hs q hq] with z hmem hfront hsel
      exact fun h0 => ⟨hfront, fun hy => hmem.trans ((he q hq).trans (hsel hy h0).symm)⟩
    · have hn : ∀ᶠ z : E × E in 𝓝 (x, q), F z.1 z.2 ≠ 0 :=
        hf.continuousAt.eventually_ne hq
      filter_upwards [hn] with z hz
      exact fun h => (hz h).elim
  filter_upwards [hall] with y hy
  exact ⟨fun q hq h0 => (hy q (hbox y q h0) h0).1 hq,
    fun hS q h0 => (hy q (hbox y q h0) h0).2 hS⟩

private theorem transport_in_ball (F : E → E → E)
    (hf : Continuous (fun z : E × E => F z.1 z.2))
    (A : E → Set E) (x y : E) {r : ℝ} (hr : 0 < r) (hy : y ∈ ball x r)
    (U : Set E) (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hz : ∀ z ∈ ball x r, ∀ q ∈ frontier U, F z q ≠ 0)
    (hex : ∀ q, F x q = 0 → (q ∈ U ↔ q ∈ A x))
    (hey : ∀ q, F y q = 0 → (q ∈ U ↔ q ∈ A y)) :
    selectedDegree (F x) (A x) = selectedDegree (F y) (A y) := by
  let p : ℝ → E := fun t => (1 - t) • x + t • y
  have hp : Continuous p :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have h0 : p 0 = x := by simp [p]
  have h1 : p 1 = y := by simp [p]
  let g : ℝ × E → E := fun z => F (p z.1) z.2
  have hg : Continuous g := hf.comp ((hp.comp continuous_fst).prodMk continuous_snd)
  have hfront : ∀ t : Icc (0 : ℝ) 1, ∀ q ∈ frontier U, g ((t : ℝ), q) ≠ 0 := by
    intro t
    exact hz (p t) (convex_ball x r (mem_ball_self hr) hy (sub_nonneg.mpr t.2.2)
      t.2.1 (sub_add_cancel _ _))
  have hd := ambientDegree_homotopy g U 0 ho hb hg.continuousOn hfront
  have hc (z : E) : Continuous (F z) := hf.comp (continuous_const.prodMk continuous_id)
  have he0 := selectedDegree_eq_ambientDegree (F (p 0)) (A (p 0)) U ho hb
    (hc _).continuousOn (hfront 0) (by rw [h0]; exact hex)
  have he1 := selectedDegree_eq_ambientDegree (F (p 1)) (A (p 1)) U ho hb
    (hc _).continuousOn (hfront 1) (by rw [h1]; exact hey)
  simpa only [h0, h1] using he0.trans (hd.trans he1.symm)

/-- A relatively clopen class of the zero graph has constant degree on a
preconnected parameter set. Uniform confinement concerns all roots. -/
theorem selectedDegree_eq_of_isPreconnected (F : E → E → E)
    (hf : Continuous (fun z : E × E => F z.1 z.2))
    (hbox : ∀ x q, F x q = 0 → q ∈ Icc 0 1)
    (S : Set E) (hS : IsPreconnected S) (A : E → Set E)
    (hstable : ∀ x ∈ S, ∀ q, F x q = 0 → ∀ᶠ z : E × E in 𝓝 (x, q),
      z.1 ∈ S → F z.1 z.2 = 0 → (z.2 ∈ A z.1 ↔ q ∈ A x))
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    selectedDegree (F x) (A x) = selectedDegree (F y) (A y) := by
  refine hS.constant (f := fun z => selectedDegree (F z) (A z)) ?_ hx hy
  intro z hz
  have hc : Continuous (F z) := hf.comp (continuous_const.prodMk continuous_id)
  have hs : ∀ q, F z q = 0 → ∀ᶠ p in 𝓝 q, F z p = 0 → (p ∈ A z ↔ q ∈ A z) := by
    intro q hq
    have ht : Tendsto (fun p => (z, p)) (𝓝 q) (𝓝 (z, q)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact (ht.eventually (hstable z hz q hq)).mono fun _ hp => hp hz
  obtain ⟨U, ho, hb, hu, he⟩ := exists_isolator (F z) (A z) hc (hbox z) hs
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (eventually_isolates F hf hbox S A z (hstable z hz) U ho hu he)
  apply tendsto_const_nhds.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr), self_mem_nhdsWithin]
    with w hw hsw
  exact transport_in_ball F hf A z w hr hw U ho hb (fun _ h => (hball h).1)
    he ((hball hw).2 hsw)

/-- Path version of degree transport. Stability is required only within S. -/
theorem selectedDegree_eq_of_joinedIn (F : E → E → E)
    (hf : Continuous (fun z : E × E => F z.1 z.2))
    (hbox : ∀ x q, F x q = 0 → q ∈ Icc 0 1)
    (S : Set E) (A : E → Set E)
    (hstable : ∀ x ∈ S, ∀ q, F x q = 0 → ∀ᶠ z : E × E in 𝓝 (x, q),
      z.1 ∈ S → F z.1 z.2 = 0 → (z.2 ∈ A z.1 ↔ q ∈ A x))
    {x y : E} (hxy : JoinedIn S x y) :
    selectedDegree (F x) (A x) = selectedDegree (F y) (A y) := by
  have hsub : range hxy.somePath ⊆ S := by
    rintro _ ⟨t, rfl⟩
    exact hxy.somePath_mem t
  refine selectedDegree_eq_of_isPreconnected F hf hbox _
    (isPreconnected_range hxy.somePath.continuous) A ?_
    ⟨0, hxy.somePath.source⟩ ⟨1, hxy.somePath.target⟩
  intro z hz q hq
  exact (hstable z (hsub hz) q hq).mono fun _ hp hm => hp (hsub hm)

end Math.Topology
