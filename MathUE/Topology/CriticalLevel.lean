import MathUE.Topology.PathFirstClosedSetHit
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.LocalExtr

/-! # Uniform descent through nested sublevel components

Starting at a point of large margin, follow a path to the first threshold crossing.
The uniform passage there reaches a component one fixed step lower. On a compact
domain no nonempty family of marked sublevels can persist under such a step.
-/

namespace Math.Topology.CriticalLevel

open Filter Set _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : Set E} {H m : E → ℝ} {t : ℝ} {b z : E}

/-- Strict sublevel relative to a prescribed domain. -/
def sublevel (K : Set E) (H : E → ℝ) (t : ℝ) : Set E := {x | x ∈ K ∧ H x < t}

theorem eventually_joined (hc : Convex ℝ K) (hH : Continuous H) (hz : z ∈ sublevel K H t) :
    ∀ᶠ x in 𝓝 z, x ∈ K → JoinedIn (sublevel K H t) z x := by
  obtain ⟨r, hr, hrH⟩ := Metric.mem_nhds_iff.mp (hH.continuousAt.eventually
    (gt_mem_nhds hz.2))
  filter_upwards [Metric.ball_mem_nhds z hr] with x hx hxK
  exact (JoinedIn.of_segment_subset
    ((hc.inter (convex_ball z r)).segment_subset
      ⟨hz.1, Metric.mem_ball_self hr⟩ ⟨hxK, hx⟩)).mono fun _ hy => ⟨hy.1, hrH hy.2⟩

theorem eventually_component (hc : Convex ℝ K) (hH : Continuous H) (hz : z ∈ sublevel K H t)
    (b : E) :
    ∀ᶠ x in 𝓝 z, x ∈ K → (x ∈ pathComponentIn (sublevel K H t) b ↔
      z ∈ pathComponentIn (sublevel K H t) b) := by
  filter_upwards [eventually_joined hc hH hz] with x hx hxK
  change JoinedIn _ b x ↔ JoinedIn _ b z
  exact ⟨fun h => h.trans (hx hxK).symm, fun h => h.trans (hx hxK)⟩

theorem localMin_of_component (hc : Convex ℝ K) (hH : Continuous H)
    (hz : z ∈ sublevel K H t) (hmin : IsMinOn H (pathComponentIn (sublevel K H t) z) z) :
    IsLocalMinOn H K z := by
  filter_upwards [(eventually_joined hc hH hz).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with x hx hxK
  exact hmin (hx hxK)

theorem exists_component_minimum (hK : IsCompact K) (hc : Convex ℝ K)
    (hH : Continuous H) (hb : b ∈ sublevel K H t) :
    ∃ w ∈ pathComponentIn (sublevel K H t) b,
      IsMinOn H (pathComponentIn (sublevel K H t) b) w := by
  let W := pathComponentIn (sublevel K H t) b
  have hsub : W ⊆ K := fun _ hx => (pathComponentIn_subset hx).1
  have hbW : b ∈ W := mem_pathComponentIn_self hb
  have hcl := closure_minimal hsub hK.isClosed
  obtain ⟨w, hw, hmin⟩ := (hK.of_isClosed_subset isClosed_closure hcl).exists_isMinOn
    ⟨b, subset_closure hbW⟩ hH.continuousOn
  have hw' : w ∈ sublevel K H t :=
    ⟨hcl hw, (hmin (subset_closure hbW)).trans_lt hb.2⟩
  obtain ⟨x, hx, hxW⟩ := mem_closure_iff_nhds.mp hw _ (eventually_component hc hH hw' b)
  exact ⟨w, (hx (hsub hxW)).mp hxW, fun _ hy => hmin (subset_closure hy)⟩

omit [NormedSpace ℝ E] in
private theorem first_margin (hm : Continuous m) {S : Set E} {y : E} {η : ℝ}
    (hp : JoinedIn S z y) (hz : η ≤ m z) (hy : m y ≤ η) :
    ∃ x, m x = η ∧ JoinedIn {w | w ∈ S ∧ η ≤ m w} z x := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨u, hu⟩ := intermediate_value_univ 1 0 (hm.comp p.continuous)
    (show η ∈ Icc ((m ∘ p) 1) ((m ∘ p) 0) by simpa using And.intro hy hz)
  have hex : (p ⁻¹' {w | m w = η}).Nonempty := ⟨u, hu⟩
  obtain ⟨s, hs, hleast⟩ :=
    ((isClosed_eq hm continuous_const).preimage p.continuous).isCompact.exists_isLeast hex
  refine ⟨p s, hs, pathInitialSegment p s, ?_⟩
  intro a
  rw [pathInitialSegment_apply]
  set r : unitInterval := ⟨min a.val s.val, _⟩
  refine ⟨hp r, ?_⟩
  by_contra! hlt
  have hr : r ≤ s := min_le_right _ _
  let q := pathInitialSegment p r
  obtain ⟨i, hi⟩ := intermediate_value_univ 1 0 (hm.comp q.continuous)
    (show η ∈ Icc ((m ∘ q) 1) ((m ∘ q) 0) by simpa using And.intro hlt.le hz)
  change m (pathInitialSegment p r i) = η at hi
  rw [pathInitialSegment_apply] at hi
  have hle : s ≤ r := (hleast (a :=
    ⟨min i.val r.val, ⟨le_min i.property.1 r.property.1,
      (min_le_left _ _).trans i.property.2⟩⟩) hi).trans (min_le_right _ _)
  apply hlt.ne
  rw [le_antisymm hr hle]
  exact hs

omit [NormedSpace ℝ E] in
/-- The high-margin path reaches a nested component one fixed step below the
original level. This lower component again contains a point of nonpositive margin. -/
theorem lower_component (hm : Continuous m) {η γ δ : ℝ}
    (hη : 0 < η) (hγ : 0 < γ) (hδ : 0 < δ)
    (hpass : ∀ x ∈ K, m x = η → ∃ b y,
      JoinedIn {w | w ∈ K ∧ η / 2 ≤ m w ∧ H w ≤ H x} x b ∧
      JoinedIn {w | w ∈ K ∧ H w ≤ H x - γ} b y ∧ m y ≤ 0)
    {h : ℝ} {p z y : E} (hz : z ∈ pathComponentIn (sublevel K H h) p)
    (hzη : η < m z) (hy : y ∈ pathComponentIn (sublevel K H h) p) (hy0 : m y ≤ 0) :
    ∃ b a, JoinedIn {x | x ∈ K ∧ η / 2 ≤ m x ∧ H x < (h - min γ δ) + δ} z b ∧
      JoinedIn (sublevel K H (h - min γ δ)) b a ∧ m a ≤ 0 ∧
      pathComponentIn (sublevel K H (h - min γ δ)) b ⊆ pathComponentIn (sublevel K H h) p := by
  change JoinedIn _ p z at hz
  let t := h - min γ δ
  have hth : t < h := sub_lt_self _ (lt_min hγ hδ)
  have hhδ : h ≤ t + δ := sub_le_iff_le_add.mp
    (show h - δ ≤ t from sub_le_sub_left (min_le_right γ δ) h)
  obtain ⟨x, hx, hzx⟩ := first_margin hm (hz.symm.trans hy) hzη.le (hy0.trans hη.le)
  obtain ⟨b, a, hxb, hba, ha⟩ := hpass x hzx.target_mem.1.1 hx
  have hxh : H x < h := hzx.target_mem.1.2
  have hzb : JoinedIn {r | r ∈ sublevel K H h ∧ η / 2 ≤ m r} z b := by
    exact (hzx.mono (V := {r | r ∈ sublevel K H h ∧ η / 2 ≤ m r})
      fun _ hr => ⟨hr.1, (half_le_self hη.le).trans hr.2⟩).trans
      (hxb.mono fun _ hr => ⟨⟨hr.1, hr.2.2.trans_lt hxh⟩, hr.2.1⟩)
  refine ⟨b, a, hzb.mono fun _ hr => ⟨hr.1.1, hr.2, hr.1.2.trans_le hhδ⟩, ?_, ha, ?_⟩
  · exact hba.mono fun _ hr => ⟨hr.1, hr.2.trans_lt
      ((sub_lt_sub_right hxh γ).trans_le (sub_le_sub_left (min_le_left γ δ) h))⟩
  · intro r hr
    change JoinedIn (sublevel K H t) b r at hr
    exact (hz.trans (hzb.mono fun _ hs => hs.1)).trans
      (hr.mono fun _ hs => ⟨hs.1, hs.2.trans hth⟩)

omit [NormedSpace ℝ E] in
/-- Iterating a fixed positive drop eventually puts the marked point below the minimum. -/
theorem descent_false (hK : IsCompact K) (hH : Continuous H) {Δ : ℝ} (hΔ : 0 < Δ)
    (P : ℝ → E → Prop) (hmem : ∀ h p, P h p → p ∈ sublevel K H h)
    (hstep : ∀ h p, P h p → ∃ b, P (h - Δ) b) {h : ℝ} {p : E} (hp : P h p) : False := by
  obtain ⟨u, _, hmin⟩ := hK.exists_isMinOn ⟨p, (hmem h p hp).1⟩ hH.continuousOn
  have descend (n : ℕ) : ∃ b, P (h - n * Δ) b := by
    induction n with
    | zero => simpa using (show ∃ b, P h b from ⟨p, hp⟩)
    | succ n ih =>
      obtain ⟨b, hb⟩ := ih
      rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub]
      exact hstep _ b hb
  obtain ⟨n, hn⟩ := exists_nat_gt ((h - H u) / Δ)
  obtain ⟨b, hb⟩ := descend n
  have hb' := hmem _ b hb
  exact (sub_lt_comm.mp ((div_lt_iff₀ hΔ).mp hn)).not_ge ((hmin hb'.1).trans hb'.2.le)

end Math.Topology.CriticalLevel
