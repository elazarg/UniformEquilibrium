import MathUE.Topology.CriticalLevel
import MathUE.Topology.SelectedDegree

/-! # A degree obstruction to strict descent on nonzero roots

A component of degree one meeting the nonpositive margin contains another
such component at a uniformly lower level. At a minimizer the nonzero roots
cannot return to the upper component. Transport their contribution to the
lower component and add the isolated zero root there. Iteration would force
a nonempty sublevel below the minimum of the potential.
-/

namespace Math.Topology.CriticalLevel

open Filter Set _root_.Topology

variable {n : ℕ}

local notation "E" => (Fin n → ℝ)

/-- At the marked point, roots returning to its component have degree one.
The component also contains a point of nonpositive margin. -/
def DegreeOneComponent (K : Set E) (H m : E → ℝ) (F Y : E → E → E) (h : ℝ) (p : E) : Prop :=
  p ∈ sublevel K H h ∧
  (∃ y ∈ pathComponentIn (sublevel K H h) p, m y ≤ 0) ∧
  selectedDegree (F p) {q | Y p q ∈ pathComponentIn (sublevel K H h) p} = 1

/-- Pass degree one and the nonpositive margin to a nested component. The
decrement depends only on the passage and the charge bound at half margin. -/
theorem lower_degree_one_component (K : Set E) (H m : E → ℝ) (F Y : E → E → E) (a : E → ℝ) (η γ : ℝ)
    (hK : IsCompact K) (hc : Convex ℝ K) (hH : Continuous H) (hm : Continuous m)
    (hf : Continuous (fun p : E × E => F p.1 p.2))
    (hy : Continuous (fun p : E × E => Y p.1 p.2))
    (hcube : ∀ x q, q - F x q ∈ Icc 0 1)
    (hneg : ∀ x ∈ K, m x < 0 → F x 0 ≠ 0)
    (hpos : ∀ x ∈ K, 0 < m x → ∀ᶠ p : E × E in 𝓝 (x, 0), F p.1 p.2 = p.2)
    (hblank : ∀ x ∈ K, Y x 0 = x)
    (ha : ∀ x ∈ K, ∀ q, F x q = 0 → q ≠ 0 → 0 < a q)
    (hdrop : ∀ x ∈ K, ∀ q, F x q = 0 → Y x q ∈ K ∧ H (Y x q) + a q ≤ H x)
    (hη : 0 < η) (hγ : 0 < γ)
    (hmin : ∀ z ∈ K, IsLocalMinOn H K z → 0 ≤ m z → η < m z)
    (hpass : ∀ x ∈ K, m x = η → ∃ b y,
      JoinedIn {w | w ∈ K ∧ η / 2 ≤ m w ∧ H w ≤ H x} x b ∧
      JoinedIn {w | w ∈ K ∧ H w ≤ H x - γ} b y ∧ m y ≤ 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ K, η / 2 ≤ m x → ∀ q, F x q = 0 → q ≠ 0 → δ ≤ a q)
    {h : ℝ} {p : E} (hp : DegreeOneComponent K H m F Y h p) :
    ∃ b, DegreeOneComponent K H m F Y (h - min γ δ) b ∧
      pathComponentIn (sublevel K H (h - min γ δ)) b ⊆ pathComponentIn (sublevel K H h) p := by
  have hcont (x : E) : Continuous (F x) := hf.comp (continuous_const.prodMk continuous_id)
  have hbox (x q : E) (h : F x q = 0) : q ∈ Icc 0 1 := by
    simpa only [h, sub_zero] using hcube x q
  have hstrict (x : E) (hx : x ∈ K) (q : E) (hq : F x q = 0) (h0 : q ≠ 0) :
      H (Y x q) < H x :=
    (lt_add_of_pos_right _ (ha x hx q hq h0)).trans_le (hdrop x hx q hq).2
  have hstable (t : ℝ) (b x : E) (hx : x ∈ sublevel K H t) (q : E) (hq : F x q = 0) :
      ∀ᶠ r : E × E in 𝓝 (x, q), r.1 ∈ sublevel K H t → F r.1 r.2 = 0 →
        (Y r.1 r.2 ∈ pathComponentIn (sublevel K H t) b ↔
          Y x q ∈ pathComponentIn (sublevel K H t) b) := by
    have hout : Y x q ∈ sublevel K H t := by
      by_cases h0 : q = 0
      · rwa [h0, hblank x hx.1]
      exact ⟨(hdrop x hx.1 q hq).1, (hstrict x hx.1 q hq h0).trans hx.2⟩
    filter_upwards [(hy.tendsto (x, q)).eventually
      (eventually_component hc hH hout b)] with p hp hpx hpq
    exact hp (hdrop _ hpx.1 _ hpq).1
  obtain ⟨hp, ⟨y, hyV, hym⟩, hd⟩ := hp
  obtain ⟨z, hz, hzmin⟩ := exists_component_minimum hK hc hH hp
  have hzK := (pathComponentIn_subset hz).1
  have hzm : 0 ≤ m z := by
    by_contra! hnegz
    let A := fun x => {q | Y x q ∈ pathComponentIn (sublevel K H h) p}
    have heq := selectedDegree_eq_of_joinedIn F hf hbox _ A (hstable h p)
      (show JoinedIn (sublevel K H h) p z from hz)
    have hempty : selectedDegree (F z) (A z) = 0 := by
      apply selectedDegree_eq_zero
      intro q hq he
      have h0 : q ≠ 0 := fun e => hneg z hzK hnegz (e ▸ he)
      exact (hstrict z hzK q he h0).not_ge (hzmin hq)
    exact zero_ne_one (hempty.symm.trans (heq.symm.trans hd))
  have hzloc := localMin_of_component hc hH (pathComponentIn_subset hz)
    (by rw [pathComponentIn_congr hz]; exact hzmin)
  obtain ⟨b, w, hzb, hbw, hw, hsub⟩ := lower_component hm hη hγ hδ hpass hz
    (hmin z hzK hzloc hzm) hyV hym
  refine ⟨b, ⟨hbw.source_mem, ⟨w, hbw, hw⟩, ?_⟩, hsub⟩
  let t := h - min γ δ
  let W := pathComponentIn (sublevel K H t) b
  let A := fun x => {q | Y x q ∈ W}
  let B := fun x => {q | q ≠ 0 ∧ q ∈ A x}
  let S := {x | x ∈ K ∧ η / 2 ≤ m x ∧ H x < t + δ}
  have hnz : selectedDegree (F b) (B b) = 0 := by
    have hstay (x : E) (hx : x ∈ S) (q : E) (hq : F x q = 0) :
        ∀ᶠ p : E × E in 𝓝 (x, q), p.1 ∈ S → F p.1 p.2 = 0 →
          (p.2 ∈ B p.1 ↔ q ∈ B x) := by
      by_cases h0 : q = 0
      · subst q
        filter_upwards [hpos x hx.1 ((half_pos hη).trans_le hx.2.1)] with p hp _ he
        have he0 : p.2 = 0 := hp.symm.trans he
        simp [B, he0]
      have hout : Y x q ∈ sublevel K H t := by
        have hlt := (hdrop x hx.1 q hq).2.trans_lt hx.2.2
        have hle := hsep x hx.1 hx.2.1 q hq h0
        exact ⟨(hdrop x hx.1 q hq).1,
          lt_of_add_lt_add_right ((add_le_add_right hle _).trans_lt hlt)⟩
      filter_upwards [(hy.tendsto (x, q)).eventually (eventually_component hc hH hout b),
        (continuous_snd.tendsto (x, q)).eventually (eventually_ne_nhds h0)]
        with p hp hp0 hpx hpq
      exact and_congr (iff_of_true hp0 h0) (hp (hdrop _ hpx.1 _ hpq).1)
    refine (selectedDegree_eq_of_joinedIn F hf hbox S B hstay hzb).symm.trans ?_
    apply selectedDegree_eq_zero
    intro q hq he
    exact (hstrict z hzb.source_mem.1 q he hq.1).not_ge (hzmin (hsub hq.2))
  have hbK := hbw.source_mem.1
  have hpair : Continuous (fun q : E => (b, q)) := continuous_const.prodMk continuous_id
  have hnear := (hpair.tendsto 0).eventually
    (hpos b hbK ((half_pos hη).trans_le hzb.target_mem.2.1))
  have h0 : (0 : E) ∈ A b := by
    change Y b 0 ∈ W
    rw [hblank b hbK]
    exact mem_pathComponentIn_self hbw.source_mem
  have hsplit : selectedDegree (F b) (A b) = 1 + selectedDegree (F b) (B b) := by
    apply selectedDegree_add_blank (F b) (A b) (hcont b) (hbox b) hnear h0
    intro q hq
    filter_upwards [(hpair.tendsto q).eventually
      (hstable t b b hbw.source_mem q hq)] with r hr
    exact hr hbw.source_mem
  rw [hnz, add_zero] at hsplit
  exact hsplit

/-- A continuous potential with the indicated uniform passage is incompatible with
descent by the charge on every root of a continuous cube fixed-point equation. -/
theorem no_potential (K : Set E) (H m : E → ℝ) (F Y : E → E → E) (a : E → ℝ) (η γ : ℝ)
    (hK : IsCompact K) (hc : Convex ℝ K) (hH : Continuous H) (hm : Continuous m)
    (hf : Continuous (fun p : E × E => F p.1 p.2))
    (hy : Continuous (fun p : E × E => Y p.1 p.2))
    (hne : ∃ x ∈ K, m x ≤ 0) (hcube : ∀ x q, q - F x q ∈ Icc 0 1)
    (hneg : ∀ x ∈ K, m x < 0 → F x 0 ≠ 0)
    (hpos : ∀ x ∈ K, 0 < m x → ∀ᶠ p : E × E in 𝓝 (x, 0), F p.1 p.2 = p.2)
    (hblank : ∀ x ∈ K, Y x 0 = x)
    (ha : ∀ x ∈ K, ∀ q, F x q = 0 → q ≠ 0 → 0 < a q)
    (hdrop : ∀ x ∈ K, ∀ q, F x q = 0 → Y x q ∈ K ∧ H (Y x q) + a q ≤ H x)
    (hη : 0 < η) (hγ : 0 < γ)
    (hmin : ∀ z ∈ K, IsLocalMinOn H K z → 0 ≤ m z → η < m z)
    (hpass : ∀ x ∈ K, m x = η → ∃ b y,
      JoinedIn {w | w ∈ K ∧ η / 2 ≤ m w ∧ H w ≤ H x} x b ∧
      JoinedIn {w | w ∈ K ∧ H w ≤ H x - γ} b y ∧ m y ≤ 0)
    (hgap : ∀ ξ : ℝ, 0 < ξ → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ K, ξ ≤ m x → ∀ q, F x q = 0 → q ≠ 0 → δ ≤ a q) : False := by
  obtain ⟨δ, hδ, hsep⟩ := hgap (η / 2) (half_pos hη)
  obtain ⟨p, hp, hpm⟩ := hne
  obtain ⟨v, _, hmax⟩ := hK.exists_isMaxOn ⟨p, hp⟩ hH.continuousOn
  let h := H v + 1
  have htop : K ⊆ sublevel K H h := fun _ hx => ⟨hx, (hmax hx).trans_lt (lt_add_one _)⟩
  have hinit : DegreeOneComponent K H m F Y h p := by
    refine ⟨htop hp, ⟨p, mem_pathComponentIn_self (htop hp), hpm⟩, ?_⟩
    apply selectedDegree_eq_one_of_total (F p) _ (hf.comp
      (continuous_const.prodMk continuous_id)) (hcube p)
    intro q hq
    exact (JoinedIn.of_segment_subset (hc.segment_subset hp (hdrop p hp q hq).1)).mono htop
  refine descent_false hK hH (lt_min hγ hδ) (DegreeOneComponent K H m F Y)
    (fun _ _ hs => hs.1) ?_ hinit
  intro t b hb
  obtain ⟨w, hw, _⟩ := lower_degree_one_component K H m F Y a η γ hK hc hH hm hf hy
    hcube hneg hpos hblank ha hdrop hη hγ hmin hpass hδ hsep hb
  exact ⟨w, hw⟩

end Math.Topology.CriticalLevel
