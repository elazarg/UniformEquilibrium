import MathUE.Topology.CriticalLevel
import MathUE.Topology.SelectedDegree

/-! # A degree obstruction to strict descent on nonzero roots

A positive margin makes the zero root isolated with index one. Along two paths
sharing the same marked point, transport first the entire class of roots returning
to a lower component, then the nonzero members of that class. At their respective
other endpoints both selections are empty.
-/

namespace Math.Topology.CriticalLevel

open Filter Set _root_.Topology

variable {n : ℕ}

local notation "E" => (Fin n → ℝ)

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
  have hcont (x : E) : Continuous (F x) := hf.comp (continuous_const.prodMk continuous_id)
  have hbox (x q : E) (h : F x q = 0) : q ∈ Icc 0 1 := by
    simpa only [h, sub_zero] using hcube x q
  have hstrict (x : E) (hx : x ∈ K) (q : E) (hq : F x q = 0) (h0 : q ≠ 0) :
      H (Y x q) < H x :=
    (lt_add_of_pos_right _ (ha x hx q hq h0)).trans_le (hdrop x hx q hq).2
  have hglobal (x : E) (hx : x ∈ K) (hxm : IsMinOn H K x) : 0 ≤ m x := by
    by_contra! hmx
    have hempty : selectedDegree (F x) univ = 0 := by
      apply selectedDegree_eq_zero
      intro q _ hq
      have h0 : q ≠ 0 := fun e => hneg x hx hmx (e ▸ hq)
      exact (hstrict x hx q hq h0).not_ge (hxm (hdrop x hx q hq).1)
    exact zero_ne_one (hempty.symm.trans (selectedDegree_eq_one_of_total (F x) univ
      (hcont x) (hcube x) (fun _ _ => mem_univ _)))
  obtain ⟨δ, hδ, hsep⟩ := hgap (η / 2) (half_pos hη)
  obtain ⟨t, z, b, w, hzb, hbw, hw, hwm, hzm⟩ :=
    exists_crossing hK hc hH hm hne hη hγ hδ hmin hpass hglobal
  let W := pathComponentIn (sublevel K H t) b
  let A := fun x => {q | Y x q ∈ W}
  let B := fun x => {q | q ≠ 0 ∧ q ∈ A x}
  let S := {x | x ∈ K ∧ η / 2 ≤ m x ∧ H x < t + δ}
  have hstable (x : E) (hx : x ∈ sublevel K H t) (q : E) (hq : F x q = 0) :
      ∀ᶠ p : E × E in 𝓝 (x, q), p.1 ∈ sublevel K H t → F p.1 p.2 = 0 →
        (p.2 ∈ A p.1 ↔ q ∈ A x) := by
    have hout : Y x q ∈ sublevel K H t := by
      by_cases h0 : q = 0
      · rwa [h0, hblank x hx.1]
      exact ⟨(hdrop x hx.1 q hq).1, (hstrict x hx.1 q hq h0).trans hx.2⟩
    filter_upwards [(hy.tendsto (x, q)).eventually
      (eventually_component hc hH hout b)] with p hp hpx hpq
    exact hp (hdrop _ hpx.1 _ hpq).1
  have hall : selectedDegree (F b) (A b) = 0 := by
    refine (selectedDegree_eq_of_joinedIn F hf hbox _ A hstable hbw).trans ?_
    apply selectedDegree_eq_zero
    intro q hq he
    have hwK := hbw.target_mem.1
    have h0 : q ≠ 0 := fun e => hneg w hwK hw (e ▸ he)
    exact (hstrict w hwK q he h0).not_ge (hwm hq)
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
    exact (hstrict z hzb.source_mem.1 q he hq.1).not_ge (hzm hq.2)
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
      (hstable b hbw.source_mem q hq)] with r hr
    exact hr hbw.source_mem
  rw [hall, hnz, add_zero] at hsplit
  exact zero_ne_one hsplit

end Math.Topology.CriticalLevel
