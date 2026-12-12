import UniformEquilibrium.Quitting.Classification.FinitePlayer.Bounds
import UniformEquilibrium.Quitting.Classification.NormalPlayer.PotentialExclusion

/-! # Degree obstruction on the box with abnormal-player floors -/

noncomputable section

namespace GameTheory.QuittingFinite

open QuittingNormal

variable {n : ℕ}

/-- A coordinate in a sufficiently narrow solo strip cannot be abnormal. -/
private theorem normal_strip (r : Table n) (B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ quittingRestrictedBox r B, ∀ i, x i - solo r i ≤ ε →
      IsQuittingNormalPlayer r i := by
  by_cases ha : HasQuittingAbnormalPlayer r
  · have hgap := minimumQuittingAbnormalGap_pos r ha
    refine ⟨_, half_pos hgap, fun x hx i hi => le_of_not_gt fun hab => ?_⟩
    have hle : minimumQuittingAbnormalGap r ≤ quittingAbnormalGap r i :=
      csInf_le (quittingAbnormalGapSet_finite r).bddBelow ⟨i, hab, rfl⟩
    have hbound : quittingAbnormalGap r i ≤ x i - solo r i :=
      sub_le_sub (hx.2 i hab) le_rfl
    exact (half_lt_self hgap).not_ge (hle.trans (hbound.trans hi))
  · exact ⟨1, zero_lt_one, fun _ _ i _ => le_of_not_gt fun hi => ha ⟨i, hi⟩⟩

theorem restricted_passageBox (r : Table n) {M : ℝ} (hr : ∀ t i, |r t i| ≤ M) :
    PassageBox r M (quittingRestrictedBox r (M + 1)) where
  compact := isCompact_quittingRestrictedBox _ _
  convex := convex_quittingRestrictedBox _ _
  subset _ hx := mem_signedBox_iff.mpr hx.1
  upper _ hx _ hy hxy :=
    ⟨mem_signedBox_iff.mp hy, fun i hi => (hx.2 i hi).trans (hxy i)⟩
  strip := by
    obtain ⟨ε, hε, hn⟩ := normal_strip r (M + 1)
    refine ⟨ε, hε, fun x hx i hi => ?_⟩
    have hnormal := hn x hx i hi
    have hb := fun t j => (hr t j).trans (lt_add_one M).le
    refine ⟨quittingSolo_mem_restrictedBox hb hnormal, fun z hz τ hτ => ⟨?_, ?_⟩⟩
    · intro j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        exact abs_solo_sub_le r hr i hτ
      · rw [Function.update_of_ne hj]
        exact hz.1 j
    · intro j hj
      have hne : j ≠ i := by
        rintro rfl
        exact (not_lt_of_ge hnormal) hj
      rw [Function.update_of_ne hne]
      exact hz.2 j hj

theorem hazardOutput_mem_restrictedBox (r : Table n) {M : ℝ} (hr : ∀ t i, |r t i| ≤ M)
    {x q : State n} (hx : x ∈ quittingRestrictedBox r (M + 1)) (hq : hazardResidual r x q = 0) :
    hazardOutput r x q ∈ quittingRestrictedBox r (M + 1) := by
  have hc := hazardResidual_zero_mem_cube r hq
  unfold hazardOutput
  rw [quittingHazardBellmanPayoff_eq_rootSuccessorPayoff r q x hc.1 hc.2]
  exact quittingRootSuccessorPayoff_mem_restrictedBox
    (fun t j => (hr t j).trans (lt_add_one M).le) hx
    ((hazardResidual_eq_zero_iff_isZeroNash r x q hc).mp hq)

/-- With a positive solo payoff, no continuously differentiable potential can
decrease by the absorption mass at every exact root of the restricted box. -/
theorem no_exactRootPotential [NeZero n] (r : Table n) {M : ℝ}
    (hr : ∀ t i, |r t i| ≤ M) (hpos : ∃ j, 0 < solo r j) {H : State n → ℝ}
    (hH : ContDiff ℝ 1 H) (hpotential : IsQuittingRestrictedExactRootPotential r (M + 1) H) :
    False := by
  have hb := fun t j => (hr t j).trans (lt_add_one M).le
  refine no_exactRootPotential_on r hr (restricted_passageBox r hr) ?_ ?_ hH hpotential
  · obtain ⟨j, hj⟩ := hpos
    have hn : IsQuittingNormalPlayer r j := isQuittingNormalPlayer_of_solo_pos hj
    refine ⟨quittingSoloReward r j, quittingSolo_mem_restrictedBox hb hn, ?_⟩
    have h := (le_soloMargin_iff r (x := quittingSoloReward r j)).mp le_rfl j
    exact h.trans (sub_self (solo r j)).le
  · exact fun _ hx _ hq => hazardOutput_mem_restrictedBox r hr hx hq

end GameTheory.QuittingFinite
