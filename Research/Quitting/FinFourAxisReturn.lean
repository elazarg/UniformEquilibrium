/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import Research.Quitting.FinFourBlockWitness
import Research.Quitting.FinFourCompleteSingletonReduction
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Returns to a coordinate segment from the solo vector

The finite paths used here carry either exact Nash steps or geometric
moves along a solo face. A geometric move need not be Nash. Its charge
is justified by integrating the singleton derivative inequality.
-/

noncomputable section

namespace GameTheory.BlockWitness

open Set Filter Topology QuittingLCPClassification
open FinFourPositiveAxisDegree (axis)

variable (r : Table)

/-- A charged step of the potential argument. The second constructor
only requires a contact at the moving player and nonnegative centered
payoffs along the segment, tested at its endpoints. -/
inductive Step (x : State) : State → ℝ → Prop
  | root (q : Product) (hn : IsεQuittingRootNash r x 0 q) :
      Step x (quittingRootSuccessorPayoff r x q) (quittingRootAbsorptionMass q)
  | face (i : Player) (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1)
      (hx : solo r ≤ x) (hi : x i = solo r i)
      (hy : solo r ≤ x + p • (quittingSoloReward r i - x)) :
      Step x (x + p • (quittingSoloReward r i - x)) p

/-- A finite sequence of steps with the actual sum of their charges. -/
inductive Path (x : State) : State → ℝ → Prop
  | nil : Path x x 0
  | snoc {y z : State} {a b : ℝ} (h : Path x y a) (hs : Step r y z b) : Path x z (a + b)

/-- Arbitrarily high charge, or a return in the closure with the charge
bounded away from zero. The paths may vary with the approximation. -/
def Returns (x : State) (D : Set State) : Prop :=
  (∀ C : ℝ, ∃ y a, Path r x y a ∧ C ≤ a) ∨
  ∃ z ∈ D, ∃ c : ℝ, 0 < c ∧ z ∈ closure {y | ∃ a, Path r x y a ∧ c ≤ a}

private theorem face_drop {B : ℝ} (hB : quittingRewardBound r < B)
    {H : State → ℝ} (hd : ContDiff ℝ 1 H) (hH : IsQuittingFullExactRootPotential r B H)
    {x : State} (hb : ∀ k, |x k| ≤ B) (i : Player) (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1)
    (hx : solo r ≤ x) (hi : x i = solo r i)
    (hy : solo r ≤ x + p • (quittingSoloReward r i - x)) :
    (∀ k, |(x + p • (quittingSoloReward r i - x)) k| ≤ B) ∧
      H (x + p • (quittingSoloReward r i - x)) + p ≤ H x := by
  let v := quittingSoloReward r i
  let f := fun t : ℝ => x + t • (v - x)
  have hr := abs_reward_le_quittingRewardBound r
  have hseg (t : ℝ) (ht : t ∈ Icc 0 p) (k : Player) : solo r k ≤ f t k ∧ f t k ≤ B := by
    have hh : solo r k ≤ x k + p * (v k - x k) := hy k
    change solo r k ≤ x k + t * (v k - x k) ∧ x k + t * (v k - x k) ≤ B
    constructor
    · rcases le_total 0 (v k - x k) with h | h
      · exact (hx k).trans (le_add_of_nonneg_right (mul_nonneg ht.1 h))
      · exact hh.trans (add_le_add_right (mul_le_mul_of_nonpos_right ht.2 h) _)
    · have hv : v k ≤ B :=
        (abs_le.mp ((hr (quittingSingletonTerminal i) k).trans hB.le)).2
      nlinarith only [mul_le_mul_of_nonneg_left hv ht.1,
        mul_le_mul_of_nonneg_left (abs_le.mp (hb k)).2 (sub_nonneg.mpr (ht.2.trans hp'))]
  refine ⟨fun k => abs_le.mpr ⟨?_, (hseg p ⟨hp.le, le_rfl⟩ k).2⟩, ?_⟩
  · exact (abs_le.mp ((hr (quittingSingletonTerminal k) k).trans hB.le)).1.trans
      (hseg p ⟨hp.le, le_rfl⟩ k).1
  have hf (t : ℝ) : HasDerivAt f (v - x) t := by
    simpa [f] using ((hasDerivAt_id t).smul_const (v - x)).const_add x
  have hder (t : ℝ) : HasDerivAt (H ∘ f) (fderiv ℝ H (f t) (v - x)) t :=
    (hd.differentiable one_ne_zero (f t)).hasFDerivAt.comp_hasDerivAt t (hf t)
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (H ∘ f)
    (fun t => fderiv ℝ H (f t) (v - x)) hp
    (fun t _ => (hder t).continuousAt.continuousWithinAt) (fun t _ => hder t)
  have hc : f t i = v i := by simp [f, v, hi, solo]
  have h := hH.singletonFace_drift hr hB (f t) i (hseg t ⟨ht.1.le, ht.2.le⟩) hc _
    (hd.differentiable one_ne_zero (f t)).hasFDerivAt
  have hv : f t - v = (t - 1) • (v - x) := by
    simp only [f, sub_smul, one_smul]
    abel
  change 1 ≤ fderiv ℝ H (f t) (f t - v) at h
  rw [hv, map_smul, smul_eq_mul] at h
  have hl : fderiv ℝ H (f t) (v - x) ≤ -1 := by
    by_contra! hgt
    linarith only [h, ht.1, mul_lt_mul_of_neg_left hgt
      (sub_neg.mpr (ht.2.trans_le hp'))]
  rw [he, Function.comp_apply, Function.comp_apply, show f 0 = x by simp [f], sub_zero] at hl
  exact (by linarith only [(div_le_iff₀ hp).mp hl] : H (f p) + p ≤ H x)

private theorem path_bound {B : ℝ} (hB : quittingRewardBound r < B)
    {H : State → ℝ} (hd : ContDiff ℝ 1 H) (hH : IsQuittingFullExactRootPotential r B H)
    {x y : State} {a : ℝ} (hx : ∀ i, |x i| ≤ B) (h : Path r x y a) :
    (∀ i, |y i| ≤ B) ∧ H y + a ≤ H x := by
  induction h with
  | nil => exact ⟨hx, by simp⟩
  | @snoc y z a b _ hs ih =>
    have hstep : (∀ i, |z i| ≤ B) ∧ H z + b ≤ H y := by
      cases hs with
      | root q hn =>
        exact ⟨fun i => abs_quittingRootSuccessorPayoff_le_bound r _ _ i
          (fun t k => (abs_reward_le_quittingRewardBound r t k).trans hB.le) ih.1,
          hH y ih.1 q hn⟩
      | face i _ hp hp' hy hi hz => exact face_drop r hB hd hH ih.1 i _ hp hp' hy hi hz
    exact ⟨hstep.1, by linarith only [hstep.2, ih.2]⟩

private theorem no_return {B : ℝ} (hB : quittingRewardBound r < B)
    {H : State → ℝ} (hd : ContDiff ℝ 1 H) (hH : IsQuittingFullExactRootPotential r B H)
    {D : Set State} {x : State} (hx : ∀ i, |x i| ≤ B) (hmin : IsMinOn H D x) :
    ¬Returns r x D := by
  rintro (hu | ⟨z, hz, c, hc, hcl⟩)
  · have hm : x ∈ Icc (fun _ => -B) (fun _ => B) :=
      ⟨fun i => (abs_le.mp (hx i)).1, fun i => (abs_le.mp (hx i)).2⟩
    obtain ⟨w, _, hw⟩ := isCompact_Icc.exists_isMinOn ⟨x, hm⟩ hd.continuous.continuousOn
    obtain ⟨y, a, hp, ha⟩ := hu (H x - H w + 1)
    obtain ⟨hy, he⟩ := path_bound r hB hd hH hx hp
    have hl : H w ≤ H y := hw
      ⟨fun i => (abs_le.mp (hy i)).1, fun i => (abs_le.mp (hy i)).2⟩
    linarith only [hl, he, ha]
  · have hclosed : IsClosed {y | H y + c ≤ H x} :=
      isClosed_le (hd.continuous.add continuous_const) continuous_const
    have hsub : {y | ∃ a, Path r x y a ∧ c ≤ a} ⊆ {y | H y + c ≤ H x} := by
      rintro y ⟨a, hp, ha⟩
      exact (add_le_add le_rfl ha).trans (path_bound r hB hd hH hx hp).2
    exact (lt_add_of_pos_right (H z) hc).not_ge
      ((show H z + c ≤ H x from closure_minimal hsub hclosed hcl).trans (hmin hz))

/-- An unbounded charge from any fixed input suffices, even at an input
that has no relation to the proposed axis. -/
theorem exists_uniformEquilibriumPayoff_of_unbounded_paths (x : State)
    (hu : ∀ C : ℝ, ∃ y a, Path r x y a ∧ C ≤ a) :
    ∃ payoff : State, (quittingGame r).IsUniformEquilibriumPayoff none payoff := by
  by_contra hfail
  let M := max (quittingRewardBound r) ‖x‖
  obtain ⟨_, _, H, hd, hH⟩ := potential_of_failure r M
    (fun t i => (abs_reward_le_quittingRewardBound r t i).trans (le_max_left _ _)) hfail
  have hb : ∀ i, |x i| ≤ M + 1 := fun i =>
    (norm_le_pi_norm x i).trans ((le_max_right _ _).trans (lt_add_one M).le)
  exact no_return r ((le_max_left _ _).trans_lt (lt_add_one M)) hd hH hb
    (show IsMinOn H ∅ x from fun _ h => h.elim) (Or.inl hu)

private theorem base_not_min {B : ℝ} (hB : quittingRewardBound r < B)
    {H : State → ℝ} (hd : ContDiff ℝ 1 H) (hH : IsQuittingFullExactRootPotential r B H)
    (D : Set State) (w : State) (hw : ∀ i, 0 ≤ w i) (hp : ∃ i, 0 < w i)
    (hseg : segment ℝ (solo r) (solo r + (quittingSingletonMatrix r).mulVec w) ⊆ D) :
    ¬IsMinOn H D (solo r) := by
  intro h
  let F := fderiv ℝ H (solo r)
  have hdiff := (hd.differentiable one_ne_zero (solo r)).hasFDerivAt
  have hlocal : IsLocalMinOn H D (solo r) := Filter.mem_of_superset self_mem_nhdsWithin h
  have hn := hlocal.hasFDerivWithinAt_nonneg hdiff.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset hseg)
  rw [add_sub_cancel_left] at hn
  have hvec : (quittingSingletonMatrix r).mulVec w =
      ∑ i, w i • (quittingSoloReward r i - solo r) := by
    funext k
    rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hvec, map_sum] at hn
  have hr := abs_reward_le_quittingRewardBound r
  have hface (i : Player) : F (quittingSoloReward r i - solo r) ≤ -1 := by
    have h1 : 1 ≤ F (solo r - quittingSoloReward r i) :=
      hH.singletonFace_drift hr hB (solo r) i
        (fun k => ⟨le_rfl, (abs_le.mp ((hr (quittingSingletonTerminal k) k).trans hB.le)).2⟩)
        rfl _ hdiff
    rw [← neg_sub, map_neg]
    exact neg_le_neg h1
  have hle : 0 ≤ ∑ i, w i * (-1) := by
    apply hn.trans
    refine Finset.sum_le_sum fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hface i) (hw i)
  obtain ⟨k, hk⟩ := hp
  have hp' := Finset.sum_pos' (s := Finset.univ) (fun i _ => hw i)
    ⟨k, Finset.mem_univ _, hk⟩
  rw [← Finset.sum_mul] at hle
  exact (mul_neg_of_pos_of_neg hp' neg_one_lt_zero).not_ge hle

private theorem coordinates_bounded
    (D : Set State) (hc : IsCompact D) (hne : D.Nonempty) :
    ∃ b : ℝ, ∀ x ∈ D, ∀ i, |x i| ≤ b := by
  let g := fun x : State => ∑ i, |x i|
  have hg : Continuous g := continuous_finsetSum _ fun i _ => (continuous_apply i).abs
  obtain ⟨y, _, hy⟩ := hc.exists_isMaxOn hne hg.continuousOn
  refine ⟨g y, fun x hx i => le_trans ?_ (hy hx)⟩
  exact Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg (x j))
    (Finset.mem_univ i)

private theorem separator_on_compact
    (hfail : ¬∃ payoff : State, (quittingGame r).IsUniformEquilibriumPayoff none payoff)
    (D : Set State) (hc : IsCompact D) (hne : D.Nonempty) :
    ∃ B H, quittingRewardBound r < B ∧ ContDiff ℝ 1 H ∧
      IsQuittingFullExactRootPotential r B H ∧ ∀ x ∈ D, ∀ i, |x i| ≤ B := by
  obtain ⟨b, hb⟩ := coordinates_bounded D hc hne
  let M := max (quittingRewardBound r) b
  have hl : quittingRewardBound r ≤ M := le_max_left _ _
  have hu : b ≤ M := le_max_right _ _
  obtain ⟨_, _, H, hd, hH⟩ := potential_of_failure r M
    (fun t i => (abs_reward_le_quittingRewardBound r t i).trans hl) hfail
  exact ⟨M + 1, H, hl.trans_lt (lt_add_one M), hd, hH,
    fun x hx i => (hb x hx i).trans (hu.trans (lt_add_one M).le)⟩

/-- A compact domain containing a segment in a nontrivial nonnegative
combination of solo directions must have a nonbase point without a return
if the original game fails. The returning endpoints may lie on other segments. -/
theorem exists_no_return_of_failure
    (hfail : ¬∃ payoff : State, (quittingGame r).IsUniformEquilibriumPayoff none payoff)
    (D : Set State) (hc : IsCompact D) (w : State) (hw : ∀ i, 0 ≤ w i) (hp : ∃ i, 0 < w i)
    (hseg : segment ℝ (solo r) (solo r + (quittingSingletonMatrix r).mulVec w) ⊆ D) :
    ∃ x ∈ D, x ≠ solo r ∧ ¬Returns r x D := by
  have hmem : solo r ∈ D := hseg (left_mem_segment ℝ _ _)
  obtain ⟨B, H, hB, hd, hH, hb⟩ := separator_on_compact r hfail D hc ⟨solo r, hmem⟩
  obtain ⟨x, hx, hmin⟩ := hc.exists_isMinOn ⟨solo r, hmem⟩ hd.continuous.continuousOn
  refine ⟨x, hx, ?_, no_return r hB hd hH (hb x hx) hmin⟩
  intro he
  rw [he] at hmin
  exact base_not_min r hB hd hH D w hw hp hseg hmin

/-- The original solo levels are included at parameter zero. -/
def axisSegment (j : Player) (L : ℝ) : Set State :=
  (fun t : ℝ => solo r + t • axis j) '' Icc 0 L

private theorem compact_axis (j : Player) (L : ℝ) : IsCompact (axisSegment r j L) :=
  isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))

private theorem no_return_on_axis_domain
    (hfail : ¬∃ payoff : State, (quittingGame r).IsUniformEquilibriumPayoff none payoff)
    (j : Player) (w : State) (hw : ∀ i, 0 ≤ w i)
    (he : (quittingSingletonMatrix r).mulVec w = axis j)
    (L : ℝ) (hL : 0 < L) (D : Set State) (hc : IsCompact D)
    (hsub : axisSegment r j L ⊆ D) :
    ∃ x ∈ D, x ≠ solo r ∧ ¬Returns r x D := by
  have hp : ∃ i, 0 < w i := by
    by_contra! h
    have hw0 : w = 0 := funext fun i => le_antisymm (h i) (hw i)
    have hj := congrFun he j
    simp [hw0, axis] at hj
  obtain ⟨i, hi⟩ := hp
  refine exists_no_return_of_failure r hfail D hc (L • w)
    (fun k => mul_nonneg hL.le (hw k)) ⟨i, mul_pos hL hi⟩ ?_
  rw [Matrix.mulVec_smul, he, segment_eq_image', add_sub_cancel_left]
  rintro _ ⟨t, ht, rfl⟩
  apply hsub
  exact ⟨t * L, ⟨mul_nonneg ht.1 hL.le, mul_le_of_le_one_left hL.le ht.2⟩,
    by simp only [smul_smul]⟩

/-- One given nonnegative preimage of the selected unit vector suffices.
At every strictly positive input on that axis, the paths need only return
to some point of the segment, possibly the solo vector. -/
theorem exists_uniformEquilibriumPayoff_of_axis_return
    (j : Player) (w : State) (hw : ∀ i, 0 ≤ w i)
    (he : (quittingSingletonMatrix r).mulVec w = axis j) (L : ℝ) (hL : 0 < L)
    (hret : ∀ t ∈ Ioc 0 L, Returns r (solo r + t • axis j) (axisSegment r j L)) :
    ∃ payoff : State, (quittingGame r).IsUniformEquilibriumPayoff none payoff := by
  by_contra hfail
  obtain ⟨_, ⟨t, ht, rfl⟩, hne, hn⟩ := no_return_on_axis_domain r hfail j w hw he L hL
    _ (compact_axis r j L) Set.Subset.rfl
  exact hn (hret t ⟨lt_of_le_of_ne ht.1 (fun h => hne (by simp [← h])), ht.2⟩)

/-- With all four axes available, the failed game's own singleton matrix
provides the required positive preimage, including in the presence of ties.
A return from any axis to any other axis is allowed. -/
theorem exists_axis_without_return_of_failure
    (hfail : ¬∃ payoff : State, (quittingGame r).IsUniformEquilibriumPayoff none payoff)
    (L : State) (hL : ∀ j, 0 < L j) :
    ∃ j, ∃ t ∈ Ioc 0 (L j),
      ¬Returns r (solo r + t • axis j) (⋃ k, axisSegment r k (L k)) := by
  obtain ⟨_, j, w, hw, he⟩ := finFour_singleton_det_pos_and_positive_axis_of_noUniform r hfail
  let D := ⋃ k, axisSegment r k (L k)
  have hc : IsCompact D := isCompact_iUnion fun k => compact_axis r k (L k)
  obtain ⟨x, hx, hne, hn⟩ := no_return_on_axis_domain r hfail j w (fun i => (hw i).le)
    he (L j) (hL j) D hc (subset_iUnion (fun k => axisSegment r k (L k)) j)
  obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.mp hx
  exact ⟨k, t, ⟨lt_of_le_of_ne ht.1 (fun h => hne (by simp [← h])), ht.2⟩, hn⟩

/-- Finite truncations of varying paths suffice. Only a subsequence of
endpoints needs to converge to the proposed returning point. -/
theorem Returns.of_tendsto {x z : State} {D : Set State} (hz : z ∈ D)
    {y : ℕ → State} (ht : Tendsto y atTop (𝓝 z)) {c : ℝ} (hc : 0 < c)
    (hp : ∀ᶠ n in atTop, ∃ a, Path r x (y n) a ∧ c ≤ a) :
    Returns r x D :=
  Or.inr ⟨z, hz, c, hc, mem_closure_of_tendsto ht hp⟩

/-- An infinite sequence yields all finite truncations, even when some
intermediate steps are blank. -/
theorem path_of_sequence (x : ℕ → State) (a : ℕ → ℝ)
    (hs : ∀ n, Step r (x n) (x (n + 1)) (a n)) (n : ℕ) :
    Path r (x 0) (x n) (∑ k ∈ Finset.range n, a k) := by
  induction n with
  | zero => simpa using (Path.nil (r := r) (x := x 0))
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact ih.snoc (hs n)

end GameTheory.BlockWitness
