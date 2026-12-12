/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import UniformEquilibrium.Quitting.Bellman.Finite.EndpointNashClosed
import UniformEquilibrium.Quitting.Classification.BadRootPremiumSupport
import UniformEquilibrium.Quitting.Projective.FullExactRootPotentialMinimum
import UniformEquilibrium.Quitting.Projective.PolynomialForwardCertificateCharacterization
import UniformEquilibrium.Quitting.Classification.LCP.ThreeCore.AmbientCarrierElimination
import UniformEquilibrium.Quitting.Classification.LCP.NormalCorePunishmentNormal
import UniformEquilibrium.Quitting.Punishment.FiniteWordPunishmentFloor
import UniformEquilibrium.Quitting.Root.CompactExactNashFiberMoat
import UniformEquilibrium.Quitting.Root.FirstBranch
import MathUE.Interval.RationalPolynomialRegularity
import UniformEquilibrium.Quitting.Punishment.ZeroSoloDisjunct

/-! # Product tests and ranked crossings on every nonempty block

All coordinates use the original raw receipts. The singleton continuation
in the two endpoints makes the blank reward equal the player's own solo.
The proof uses the exact-root potential and a short segment crossing at a
minimum. A second family of minima, one per player, controls all exact
root paths from those inputs with a common positive margin. Minimizing
over the union of low inputs and outputs with a binding quit offer
produces a final nonblank stage.
-/

noncomputable section

namespace GameTheory.BlockWitness

open Set Filter Topology Metric ThreeCoreAmbientCarrierElimination

abbrev Player := Fin 4
abbrev State := Payoff Player
abbrev Product := Player → PMF Bool
abbrev Table := {S : Finset Player // S.Nonempty} → State

variable (r : Table)

def solo : State := fun i => r (quittingSingletonTerminal i) i

def wait (q : Product) (i : Player) := quittingRootContinuePayoff r (solo r) q i
def offer (q : Product) (i : Player) := quittingRootQuitPayoff r (solo r) q i
def Proper (q : Product) : Prop := ∀ i, 0 < (q i false).toReal

/-- All four tests are on just the two products, without unknown continuation values. -/
def Test (S : Finset Player) (q u : Product) : Prop :=
  Proper q ∧ Proper u ∧
  (∃ k ∈ S, solo r k < wait r q k ∧ offer r q k ≤ wait r q k) ∧
  (∀ i ∈ S, 0 < (q i true).toReal → solo r i < offer r q i) ∧
  (∃ h ∈ S, offer r u h ≤ wait r u h) ∧
  (∀ i ∈ S, 0 < (q i true).toReal → offer r q i < wait r q i → offer r u i < solo r i)

private theorem offer_eq (x : State) (q : Product) (i : Player) :
    quittingRootQuitPayoff r x q i = offer r q i := by
  exact (quittingRootQuitPayoff_eq_fixedOpponentsQuitValue r (fun _ => q) i x 0).trans
    (quittingRootQuitPayoff_eq_fixedOpponentsQuitValue r (fun _ => q) i (solo r) 0).symm

private theorem wait_mono (x y : State) (q : Product) (i : Player) (h : x i ≤ y i) :
    quittingRootContinuePayoff r x q i ≤ quittingRootContinuePayoff r y q i := by
  refine (quittingRootContinuePayoff_eq_fixedOpponents r (fun _ => q) i x 0).le.trans ?_
  refine le_trans ?_ (quittingRootContinuePayoff_eq_fixedOpponents r (fun _ => q) i y 0).ge
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h
    (quittingStationaryFixedOpponentsContinueMass_nonneg q i))

/-- At a proper Nash product the output equals the wait value, dominates
the quit offer, and equals that offer for every active player. -/
theorem offer_optimal (x : State) (q : Product) (hn : IsεQuittingRootNash r x 0 q)
    (hp : Proper q) (i : Player) :
    offer r q i ≤ quittingRootSuccessorPayoff r x q i ∧
    quittingRootSuccessorPayoff r x q i = quittingRootContinuePayoff r x q i ∧
    (0 < (q i true).toReal → offer r q i = quittingRootSuccessorPayoff r x q i) := by
  rw [← offer_eq r x]
  have hq := quittingRootQuitPayoff_le_successor_of_isZeroNash r x q i hn
  have hc := quittingRootContinuePayoff_le_successor_of_isZeroNash r x q i hn
  have hm := quittingRootSuccessorPayoff_eq_endpointMix r x q i
  have hs := quittingRoot_continueProbability_add_quitProbability q i
  have h (a b y z w : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (h1 : b + a = 1)
      (hy : y ≤ w) (hz : z ≤ w) (hw : w = a * y + b * z) :
      w = z ∧ (0 < a → y = w) := by
    have he : a * (w - y) + b * (w - z) = 0 := by
      nlinarith only [hw, congrArg (fun t => t * w) h1]
    constructor
    · by_contra! hne
      linarith [mul_nonneg ha (sub_nonneg.mpr hy),
        mul_pos hb (sub_pos.mpr (lt_of_le_of_ne hz (Ne.symm hne)))]
    · intro ha'
      by_contra! hne
      linarith [mul_nonneg hb.le (sub_nonneg.mpr hz),
        mul_pos ha' (sub_pos.mpr (lt_of_le_of_ne hy hne))]
  exact ⟨hq, h _ _ _ _ _ ENNReal.toReal_nonneg (hp i) hs hq hc hm⟩

private theorem proper_of_not_sure (q : Product) (hn : ¬QuittingRootHasSureQuitter q) :
    Proper q := by
  intro i
  exact ENNReal.toReal_pos (fun h => hn ⟨i, (pmf_eq_pure_true_iff_apply_false_eq_zero
    (q i)).mpr h⟩) ((q i).apply_ne_top false)

private theorem sure_drop (x y : State) (q : Product) (hy : y ≤ x)
    (hn : IsεQuittingRootNash r x 0 q) (hs : QuittingRootHasSureQuitter q) :
    IsεQuittingRootNash r y 0 q := by
  rw [isZeroQuittingRootNash_iff_coordinateNashDefect_eq_zero]
  intro i
  refine le_antisymm ?_ (quittingRootCoordinateNashDefect_nonneg r y q i)
  rw [quittingRootCoordinateNashDefect, sub_nonpos, offer_eq r y, ← offer_eq r x]
  have he : quittingRootSuccessorPayoff r y q i = quittingRootSuccessorPayoff r x q i :=
    quittingRootExpectedPayoff_eq_of_hasSureQuitter r q hs y x i
  rw [he]
  exact max_le (quittingRootQuitPayoff_le_successor_of_isZeroNash r x q i hn)
    ((wait_mono r y x q i (hy i)).trans
      (quittingRootContinuePayoff_le_successor_of_isZeroNash r x q i hn))

private theorem floor_exists (hs : ¬HasQuittingPunishmentVectorNashRootWithSureQuitter r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : State, (∀ i, quittingPunishmentValue r i - δ ≤ x i) →
      ∀ q, IsεQuittingRootNash r x 0 q → Proper q := by
  let p : State := quittingPunishmentValue r
  let high : Set (QuittingRootSimplex Player) :=
    {z | quittingRootAbsorptionMass (quittingRootOfSimplex z) = 1}
  have he (q : Product) : QuittingRootHasSureQuitter q ↔ quittingRootAbsorptionMass q = 1 := by
    rw [quittingRootHasSureQuitter_iff_allContinue_mass_zero,
      quittingRootAbsorptionMass, quittingStationaryContinueMass, sub_eq_self]
    exact (ENNReal.toReal_eq_zero_iff _ |>.trans (or_iff_left (PMF.apply_ne_top _ _))).symm
  have hpos (z : QuittingRootSimplex Player) (hz : z ∈ high) :
      0 < quittingRootTotalNashDefect r p (quittingRootOfSimplex z) := by
    refine lt_of_le_of_ne (quittingRootTotalNashDefect_nonneg _ _ _) ?_
    intro h
    obtain ⟨i, hi⟩ := (he (quittingRootOfSimplex z)).mpr hz
    exact hs ⟨i, _, hi, (isZeroQuittingRootNash_iff_coordinateNashDefect_eq_zero _ _ _).mp
      ((isZeroQuittingRootNash_iff_totalNashDefect_eq_zero _ _ _).mpr h.symm)⟩
  obtain ⟨a, ha, hnear⟩ := Math.Topology.exists_eventually_uniform_pos_on_closed_of_compactSpace
    (fun x z => quittingRootTotalNashDefect r x (quittingRootOfSimplex z))
    (continuous_quittingRootTotalNashDefect_simplex r) high
    (isClosed_eq continuous_quittingRootAbsorptionMass_simplex continuous_const) p hpos
  have ht : Tendsto (fun t : ℝ => fun i => p i - t) (𝓝[>] 0) (𝓝 p) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa using (tendsto_const_nhds (x := p i)).sub
      (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
  have hδpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hgap⟩ := (hδpos.and (ht.eventually hnear)).exists
  refine ⟨δ, hδ, fun x hx q hn => proper_of_not_sure q fun hq => ?_⟩
  have hd := hgap (quittingSimplexOfRoot q) (by
    change quittingRootAbsorptionMass _ = 1
    rw [quittingRootOfSimplex_simplexOfRoot]
    exact (he q).mp hq)
  rw [quittingRootOfSimplex_simplexOfRoot,
    (isZeroQuittingRootNash_iff_totalNashDefect_eq_zero _ _ _).mp
      (sure_drop r x (fun i => p i - δ) q hx hn hq)] at hd
  exact ha.not_ge hd

/-- A drop proportional to displacement extends along every sufficiently short
segment near a strictly differentiable point, even for vanishing charges. -/
private theorem segment_drop {H : State → ℝ} {x : State} {D : State →L[ℝ] ℝ}
    (hd : HasStrictFDerivAt H D x) {B : ℝ} (hB : 0 < B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ ball x ε, ∀ b ∈ ball x ε, ∀ A : ℝ,
      ‖b - a‖ ≤ B * A → H b + A ≤ H a → ∀ z ∈ segment ℝ a b, H z ≤ H a := by
  have hl := hd.isLittleO.def (show 0 < 1 / (2 * B) by positivity)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hl
  have he (a b : State) (ha : a ∈ ball x ε) (hb : b ∈ ball x ε) (A : ℝ)
      (hn : ‖b - a‖ ≤ B * A) : |H b - H a - D (b - a)| ≤ A / 2 := by
    have hm : (b, a) ∈ ball (x, x) ε := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hb, ha⟩
    have h := hball hm
    change ‖H b - H a - D (b - a)‖ ≤ 1 / (2 * B) * ‖b - a‖ at h
    rw [Real.norm_eq_abs] at h
    refine h.trans ((mul_le_mul_of_nonneg_left hn (by positivity)).trans ?_)
    exact le_of_eq (by field_simp)
  refine ⟨ε, hε, fun a ha b hb A hn hdrop z hz => ?_⟩
  have hz' := (convex_ball x ε).segment_subset ha hb hz
  have hder : D (b - a) ≤ -(A / 2) := by
    linarith only [(abs_le.mp (he a b ha hb A hn)).1, hdrop]
  rw [segment_eq_image'] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  have hnear : ‖a + t • (b - a) - a‖ ≤ B * (t * A) := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1, mul_left_comm B]
    exact mul_le_mul_of_nonneg_left hn ht.1
  have hu := (abs_le.mp (he _ _ ha hz' (t * A) hnear)).2
  rw [add_sub_cancel_left, map_smul, smul_eq_mul] at hu
  linarith only [hu, mul_le_mul_of_nonneg_left hder ht.1]

/-- If the last point is strictly positive on S and the first has a contact,
some intermediate point is on the lower boundary relative to S. -/
private theorem crossing (S : Finset Player) (a b : State)
    (ha : ∃ i ∈ S, a i ≤ solo r i) (hb : ∀ i ∈ S, solo r i < b i) :
    ∃ z ∈ segment ℝ a b, (∀ i ∈ S, solo r i ≤ z i) ∧ ∃ i ∈ S, z i ≤ solo r i := by
  let U := {z : State | ∀ i ∈ S, solo r i < z i}
  let V := {z : State | ∃ i ∈ S, z i < solo r i}
  have hu : IsOpen U := by
    simp only [U, ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_apply i)
  have hv : IsOpen V := by
    simp only [V, ofPred_exists]
    apply isOpen_iUnion
    intro i
    by_cases h : i ∈ S
    · simp only [h, true_and]
      exact isOpen_lt (continuous_apply i) continuous_const
    · simp [h]
  have huv : Disjoint U V := by
    apply Set.disjoint_left.mpr
    rintro z hz ⟨i, hi, h⟩
    exact (hz i hi).not_ge h.le
  by_contra! h
  have hsub : segment ℝ a b ⊆ U ∪ V := by
    intro z hz
    by_cases hpos : ∀ i ∈ S, solo r i ≤ z i
    · exact Or.inl fun i hi => h z hz hpos i hi
    · push Not at hpos
      exact Or.inr hpos
  have hU := (convex_segment a b).isPreconnected.subset_left_of_subset_union hu hv huv hsub
    ⟨b, right_mem_segment ℝ a b, hb⟩
  obtain ⟨i, hi, hle⟩ := ha
  exact hle.not_gt (hU (left_mem_segment ℝ a b) i hi)

/-- The reward box restricted to the relaxed individual punishment floors. -/
def box (δ B : ℝ) : Set State :=
  Icc (fun i => max (-B) (quittingPunishmentValue r i - δ)) (fun _ => B)

private theorem box_abs {δ B : ℝ} {x : State} (hx : x ∈ box r δ B) (i : Player) :
    |x i| ≤ B :=
  abs_le.mpr ⟨(le_max_left _ _).trans (hx.1 i), hx.2 i⟩

private theorem preserved {δ B : ℝ} (hδ : 0 ≤ δ)
    (hr : ∀ s i, |r s i| ≤ B) {x : State} (hx : x ∈ box r δ B) {q : Product}
    (hn : IsεQuittingRootNash r x 0 q) : quittingRootSuccessorPayoff r x q ∈ box r δ B := by
  have h (i : Player) := abs_le.mp
    (abs_quittingRootSuccessorPayoff_le_bound r x q i hr (box_abs r hx))
  refine ⟨fun i => max_le (h i).1 ?_, fun i => (h i).2⟩
  have he := (isZeroQuittingRootNash_iff_coordinateNashDefect_eq_zero r x q).mp hn i
  rw [quittingRootCoordinateNashDefect, sub_eq_zero] at he
  rw [← he]
  exact quittingPunishmentValue_sub_le_rootEndpointMax r x q i δ hδ
    ((le_max_right _ _).trans (hx.1 i))

private def Seed (S : Finset Player) (x : State) : Prop :=
  ∃ u, Proper u ∧ (∃ h ∈ S, offer r u h ≤ wait r u h) ∧
    ∀ i ∈ S, x i < solo r i → offer r u i < solo r i

private def low (S : Finset Player) (x : State) : Prop := ∃ i ∈ S, x i ≤ solo r i

private theorem isClosed_seed (S : Finset Player) : IsClosed {x | Seed r S x} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have he : ∀ᶠ y : State in 𝓝 x, ∀ i, x i < solo r i → y i < solo r i := by
    apply eventually_all.mpr
    intro i
    by_cases h : x i < solo r i
    · have hnear : ∀ᶠ y : State in 𝓝 x, y i < solo r i :=
        (show Continuous (fun z : State => z i) from continuous_apply i).continuousAt
          (gt_mem_nhds h)
      exact hnear.mono fun _ hy _ => hy
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [he] with y hy
  rintro ⟨u, hp, hh, hu⟩
  exact hx ⟨u, hp, hh, fun i hi h => hu i hi (hy i h)⟩

private theorem isClosed_low (S : Finset Player) : IsClosed {x | low r S x} := by
  simp only [low, ofPred_exists]
  apply isClosed_iUnion_of_finite
  intro i
  by_cases h : i ∈ S
  · simp only [h, true_and]
    exact isClosed_le (continuous_apply i) continuous_const
  · simp [h]

private theorem next_seed {S : Finset Player} {x : State} {q : Product}
    (hn : IsεQuittingRootNash r x 0 q) (hp : Proper q) (hl : low r S x) :
    Seed r S (quittingRootSuccessorPayoff r x q) := by
  obtain ⟨i, hi, he⟩ := hl
  have hu := offer_optimal r x q hn hp i
  exact ⟨q, hp, ⟨i, hi, hu.1.trans (hu.2.1.le.trans (wait_mono r x _ q i he))⟩,
    fun k _ hk => (offer_optimal r x q hn hp k).1.trans_lt hk⟩

private theorem exit_test {S : Finset Player} {x : State} {q : Product}
    (hn : IsεQuittingRootNash r x 0 q) (hp : Proper q)
    (hl : low r S x) (hs : Seed r S x)
    (hexit : ¬ low r S (quittingRootSuccessorPayoff r x q)) :
    ∃ u, Test r S q u := by
  obtain ⟨u, hu, hh, hsign⟩ := hs
  obtain ⟨k, hk, hle⟩ := hl
  unfold low at hexit
  push Not at hexit
  have ho := offer_optimal r x q hn hp k
  have hw := ho.2.1.le.trans (wait_mono r x _ q k hle)
  refine ⟨u, hp, hu, ⟨k, hk, lt_of_lt_of_le (hexit k hk) hw, ho.1.trans hw⟩, ?_, hh, ?_⟩
  · intro i hi ha
    rw [(offer_optimal r x q hn hp i).2.2 ha]
    exact hexit i hi
  · intro i hi ha hd
    apply hsign i hi
    by_contra! h
    have hq := offer_optimal r x q hn hp i
    exact hd.not_ge ((wait_mono r _ x q i h).trans (hq.2.2 ha |>.trans hq.2.1).ge)

private theorem small_segments {B : ℝ} (hB : 0 < B) (hr : ∀ t i, |r t i| ≤ B)
    (H : State → ℝ) (hH : IsQuittingFullExactRootPotential r B H)
    (x : State) (hd : ContDiff ℝ 1 H)
    (hzero : ∀ q, IsεQuittingRootNash r x 0 q → quittingRootAbsorptionMass q = 0) :
    ∀ᶠ a : State in 𝓝 x, (∀ i, |a i| ≤ B) → ∀ q, IsεQuittingRootNash r a 0 q →
      ∀ z ∈ segment ℝ a (quittingRootSuccessorPayoff r a q), H z ≤ H a := by
  have hdiff := (hd.differentiable one_ne_zero x).hasFDerivAt
  obtain ⟨ε, hε, hseg⟩ := segment_drop
    (hd.contDiffAt.hasStrictFDerivAt hdiff one_ne_zero) (show 0 < 2 * B by positivity)
  have hnear := eventually_exactRoot_absorption_lt_of_exact_fiber_absorption_zero
    r x hzero (ε / 2 / (2 * B)) (by positivity)
  filter_upwards [hnear, ball_mem_nhds x (half_pos hε)] with a ha hax hab q hn
  let y := quittingRootSuccessorPayoff r a q
  have hb : ‖y - a‖ ≤ 2 * B * quittingRootAbsorptionMass q := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity)
      (quittingRootAbsorptionMass_nonneg q))]
    exact fun i => abs_quittingRootSuccessorPayoff_sub_tail_le_two_mul_absorptionMass
      r a q i B hr (hab i)
  have hdist : dist y a < ε / 2 := by
    rw [dist_eq_norm]
    exact hb.trans_lt (by
      rw [mul_comm]
      exact (lt_div_iff₀ (by positivity)).mp (ha q hn))
  have hy : y ∈ ball x ε :=
    (dist_triangle y a x).trans_lt ((add_lt_add hdist (show dist a x < ε / 2 from hax)).trans_eq
      (add_halves ε))
  exact hseg a (ball_subset_ball (half_le_self hε.le) hax) y hy _
    hb (hH a hab q hn)

/-- A local minimum subject to the single cap on i cannot lie weakly
above every solo. The segment toward i's column stays at equality on i. -/
private theorem no_contact_min {M B δ : ℝ}
    (hr : ∀ t i, |r t i| ≤ M) (hB : M < B) (hδ : 0 < δ)
    (hnormal : ∀ i, quittingPunishmentValue r i ≤ solo r i)
    (i : Player) (x : State) (hx : x ∈ box r δ B)
    (hi : x i ≤ solo r i) (hs : ∀ k, solo r k ≤ x k)
    (H : State → ℝ) (hd : ContDiff ℝ 1 H) (hH : IsQuittingFullExactRootPotential r B H)
    (hmin : ∀ᶠ a in 𝓝 x, a ∈ box r δ B → a i ≤ solo r i →
      a ∈ segment ℝ x (quittingSoloReward r i) → H x ≤ H a) : False := by
  have he : x i = quittingSoloReward r i i := le_antisymm hi (hs i)
  have hrB : ∀ t k, |r t k| ≤ B := fun t k => (hr t k).trans hB.le
  have hnear : ∀ᶠ a : State in 𝓝 x, ∀ k, quittingPunishmentValue r k - δ ≤ a k := by
    apply eventually_all.mpr
    intro k
    have hk : quittingPunishmentValue r k - δ < x k :=
      (sub_lt_self _ hδ).trans_le ((hnormal k).trans (hs k))
    exact (show Continuous (fun z : State => z k) from continuous_apply k).continuousAt
      (le_mem_nhds hk)
  let v := quittingSoloReward r i
  have hlocal : IsLocalMinOn H (segment ℝ x v) x := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnear,
      mem_nhdsWithin_of_mem_nhds hmin] with a ha hfloor hma
    have hv : v ∈ Icc (fun _ => -B) (fun _ => B) :=
      ⟨fun k => (abs_le.mp (hrB (quittingSingletonTerminal i) k)).1,
       fun k => (abs_le.mp (hrB (quittingSingletonTerminal i) k)).2⟩
    have hx' : x ∈ Icc (fun _ => -B) (fun _ => B) :=
      ⟨fun k => (abs_le.mp (box_abs r hx k)).1, hx.2⟩
    have ha' := (convex_Icc _ _).segment_subset hx' hv ha
    have haB : a ∈ box r δ B := ⟨fun k => max_le (ha'.1 k) (hfloor k), ha'.2⟩
    refine hma haB ?_ ha
    rw [segment_eq_image'] at ha
    obtain ⟨t, _, rfl⟩ := ha
    simp [v, he, solo]
  have hdiff := (hd.differentiable one_ne_zero x).hasFDerivAt
  have hdrift := hH.singletonFace_drift hr hB x i (fun k => ⟨hs k, hx.2 k⟩) he _ hdiff
  have hnonneg := hlocal.hasFDerivWithinAt_nonneg hdiff.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset (show segment ℝ x v ⊆ segment ℝ x v from
      Set.Subset.rfl))
  rw [← neg_sub x v, map_neg] at hnonneg
  exact (not_lt_of_ge (neg_nonneg.mp hnonneg)) (zero_lt_one.trans_le hdrift)

private theorem no_blank_min {M B δ : ℝ}
    (hr : ∀ t i, |r t i| ≤ M) (hB : M < B) (hδ : 0 < δ)
    (hnormal : ∀ i, quittingPunishmentValue r i ≤ solo r i)
    (hp : ∀ x ∈ box r δ B, ∀ q, IsεQuittingRootNash r x 0 q → Proper q)
    (S : Finset Player) (x : State) (hx : x ∈ box r δ B)
    (hl : low r S x) (hs : ∀ i, solo r i ≤ x i)
    (H : State → ℝ) (hd : ContDiff ℝ 1 H) (hH : IsQuittingFullExactRootPotential r B H)
    (hmin : ∀ z ∈ box r δ B, low r S z → Seed r S z → H x ≤ H z)
    (hzero : ∀ q, IsεQuittingRootNash r x 0 q → quittingRootAbsorptionMass q = 0)
    (hu : ∃ u, Proper u ∧ ∃ h ∈ S, offer r u h ≤ wait r u h) : False := by
  obtain ⟨i, hi, hi'⟩ := hl
  have hrB : ∀ t k, |r t k| ≤ B := fun t k => (hr t k).trans hB.le
  have hpos : 0 < B := (abs_nonneg _).trans_lt ((hr (quittingSingletonTerminal i) i).trans_lt hB)
  apply no_contact_min r hr hB hδ hnormal i x hx hi' hs H hd hH
  filter_upwards [small_segments r hpos hrB H hH x hd hzero] with a hseg haB hai _
  have hal : low r S a := ⟨i, hi, hai⟩
  obtain ⟨q, hq⟩ := exists_isZeroQuittingRootNash (reward := r) a
  let y := quittingRootSuccessorPayoff r a q
  have hy : y ∈ box r δ B := preserved r hδ.le hrB haB hq
  have hdesc := hseg (box_abs r haB) q hq
  by_cases hyl : low r S y
  · exact (hmin y hy hyl (next_seed r hq (hp a haB q hq) hal)).trans
      (hdesc y (right_mem_segment ℝ a y))
  unfold low at hyl
  push Not at hyl
  obtain ⟨z, hz, hzfloor, hzl⟩ := crossing r S a y hal hyl
  obtain ⟨u, hproper, hw⟩ := hu
  have hzbox : z ∈ box r δ B := (convex_Icc _ _).segment_subset haB hy hz
  exact (hmin z hzbox hzl ⟨u, hproper, hw, fun k hk hc =>
    ((hzfloor k hk).not_gt hc).elim⟩).trans (hdesc z hz)

private theorem solo_mem_box {B δ : ℝ}
    (hrB : ∀ t i, |r t i| ≤ B) (hδ : 0 < δ)
    (hnormal : ∀ i, quittingPunishmentValue r i ≤ solo r i) :
    solo r ∈ box r δ B := by
  have hs (i : Player) : -B ≤ solo r i ∧ solo r i ≤ B :=
    abs_le.mp (hrB (quittingSingletonTerminal i) i)
  exact ⟨fun i => max_le (hs i).1 ((sub_le_self _ hδ.le).trans (hnormal i)),
    fun i => (hs i).2⟩

private theorem test_of_potential {M B : ℝ}
    (hr : ∀ t i, |r t i| ≤ M) (hB : M < B)
    (hnormal : ∀ i, quittingPunishmentValue r i ≤ solo r i)
    (hsure : ¬HasQuittingPunishmentVectorNashRootWithSureQuitter r)
    (H : State → ℝ) (hd : ContDiff ℝ 1 H) (hH : IsQuittingFullExactRootPotential r B H)
    (S : Finset Player) (hne : S.Nonempty) :
    ∃ q u, Test r S q u := by
  obtain ⟨δ, hδ, hproper⟩ := floor_exists r hsure
  have hp (x : State) (hx : x ∈ box r δ B) :=
    hproper x (fun i => (le_max_right _ _).trans (hx.1 i))
  have hrB (t) (k) := (hr t k).trans hB.le
  have hb := solo_mem_box r hrB hδ hnormal
  obtain ⟨j, hj⟩ := hne
  have hl : low r S (solo r) := ⟨j, hj, le_rfl⟩
  have hseed : Seed r S (solo r) := by
    obtain ⟨q, hn⟩ := exists_isZeroQuittingRootNash (reward := r) (solo r)
    obtain ⟨u, hu, hh, _⟩ := next_seed r hn (hp _ hb q hn) hl
    exact ⟨u, hu, hh, fun i _ h => (lt_irrefl _ h).elim⟩
  let X := box r δ B ∩ {x | low r S x} ∩ {x | Seed r S x}
  have hc : IsCompact X :=
    (isCompact_Icc.inter_right (isClosed_low r S)).inter_right (isClosed_seed r S)
  obtain ⟨x, ⟨⟨hx, hlx⟩, hsx⟩, hmin⟩ :=
    hc.exists_isMinOn ⟨solo r, ⟨hb, hl⟩, hseed⟩ hd.continuous.continuousOn
  have hminimum (z : State) (hz : z ∈ box r δ B) (hlo : low r S z) (hs : Seed r S z) :
      H x ≤ H z := hmin (show z ∈ X from ⟨⟨hz, hlo⟩, hs⟩)
  by_contra hno
  have hzero (q : Product) (hn : IsεQuittingRootNash r x 0 q) :
      quittingRootAbsorptionMass q = 0 := by
    have hq := hp x hx q hn
    have hlow : low r S (quittingRootSuccessorPayoff r x q) := by
      by_contra h
      exact hno ⟨q, exit_test r hn hq hlx hsx h⟩
    have hle := hminimum _ (preserved r hδ.le hrB hx hn) hlow (next_seed r hn hq hlx)
    exact le_antisymm (by linarith only [hle, hH x (box_abs r hx) q hn])
      (quittingRootAbsorptionMass_nonneg q)
  have hs : ∀ i, solo r i ≤ x i := by
    by_contra! h
    obtain ⟨q, hn⟩ := exists_isZeroQuittingRootNash (reward := r) x
    exact (exactRoot_absorptionMass_pos_of_below_singleton r x q hn h).ne' (hzero q hn)
  obtain ⟨u, hu, hh, _⟩ := hseed
  exact no_blank_min r hr hB hδ hnormal hp S x hx hlx hs H hd hH hminimum hzero ⟨u, hu, hh⟩

/-- A separator on any requested reward box, enlarged by one unit. -/
theorem potential_of_failure (M : ℝ) (hr : ∀ t i, |r t i| ≤ M)
    (hfail : ¬∃ payoff : State, (quittingGame r).IsUniformEquilibriumPayoff none payoff) :
    (∀ i, quittingPunishmentValue r i ≤ solo r i) ∧
    ¬HasQuittingPunishmentVectorNashRootWithSureQuitter r ∧
    ∃ H, ContDiff ℝ 1 H ∧ IsQuittingFullExactRootPotential r (M + 1) H := by
  have hcore :=
    normalCore_eq_univ_of_fourPlayer_not_exists_uniformEquilibriumPayoff r (by simp [Player]) hfail
  have hn := QuittingLCPClassification.all_punishmentNormal_of_normalCore_eq_univ r hcore
  have hpos : ∃ i, 0 < r (quittingSingletonTerminal i) i := by
    by_contra! h
    exact hfail (exists_uniformEquilibriumPayoff_of_zeroSolo r h)
  obtain ⟨hsure, t, ht, _, p, hp⟩ :=
    (quittingGame_not_exists_uniformEquilibriumPayoff_iff_noSureRoot_and_rationalPotential
      r M hr hn hpos).mp hfail
  have hH := isQuittingFullExactRootPotential_add_one_of_robust_add_two r
    (by exact_mod_cast ht.le : 0 ≤ (t : ℝ)) hr
    (fun x => Math.Interval.RationalPolynomial.evalReal x p) hp
  exact ⟨hn, hsure, _, Math.Interval.RationalPolynomial.contDiff_evalReal p 1, hH⟩

/-- Failure on the original game forces two proper products on *each* nonempty
block. Both products may depend on the block. Neither is given as an input. -/
theorem exists_test_of_failure
    (hfail : ¬∃ payoff : State, (quittingGame r).IsUniformEquilibriumPayoff none payoff)
    (S : Finset Player) (hne : S.Nonempty) :
    ∃ q u, Test r S q u := by
  obtain ⟨hn, hsure, H, hd, hH⟩ :=
    potential_of_failure r _ (abs_reward_le_quittingRewardBound r) hfail
  exact test_of_potential r (abs_reward_le_quittingRewardBound r)
    (lt_add_one _) hn hsure H hd hH S hne

theorem exists_uniformEquilibriumPayoff_of_failed_test
    (S : Finset Player) (hne : S.Nonempty) (hexcl : ∀ q u, ¬Test r S q u) :
    ∃ payoff : State, (quittingGame r).IsUniformEquilibriumPayoff none payoff := by
  by_contra h
  obtain ⟨q, u, hu⟩ := exists_test_of_failure r h S hne
  exact hexcl q u hu

/-- An exact root carries the given continuation to its one-stage payoff.
The inputs in this relation are annotations, with no profile attached. -/
def ExactStep (x y : State) : Prop :=
  ∃ q, IsεQuittingRootNash r x 0 q ∧ quittingRootSuccessorPayoff r x q = y

/-- One order of the players and one input per player work for every block.
Every nonempty finite path from the selected input has the stated margin.
The first step has positive absorption, while later steps may be blank. -/
structure RankedCrossings (δ : ℝ) (m : State) (x : Player → State) (ε : ℝ) : Prop where
  positive : 0 < ε
  inside : ∀ i, x i ∈ box r δ (quittingRewardBound r + 1)
  capped : ∀ i, x i i ≤ solo r i
  below : ∀ i, ∃ k, x i k < solo r k
  higher : ∀ i j, m i < m j → solo r j < x i j
  first : ∀ i q, IsεQuittingRootNash r (x i) 0 q → Proper q ∧ 0 < quittingRootAbsorptionMass q
  paths : ∀ i y, Relation.TransGen (ExactStep r) (x i) y →
    y ∈ box r δ (quittingRewardBound r + 1) ∧
    (∀ q, IsεQuittingRootNash r y 0 q → Proper q) ∧
    ∀ j, m i ≤ m j → solo r j + ε ≤ y j

private theorem first_charge (x : State) (hbelow : ∃ k, x k < solo r k) :
    ∃ a : ℝ, 0 < a ∧ ∀ q, IsεQuittingRootNash r x 0 q → a ≤ quittingRootAbsorptionMass q := by
  obtain ⟨a, ha, hl⟩ :=
    (isCompact_setOf_isZeroQuittingRootEndpointNash_root r x).exists_forall_le'
      continuous_quittingRootAbsorptionMass_simplex.continuousOn
      (fun z hz => exactRoot_absorptionMass_pos_of_below_singleton r x _
        ((isZeroQuittingRootEndpointNash_iff_isZeroQuittingRootNash r x _).mp hz) hbelow)
  refine ⟨a, ha, fun q hq => ?_⟩
  have h := hl (quittingSimplexOfRoot q) (by
    change IsεQuittingRootEndpointNash r x 0 _
    rw [quittingRootOfSimplex_simplexOfRoot]
    exact (isZeroQuittingRootEndpointNash_iff_isZeroQuittingRootNash r x _).mpr hq)
  simpa only [quittingRootOfSimplex_simplexOfRoot] using h

private theorem path_drop {δ B a : ℝ} (hδ : 0 < δ) (hr : ∀ t i, |r t i| ≤ B)
    {H : State → ℝ} (hH : IsQuittingFullExactRootPotential r B H)
    {x y : State} (hx : x ∈ box r δ B)
    (ha : ∀ q, IsεQuittingRootNash r x 0 q → a ≤ quittingRootAbsorptionMass q)
    (hpath : Relation.TransGen (ExactStep r) x y) :
    y ∈ box r δ B ∧ H y + a ≤ H x := by
  induction hpath with
  | single h =>
    obtain ⟨q, hn, rfl⟩ := h
    exact ⟨preserved r hδ.le hr hx hn,
      (add_le_add le_rfl (ha q hn)).trans (hH x (box_abs r hx) q hn)⟩
  | tail _ h ih =>
    obtain ⟨q, hn, rfl⟩ := h
    have he := hH _ (box_abs r ih.1) q hn
    exact ⟨preserved r hδ.le hr ih.1 hn,
      (add_le_add_left ((le_add_of_nonneg_right (quittingRootAbsorptionMass_nonneg q)).trans he)
        a).trans ih.2⟩

/-- A positive first charge confines the whole path to a compact sublevel.
Consequently the distance from each relevant solo threshold is uniform even
when the number of later steps is unbounded. -/
private theorem path_margin {δ B : ℝ} (hδ : 0 < δ) (hr : ∀ t i, |r t i| ≤ B)
    {H : State → ℝ} (hd : Continuous H) (hH : IsQuittingFullExactRootPotential r B H)
    (x : Player → State) (hx : ∀ i, x i ∈ box r δ B)
    (hbelow : ∀ i, ∃ k, x i k < solo r k)
    (hmin : ∀ j y, y ∈ box r δ B → y j ≤ solo r j → H (x j) ≤ H y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i j, H (x i) ≤ H (x j) →
      ∀ y, Relation.TransGen (ExactStep r) (x i) y → solo r j + ε ≤ y j := by
  have hall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i j, H (x i) ≤ H (x j) →
      ∀ y, Relation.TransGen (ExactStep r) (x i) y → solo r j + ε ≤ y j := by
    apply eventually_all.mpr
    intro i
    obtain ⟨a, ha, hcharge⟩ := first_charge r (x i) (hbelow i)
    let K := box r δ B ∩ {y | H y + a ≤ H (x i)}
    have hc : IsCompact K :=
      isCompact_Icc.inter_right (isClosed_le (hd.add continuous_const) continuous_const)
    apply eventually_all.mpr
    intro j
    by_cases hij : H (x i) ≤ H (x j)
    · have hp (y : State) (hy : y ∈ K) : solo r j < y j := by
        by_contra! h
        exact (lt_add_of_pos_right (H y) ha).not_ge
          (hy.2.trans (hij.trans (hmin j y hy.1 h)))
      obtain ⟨z, hz, hl⟩ := hc.exists_forall_le' (continuous_apply j).continuousOn hp
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (sub_pos.mpr hz))]
        with ε hε _ y hpath
      exact (le_sub_iff_add_le'.mp hε).trans (hl y (path_drop r hδ hr hH (hx i) hcharge hpath))
    · exact Eventually.of_forall fun _ h => (hij h).elim
  exact ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and hall).exists

/-- Failure gives a single order for all blocks, for every sufficiently small
enlargement of the punishment box. Neither the order nor the points nor the
positive margin need be independent of that enlargement. -/
theorem exists_ranked_crossings_of_failure
    (hfail : ¬∃ payoff : State, (quittingGame r).IsUniformEquilibriumPayoff none payoff) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d → ∃ m x ε, RankedCrossings r δ m x ε := by
  obtain ⟨hn, hsure, H, hd, hH⟩ :=
    potential_of_failure r _ (abs_reward_le_quittingRewardBound r) hfail
  obtain ⟨d, hdpos, hp⟩ := floor_exists r hsure
  refine ⟨d, hdpos, fun δ hδ hle => ?_⟩
  let B := quittingRewardBound r + 1
  have hr := abs_reward_le_quittingRewardBound r
  have hB : quittingRewardBound r < B := lt_add_one _
  have hrB (t) (k) := (hr t k).trans hB.le
  have hproper (y : State) (hy : y ∈ box r δ B) :=
    hp y (fun k => (sub_le_sub_left hle _).trans ((le_max_right _ _).trans (hy.1 k)))
  have hb := solo_mem_box r hrB hδ hn
  have hchoose (i : Player) : ∃ x ∈ box r δ B, x i ≤ solo r i ∧
      ∀ y ∈ box r δ B, y i ≤ solo r i → H x ≤ H y := by
    let K := box r δ B ∩ {y | y i ≤ solo r i}
    have hc : IsCompact K :=
      isCompact_Icc.inter_right (isClosed_le (continuous_apply i) continuous_const)
    obtain ⟨x, ⟨hx, hi⟩, hm⟩ :=
      hc.exists_isMinOn ⟨solo r, hb, show solo r i ≤ solo r i from le_rfl⟩
        hd.continuous.continuousOn
    exact ⟨x, hx, hi, fun y hy h => hm (show y ∈ K from ⟨hy, h⟩)⟩
  choose x hx hcap hmin using hchoose
  have hbelow (i : Player) : ∃ k, x i k < solo r k := by
    by_contra! h
    exact no_contact_min r hr hB hδ hn i (x i) (hx i) (hcap i) h H hd hH
      (Eventually.of_forall fun a ha hi _ => hmin i a ha hi)
  obtain ⟨ε, hε, hmargin⟩ := path_margin r hδ hrB hd.continuous hH x hx hbelow hmin
  refine ⟨fun i => H (x i), x, ε, hε, hx, hcap, hbelow, ?_, ?_, ?_⟩
  · intro i j hij
    exact lt_of_not_ge fun h => hij.not_ge (hmin j _ (hx i) h)
  · intro i q hq
    exact ⟨hproper _ (hx i) q hq,
      exactRoot_absorptionMass_pos_of_below_singleton r _ _ hq (hbelow i)⟩
  · intro i y hpath
    have hy := (path_drop r hδ hrB hH (hx i)
      (fun q _ => quittingRootAbsorptionMass_nonneg q) hpath).1
    exact ⟨hy, hproper y hy, fun j hij => hmargin i j hij y hpath⟩

/-- Each block containing i as a minimizer uses the same input and the same
margin. The one-step conclusion follows by a path of length one. -/
theorem RankedCrossings.block {δ ε : ℝ} {m : State} {x : Player → State}
    (h : RankedCrossings r δ m x ε) (i : Player) (S : Finset Player)
    (hi : i ∈ S) (hmin : ∀ j ∈ S, m i ≤ m j) :
    (∃ k ∈ S, x i k ≤ solo r k) ∧
    ∀ q, IsεQuittingRootNash r (x i) 0 q → ∀ j ∈ S,
      solo r j + ε ≤ quittingRootSuccessorPayoff r (x i) q j := by
  refine ⟨⟨i, hi, h.capped i⟩, fun q hn j hj => ?_⟩
  exact (h.paths i _ (.single ⟨q, hn, rfl⟩)).2.2 j (hmin j hj)

/-- To prove existence, one may return to the selected block in any positive
finite number of exact steps. Intermediate payoffs need not stay low. -/
theorem exists_uniformEquilibriumPayoff_of_block_return
    (S : Finset Player) (hne : S.Nonempty) (d : ℝ) (hd : 0 < d)
    (hreturn : ∀ x ∈ box r d (quittingRewardBound r + 1),
      (∃ i ∈ S, x i ≤ solo r i) → (∃ k, x k < solo r k) →
      (∀ q, IsεQuittingRootNash r x 0 q → Proper q) →
      ∃ y, Relation.TransGen (ExactStep r) x y ∧ ∃ j ∈ S, y j ≤ solo r j) :
    ∃ payoff : State, (quittingGame r).IsUniformEquilibriumPayoff none payoff := by
  by_contra hfail
  obtain ⟨δ, hδ, hw⟩ := exists_ranked_crossings_of_failure r hfail
  obtain ⟨m, x, ε, h⟩ := hw (min d δ) (lt_min hd hδ) (min_le_right _ _)
  obtain ⟨i, hi, hmin⟩ := S.exists_min_image m hne
  have hx := h.inside i
  have hb : x i ∈ box r d (quittingRewardBound r + 1) :=
    ⟨fun k => (max_le_max le_rfl (sub_le_sub_left (min_le_left d δ) _)).trans (hx.1 k),
      hx.2⟩
  obtain ⟨y, hpath, j, hj, hjle⟩ := hreturn _ hb ⟨i, hi, h.capped i⟩ (h.below i)
    (fun q hq => (h.first i q hq).1)
  exact (lt_add_of_pos_right (solo r j) h.positive).not_ge
    (((h.paths i y hpath).2.2 j (hmin j hj)).trans hjle)

/-- All outputs of nonblank Nash products belong to this set. The weak
condition also keeps blank products with a contact, making it closed. -/
private def contactOutputs (K : Set State) : Set State :=
  {y | ∃ x ∈ K, ∃ q, IsεQuittingRootNash r x 0 q ∧
    quittingRootSuccessorPayoff r x q = y ∧ ∃ i, quittingRootQuitPayoff r x q i = y i}

private theorem compact_contactOutputs (K : Set State) (hc : IsCompact K) :
    IsCompact (contactOutputs r K) := by
  let Y := fun z : State × QuittingRootSimplex Player =>
    quittingRootSuccessorPayoff r z.1 (quittingRootOfSimplex z.2)
  let N := {z : State × QuittingRootSimplex Player |
    IsεQuittingRootEndpointNash r z.1 0 (quittingRootOfSimplex z.2)}
  let C := {z : State × QuittingRootSimplex Player |
    ∃ i, quittingRootQuitPayoff r z.1 (quittingRootOfSimplex z.2) i = Y z i}
  have hY : Continuous Y := continuous_quittingRootSuccessorPayoff_simplex r
  have hC : IsClosed C := by
    simp only [C, ofPred_exists]
    exact isClosed_iUnion_of_finite fun i => isClosed_eq
      (continuous_quittingRootQuitPayoff_simplex r i) ((continuous_apply i).comp hY)
  let F := ((K ×ˢ univ) ∩ N) ∩ C
  have hF : IsCompact F := ((hc.prod isCompact_univ).inter_right
    (isClosed_isZeroQuittingRootEndpointNash_simplex r)).inter_right hC
  have he : contactOutputs r K = Y '' F := by
    ext y
    constructor
    · rintro ⟨x, hx, q, hn, rfl, hi⟩
      refine ⟨(x, quittingSimplexOfRoot q), ⟨⟨⟨hx, mem_univ _⟩, ?_⟩, ?_⟩, ?_⟩
      · simpa only [N, mem_ofPred_eq, quittingRootOfSimplex_simplexOfRoot] using
          (isZeroQuittingRootEndpointNash_iff_isZeroQuittingRootNash r x q).mpr hn
      · simpa only [C, Y, mem_ofPred_eq, quittingRootOfSimplex_simplexOfRoot] using hi
      · simp only [Y, quittingRootOfSimplex_simplexOfRoot]
    · rintro ⟨z, ⟨⟨hz, hn⟩, hi⟩, rfl⟩
      exact ⟨z.1, hz.1, quittingRootOfSimplex z.2,
        (isZeroQuittingRootEndpointNash_iff_isZeroQuittingRootNash r _ _).mp hn, rfl, hi⟩
  rw [he]
  exact hF.image hY

private theorem blank_of_zero {q : Product} (ha : quittingRootAbsorptionMass q = 0) :
    q = quittingAllContinueRoot := by
  rw [quittingRootAbsorptionMass, sub_eq_zero] at ha
  exact funext (eq_pure_false_of_quittingStationaryContinueMass_eq_one ha.symm)

private theorem successor_le {x U : State} (hx : x ≤ U)
    (hU : ∀ t i, r t i ≤ U i) (q : Product) :
    quittingRootSuccessorPayoff r x q ≤ U := by
  intro i
  unfold quittingRootSuccessorPayoff quittingRootExpectedPayoff
  open _root_.Math.Probability Math.PMFProduct Math.ProbabilityMassFunction in
    refine le_trans ?_ (expect_const (pmfPi q) (U i)).le
    apply expect_mono_on_support
    intro a _
    unfold quittingRootPayoff
    split
    · exact hU _ i
    · exact hx i

/-- Failure forces an actual nonblank exact stage at an annotation, whose
output strictly exceeds every own solo and admits precisely the blank
equilibrium. Both states are bounded above by the coordinatewise receipt
maxima. No physical realization of the annotation is asserted. -/
theorem exists_last_nonblank_of_failure
    (hfail : ¬∃ payoff : State, (quittingGame r).IsUniformEquilibriumPayoff none payoff) :
    ∃ x q y, Proper q ∧ 0 < quittingRootAbsorptionMass q ∧ IsεQuittingRootNash r x 0 q ∧
      quittingRootSuccessorPayoff r x q = y ∧ (∀ i, solo r i < y i) ∧
      (∀ i, ∃ t, x i ≤ r t i) ∧ (∀ i, ∃ t, y i ≤ r t i) ∧
      ∀ u, IsεQuittingRootNash r y 0 u ↔ u = quittingAllContinueRoot := by
  have hr := abs_reward_le_quittingRewardBound r
  let B := quittingRewardBound r + 1
  have hB : quittingRewardBound r < B := lt_add_one _
  have hrB (t) (i) := (hr t i).trans hB.le
  obtain ⟨hnormal, hsure, H, hd, hH⟩ := potential_of_failure r _ hr hfail
  obtain ⟨δ, hδ, hp⟩ := floor_exists r hsure
  have hmax (i : Player) : ∃ t, ∀ s, r s i ≤ r t i := by
    obtain ⟨t, _, ht⟩ := Finset.univ.exists_max_image (fun s => r s i)
      ⟨quittingSingletonTerminal i, Finset.mem_univ _⟩
    exact ⟨t, fun s => ht s (Finset.mem_univ _)⟩
  choose t ht using hmax
  let U : State := fun i => r (t i) i
  have hU (s) (i) : r s i ≤ U i := ht i s
  let K := box r δ B ∩ Iic U
  let D := (K ∩ {x | low r Finset.univ x}) ∪ contactOutputs r K
  have hc : IsCompact K := isCompact_Icc.inter_right isClosed_Iic
  have hD : IsCompact D :=
    (hc.inter_right (isClosed_low r _)).union (compact_contactOutputs r K hc)
  have hs : solo r ∈ D := Or.inl
    ⟨⟨solo_mem_box r hrB hδ hnormal, fun i => hU (quittingSingletonTerminal i) i⟩,
      0, Finset.mem_univ _, le_rfl⟩
  obtain ⟨y, hy, hmin⟩ := hD.exists_isMinOn ⟨solo r, hs⟩ hd.continuous.continuousOn
  have hyK : y ∈ K := by
    rcases hy with h | ⟨x, hx, q, hn, he, _⟩
    · exact h.1
    · rw [← he]
      exact ⟨preserved r hδ.le hrB hx.1 hn, successor_le r hx.2 hU q⟩
  have hz (u : Product) (hn : IsεQuittingRootNash r y 0 u) : quittingRootAbsorptionMass u = 0 := by
    by_contra hne
    have ha := lt_of_le_of_ne (quittingRootAbsorptionMass_nonneg u) (Ne.symm hne)
    obtain ⟨i, hi⟩ := (quittingRootAbsorptionMass_pos_iff_exists_quitProbability_pos u).mp ha
    have hu := hp y (fun k => (le_max_right _ _).trans (hyK.1.1 k)) u hn
    have hm : H y ≤ H (quittingRootSuccessorPayoff r y u) :=
      hmin (show quittingRootSuccessorPayoff r y u ∈ D from
        Or.inr ⟨y, hyK, u, hn, rfl, i, (offer_eq r y u i).trans
          ((offer_optimal r y u hn hu i).2.2 hi)⟩)
    exact (lt_add_of_pos_right _ ha).not_ge ((hH y (box_abs r hyK.1) u hn).trans hm)
  have hblank : IsεQuittingRootNash r y 0 quittingAllContinueRoot := by
    obtain ⟨u, hu⟩ := exists_isZeroQuittingRootNash (reward := r) y
    exact blank_of_zero (hz u hu) ▸ hu
  have hpos (i : Player) : solo r i < y i := by
    by_contra! hi
    apply no_contact_min r hr hB hδ hnormal i y hyK.1 hi
      ((isZeroQuittingRootNash_allContinue_iff_singleton_le r y).mp hblank) H hd hH
    refine Eventually.of_forall fun z hk hlo hseg => ?_
    have hu : quittingSoloReward r i ∈ Iic U := fun k => hU (quittingSingletonTerminal i) k
    have hzU := (convex_Iic U).segment_subset hyK.2 hu hseg
    exact hmin (show z ∈ D from Or.inl ⟨⟨hk, hzU⟩, i, Finset.mem_univ i, hlo⟩)
  rcases hy with h | ⟨x, hx, q, hn, he, i, hi⟩
  · obtain ⟨i, _, hi⟩ := h.2
    exact ((hpos i).not_ge hi).elim
  have hq := hp x (fun k => (le_max_right _ _).trans (hx.1.1 k)) q hn
  refine ⟨x, q, y, hq, ?_, hn, he, hpos,
    fun i => ⟨t i, hx.2 i⟩, fun i => ⟨t i, hyK.2 i⟩, fun u =>
    ⟨fun h => blank_of_zero (hz u h), fun h => h.symm ▸ hblank⟩⟩
  apply lt_of_le_of_ne (quittingRootAbsorptionMass_nonneg q)
  intro ha
  rw [blank_of_zero ha.symm, quittingRootQuitPayoff_allContinueRoot] at hi
  exact (hpos i).ne hi

/-- A second nonblank Nash product from every all-high output excludes
failure, even if this next step would leave the all-high region. -/
theorem exists_uniformEquilibriumPayoff_of_bounded_positive_successor
    (hstep : ∀ x q y, Proper q → 0 < quittingRootAbsorptionMass q →
      IsεQuittingRootNash r x 0 q → quittingRootSuccessorPayoff r x q = y →
      (∀ i, solo r i < y i) → (∀ i, ∃ t, x i ≤ r t i) → (∀ i, ∃ t, y i ≤ r t i) →
      ∃ u, IsεQuittingRootNash r y 0 u ∧
        0 < quittingRootAbsorptionMass u) :
    ∃ payoff : State, (quittingGame r).IsUniformEquilibriumPayoff none payoff := by
  by_contra hfail
  obtain ⟨x, q, y, hp, ha, hn, he, hi, hx, hy, hu⟩ := exists_last_nonblank_of_failure r hfail
  obtain ⟨u, hr, hpos⟩ := hstep x q y hp ha hn he hi hx hy
  rw [(hu u).mp hr, quittingRootAbsorptionMass_allContinue_eq_zero] at hpos
  exact (lt_irrefl _ hpos)

/-- A version for tests that do not require the receipt maxima. -/
theorem exists_uniformEquilibriumPayoff_of_positive_successor
    (hstep : ∀ x q y, Proper q → 0 < quittingRootAbsorptionMass q →
      IsεQuittingRootNash r x 0 q → quittingRootSuccessorPayoff r x q = y →
      (∀ i, solo r i < y i) → ∃ u, IsεQuittingRootNash r y 0 u ∧
        0 < quittingRootAbsorptionMass u) :
    ∃ payoff : State, (quittingGame r).IsUniformEquilibriumPayoff none payoff := by
  apply exists_uniformEquilibriumPayoff_of_bounded_positive_successor
  exact fun x q y hp ha hn he hi _ _ => hstep x q y hp ha hn he hi

end GameTheory.BlockWitness
