/-
Copyright (c) 2026 GameTheory contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: GameTheory contributors
-/

import UniformEquilibrium.SpecialCases.ZeroSum.MertensNeyman.AccountStrategyAlgebraic
import MathUE.DecreasingEvaluation

/-! # Constant payoff under arbitrary patient evaluations of a finite zero-sum game -/

noncomputable section

open Filter Topology Set Math.Probability Math.PMFProduct Math.ProbabilityMassFunction
namespace GameTheory.StochasticGame
/-- Under a selected local saddle the corrected value has one-stage drift equal to the
squared discount times the derivative, uniformly of order strictly greater than one. -/
theorem exists_selected_corrected_value_drift
    (G : StochasticGame (Fin 2)) [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)] (hzs : G.IsZeroSum) :
    let V := G.discountedShapleyRateValue
    let D := fun l s => deriv (fun t => V t s) l
    let W := fun l s => V l s - l * (1 - l) * D l s
    ∃ (x : ℝ → G.StationaryMixedProfile) (q C : ℝ), 0 < q ∧ 0 < C ∧
      ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ s,
        let A := fun i j => l * G.rowStagePayoff s i j +
          (1 - l) * expect (G.pairTransition s i j) (V l)
        ((∀ z, MinimaxLoomis.E A z (stdSimplexEquiv (x l s 1)) ≤ V l s) ∧
          (∀ z, V l s ≤ MinimaxLoomis.E A (stdSimplexEquiv (x l s 0)) z)) ∧
        W l s - expect (G.stationaryStateKernel (x l) s) (W l) = l ^ 2 * D l s ∧
        |W l s - expect (G.stationaryStateKernel (x l) s) (W l)| ≤ C * l ^ (1 + q) := by
  classical
  let V := G.discountedShapleyRateValue
  let D := fun l s => deriv (fun t => V t s) l
  let W := fun l s => V l s - l * (1 - l) * D l s
  obtain ⟨x, hx⟩ := G.exists_selected_discounted_local_drift hzs
  obtain ⟨q, ρ, hq, hρ, hbound⟩ := G.exists_deriv_bound_discountedShapleyRateValue hzs
  refine ⟨x, q, ρ⁻¹, hq, inv_pos.mpr hρ, ?_⟩
  filter_upwards [hx, Ioo_mem_nhdsGT hρ] with l hstep hl
  intro s
  have h := (hstep s).1
  change V l s - _ = l * (D l s - (1 - l) * _) at h
  rw [← expect_stationaryStateKernel, ← expect_stationaryStateKernel] at h
  have he : W l s - expect (G.stationaryStateKernel (x l) s) (W l) = l ^ 2 * D l s := by
    simp only [W, expect_sub, expect_const_mul]
    linarith only [h]
  refine ⟨(hstep s).2, he, ?_⟩
  change |W l s - _| ≤ _
  rw [he, abs_mul, abs_of_nonneg (sq_nonneg l)]
  calc
    _ ≤ l ^ 2 * (l ^ (q - 1) / ρ) :=
      mul_le_mul_of_nonneg_left (hbound l hl s).2 (sq_nonneg l)
    _ = ρ⁻¹ * l ^ (1 + q) := by
      rw [show (1 : ℝ) + q = 2 + (q - 1) by ring, Real.rpow_add hl.1, Real.rpow_two]
      ring

/-- The discounted value and its corrected potential are analytic in a common fractional
power of the discount, with identical limits at discount zero. -/
theorem exists_analytic_reparam_corrected_value
    (G : StochasticGame (Fin 2)) [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)] (hzs : G.IsZeroSum) :
    let V := G.discountedShapleyRateValue
    ∃ (q : ℝ) (f w : G.State → ℝ → ℝ), 0 < q ∧
      (∀ s, AnalyticAt ℝ (f s) 0 ∧ AnalyticAt ℝ (w s) 0 ∧ f s 0 = w s 0) ∧
      ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ s,
        V l s = f s (l ^ q) ∧
          V l s - l * (1 - l) * deriv (fun t => V t s) l = w s (l ^ q) := by
  classical
  obtain ⟨germ⟩ := analyticBellmanGermExistence.forGame G
  let n := germ.ramification
  let q := (n : ℝ)⁻¹
  have hq : 0 < q := inv_pos.mpr (by exact_mod_cast germ.ramification_pos)
  let f := fun (s : G.State) (t : ℝ) => germ.assignment t (.val s 0)
  let w := fun s t => f s t - (1 - t ^ n) * deriv (f s) t * q * t
  have hf (s : G.State) : AnalyticAt ℝ (f s) 0 := germ.analytic_coordinate (.val s 0)
  refine ⟨q, f, w, hq, fun s => ⟨hf s, ?_, by simp [w]⟩, ?_⟩
  · exact (hf s).sub ((((analyticAt_const.sub (analyticAt_id.pow n)).mul
      (hf s).deriv).mul analyticAt_const).mul analyticAt_id)
  let ρ := min 1 (germ.radius ^ n)
  have hρ : 0 < ρ := lt_min zero_lt_one (pow_pos germ.radius_pos _)
  apply Filter.eventually_all.mpr
  intro s
  have hv (l : ℝ) (hl : l ∈ Ioo 0 ρ) :
      G.discountedShapleyRateValue l s = f s (l ^ q) :=
    germ.discountedShapleyRateValue_eq hzs hl s
  obtain ⟨b, hb, hder⟩ := _root_.Math.puiseuxDerivativeEnvelope_of_analytic_rpow_reparam
    hq hρ hv (hf s)
  filter_upwards [Ioo_mem_nhdsGT hb, Ioo_mem_nhdsGT hρ] with l hl hr
  have hd := (hder l hl.1 hl.2).1.deriv
  have hn : (l ^ q) ^ n = l := Real.rpow_inv_natCast_pow hl.1.le germ.ramification_pos.ne'
  have hp : l ^ (q - 1) * l = l ^ q := by
    calc
      _ = l ^ (q - 1) * l ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hl.1, sub_add_cancel]
  refine ⟨hv l hr, ?_⟩
  rw [hv l hr, hd]
  dsimp only [w]
  rw [hn, ← hp]
  ring

/-- Under an arbitrary behavioral profile the expected one-stage Bellman expression is
the history-law average of the local matrix evaluated at the two current mixed actions. -/
theorem expected_discounted_local_matrix
    (G : StochasticGame (Fin 2)) [Fintype G.State] [∀ i, Fintype (G.Act i)]
    (σ : G.BehaviorProfile) (s₀ : G.State) (t : ℕ) (l : ℝ) (V : G.State → ℝ) :
    l * G.expectedStagePayoff σ s₀ t 0 + (1 - l) * G.expectedStateValue σ s₀ (t + 1) V =
      expect (G.histDist σ s₀ t) (fun h =>
        MinimaxLoomis.E (fun i j => l * G.rowStagePayoff h.2 i j +
          (1 - l) * expect (G.pairTransition h.2 i j) V)
          (stdSimplexEquiv (σ 0 t h)) (stdSimplexEquiv (σ 1 t h))) := by
  rw [expectedStagePayoff, expectedStateValue_succ, ← expect_const_mul,
    ← expect_const_mul, ← expect_add]
  apply congrArg (expect _)
  funext h
  rw [stageEUAt, ← expect_const_mul, ← expect_const_mul, ← expect_add]
  have hpair : G.pairMixedActionProfile (σ 0 t h) (σ 1 t h) = fun i => σ i t h := by
    funext i
    fin_cases i <;> rfl
  simpa only [stageActionDist, Equiv.symm_apply_apply, hpair, MinimaxLoomis.E,
    rowStagePayoff, pairTransition] using
    G.expect_pairSimplex_eq_wsum (stdSimplexEquiv (σ 0 t h)) (stdSimplexEquiv (σ 1 t h))
      (fun a => l * G.stagePayoff h.2 a 0 + (1 - l) * expect (G.transition h.2 a) V)

/-- The selected saddle bounds the actual one-stage reward and continuation in expectation
at every date, with arbitrary behavioral play by the opposing player and at all prior dates. -/
theorem exists_selected_behavioral_bellman_step
    (G : StochasticGame (Fin 2)) [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)] (hzs : G.IsZeroSum) :
    let V := G.discountedShapleyRateValue
    let W := fun l s => V l s - l * (1 - l) * deriv (fun t => V t s) l
    ∃ (x : ℝ → G.StationaryMixedProfile) (q C : ℝ), 0 < q ∧ 0 < C ∧
      ∀ᶠ l in 𝓝[>] (0 : ℝ),
      (∀ s, |W l s - expect (G.stationaryStateKernel (x l) s) (W l)| ≤ C * l ^ (1 + q)) ∧
      ∀ (σ : G.BehaviorProfile) (s₀ : G.State) (t : ℕ),
        let current := G.expectedStateValue σ s₀ t (V l)
        let next := l * G.expectedStagePayoff σ s₀ t 0 +
          (1 - l) * G.expectedStateValue σ s₀ (t + 1) (V l)
        ((∀ h, σ 0 t h = x l h.2 0) → current ≤ next) ∧
          ((∀ h, σ 1 t h = x l h.2 1) → next ≤ current) := by
  obtain ⟨x, q, C, hq, hC, hx⟩ := G.exists_selected_corrected_value_drift hzs
  refine ⟨x, q, C, hq, hC, ?_⟩
  filter_upwards [hx] with l hl
  refine ⟨fun s => (hl s).2.2, ?_⟩
  intro σ s₀ t
  dsimp only
  rw [G.expected_discounted_local_matrix, expectedStateValue]
  constructor
  · intro hrow
    apply expect_mono
    intro h
    rw [hrow]
    exact (hl h.2).1.2 _
  · intro hcol
    apply expect_mono
    intro h
    rw [hcol]
    exact (hl h.2).1.1 _

/-- Discounted saddle actions, an extended discounted value and a corrected potential for
weighted play. Both potentials agree at zero and satisfy a common power modulus. -/
structure WeightedSaddleData (G : StochasticGame (Fin 2))
    [Fintype G.State] [∀ i, Fintype (G.Act i)] [∀ i, Nonempty (G.Act i)] where
  action : ℝ → G.StationaryMixedProfile
  value : ℝ → G.State → ℝ
  corrected : ℝ → G.State → ℝ
  exponent : ℝ
  radius : ℝ
  bound : ℝ
  exponent_pos : 0 < exponent
  exponent_lt_one : exponent < 1
  radius_pos : 0 < radius
  bound_nonneg : 0 ≤ bound
  endpoint : corrected 0 = value 0
  discounted : ∀ l ∈ Ioo 0 radius, value l = G.discountedShapleyRateValue l
  variation : ∀ l ∈ Ico 0 radius, ∀ m ∈ Ico 0 radius, ∀ s,
    max |value l s - value m s| |corrected l s - corrected m s| ≤
      bound * |l ^ exponent - m ^ exponent|
  drift : ∀ l ∈ Ioo 0 radius, ∀ s,
    |corrected l s - expect (G.stationaryStateKernel (action l) s) (corrected l)| ≤
      bound * l ^ (1 + exponent)
  bellman : ∀ l ∈ Ioo 0 radius, ∀ (σ : G.BehaviorProfile) (s₀ : G.State) (t : ℕ),
    let current := G.expectedStateValue σ s₀ t (value l)
    let next := l * G.expectedStagePayoff σ s₀ t 0 +
      (1 - l) * G.expectedStateValue σ s₀ (t + 1) (value l)
    ((∀ h, σ 0 t h = action l h.2 0) → current ≤ next) ∧
      ((∀ h, σ 1 t h = action l h.2 1) → next ≤ current)

/-- Every finite two-player zero-sum game supplies the coupled saddle and potential data. -/
theorem nonempty_weightedSaddleData
    (G : StochasticGame (Fin 2)) [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)] (hzs : G.IsZeroSum) : Nonempty (WeightedSaddleData G) := by
  classical
  obtain ⟨x, p, D, hp, hD, hx⟩ := G.exists_selected_behavioral_bellman_step hzs
  obtain ⟨q, f, w, hq, hfw, he⟩ := G.exists_analytic_reparam_corrected_value hzs
  let F := fun t : ℝ => fun s : G.State => (f s t, w s t)
  have hF : AnalyticAt ℝ F 0 := analyticAt_pi_iff.mpr fun s => (hfw s).1.prod (hfw s).2.1
  obtain ⟨a, r, C, ha, hab, hr, hC, hmod⟩ :=
    _root_.Math.exists_lipschitz_power_reparam hF hq (lt_min hp zero_lt_one)
  obtain ⟨b, hb, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hx.and he)
  let ρ := min b (min r 1)
  have hρ : 0 < ρ := lt_min hb (lt_min hr zero_lt_one)
  have hsmall (l : ℝ) (hl : l ∈ Ioo 0 ρ) : l ∈ Ioo (0 : ℝ) b :=
    ⟨hl.1, hl.2.trans_le (min_le_left _ _)⟩
  have hval (l : ℝ) (hl : l ∈ Ioo 0 ρ) :
      (fun s => f s (l ^ q)) = G.discountedShapleyRateValue l := by
    funext s
    exact ((hs (hsmall l hl)).2 s).1.symm
  refine ⟨⟨x, fun l s => f s (l ^ q), fun l s => w s (l ^ q), a, ρ, max C D,
    ha, hab.trans_le (min_le_right _ _), hρ, hC.trans (le_max_left _ _), ?_, hval,
    ?_, ?_, ?_⟩⟩
  · funext s
    simpa only [Real.zero_rpow hq.ne'] using (hfw s).2.2.symm
  · intro l hl m hm s
    have hr' : ρ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
    have h := hmod l ⟨hl.1, hl.2.trans_le hr'⟩ m ⟨hm.1, hm.2.trans_le hr'⟩
    have hc := (norm_le_pi_norm (F (l ^ q) - F (m ^ q)) s).trans h
    have ht := mul_le_mul_of_nonneg_right (le_max_left C D) (abs_nonneg (l ^ a - m ^ a))
    exact hc.trans ht
  · intro l hl s
    have hs' := hs (hsmall l hl)
    have hw : (fun z => w z (l ^ q)) = fun z =>
        G.discountedShapleyRateValue l z - l * (1 - l) *
          deriv (fun t => G.discountedShapleyRateValue t z) l := funext fun z => (hs'.2 z).2.symm
    change |(fun z => w z (l ^ q)) s - _| ≤ _
    rw [hw]
    apply (hs'.1.1 s).trans
    exact mul_le_mul (le_max_right C D)
      (Real.rpow_le_rpow_of_exponent_ge hl.1
        (hl.2.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
        (by linarith [hab.trans_le (min_le_left p 1)]))
      (Real.rpow_nonneg hl.1.le _) (hD.le.trans (le_max_right _ _))
  · intro l hl
    simpa only [hval l hl] using (hs (hsmall l hl)).1.2

namespace WeightedSaddleData

variable {G : StochasticGame (Fin 2)} [Fintype G.State] [∀ i, Fintype (G.Act i)]
  [∀ i, Nonempty (G.Act i)] (D : WeightedSaddleData G)

private theorem expected_variation
    (σ : G.BehaviorProfile) (s₀ : G.State) (t : ℕ) {u v : ℝ}
    (hu : u ∈ Ico 0 D.radius) (hv : v ∈ Ico 0 D.radius)
    (F : ℝ → G.State → ℝ) (hF : F = D.value ∨ F = D.corrected) :
    |G.expectedStateValue σ s₀ t (F u) - G.expectedStateValue σ s₀ t (F v)| ≤
      D.bound * |u ^ D.exponent - v ^ D.exponent| := by
  unfold expectedStateValue
  rw [← expect_sub]
  apply abs_expect_le_of_abs_le
  intro h
  rcases hF with rfl | rfl
  · exact (le_max_left _ _).trans (D.variation u hu v hv h.2)
  · exact (le_max_right _ _).trans (D.variation u hu v hv h.2)

/-- Local estimates at a rate, including at zero when the chosen actions are limiting saddles. -/
def ValidRate (l : ℝ) : Prop :=
  l ∈ Ico 0 D.radius ∧
    (∀ s, |D.corrected l s - expect (G.stationaryStateKernel (D.action l) s) (D.corrected l)| ≤
      D.bound * l ^ (1 + D.exponent)) ∧
    ∀ (σ : G.BehaviorProfile) (s₀ : G.State) (t : ℕ),
      let current := G.expectedStateValue σ s₀ t (D.value l)
      let next := l * G.expectedStagePayoff σ s₀ t 0 +
        (1 - l) * G.expectedStateValue σ s₀ (t + 1) (D.value l)
      ((∀ h, σ 0 t h = D.action l h.2 0) → current ≤ next) ∧
        ((∀ h, σ 1 t h = D.action l h.2 1) → next ≤ current)

theorem validRate_of_pos {l : ℝ} (hl : l ∈ Ioo 0 D.radius) : D.ValidRate l :=
  ⟨⟨hl.1.le, hl.2⟩, D.drift l hl, D.bellman l hl⟩

private theorem expected_corrected_step (σ : G.BehaviorProfile) (s₀ : G.State) (t : ℕ)
    {l : ℝ} (hl : D.ValidRate l)
    (hσ : ∀ i h, σ i t h = D.action l h.2 i) :
    |G.expectedStateValue σ s₀ (t + 1) (D.corrected l) -
      G.expectedStateValue σ s₀ t (D.corrected l)| ≤ D.bound * l ^ (1 + D.exponent) := by
  rw [expectedStateValue_succ, expectedStateValue, ← expect_sub]
  apply abs_expect_le_of_abs_le
  intro h
  have hh : G.stageActionDist σ h = pmfPi (D.action l h.2) := by
    unfold stageActionDist
    congr 1
    exact funext fun i => hσ i h
  rw [hh, abs_sub_comm]
  simpa only [stationaryStateKernel, expect_bind] using hl.2.1 h.2

private def prefixError (d : ℝ) : ℝ :=
  D.bound * (6 * d ^ D.exponent + 3 * (d ^ D.exponent / (1 - D.exponent)))

noncomputable def errorBound (B d : ℝ) : ℝ :=
  D.bound * (6 * d ^ D.exponent + 3 * (d ^ D.exponent / (1 - D.exponent))) +
    2 * (d / D.radius + d) * B

/-- On a prefix of small positive relative rates, a unilateral saddle action bounds the
weighted reward plus the residual discounted value. The prior history law is unrestricted. -/
theorem bounded_prefix_bellman (e : Math.NormalizedEvaluation) {d : ℝ}
    (hc : e.PowerBound D.exponent d) (σ : G.BehaviorProfile)
    (s₀ : G.State) (k : ℕ) (hl : ∀ m ≤ k, D.ValidRate (e.rate m)) :
    let U := ∑ m ∈ Finset.range k, e.weight m * G.expectedStagePayoff σ s₀ m 0
    let residual := e.remaining k * G.expectedStateValue σ s₀ k (D.value (e.rate k))
    let initial := D.value (e.rate 0) s₀
    let err := D.bound * (d ^ D.exponent + d ^ D.exponent / (1 - D.exponent))
    ((∀ m < k, ∀ h, σ 0 m h = D.action (e.rate m) h.2 0) → initial ≤ U + residual + err) ∧
      ((∀ m < k, ∀ h, σ 1 m h = D.action (e.rate m) h.2 1) → U + residual ≤ initial + err) := by
  let A := fun m => e.remaining m * G.expectedStateValue σ s₀ m (D.value (e.rate m))
  let p := fun m => e.weight m * G.expectedStagePayoff σ s₀ m 0
  let c := fun m => D.bound *
    (e.remaining (m + 1) * |e.rate (m + 1) ^ D.exponent - e.rate m ^ D.exponent|)
  have hcost : ∑ m ∈ Finset.range k, c m ≤
      D.bound * (d ^ D.exponent + d ^ D.exponent / (1 - D.exponent)) := by
    unfold c
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hc.switch k)
      D.bound_nonneg
  have hlocal (m : ℕ) (hm : m < k) :
      ((∀ h, σ 0 m h = D.action (e.rate m) h.2 0) → A m - A (m + 1) ≤ p m + c m) ∧
      ((∀ h, σ 1 m h = D.action (e.rate m) h.2 1) → p m ≤ (A m - A (m + 1)) + c m) := by
    have h := (hl m hm.le).2.2 σ s₀ m
    let E := fun u => G.expectedStateValue σ s₀ (m + 1) (D.value u)
    have hs := D.expected_variation σ s₀ (m + 1)
      (show e.rate (m + 1) ∈ Ico 0 D.radius from ⟨(e.rate_mem _).1, (hl _ hm).1.2⟩)
      (show e.rate m ∈ Ico 0 D.radius from ⟨(e.rate_mem _).1, (hl _ hm.le).1.2⟩)
      D.value (Or.inl rfl)
    have hh := abs_le.mp hs
    have hlow := mul_le_mul_of_nonneg_left hh.1 (e.remaining_nonneg (m + 1))
    have hup := mul_le_mul_of_nonneg_left hh.2 (e.remaining_nonneg (m + 1))
    have hid : e.remaining m *
        (e.rate m * G.expectedStagePayoff σ s₀ m 0 + (1 - e.rate m) * E (e.rate m)) =
        p m + e.remaining (m + 1) * E (e.rate m) := by
      rw [mul_add, ← mul_assoc, e.remaining_mul_rate, ← mul_assoc, ← e.remaining_mul_one_sub_rate]
    constructor
    · intro hσ
      have hb := mul_le_mul_of_nonneg_left (h.1 hσ) (e.remaining_nonneg m)
      change A m ≤ _ at hb
      rw [hid] at hb
      dsimp only [A, c, E, p] at *
      linarith only [hb, hlow]
    · intro hσ
      have hb := mul_le_mul_of_nonneg_left (h.2 hσ) (e.remaining_nonneg m)
      change _ ≤ A m at hb
      rw [hid] at hb
      dsimp only [A, c, E, p] at *
      linarith only [hb, hup]
  have hzero : A 0 = D.value (e.rate 0) s₀ := by simp [A]
  constructor
  · intro hσ
    have h := Finset.sum_le_sum (s := Finset.range k) (fun m hm =>
      (hlocal m (Finset.mem_range.mp hm)).1 (hσ m (Finset.mem_range.mp hm)))
    rw [Math.sum_range_sub_succ, Finset.sum_add_distrib, hzero] at h
    change _ ≤ (∑ m ∈ Finset.range k, p m) + A k + _
    linarith only [h, hcost]
  · intro hσ
    have h := Finset.sum_le_sum (s := Finset.range k) (fun m hm =>
      (hlocal m (Finset.mem_range.mp hm)).2 (hσ m (Finset.mem_range.mp hm)))
    rw [Finset.sum_add_distrib, Math.sum_range_sub_succ, hzero] at h
    change (∑ m ∈ Finset.range k, p m) + A k ≤ _
    linarith only [h, hcost]
/-- With both players following the selected actions, the corrected potential is almost
conserved in expectation after multiplication by the remaining mass of the prefix. -/
theorem bounded_prefix_corrected_drift (e : Math.NormalizedEvaluation) {d : ℝ}
    (hc : e.PowerBound D.exponent d) (σ : G.BehaviorProfile)
    (s₀ : G.State) (k : ℕ) (hl : ∀ m ≤ k, D.ValidRate (e.rate m))
    (hσ : ∀ m < k, ∀ i h, σ i m h = D.action (e.rate m) h.2 i) :
    e.remaining k * |G.expectedStateValue σ s₀ k (D.corrected (e.rate k)) -
        D.corrected (e.rate 0) s₀| ≤
      D.bound * (d ^ D.exponent + 2 * (d ^ D.exponent / (1 - D.exponent))) := by
  let A := fun m => G.expectedStateValue σ s₀ m (D.corrected (e.rate m))
  let power := fun m => e.remaining m * e.rate m ^ (1 + D.exponent)
  let switch := fun m => e.remaining (m + 1) * |e.rate (m + 1) ^ D.exponent - e.rate m ^ D.exponent|
  have hlocal (m : ℕ) (hm : m < k) :
      e.remaining k * |A (m + 1) - A m| ≤ D.bound * (switch m + power m) := by
    let B := G.expectedStateValue σ s₀ (m + 1) (D.corrected (e.rate m))
    have hv := D.expected_variation σ s₀ (m + 1)
      (show e.rate (m + 1) ∈ Ico 0 D.radius from ⟨(e.rate_mem _).1, (hl _ hm).1.2⟩)
      (show e.rate m ∈ Ico 0 D.radius from ⟨(e.rate_mem _).1, (hl _ hm.le).1.2⟩)
      D.corrected (Or.inr rfl)
    have hd := D.expected_corrected_step σ s₀ m (hl _ hm.le) (hσ m hm)
    change |A (m + 1) - B| ≤ _ at hv
    change |B - A m| ≤ _ at hd
    have ht := (abs_sub_le (A (m + 1)) B (A m)).trans (add_le_add hv hd)
    apply (mul_le_mul_of_nonneg_left ht (e.remaining_nonneg k)).trans
    unfold switch power
    rw [mul_add, mul_add]
    apply add_le_add
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (e.remaining_antitone hm) (abs_nonneg _)) D.bound_nonneg
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (e.remaining_antitone hm.le)
          (Real.rpow_nonneg (e.rate_mem _).1 _)) D.bound_nonneg
  have hz : A 0 = D.corrected (e.rate 0) s₀ := by simp [A]
  change e.remaining k * |A k - _| ≤ _
  rw [← hz, ← Finset.sum_range_sub A]
  calc
    _ ≤ e.remaining k * ∑ m ∈ Finset.range k, |A (m + 1) - A m| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (e.remaining_nonneg _)
    _ = _ := Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum fun m hm => hlocal m (Finset.mem_range.mp hm)
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ D.bound_nonneg
      have h₁ := hc.switch k
      have h₂ := e.sum_rate_power hc.weight_le D.exponent_pos D.exponent_lt_one k
      change (∑ m ∈ Finset.range k, switch m) ≤ _ at h₁
      change (∑ m ∈ Finset.range k, power m) ≤ _ at h₂
      linarith only [h₁, h₂]

private theorem endpoint_error (e : Math.NormalizedEvaluation) {d : ℝ}
    (hc : e.PowerBound D.exponent d) (σ : G.BehaviorProfile)
    (s₀ : G.State) (k : ℕ) (hl : D.ValidRate (e.rate k))
    (F : ℝ → G.State → ℝ) (hF : F = D.value ∨ F = D.corrected) :
    |e.remaining k * (G.expectedStateValue σ s₀ k (F (e.rate k)) -
        G.expectedStateValue σ s₀ k (D.value 0))| ≤ D.bound * d ^ D.exponent := by
  have hf : F 0 = D.value 0 := hF.elim (fun h => h ▸ rfl) (fun h => h ▸ D.endpoint)
  have hh := D.expected_variation σ s₀ k
    (show e.rate k ∈ Ico 0 D.radius from hl.1)
    (show (0 : ℝ) ∈ Ico 0 D.radius from ⟨le_rfl, D.radius_pos⟩) F hF
  rw [hf, Real.zero_rpow D.exponent_pos.ne', sub_zero,
    abs_of_nonneg (Real.rpow_nonneg hl.1.1 _)] at hh
  rw [abs_mul, abs_of_nonneg (e.remaining_nonneg _)]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (e.remaining_nonneg k)
    _ = D.bound * (e.remaining k * e.rate k ^ D.exponent) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (e.remaining_mul_rate_power_le hc.weight_le D.exponent_pos D.exponent_lt_one k) D.bound_nonneg

/-- The selected policies secure both continuation-adjusted one-sided bounds against
behavioral opponents and satisfy the constant-payoff estimate together, on small-rate prefixes. -/
theorem bounded_small_rate_prefix (e : Math.NormalizedEvaluation) {d : ℝ}
    (hc : e.PowerBound D.exponent d) (σ : G.BehaviorProfile)
    (s₀ : G.State) (k : ℕ) (hl : ∀ m ≤ k, D.ValidRate (e.rate m)) :
    let U := ∑ m ∈ Finset.range k, e.weight m * G.expectedStagePayoff σ s₀ m 0
    let v := D.value 0 s₀
    let residual := e.remaining k * G.expectedStateValue σ s₀ k (D.value 0)
    let follows := fun i => ∀ m < k, ∀ h, σ i m h = D.action (e.rate m) h.2 i
    (follows 0 → v ≤ U + residual + D.prefixError d) ∧
      (follows 1 → U + residual ≤ v + D.prefixError d) ∧
      ((∀ i, follows i) → |U - (1 - e.remaining k) * v| ≤ D.prefixError d) := by
  let R := e.remaining k
  let v := D.value 0 s₀
  let V := G.expectedStateValue σ s₀ k (D.value (e.rate k))
  let W := G.expectedStateValue σ s₀ k (D.corrected (e.rate k))
  let Z := G.expectedStateValue σ s₀ k (D.value 0)
  let U := ∑ m ∈ Finset.range k, e.weight m * G.expectedStagePayoff σ s₀ m 0
  let T := d ^ D.exponent
  let P := T / (1 - D.exponent)
  have hd₀ : 0 ≤ d := (e.nonneg 0).trans (hc.weight_le 0)
  have hT : 0 ≤ D.bound * T := mul_nonneg D.bound_nonneg (Real.rpow_nonneg hd₀ _)
  have hP : 0 ≤ D.bound * P := mul_nonneg D.bound_nonneg
    (div_nonneg (Real.rpow_nonneg hd₀ _) (sub_nonneg.mpr D.exponent_lt_one.le))
  have hR : 0 ≤ R := e.remaining_nonneg k
  have hR1 : R ≤ 1 := by
    simpa only [R, Math.NormalizedEvaluation.remaining_zero] using e.remaining_antitone k.zero_le
  have hV := abs_le.mp (D.endpoint_error e hc σ s₀ k (hl _ le_rfl) _ (Or.inl rfl))
  have hW := abs_le.mp (D.endpoint_error e hc σ s₀ k (hl _ le_rfl) _ (Or.inr rfl))
  have h₀ := D.endpoint_error e hc σ s₀ 0 (hl _ k.zero_le) _ (Or.inl rfl)
  have hw₀ := D.endpoint_error e hc σ s₀ 0 (hl _ k.zero_le) _ (Or.inr rfl)
  simp only [Math.NormalizedEvaluation.remaining_zero, one_mul, expectedStateValue_zero] at h₀ hw₀
  have h₀' := abs_le.mp h₀
  have hw₀' : |R * (D.corrected (e.rate 0) s₀ - v)| ≤ D.bound * T := by
    rw [abs_mul, abs_of_nonneg hR]
    exact (mul_le_mul_of_nonneg_left hw₀ hR).trans
      ((mul_le_mul_of_nonneg_right hR1 hT).trans_eq (one_mul _))
  have hw₀'' := abs_le.mp hw₀'
  change -_ ≤ R * (V - Z) ∧ R * (V - Z) ≤ _ at hV
  change -_ ≤ R * (W - Z) ∧ R * (W - Z) ≤ _ at hW
  have h := D.bounded_prefix_bellman e hc σ s₀ k hl
  dsimp only at h ⊢
  change (_ → D.value (e.rate 0) s₀ ≤ U + R * V + D.bound * (T + P)) ∧
    (_ → U + R * V ≤ D.value (e.rate 0) s₀ + D.bound * (T + P)) at h
  change -_ ≤ D.value (e.rate 0) s₀ - v ∧ D.value (e.rate 0) s₀ - v ≤ _ at h₀'
  change (_ → v ≤ U + R * Z + D.bound * (6 * T + 3 * P)) ∧
    (_ → U + R * Z ≤ v + D.bound * (6 * T + 3 * P)) ∧
    (_ → |U - (1 - R) * v| ≤ D.bound * (6 * T + 3 * P))
  refine ⟨fun hh => ?_, fun hh => ?_, fun hh => ?_⟩
  · linarith only [h.1 hh, h₀'.1, hV.2, hT, hP]
  · linarith only [h.2 hh, h₀'.2, hV.1, hT, hP]
  · have hjoint := D.bounded_prefix_corrected_drift e hc σ s₀ k hl (fun m hm i => hh i m hm)
    change R * |W - D.corrected (e.rate 0) s₀| ≤ D.bound * (T + 2 * P) at hjoint
    rw [← abs_of_nonneg hR, ← abs_mul] at hjoint
    have hj := abs_le.mp hjoint
    apply abs_le.mpr
    constructor
    · linarith only [h.1 (hh 0), h₀'.1, hV.2, hW.1, hj.2, hw₀''.2, hT]
    · linarith only [h.2 (hh 1), h₀'.2, hV.1, hW.2, hj.1, hw₀''.1, hT]

theorem bounded_all_prefixes (e : Math.NormalizedEvaluation) {d : ℝ}
    (hc : e.PowerBound D.exponent d) (hd : d < D.radius)
    (hvalid : ∀ m, 0 < e.remaining m → e.rate m < D.radius → D.ValidRate (e.rate m))
    (σ : G.BehaviorProfile) (s₀ : G.State) (B : ℝ)
    (hpay : ∀ s a, |G.stagePayoff s a 0| ≤ B) (hv : ∀ s, |D.value 0 s| ≤ B) (k : ℕ) :
    let U := e.prefixPayoff (fun m => G.expectedStagePayoff σ s₀ m 0) k
    let v := D.value 0 s₀
    let follows := fun i => ∀ m < k, ∀ h, σ i m h = D.action (e.rate m) h.2 i
    (follows 0 → v ≤ U + e.remaining k * B + D.errorBound B d) ∧
      (follows 1 → U - e.remaining k * B ≤ v + D.errorBound B d) ∧
      ((∀ i, follows i) → |U - (1 - e.remaining k) * v| ≤ D.errorBound B d) := by
  obtain ⟨n, hnk, hl, htail⟩ := e.exists_small_rate_prefix D.radius_pos hc.weight_le hd k
  have hgood m (hm : m ≤ n) := hvalid m (hl m hm).1 (hl m hm).2
  let u := fun m => e.prefixPayoff (fun t => G.expectedStagePayoff σ s₀ t 0) m
  let v := D.value 0 s₀
  let Z := G.expectedStateValue σ s₀ n (D.value 0)
  let M := d / D.radius + d
  have hB : 0 ≤ B := (abs_nonneg _).trans (hv s₀)
  have hM : 0 ≤ M := add_nonneg (div_nonneg ((e.nonneg 0).trans (hc.weight_le 0)) D.radius_pos.le)
    ((e.nonneg 0).trans (hc.weight_le 0))
  have htail' : e.remaining n - e.remaining k ≤ M := by
    rcases htail with rfl | h
    · simpa only [sub_self] using hM
    · linarith only [h, e.remaining_nonneg k]
  have htailB := mul_le_mul_of_nonneg_right htail' hB
  have hZ : |Z| ≤ B := abs_expect_le_of_abs_le _ _ (fun h => hv h.2)
  have hZ' := abs_le.mp hZ
  have hv' := abs_le.mp (hv s₀)
  have hhi := mul_le_mul_of_nonneg_left hZ'.2 (e.remaining_nonneg n)
  have hlo := mul_le_mul_of_nonneg_left hZ'.1 (e.remaining_nonneg n)
  have hΔ := abs_le.mp (e.abs_prefix_sub_le
    (fun m => G.abs_expectedStagePayoff_le hpay σ s₀ m) hnk)
  change -_ ≤ u k - u n ∧ u k - u n ≤ _ at hΔ
  have h := D.bounded_small_rate_prefix e hc σ s₀ n hgood
  change (_ → v ≤ u n + e.remaining n * Z + _) ∧
    (_ → u n + e.remaining n * Z ≤ v + _) ∧ (_ → |u n - (1 - e.remaining n) * v| ≤ _) at h
  change (_ → v ≤ u k + e.remaining k * B + (D.prefixError d + 2 * M * B)) ∧
    (_ → u k - e.remaining k * B ≤ v + (D.prefixError d + 2 * M * B)) ∧
    (_ → |u k - (1 - e.remaining k) * v| ≤ D.prefixError d + 2 * M * B)
  refine ⟨fun hf => ?_, fun hf => ?_, fun hf => ?_⟩
  · have h₁ := h.1 (fun m hm => hf m (hm.trans_le hnk))
    linarith only [h₁, hΔ.1, hhi, htailB]
  · have h₁ := h.2.1 (fun m hm => hf m (hm.trans_le hnk))
    linarith only [h₁, hΔ.2, hlo, htailB]
  · have h₁ := abs_le.mp (h.2.2 (fun i m hm => hf i m (hm.trans_le hnk)))
    have hr := sub_nonneg.mpr (e.remaining_antitone hnk)
    have hup := mul_le_mul_of_nonneg_left hv'.2 hr
    have hdown := mul_le_mul_of_nonneg_left hv'.1 hr
    apply abs_le.mpr
    constructor
    · linarith only [h₁.1, hΔ.1, hup, htailB]
    · linarith only [h₁.2, hΔ.2, hdown, htailB]

theorem discounted_value_limit (s : G.State) :
    Tendsto (fun l => G.discountedShapleyRateValue l s) (𝓝[>] (0 : ℝ)) (𝓝 (D.value 0 s)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hpow := (Real.continuousAt_rpow_const 0 D.exponent (Or.inr D.exponent_pos.le)).tendsto
  rw [Real.zero_rpow D.exponent_pos.ne'] at hpow
  have hL := (hpow.const_mul D.bound).mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)
  rw [mul_zero] at hL
  filter_upwards [Ioo_mem_nhdsGT D.radius_pos, hL.eventually_lt_const hε] with l hl h
  rw [Real.dist_eq, ← D.discounted l hl]
  have hvar := (le_max_left _ _).trans (D.variation l ⟨hl.1.le, hl.2⟩ 0
    ⟨le_rfl, D.radius_pos⟩ s)
  rw [Real.zero_rpow D.exponent_pos.ne', sub_zero,
    abs_of_nonneg (Real.rpow_nonneg hl.1.le _)] at hvar
  exact hvar.trans_lt h

theorem eventually_errorBound_lt (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), D.errorBound B d + d * B < ε := by
  have hp := Real.continuous_rpow_const D.exponent_pos.le
  have h : Continuous (fun d => D.errorBound B d + d * B) := by
    unfold errorBound
    fun_prop (disch := positivity)
  have hz : D.errorBound B 0 + 0 * B = 0 := by
    simp [errorBound, Real.zero_rpow D.exponent_pos.ne']
  have ht := (h.tendsto 0).mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)
  rw [hz] at ht
  exact ht.eventually_lt_const hε

theorem bounded_whole_security (e : Math.NormalizedEvaluation) {d : ℝ}
    (hc : e.PowerBound D.exponent d) (hd : d < D.radius)
    (hvalid : ∀ m, 0 < e.remaining m → e.rate m < D.radius → D.ValidRate (e.rate m))
    (σ : G.BehaviorProfile) (s₀ : G.State) (B : ℝ)
    (hpay : ∀ s a, |G.stagePayoff s a 0| ≤ B) (hv : ∀ s, |D.value 0 s| ≤ B) :
    let U := ∑' m, e.weight m * G.expectedStagePayoff σ s₀ m 0
    let follows := fun i => ∀ m h, σ i m h = D.action (e.rate m) h.2 i
    (follows 0 → D.value 0 s₀ - D.errorBound B d ≤ U) ∧
      (follows 1 → U ≤ D.value 0 s₀ + D.errorBound B d) := by
  have hlim := (e.summable_weight_mul
    (fun m => G.abs_expectedStagePayoff_le hpay σ s₀ m)).hasSum.tendsto_sum_nat
  have htail := e.remaining_tendsto.mul_const B
  rw [zero_mul] at htail
  constructor
  · intro hσ
    have h := hlim.add htail
    rw [add_zero] at h
    apply ge_of_tendsto' h
    intro k
    have hh := (D.bounded_all_prefixes e hc hd hvalid σ s₀ B hpay hv k).1 (fun m _ => hσ m)
    unfold Math.NormalizedEvaluation.prefixPayoff at hh
    linarith only [hh]
  · intro hσ
    have h := hlim.sub htail
    rw [sub_zero] at h
    apply le_of_tendsto' h
    intro k
    exact (D.bounded_all_prefixes e hc hd hvalid σ s₀ B hpay hv k).2.1 (fun m _ => hσ m)

/-- A deterministic error bound for prefixes ending inside the small-discount interval. -/
noncomputable def smallRateError (e : Math.DecreasingEvaluation) : ℝ :=
  D.bound * (6 * e.weight 0 ^ D.exponent + 3 * (e.weight 0 ^ D.exponent / (1 - D.exponent)))

theorem smallRateError_nonneg (e : Math.DecreasingEvaluation) : 0 ≤ D.smallRateError e := by
  have h := Real.rpow_nonneg (e.nonneg 0) D.exponent
  have hd := D.bound_nonneg
  have ha := sub_pos.mpr D.exponent_lt_one
  unfold smallRateError
  positivity

theorem prefix_bellman (e : Math.DecreasingEvaluation) (σ : G.BehaviorProfile)
    (s₀ : G.State) (k : ℕ) (hl : ∀ m ≤ k, e.rate m ∈ Ioo 0 D.radius) :
    let U := ∑ m ∈ Finset.range k, e.weight m * G.expectedStagePayoff σ s₀ m 0
    let residual := e.remaining k * G.expectedStateValue σ s₀ k (D.value (e.rate k))
    let initial := D.value (e.rate 0) s₀
    let err := D.bound * (e.weight 0 ^ D.exponent + e.weight 0 ^ D.exponent / (1 - D.exponent))
    ((∀ m < k, ∀ h, σ 0 m h = D.action (e.rate m) h.2 0) → initial ≤ U + residual + err) ∧
      ((∀ m < k, ∀ h, σ 1 m h = D.action (e.rate m) h.2 1) → U + residual ≤ initial + err) :=
  D.bounded_prefix_bellman e.toNormalizedEvaluation
    (e.powerBound D.exponent_pos D.exponent_lt_one)
    σ s₀ k (fun m hm => D.validRate_of_pos (hl m hm))

theorem prefix_corrected_drift (e : Math.DecreasingEvaluation) (σ : G.BehaviorProfile)
    (s₀ : G.State) (k : ℕ) (hl : ∀ m ≤ k, e.rate m ∈ Ioo 0 D.radius)
    (hσ : ∀ m < k, ∀ i h, σ i m h = D.action (e.rate m) h.2 i) :
    e.remaining k * |G.expectedStateValue σ s₀ k (D.corrected (e.rate k)) -
        D.corrected (e.rate 0) s₀| ≤
      D.bound * (e.weight 0 ^ D.exponent + 2 * (e.weight 0 ^ D.exponent / (1 - D.exponent))) :=
  D.bounded_prefix_corrected_drift e.toNormalizedEvaluation
    (e.powerBound D.exponent_pos D.exponent_lt_one)
    σ s₀ k (fun m hm => D.validRate_of_pos (hl m hm)) hσ

theorem small_rate_prefix (e : Math.DecreasingEvaluation) (σ : G.BehaviorProfile)
    (s₀ : G.State) (k : ℕ) (hl : ∀ m ≤ k, e.rate m ∈ Ioo 0 D.radius) :
    let U := ∑ m ∈ Finset.range k, e.weight m * G.expectedStagePayoff σ s₀ m 0
    let v := D.value 0 s₀
    let residual := e.remaining k * G.expectedStateValue σ s₀ k (D.value 0)
    let follows := fun i => ∀ m < k, ∀ h, σ i m h = D.action (e.rate m) h.2 i
    (follows 0 → v ≤ U + residual + D.smallRateError e) ∧
      (follows 1 → U + residual ≤ v + D.smallRateError e) ∧
      ((∀ i, follows i) → |U - (1 - e.remaining k) * v| ≤ D.smallRateError e) :=
  D.bounded_small_rate_prefix e.toNormalizedEvaluation
    (e.powerBound D.exponent_pos D.exponent_lt_one)
    σ s₀ k (fun m hm => D.validRate_of_pos (hl m hm))

theorem all_prefixes (e : Math.DecreasingEvaluation) (hd : e.weight 0 < D.radius)
    (σ : G.BehaviorProfile) (s₀ : G.State) (B : ℝ)
    (hpay : ∀ s a, |G.stagePayoff s a 0| ≤ B) (hv : ∀ s, |D.value 0 s| ≤ B) (k : ℕ) :
    let U := e.prefixPayoff (fun m => G.expectedStagePayoff σ s₀ m 0) k
    let v := D.value 0 s₀
    let follows := fun i => ∀ m < k, ∀ h, σ i m h = D.action (e.rate m) h.2 i
    (follows 0 → v ≤ U + e.remaining k * B + D.errorBound B (e.weight 0)) ∧
      (follows 1 → U - e.remaining k * B ≤ v + D.errorBound B (e.weight 0)) ∧
      ((∀ i, follows i) → |U - (1 - e.remaining k) * v| ≤ D.errorBound B (e.weight 0)) :=
  D.bounded_all_prefixes e.toNormalizedEvaluation
    (e.powerBound D.exponent_pos D.exponent_lt_one) hd
    (fun _ hm hr => D.validRate_of_pos ⟨div_pos (e.weight_pos_of_remaining_pos hm) hm, hr⟩)
    σ s₀ B hpay hv k

theorem whole_security (e : Math.DecreasingEvaluation) (hd : e.weight 0 < D.radius)
    (σ : G.BehaviorProfile) (s₀ : G.State) (B : ℝ)
    (hpay : ∀ s a, |G.stagePayoff s a 0| ≤ B) (hv : ∀ s, |D.value 0 s| ≤ B) :
    let U := ∑' m, e.weight m * G.expectedStagePayoff σ s₀ m 0
    let follows := fun i => ∀ m h, σ i m h = D.action (e.rate m) h.2 i
    (follows 0 → D.value 0 s₀ - D.errorBound B (e.weight 0) ≤ U) ∧
      (follows 1 → U ≤ D.value 0 s₀ + D.errorBound B (e.weight 0)) :=
  D.bounded_whole_security e.toNormalizedEvaluation
    (e.powerBound D.exponent_pos D.exponent_lt_one) hd
    (fun _ hm hr => D.validRate_of_pos ⟨div_pos (e.weight_pos_of_remaining_pos hm) hm, hr⟩)
    σ s₀ B hpay hv

end WeightedSaddleData

/-- The limiting Shapley matrix admits a simultaneous saddle at every state.
The same choice supplies both unilateral behavioral bounds and zero corrected drift. -/
theorem exists_weightedSaddleData_zero
    (G : StochasticGame (Fin 2)) [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)] (hzs : G.IsZeroSum) :
    ∃ D : WeightedSaddleData G,
      (∀ s, |D.corrected 0 s - expect (G.stationaryStateKernel (D.action 0) s)
        (D.corrected 0)| ≤ D.bound * (0 : ℝ) ^ (1 + D.exponent)) ∧
      ∀ (σ : G.BehaviorProfile) (s₀ : G.State) (t : ℕ),
        ((∀ h, σ 0 t h = D.action 0 h.2 0) →
          G.expectedStateValue σ s₀ t (D.value 0) ≤
            G.expectedStateValue σ s₀ (t + 1) (D.value 0)) ∧
        ((∀ h, σ 1 t h = D.action 0 h.2 1) →
          G.expectedStateValue σ s₀ (t + 1) (D.value 0) ≤
            G.expectedStateValue σ s₀ t (D.value 0)) := by
  classical
  obtain ⟨D⟩ := G.nonempty_weightedSaddleData hzs
  let A := fun s i j => expect (G.pairTransition s i j) (D.value 0)
  have hfix (s : G.State) : D.value 0 s = MinimaxLoomis.lam0 (A s) := by
    let B := fun (l : ℝ) i j => l * G.rowStagePayoff s i j +
      (1 - l) * expect (G.pairTransition s i j) (G.discountedShapleyRateValue l)
    have hB : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 (A s)) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_pi_nhds.mpr
      intro j
      have hE : Tendsto (fun l => expect (G.pairTransition s i j)
          (G.discountedShapleyRateValue l)) (𝓝[>] (0 : ℝ)) (𝓝 (A s i j)) := by
        simp only [A, expect_eq_sum]
        apply tendsto_finsetSum
        intro z _
        exact tendsto_const_nhds.mul (D.discounted_value_limit z)
      have hl : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := tendsto_const_nhds
      simpa only [B, id_eq, zero_mul, sub_zero, one_mul, zero_add] using
        (hl.mul_const (G.rowStagePayoff s i j)).add ((h1.sub hl).mul hE)
    have hL : LipschitzWith 1
        (MinimaxLoomis.lam0 (I := G.Act 0) (J := G.Act 1)) := by
      apply LipschitzWith.of_dist_le_mul
      intro U V
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      apply MinimaxLoomis.abs_lam0_sub_le_of_entrywise_abs_le
      intro i j
      simpa only [Real.dist_eq] using
        (dist_le_pi_dist (U i) (V i) j).trans (dist_le_pi_dist U V i)
    apply tendsto_nhds_unique (D.discounted_value_limit s)
    apply ((hL.continuous.tendsto (A s)).comp hB).congr'
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with l hl
    simpa only [Function.comp_apply, B, expect_eq_sum] using
      (G.discountedShapleyRateValue_eq_lam0 ⟨hl.1, hl.2.le⟩ s).symm
  choose row hr using fun s => MinimaxLoomis.exists_xx_lam0 (A s)
  choose col hc using fun s => MinimaxLoomis.exists_yy_mu0 (A s)
  let x : G.StationaryMixedProfile := fun s =>
    G.pairMixedActionProfile (stdSimplexEquiv.symm (row s)) (stdSimplexEquiv.symm (col s))
  have hrow (s : G.State) (z : Convexity.StdSimplex ℝ (G.Act 1)) :
      D.value 0 s ≤ MinimaxLoomis.E (A s) (stdSimplexEquiv (x s 0)) z := by
    simp only [hfix, x, pairMixedActionProfile_zero, Equiv.apply_symm_apply,
      MinimaxLoomis.E, wsum_wsum_comm (row s) z]
    exact (ge_iff_simplex_ge.mp (hr s)) z
  have hcol (s : G.State) (z : Convexity.StdSimplex ℝ (G.Act 0)) :
      MinimaxLoomis.E (A s) z (stdSimplexEquiv (x s 1)) ≤ D.value 0 s := by
    rw [hfix, Loomis.minmax_from_general]
    simpa only [x, pairMixedActionProfile_one, Equiv.apply_symm_apply, MinimaxLoomis.E] using
      (le_iff_simplex_le.mp (hc s)) z
  let D' : WeightedSaddleData G := { D with
    action := fun l => if l = 0 then x else D.action l
    drift := fun l hl => by simpa only [ite_eq_right hl.1.ne'] using D.drift l hl
    bellman := fun l hl => by simpa only [ite_eq_right hl.1.ne'] using D.bellman l hl }
  refine ⟨D', ?_, ?_⟩
  · intro s
    have h := le_antisymm (hrow s (stdSimplexEquiv (x s 1)))
      (hcol s (stdSimplexEquiv (x s 0)))
    have hpow : (1 : ℝ) + D.exponent ≠ 0 := (by linarith [D.exponent_pos] : 0 < 1 + D.exponent).ne'
    simp only [D', D.endpoint, expect_stationaryStateKernel, ite_true,
      Real.zero_rpow hpow, mul_zero]
    change |D.value 0 s - MinimaxLoomis.E (A s) _ _| ≤ 0
    rw [← h, sub_self, abs_zero]
  · intro σ s₀ t
    simp only [D', ite_true]
    have hs := G.expected_discounted_local_matrix σ s₀ t 0 (D.value 0)
    simp only [zero_mul, sub_zero, one_mul, zero_add] at hs
    rw [hs, expectedStateValue]
    constructor
    · intro hh
      apply expect_mono
      intro h
      rw [hh]
      exact hrow h.2 _
    · intro hh
      apply expect_mono
      intro h
      rw [hh]
      exact hcol h.2 _

/-- The stage action depends only on the relative weight and current state, including
on stages carrying zero weight. -/
def normalizedRelativeWeightProfile (G : StochasticGame (Fin 2))
    (x : ℝ → G.StationaryMixedProfile) (e : Math.NormalizedEvaluation) : G.BehaviorProfile :=
  fun i m h => x (e.rate m) h.2 i

/-- The relative-weight prescription is Markov: at each date it looks only at the current
state and the prescribed evaluation. -/
def relativeWeightProfile (G : StochasticGame (Fin 2))
    (x : ℝ → G.StationaryMixedProfile) (e : Math.DecreasingEvaluation) : G.BehaviorProfile :=
  G.normalizedRelativeWeightProfile x e.toNormalizedEvaluation

/-- A stationary choice supplies both unilateral Bellman inequalities at a given rate. -/
def IsRateSaddleFor (G : StochasticGame (Fin 2)) (l : ℝ) (v : G.State → ℝ)
    (x : G.StationaryMixedProfile) : Prop :=
  ∀ (σ : G.BehaviorProfile) (s₀ : G.State) (t : ℕ),
    let current := G.expectedStateValue σ s₀ t v
    let next := l * G.expectedStagePayoff σ s₀ t 0 +
      (1 - l) * G.expectedStateValue σ s₀ (t + 1) v
    ((∀ h, σ 0 t h = x h.2 0) → current ≤ next) ∧
      ((∀ h, σ 1 t h = x h.2 1) → next ≤ current)

/-- At every positive relative weight through one, a stationary saddle of the
discounted Shapley matrix supplies both behavioral one-step inequalities. -/
theorem exists_positive_rate_bellman
    (G : StochasticGame (Fin 2)) [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)] (l : ℝ) (hl : l ∈ Ioc (0 : ℝ) 1) :
    ∃ x : G.StationaryMixedProfile,
      G.IsRateSaddleFor l (G.discountedShapleyRateValue l) x := by
  classical
  let V := G.discountedShapleyRateValue l
  let A := fun s i j =>
    l * G.rowStagePayoff s i j + (1 - l) * expect (G.pairTransition s i j) V
  have hv (s : G.State) : V s = MinimaxLoomis.lam0 (A s) := by
    simpa only [V, A, expect_eq_sum] using G.discountedShapleyRateValue_eq_lam0 hl s
  choose row hr using fun s => MinimaxLoomis.exists_xx_lam0 (A s)
  choose col hc using fun s => MinimaxLoomis.exists_yy_mu0 (A s)
  let x : G.StationaryMixedProfile := fun s =>
    G.pairMixedActionProfile (stdSimplexEquiv.symm (row s)) (stdSimplexEquiv.symm (col s))
  refine ⟨x, ?_⟩
  intro σ s₀ t
  dsimp only
  rw [G.expected_discounted_local_matrix, expectedStateValue]
  constructor
  · intro hh
    apply expect_mono
    intro h
    rw [hh]
    change V h.2 ≤ MinimaxLoomis.E (A h.2) (stdSimplexEquiv (x h.2 0))
      (stdSimplexEquiv (σ 1 t h))
    rw [hv]
    simp only [x, pairMixedActionProfile_zero, Equiv.apply_symm_apply,
      MinimaxLoomis.E, wsum_wsum_comm (row h.2) (stdSimplexEquiv (σ 1 t h))]
    exact (ge_iff_simplex_ge.mp (hr h.2)) _
  · intro hh
    apply expect_mono
    intro h
    rw [hh]
    change MinimaxLoomis.E (A h.2) (stdSimplexEquiv (σ 0 t h))
      (stdSimplexEquiv (x h.2 1)) ≤ V h.2
    rw [hv, Loomis.minmax_from_general]
    simpa only [x, pairMixedActionProfile_one, Equiv.apply_symm_apply, MinimaxLoomis.E] using
      (le_iff_simplex_le.mp (hc h.2)) (stdSimplexEquiv (σ 0 t h))

/-- Finite zero-sum stochastic games have constant payoff under arbitrary normalized
evaluations with small total variation of their powered stage weights. The same Markov policies
secure the whole weighted payoff against all behavioral opponents. The game fixes one exponent,
value vector and policy family before the tolerance, evaluation and initial state are chosen. -/
theorem exists_markov_constant_payoff_of_power_variation
    (G : StochasticGame (Fin 2)) [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)] (hzs : G.IsZeroSum) :
    ∃ (p : ℝ) (v : G.State → ℝ) (x : ℝ → G.StationaryMixedProfile), 0 < p ∧ p < 1 ∧
      (∀ s, Tendsto (fun l => G.discountedShapleyRateValue l s) (𝓝[>] (0 : ℝ)) (𝓝 (v s))) ∧
      G.IsRateSaddleFor 0 v (x 0) ∧
      (∀ l ∈ Ioc (0 : ℝ) 1, G.IsRateSaddleFor l (G.discountedShapleyRateValue l) (x l)) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ (e : Math.NormalizedEvaluation) (I : ℝ),
        HasSum (fun m => |e.weight (m + 1) ^ p - e.weight m ^ p|) I → I ≤ δ → ∀ s₀,
        let σ := G.normalizedRelativeWeightProfile x e
        let payoff := fun τ : G.BehaviorProfile =>
          ∑' m, e.weight m * G.expectedStagePayoff τ s₀ m 0
        (∀ τ : G.BehaviorStrategy 1, v s₀ - ε ≤ payoff (Function.update σ 1 τ)) ∧
        (∀ τ : G.BehaviorStrategy 0, payoff (Function.update σ 0 τ) ≤ v s₀ + ε) ∧
        (∀ k, |e.prefixPayoff (fun m => G.expectedStagePayoff σ s₀ m 0) k -
          (1 - e.remaining k) * v s₀| ≤ ε) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          |e.headPayoff (fun m => G.expectedStagePayoff σ s₀ m 0) t - t * v s₀| ≤ ε := by
  classical
  obtain ⟨D₀, hdrift, hstep⟩ := G.exists_weightedSaddleData_zero hzs
  let y (l : ℝ) := if h : l ∈ Ioc (0 : ℝ) 1 then
    Classical.choose (G.exists_positive_rate_bellman l h) else D₀.action l
  let D : WeightedSaddleData G := { D₀ with
    action := fun l => if l < D₀.radius then D₀.action l else y l
    drift := fun l hl => by simpa only [ite_eq_left hl.2] using D₀.drift l hl
    bellman := fun l hl => by simpa only [ite_eq_left hl.2] using D₀.bellman l hl }
  have hact : D.action 0 = D₀.action 0 := ite_eq_left D₀.radius_pos
  have hzero : D.ValidRate 0 := by
    refine ⟨⟨le_rfl, D.radius_pos⟩, ?_, ?_⟩
    · simpa only [hact] using hdrift
    · simpa only [hact, zero_mul, sub_zero, one_mul, zero_add] using hstep
  obtain ⟨B₁, hb₁⟩ := exists_abs_bound_of_finite
    (fun z : G.State × G.JointAct => G.stagePayoff z.1 z.2 0)
  obtain ⟨B₂, hb₂⟩ := exists_abs_bound_of_finite (D.value 0)
  let B := max 0 (max B₁ B₂)
  have hB : 0 ≤ B := le_max_left _ _
  have hpay s a : |G.stagePayoff s a 0| ≤ B :=
    (hb₁ (s, a)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hv s : |D.value 0 s| ≤ B := (hb₂ s).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨D.exponent, D.value 0, D.action, D.exponent_pos, D.exponent_lt_one,
    D.discounted_value_limit, hzero.2.2, ?_, ?_⟩
  · intro l hl
    by_cases h : l < D₀.radius
    · have hb := D₀.bellman l ⟨hl.1, h⟩
      rw [D₀.discounted l ⟨hl.1, h⟩] at hb
      simpa only [IsRateSaddleFor, D, ite_eq_left h] using hb
    · simpa only [IsRateSaddleFor, D, ite_eq_right h, y, dite_eq_left hl] using
        Classical.choose_spec (G.exists_positive_rate_bellman l hl)
  intro ε hε
  obtain ⟨r, hr, he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (D.eventually_errorBound_lt B hε)
  let d := min r D.radius / 2
  have hmin := lt_min hr D.radius_pos
  have hd : 0 < d := half_pos hmin
  have hsmall : d < min r D.radius := half_lt_self hmin
  have hε' := he (show d ∈ Ioo 0 r from ⟨hd, hsmall.trans_le (min_le_left _ _)⟩)
  change D.errorBound B d + d * B < ε at hε'
  have herr : D.errorBound B d ≤ ε := by linarith only [hε', mul_nonneg hd.le hB]
  refine ⟨d ^ D.exponent, Real.rpow_pos_of_pos hd _, ?_⟩
  intro e I hI hi s₀
  have hc := e.powerBound_of_hasSum D.exponent_pos D.exponent_lt_one hd.le hI hi
  have hdρ := hsmall.trans_le (min_le_right _ _)
  have hgood m (_ : 0 < e.remaining m) (hm : e.rate m < D.radius) : D.ValidRate (e.rate m) := by
    rcases (e.rate_mem m).1.eq_or_lt with h | h
    · rwa [← h]
    · exact D.validRate_of_pos ⟨h, hm⟩
  let σ := G.normalizedRelativeWeightProfile D.action e
  have hp k := (D.bounded_all_prefixes e hc hdρ hgood σ s₀ B hpay hv k).2.2
    (fun _ _ _ _ => rfl)
  refine ⟨fun τ => ?_, fun τ => ?_, fun k => (hp k).trans herr, fun t ht => ?_⟩
  · have h := (D.bounded_whole_security e hc hdρ hgood (Function.update σ 1 τ) s₀ B hpay hv).1
      (fun m h => by rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]; rfl)
    exact (sub_le_sub_left herr _).trans h
  · have h := (D.bounded_whole_security e hc hdρ hgood (Function.update σ 0 τ) s₀ B hpay hv).2
      (fun m h => by rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]; rfl)
    exact h.trans (add_le_add_right herr _)
  · exact (e.abs_headPayoff_sub_le hc.weight_le (fun m => G.abs_expectedStagePayoff_le hpay σ s₀ m)
      (hv s₀) hp ht).trans hε'.le

/-- Uniform constant payoff for nonincreasing evaluations in a finite zero-sum stochastic game.
The limiting target and the family of Markov actions are independent of accuracy, initial state,
and evaluation. Each player secures the full weighted payoff against every behavioral opponent. -/
theorem exists_markov_constant_payoff
    (G : StochasticGame (Fin 2)) [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)] (hzs : G.IsZeroSum) :
    ∃ (v : G.State → ℝ) (x : ℝ → G.StationaryMixedProfile),
      (∀ s, Tendsto (fun l => G.discountedShapleyRateValue l s) (𝓝[>] (0 : ℝ)) (𝓝 (v s))) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ (e : Math.DecreasingEvaluation), e.weight 0 ≤ δ → ∀ s₀,
        let σ := G.relativeWeightProfile x e
        let payoff := fun τ : G.BehaviorProfile =>
          ∑' m, e.weight m * G.expectedStagePayoff τ s₀ m 0
        (∀ τ : G.BehaviorStrategy 1, v s₀ - ε ≤ payoff (Function.update σ 1 τ)) ∧
        (∀ τ : G.BehaviorStrategy 0, payoff (Function.update σ 0 τ) ≤ v s₀ + ε) ∧
        (∀ k, |e.prefixPayoff (fun m => G.expectedStagePayoff σ s₀ m 0) k -
          (1 - e.remaining k) * v s₀| ≤ ε) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          |e.headPayoff (fun m => G.expectedStagePayoff σ s₀ m 0) t - t * v s₀| ≤ ε := by
  classical
  obtain ⟨D⟩ := G.nonempty_weightedSaddleData hzs
  obtain ⟨B₁, hb₁⟩ := exists_abs_bound_of_finite
    (fun p : G.State × G.JointAct => G.stagePayoff p.1 p.2 0)
  obtain ⟨B₂, hb₂⟩ := exists_abs_bound_of_finite (D.value 0)
  let B := max 0 (max B₁ B₂)
  have hB : 0 ≤ B := le_max_left _ _
  have hpay s a : |G.stagePayoff s a 0| ≤ B :=
    (hb₁ (s, a)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hv s : |D.value 0 s| ≤ B := (hb₂ s).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨D.value 0, D.action, D.discounted_value_limit, ?_⟩
  intro ε hε
  obtain ⟨r, hr, he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (D.eventually_errorBound_lt B hε)
  let δ := min r D.radius / 2
  have hmin := lt_min hr D.radius_pos
  refine ⟨δ, half_pos hmin, ?_⟩
  intro e hd s₀
  have hd' := hd.trans_lt (half_lt_self hmin)
  have hdρ := hd'.trans_le (min_le_right _ _)
  have hε' := he (show e.weight 0 ∈ Ioo 0 r from
    ⟨e.weight_pos_of_remaining_pos (by simp), hd'.trans_le (min_le_left _ _)⟩)
  change D.errorBound B (e.weight 0) + e.weight 0 * B < ε at hε'
  have herr : D.errorBound B (e.weight 0) ≤ ε := by
    linarith only [hε', mul_nonneg (e.nonneg 0) hB]
  let σ := G.relativeWeightProfile D.action e
  have hp k := (D.all_prefixes e hdρ σ s₀ B hpay hv k).2.2 (fun _ _ _ _ => rfl)
  refine ⟨fun τ => ?_, fun τ => ?_, fun k => (hp k).trans herr, fun t ht => ?_⟩
  · have h := (D.whole_security e hdρ (Function.update σ 1 τ) s₀ B hpay hv).1 (by
      intro m h
      rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      rfl)
    exact (sub_le_sub_left herr _).trans h
  · have h := (D.whole_security e hdρ (Function.update σ 0 τ) s₀ B hpay hv).2 (by
      intro m h
      rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      rfl)
    exact h.trans (add_le_add_right herr _)
  · exact (e.abs_headPayoff_sub_le (fun m => G.abs_expectedStagePayoff_le hpay σ s₀ m)
      (hv s₀) hp ht).trans hε'.le

end StochasticGame
end GameTheory
