/-
Copyright (c) 2026 GameTheory contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: GameTheory contributors
-/

import MathUE.SequenceVariation
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Relative rates, tail mass, and variation for nonincreasing evaluations -/

open Set Topology

namespace Math

/-- An analytic germ in a positive power of the rate is Lipschitz in some arbitrarily
small positive power, on a common interval including the endpoint. -/
theorem exists_lipschitz_power_reparam
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : AnalyticAt ℝ f 0) {q b : ℝ} (hq : 0 < q) (hb : 0 < b) :
    ∃ a ρ C : ℝ, 0 < a ∧ a < b ∧ 0 < ρ ∧ 0 ≤ C ∧
      ∀ u ∈ Ico (0 : ℝ) ρ, ∀ v ∈ Ico (0 : ℝ) ρ,
        ‖f (u ^ q) - f (v ^ q)‖ ≤ C * |u ^ a - v ^ a| := by
  obtain ⟨n, hn⟩ := exists_nat_gt (q / b)
  have hn0 : 0 < (n : ℝ) := (div_pos hq hb).trans hn
  have hnn : n ≠ 0 := by exact_mod_cast hn0.ne'
  let a := q / n
  have ha : 0 < a := div_pos hq hn0
  have hab : a < b := (div_lt_iff₀ hn0).mpr (by linarith [(div_lt_iff₀ hb).mp hn])
  let F := fun t : ℝ => f (t ^ n)
  have hF : AnalyticAt ℝ F 0 := by
    apply AnalyticAt.comp_of_eq hf (analyticAt_id.pow n)
    simp [hnn]
  obtain ⟨K, U, hU, hK⟩ := (hF.contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  let ρ := r ^ a⁻¹
  have hp : ρ ^ a = r := Real.rpow_inv_rpow hr.le ha.ne'
  have hmem (u : ℝ) (hu : u ∈ Ico 0 ρ) : u ^ a ∈ U := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg hu.1 _)]
    rw [← hp]
    exact Real.rpow_lt_rpow hu.1 hu.2 ha
  have hrepr (u : ℝ) (hu : 0 ≤ u) : F (u ^ a) = f (u ^ q) := by
    unfold F
    rw [← Real.rpow_mul_natCast hu, div_mul_cancel₀ q hn0.ne']
  refine ⟨a, ρ, K, ha, hab, Real.rpow_pos_of_pos hr _, K.coe_nonneg, ?_⟩
  intro u hu v hv
  have hh := hK.dist_le_mul _ (hmem u hu) _ (hmem v hv)
  rwa [hrepr u hu.1, hrepr v hv.1, dist_eq_norm, Real.dist_eq] at hh

/-- A finite prefix of an evaluation spends a bounded total on superlinear powers of its
relative stage weights. The remaining mass may vanish at a finite date. -/
theorem sum_relative_weight_power_le
    (remaining rate : ℕ → ℝ) {a d : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hstart : remaining 0 = 1) (hr : ∀ m, 0 ≤ remaining m)
    (hl : ∀ m, rate m ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ m, remaining (m + 1) = remaining m * (1 - rate m))
    (hweight : ∀ m, remaining m * rate m ≤ d) (k : ℕ) :
    ∑ m ∈ Finset.range k, remaining m * rate m ^ (1 + a) ≤ d ^ a / (1 - a) := by
  have hd : 0 ≤ d := (mul_nonneg (hr 0) (hl 0).1).trans (hweight 0)
  have hlocal (m : ℕ) :
      remaining m * rate m ^ (1 + a) * (1 - a) ≤
        d ^ a * (remaining m ^ (1 - a) - remaining (m + 1) ^ (1 - a)) := by
    rcases (hr m).eq_or_lt with hz | hp
    · simp [hstep, ← hz, Real.zero_rpow (by linarith : 1 - a ≠ 0)]
    have hb := rpow_one_add_le_one_add_mul_self
      (show -1 ≤ -rate m by linarith [(hl m).2]) (by linarith : 0 ≤ 1 - a)
      (by linarith : 1 - a ≤ 1)
    have hpow : remaining m ^ a * remaining m ^ (1 - a) = remaining m := by
      rw [← Real.rpow_add hp, add_sub_cancel, Real.rpow_one]
    have hrate : rate m ^ (1 + a) = rate m * rate m ^ a := by
      rw [Real.rpow_add_of_nonneg (hl m).1 zero_le_one ha.le, Real.rpow_one]
    have hmain : remaining m * rate m ^ (1 + a) =
        (remaining m * rate m) ^ a * (remaining m ^ (1 - a) * rate m) := by
      rw [Real.mul_rpow (hr m) (hl m).1, hrate]
      linear_combination rate m * rate m ^ a * -hpow
    rw [hmain, hstep, Real.mul_rpow (hr m) (sub_nonneg.mpr (hl m).2)]
    calc
      _ ≤ d ^ a * (remaining m ^ (1 - a) * rate m) * (1 - a) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (mul_nonneg hp.le (hl m).1) (hweight m) ha.le)
          (mul_nonneg (Real.rpow_nonneg hp.le _) (hl m).1)) (sub_nonneg.mpr ha1.le)
      _ ≤ _ := by
        have hb' : rate m * (1 - a) ≤ 1 - (1 - rate m) ^ (1 - a) := by
          rw [sub_eq_add_neg 1 (rate m)]
          linarith only [hb]
        have h := mul_le_mul_of_nonneg_left hb'
          (mul_nonneg (Real.rpow_nonneg hd a) (Real.rpow_nonneg (hr m) (1 - a)))
        linarith only [h]
  apply (le_div_iff₀ (sub_pos.mpr ha1)).mpr
  rw [Finset.sum_mul]
  calc
    _ ≤ _ := Finset.sum_le_sum fun m _ => hlocal m
    _ = d ^ a * (1 - remaining k ^ (1 - a)) := by
      rw [← Finset.mul_sum, sum_range_sub_succ, hstart, Real.one_rpow]
    _ ≤ d ^ a := by
      nlinarith only [mul_nonneg (Real.rpow_nonneg hd a) (Real.rpow_nonneg (hr k) (1 - a))]
/-- For nonincreasing stage weights the remaining-mass-weighted variation of the
relative rates has a bound uniform over every finite prefix. -/
theorem sum_relative_weight_power_variation_le
    (remaining rate : ℕ → ℝ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hstart : remaining 0 = 1) (hr : ∀ m, 0 ≤ remaining m)
    (hl : ∀ m, rate m ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ m, remaining (m + 1) = remaining m * (1 - rate m))
    (hanti : Antitone (fun m => remaining m * rate m)) (k : ℕ) :
    ∑ m ∈ Finset.range k, remaining (m + 1) * |rate (m + 1) ^ a - rate m ^ a| ≤
      rate 0 ^ a + rate 0 ^ a / (1 - a) := by
  let mass := fun m => remaining m * rate m ^ a
  have hfactor (m : ℕ) : mass m = remaining m ^ (1 - a) * (remaining m * rate m) ^ a := by
    rw [Real.mul_rpow (hr _) (hl _).1, ← mul_assoc,
      ← Real.rpow_add_of_nonneg (hr _) (sub_nonneg.mpr ha1.le) ha.le, sub_add_cancel,
      Real.rpow_one]
  have hm (m : ℕ) : mass (m + 1) ≤ mass m := by
    rw [hfactor, hfactor]
    have hrle : remaining (m + 1) ≤ remaining m := by
      rw [hstep]
      nlinarith only [mul_nonneg (hr m) (hl m).1]
    exact mul_le_mul
      (Real.rpow_le_rpow (hr _) hrle (sub_nonneg.mpr ha1.le))
      (Real.rpow_le_rpow (mul_nonneg (hr _) (hl _).1) (hanti (Nat.le_succ m)) ha.le)
      (Real.rpow_nonneg (mul_nonneg (hr _) (hl _).1) _) (Real.rpow_nonneg (hr _) _)
  have hlocal (m : ℕ) : remaining (m + 1) * |rate (m + 1) ^ a - rate m ^ a| ≤
      (mass m - mass (m + 1)) + remaining m * rate m ^ (1 + a) := by
    rw [← abs_of_nonneg (hr (m + 1)), ← abs_mul]
    have hid : remaining (m + 1) * (rate (m + 1) ^ a - rate m ^ a) =
        mass (m + 1) - mass m + remaining m * rate m ^ (1 + a) := by
      simp only [mass, hstep, Real.rpow_add_of_nonneg (hl m).1 zero_le_one ha.le, Real.rpow_one]
      ring
    rw [hid]
    exact (abs_add_le _ _).trans_eq (by
      rw [abs_of_nonpos (sub_nonpos.mpr (hm m)),
        abs_of_nonneg (mul_nonneg (hr m) (Real.rpow_nonneg (hl m).1 _))]
      ring)
  calc
    _ ≤ _ := Finset.sum_le_sum fun m _ => hlocal m
    _ = mass 0 - mass k + ∑ m ∈ Finset.range k, remaining m * rate m ^ (1 + a) := by
      rw [Finset.sum_add_distrib, sum_range_sub_succ]
    _ ≤ _ := by
      have hbound m : remaining m * rate m ≤ rate 0 := by
        simpa only [hstart, one_mul] using hanti (Nat.zero_le m)
      have hcost := sum_relative_weight_power_le remaining rate ha ha1 hstart hr hl hstep hbound k
      have hnon : 0 ≤ mass k := mul_nonneg (hr _) (Real.rpow_nonneg (hl _).1 _)
      have hzero : mass 0 = rate 0 ^ a := by simp [mass, hstart]
      linarith
/-- A normalized nonincreasing evaluation of an infinite stream of stage rewards. -/
structure DecreasingEvaluation where
  weight : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ weight n
  antitone : Antitone weight
  normalized : HasSum weight 1

namespace DecreasingEvaluation

def remaining (e : DecreasingEvaluation) (n : ℕ) : ℝ :=
  1 - ∑ m ∈ Finset.range n, e.weight m

noncomputable def rate (e : DecreasingEvaluation) (n : ℕ) : ℝ := e.weight n / e.remaining n

@[simp] theorem remaining_zero (e : DecreasingEvaluation) : e.remaining 0 = 1 := by
  simp [remaining]

theorem remaining_succ (e : DecreasingEvaluation) (n : ℕ) :
    e.remaining (n + 1) = e.remaining n - e.weight n := by
  simp only [remaining, Finset.sum_range_succ]
  ring

theorem remaining_nonneg (e : DecreasingEvaluation) (n : ℕ) : 0 ≤ e.remaining n := by
  apply sub_nonneg.mpr
  rw [← e.normalized.tsum_eq]
  exact e.normalized.summable.sum_le_tsum _ (fun i _ => e.nonneg i)

theorem remaining_antitone (e : DecreasingEvaluation) : Antitone e.remaining :=
  antitone_nat_of_succ_le fun n => by rw [remaining_succ]; exact sub_le_self _ (e.nonneg n)

theorem remaining_tendsto (e : DecreasingEvaluation) :
    Filter.Tendsto e.remaining Filter.atTop (nhds 0) := by
  unfold remaining
  simpa only [sub_self] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub e.normalized.tendsto_sum_nat

theorem weight_le_remaining (e : DecreasingEvaluation) (n : ℕ) : e.weight n ≤ e.remaining n := by
  have h := e.remaining_nonneg (n + 1)
  rwa [remaining_succ, sub_nonneg] at h

theorem weight_pos_of_remaining_pos (e : DecreasingEvaluation) {n : ℕ}
    (hr : 0 < e.remaining n) : 0 < e.weight n := by
  by_contra! h
  have hz (j : ℕ) : e.weight (j + n) = 0 := le_antisymm
    ((e.antitone (Nat.le_add_left n j)).trans h) (e.nonneg _)
  have hsum := e.normalized.summable.sum_add_tsum_nat_add n
  rw [e.normalized.tsum_eq, show (fun j => e.weight (j + n)) = fun _ => 0 from funext hz,
    tsum_zero, add_zero] at hsum
  exact hr.ne' (sub_eq_zero.mpr hsum.symm)

theorem rate_mem (e : DecreasingEvaluation) (n : ℕ) : e.rate n ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (e.nonneg _) (e.remaining_nonneg _), ?_⟩
  rcases (e.remaining_nonneg n).eq_or_lt with hz | hp
  · simp [rate, ← hz]
  · exact (div_le_one hp).mpr (e.weight_le_remaining n)

theorem remaining_mul_rate (e : DecreasingEvaluation) (n : ℕ) :
    e.remaining n * e.rate n = e.weight n := by
  rcases (e.remaining_nonneg n).eq_or_lt with hz | hp
  · have hw := (e.weight_le_remaining n).trans_eq hz.symm
    simp [← hz, le_antisymm hw (e.nonneg n)]
  · exact mul_div_cancel₀ _ hp.ne'

theorem remaining_mul_one_sub_rate (e : DecreasingEvaluation) (n : ℕ) :
    e.remaining (n + 1) = e.remaining n * (1 - e.rate n) := by
  rw [remaining_succ, mul_sub, mul_one, remaining_mul_rate]

theorem remaining_mul_rate_power_le (e : DecreasingEvaluation) {a : ℝ}
    (ha : 0 < a) (ha' : a < 1) (n : ℕ) :
    e.remaining n * e.rate n ^ a ≤ e.weight 0 ^ a := by
  have hr := e.remaining_nonneg n
  have hpow : e.remaining n ^ (1 - a) * e.remaining n ^ a = e.remaining n := by
    rw [← Real.rpow_add_of_nonneg hr (sub_nonneg.mpr ha'.le) ha.le, sub_add_cancel, Real.rpow_one]
  calc
    _ = e.remaining n ^ (1 - a) * e.weight n ^ a := by
      rw [← e.remaining_mul_rate n, Real.mul_rpow hr (e.rate_mem n).1, ← mul_assoc, hpow]
    _ ≤ 1 * e.weight 0 ^ a := by
      apply mul_le_mul _ (Real.rpow_le_rpow (e.nonneg n) (e.antitone n.zero_le) ha.le)
        (Real.rpow_nonneg (e.nonneg n) _) zero_le_one
      apply Real.rpow_le_one hr _ (sub_nonneg.mpr ha'.le)
      simpa only [remaining_zero] using e.remaining_antitone n.zero_le
    _ = _ := one_mul _

theorem sum_rate_power (e : DecreasingEvaluation) {a : ℝ} (ha : 0 < a) (ha' : a < 1) (k : ℕ) :
    ∑ m ∈ Finset.range k, e.remaining m * e.rate m ^ (1 + a) ≤ e.weight 0 ^ a / (1 - a) :=
  sum_relative_weight_power_le _ _ ha ha' e.remaining_zero e.remaining_nonneg e.rate_mem
    e.remaining_mul_one_sub_rate (fun m => by rw [remaining_mul_rate]; exact e.antitone m.zero_le) k

theorem sum_rate_variation (e : DecreasingEvaluation) {a : ℝ} (ha : 0 < a) (ha' : a < 1) (k : ℕ) :
    ∑ m ∈ Finset.range k, e.remaining (m + 1) * |e.rate (m + 1) ^ a - e.rate m ^ a| ≤
      e.weight 0 ^ a + e.weight 0 ^ a / (1 - a) := by
  simpa only [rate, remaining_zero, div_one] using sum_relative_weight_power_variation_le
    e.remaining e.rate ha ha' e.remaining_zero e.remaining_nonneg e.rate_mem
    e.remaining_mul_one_sub_rate (by simpa only [remaining_mul_rate] using e.antitone) k
/-- Stop a given prefix just before its first inadmissible relative rate. Every genuinely
shortened prefix leaves at most the largest stage weight times a fixed radius-dependent factor. -/
theorem exists_small_rate_prefix (e : DecreasingEvaluation) {r : ℝ}
    (hr : 0 < r) (hd : e.weight 0 < r) (k : ℕ) :
    ∃ n ≤ k, (∀ m ≤ n, e.rate m ∈ Set.Ioo 0 r) ∧
      (n = k ∨ e.remaining n ≤ e.weight 0 / r + e.weight 0) := by
  classical
  by_cases h : ∀ m ≤ k, e.rate m ∈ Set.Ioo 0 r
  · exact ⟨k, le_rfl, h, Or.inl rfl⟩
  push Not at h
  obtain ⟨j, hj, hbad⟩ := h
  have hex : ∃ m, e.rate m ∉ Set.Ioo 0 r := ⟨j, hbad⟩
  let b := Nat.find hex
  have hb : e.rate b ∉ Set.Ioo 0 r := Nat.find_spec hex
  have hbk : b ≤ k := (Nat.find_min' hex hbad).trans hj
  have hz : 0 < e.weight 0 := e.weight_pos_of_remaining_pos (by simp)
  have hbpos : 0 < b := by
    by_contra! hzero
    have h0 : b = 0 := Nat.eq_zero_of_le_zero hzero
    apply hb
    simpa [h0, rate] using (show e.weight 0 ∈ Set.Ioo 0 r from ⟨hz, hd⟩)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hbpos.ne'
  refine ⟨n, by omega, fun m hm => ?_, Or.inr ?_⟩
  · exact not_not.mp (Nat.find_min hex (show m < b by omega))
  · have htail : e.remaining b ≤ e.weight 0 / r := by
      rcases (e.remaining_nonneg b).eq_or_lt with hz | hp
      · rw [← hz]
        exact div_nonneg (e.nonneg _) hr.le
      · have hrate : r ≤ e.rate b := le_of_not_gt fun hlt =>
          hb ⟨div_pos (e.weight_pos_of_remaining_pos hp) hp, hlt⟩
        apply (le_div_iff₀ hr).mpr
        calc
          _ ≤ e.remaining b * e.rate b := mul_le_mul_of_nonneg_left hrate hp.le
          _ = _ := e.remaining_mul_rate _
          _ ≤ _ := e.antitone b.zero_le
    rw [hn, remaining_succ] at htail
    linarith only [htail, e.antitone n.zero_le]

/-- Expected or deterministic accumulated reward under the evaluation. -/
def prefixPayoff (e : DecreasingEvaluation) (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range k, e.weight m * g m

theorem abs_prefix_sub_le (e : DecreasingEvaluation) {g : ℕ → ℝ} {B : ℝ}
    (hg : ∀ m, |g m| ≤ B) {n k : ℕ} (hnk : n ≤ k) :
    |e.prefixPayoff g k - e.prefixPayoff g n| ≤ (e.remaining n - e.remaining k) * B := by
  induction k, hnk using Nat.le_induction with
  | base => simp
  | succ k hnk ih =>
    have hs : e.prefixPayoff g (k + 1) = e.prefixPayoff g k + e.weight k * g k :=
      Finset.sum_range_succ _ k
    rw [hs, remaining_succ]
    calc
      _ = |(e.prefixPayoff g k - e.prefixPayoff g n) + e.weight k * g k| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ (e.remaining n - e.remaining k) * B + e.weight k * B := add_le_add ih (by
        rw [abs_mul, abs_of_nonneg (e.nonneg k)]
        exact mul_le_mul_of_nonneg_left (hg k) (e.nonneg k))
      _ = _ := by ring

theorem summable_weight_mul (e : DecreasingEvaluation) {g : ℕ → ℝ} {B : ℝ}
    (hg : ∀ m, |g m| ≤ B) : Summable (fun m => e.weight m * g m) := by
  apply Summable.of_norm_bounded (e.normalized.summable.mul_right B)
  intro m
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (e.nonneg _)]
  exact mul_le_mul_of_nonneg_left (hg m) (e.nonneg _)

/-- Accumulate up to and including the first positive prefix whose mass reaches the requested
fraction. At zero this counts the first stage, and a never-attained cut includes every stage. -/
noncomputable def headPayoff (e : DecreasingEvaluation) (g : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' m, Set.indicator {m : ℕ | ∀ j, 1 ≤ j → j ≤ m → 1 - e.remaining j < t}
    (fun m => e.weight m * g m) m

theorem abs_headPayoff_sub_le (e : DecreasingEvaluation) {g : ℕ → ℝ} {B v err : ℝ}
    (hg : ∀ m, |g m| ≤ B) (hv : |v| ≤ B)
    (hp : ∀ k, |e.prefixPayoff g k - (1 - e.remaining k) * v| ≤ err)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |e.headPayoff g t - t * v| ≤ err + e.weight 0 * B := by
  classical
  let cut := fun k : ℕ => 1 ≤ k ∧ t ≤ 1 - e.remaining k
  by_cases h : ∃ k, cut k
  · let n := Nat.find h
    have hn : cut n := Nat.find_spec h
    have hprev (j : ℕ) (hj : 1 ≤ j) (hjn : j < n) : 1 - e.remaining j < t :=
      lt_of_not_ge fun hle => Nat.find_min h hjn ⟨hj, hle⟩
    have hid (m : ℕ) :
        (∀ j, 1 ≤ j → j ≤ m → 1 - e.remaining j < t) ↔ m < n := by
      constructor
      · intro H
        by_contra! hge
        exact (H n hn.1 hge).not_ge hn.2
      · intro H j hj hjm
        exact hprev j hj (hjm.trans_lt H)
    have heq : e.headPayoff g t = e.prefixPayoff g n := by
      unfold headPayoff prefixPayoff
      rw [tsum_eq_sum (s := Finset.range n) (fun m hm => ?_)]
      · apply Finset.sum_congr rfl
        intro m hm
        exact Set.indicator_of_mem ((hid m).mpr (Finset.mem_range.mp hm)) _
      · exact Set.indicator_of_notMem (fun hm' => hm (Finset.mem_range.mpr ((hid m).mp hm'))) _
    have hm : 1 - e.remaining n - t ≤ e.weight 0 := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hn.1; omega : n ≠ 0)
      rw [hj, remaining_succ]
      by_cases hz : j = 0
      · subst j
        rw [remaining_zero]
        linarith only [ht.1]
      · have hlt := hprev j (Nat.one_le_iff_ne_zero.mpr hz) (by omega)
        linarith only [hlt, e.antitone j.zero_le]
    rw [heq]
    calc
      _ ≤ |e.prefixPayoff g n - (1 - e.remaining n) * v| +
          |(1 - e.remaining n) * v - t * v| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add (hp n) (by
        rw [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hn.2)]
        exact mul_le_mul hm hv (abs_nonneg _) (e.nonneg _))
  · have hsmall (n : ℕ) (hn : 1 ≤ n) : 1 - e.remaining n < t :=
      lt_of_not_ge fun hle => h ⟨n, hn, hle⟩
    have hR := (tendsto_const_nhds (x := (1 : ℝ))).sub e.remaining_tendsto
    rw [sub_zero] at hR
    have ht' : t = 1 := le_antisymm ht.2 (le_of_tendsto hR
      (Filter.eventually_atTop.mpr ⟨1, fun n hn => (hsmall n hn).le⟩))
    have heq : e.headPayoff g t = ∑' m, e.weight m * g m := by
      apply tsum_congr
      intro m
      exact Set.indicator_of_mem (fun j hj _ => hsmall j hj) _
    have hsum := (e.summable_weight_mul hg).hasSum.tendsto_sum_nat
    have hlim := (hsum.sub (hR.mul_const v)).abs
    rw [one_mul] at hlim
    rw [heq, ht', one_mul]
    exact (le_of_tendsto' hlim hp).trans (le_add_of_nonneg_right
      (mul_nonneg (e.nonneg _) ((abs_nonneg _).trans hv)))

end DecreasingEvaluation
end Math
