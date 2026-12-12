import UniformEquilibrium.Quitting.Projective.ChronologicalPath
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # A deadline preserving the final output of a finite path

Once the joint reach probability is small, only one player can retain substantial
reach by continuing alone. Reserve enough dates to find a small drop in that
player's reach before switching to a punishment.
-/

noncomputable section

namespace GameTheory.RestrictedPath

open Maths.ChargedPathBudget

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {r : {S : Finset ι // S.Nonempty} → Payoff ι} {B ρ : ℝ}
    {floor : Payoff ι}

omit [Nonempty ι] [DecidableEq ι] in
private theorem joint_reach (q : ℕ → ι → PMF Bool) {k : ℕ} {m : ℝ} (hm : 0 < m)
    (hk : m ≤ ∑ j ∈ Finset.range k, quittingRootAbsorptionMass (q j)) :
    (∏ j ∈ Finset.range k, quittingStationaryContinueMass (q j)) ≤ (1 / m) ^ 2 := by
  have hexp : m ≤ Real.exp (m / 2) := by
    have h := Real.add_one_le_exp (m / 2 - 1)
    have h' : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    calc
      _ = (m / 2 - 1 + 1) * 2 := by ring
      _ ≤ Real.exp (m / 2 - 1) * Real.exp 1 :=
        mul_le_mul h h' (by norm_num) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, sub_add_cancel]
  calc
    _ ≤ Real.exp (-(∑ j ∈ Finset.range k, quittingRootAbsorptionMass (q j))) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      apply Finset.prod_le_prod₀ (fun j _ => quittingStationaryContinueMass_nonneg _)
      intro j _
      unfold quittingRootAbsorptionMass
      linarith [Real.add_one_le_exp (-(1 - quittingStationaryContinueMass (q j)))]
    _ ≤ Real.exp (-m) := Real.exp_le_exp.mpr (neg_le_neg hk)
    _ = (1 / Real.exp (m / 2)) ^ 2 := by
      rw [Real.exp_neg, div_pow, one_pow, one_div, sq, ← Real.exp_add, add_halves]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le hm hexp) 2

private theorem small_drop (R : ℕ → ℝ) (hR : ∀ j, 0 ≤ R j) {k : ℕ} (hk : R k ≤ 1)
    {m : ℕ} (hm : 0 < m) :
    ∃ t, k ≤ t ∧ t < k + m ∧ R t - R (t + 1) ≤ 1 / (m : ℝ) := by
  by_contra! h
  have hlt : (∑ _j ∈ Finset.range m, 1 / (m : ℝ)) <
      ∑ j ∈ Finset.range m, (R (k + j) - R (k + (j + 1))) := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hm.ne')
    intro j hj
    rw [← add_assoc]
    exact h _ (Nat.le_add_right _ _) (Nat.add_lt_add_left (Finset.mem_range.mp hj) _)
  rw [Finset.sum_range_sub' (fun j => R (k + j)), Nat.add_zero, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one_div, div_self (by positivity)] at hlt
  linarith [hR (k + m)]

private theorem exceptional_player (q : ℕ → ι → PMF Bool) (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hjoint : (∏ j ∈ Finset.range k, quittingStationaryContinueMass (q j)) ≤ δ ^ 2) :
    ∃ p : ι, ∀ i, i ≠ p →
      (∏ j ∈ Finset.range k, quittingRootOpponentContinueMass (q j) i) ≤ δ := by
  let R (i : ι) := ∏ j ∈ Finset.range k, quittingRootOpponentContinueMass (q j) i
  obtain ⟨p, -, hmax⟩ := Finset.exists_max_image Finset.univ R Finset.univ_nonempty
  refine ⟨p, fun i hi => ?_⟩
  have hprod : R i * R p ≤ δ ^ 2 := by
    apply le_trans _ hjoint
    unfold R
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀
    · exact fun j _ => mul_nonneg (quittingRootOpponentContinueMass_nonneg _ _)
        (quittingRootOpponentContinueMass_nonneg _ _)
    intro j _
    rw [quittingStationaryContinueMass_eq_forcedContinue_mul_own (q j) i]
    exact mul_le_mul_of_nonneg_left
      (quittingRootOpponentContinueMass_le_continueProbability_of_ne _ hi)
      (quittingRootOpponentContinueMass_nonneg _ _)
  have hnonneg : 0 ≤ R i := Finset.prod_nonneg fun _ _ =>
    quittingRootOpponentContinueMass_nonneg _ _
  change R i ≤ δ
  nlinarith [mul_le_mul_of_nonneg_left (hmax i (Finset.mem_univ i)) hnonneg]

/-- A path of weight at least `2m` supplies a chronological prefix starting at its
final output. The last root is reserved for estimating the exceptional player's
quit offer, so the weight bound includes this unused root. -/
theorem exists_deadline
    (hf : ∀ s : QuittingFloorRobustChargedState floor ρ B, s.val ∈ quittingRestrictedBox r B)
    (hρ : 0 < ρ) {m : ℕ} (hm : 2 ≤ m)
    {x y} (path : (quittingFloorRobustChargedRelation r floor ρ B).Path x y)
    (hp : 2 * (m : ℝ) ≤ path.chargeSum) :
    ∃ (q : ℕ → ι → PMF Bool) (u : ℕ → quittingRestrictedBox r B) (t : ℕ) (p : ι),
      (u 0).val = y.val ∧
      (∀ j ≤ t, wordError r (u j).val (q j) (u (j + 1)).val ≤
        2 * ρ * quittingRootAbsorptionMass (q j)) ∧
      (∏ j ∈ Finset.range t, quittingStationaryContinueMass (q j)) ≤ 1 / (m : ℝ) ∧
      (∀ i, i ≠ p → (∏ j ∈ Finset.range t, quittingRootOpponentContinueMass (q j) i) ≤
        1 / (m : ℝ)) ∧
      (∏ j ∈ Finset.range t, quittingRootOpponentContinueMass (q j) p) *
        (1 - quittingRootOpponentContinueMass (q t) p) ≤ 1 / (m : ℝ) ∧
      (∑ j ∈ Finset.range (t + 1), quittingRootAbsorptionMass (q j)) ≤ 2 * (m : ℝ) + 1 := by
  obtain ⟨u, q, n, hzero, -, hcharge, hstep⟩ :=
    reverse_path (fun s => ⟨s.val, hf s⟩) (fun _ => rfl) hρ path
  let a (j : ℕ) := quittingRootAbsorptionMass (q j)
  have ha (j : ℕ) : a j ≤ 1 := quittingRootAbsorptionMass_le_one _
  obtain ⟨L, hLn, hL, hupper⟩ := bounded_prefix ha (by positivity) (hp.trans hcharge.ge)
  have hs (b d : ℕ) : (∑ j ∈ Finset.range d, a (b + j)) ≤ (d : ℝ) := by
    simpa using Finset.sum_le_sum (s := Finset.range d) (fun j _ => ha (b + j))
  have hmL : m ≤ L := by
    have h := hs 0 L
    simp only [zero_add] at h
    exact_mod_cast (show (m : ℝ) ≤ L by linarith)
  let k := L - m
  have hk : k + m = L := Nat.sub_add_cancel hmL
  have hmass : (m : ℝ) ≤ ∑ j ∈ Finset.range k, a j := by
    have h := Finset.sum_range_add a k m
    rw [hk] at h
    linarith [hs k m]
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hmpos : 0 < (m : ℝ) := by linarith
  have hjoint := joint_reach q hmpos hmass
  obtain ⟨p, hother⟩ := exceptional_player q k (by positivity) hjoint
  let R (t : ℕ) := ∏ j ∈ Finset.range t, quittingRootOpponentContinueMass (q j) p
  have hR t : 0 ≤ R t := Finset.prod_nonneg fun _ _ =>
    quittingRootOpponentContinueMass_nonneg _ _
  have hRk : R k ≤ 1 := Finset.prod_le_one₀ (fun _ _ =>
    quittingRootOpponentContinueMass_nonneg _ _) (fun _ _ =>
      quittingRootOpponentContinueMass_le_one _ _)
  obtain ⟨t, hkt, ht, hdrop⟩ := small_drop R hR hRk (m := m) (by omega)
  rw [hk] at ht
  refine ⟨q, u, t, p, congrArg Subtype.val hzero, fun j hj => hstep j (by omega), ?_,
    ?_, ?_, ?_⟩
  · have hδ : 1 / (m : ℝ) ≤ 1 := (div_le_self (by norm_num) hm')
    refine le_trans ?_ (hjoint.trans (by nlinarith [show 0 ≤ 1 / (m : ℝ) by positivity]))
    exact Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.range_mono hkt)
      (fun _ _ => quittingStationaryContinueMass_nonneg _)
      (fun _ _ _ => quittingStationaryContinueMass_le_one _)
  · intro i hi
    exact (Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.range_mono hkt)
      (fun j _ => quittingRootOpponentContinueMass_nonneg (q j) i)
      (fun _ _ _ => quittingRootOpponentContinueMass_le_one _ _)).trans (hother i hi)
  · unfold R at hdrop
    rw [Finset.prod_range_succ] at hdrop
    rwa [mul_sub, mul_one]
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht)
      (fun j _ _ => quittingRootAbsorptionMass_nonneg (q j))).trans hupper

end GameTheory.RestrictedPath
