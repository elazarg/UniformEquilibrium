import UniformEquilibrium.Quitting.Paths.QuitEndpointOpponentBound
import UniformEquilibrium.Quitting.Projective.ChronologicalPath
import UniformEquilibrium.Quitting.Root.TerminalSemanticPair

/-! # Preserving the endpoint of a finite restricted path

At a selected deadline we replace the unused root by a punishment for the player
with potentially large reach. The unused root's quit offer controls the cost of
this replacement. Earlier roots propagate the prescribed payoff with joint reach
and each unilateral cap with that player's opponent reach.
-/

noncomputable section

namespace GameTheory.RestrictedPath

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {r : {S : Finset ι // S.Nonempty} → Payoff ι} {B M ρ δ K : ℝ}

private theorem endpoints {q : ι → PMF Bool} {x y : Payoff ι} {e : ℝ}
    (h : wordError r x q y ≤ e) (i : ι) :
    |quittingRootSuccessorPayoff r y q i - x i| ≤ e ∧
    quittingRootQuitPayoff r y q i ≤ x i + e ∧
    quittingRootContinuePayoff r y q i ≤ x i + e := by
  have hn := norm_le_pi_norm (x - quittingRootSuccessorPayoff r y q) i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at hn
  have hd := Finset.le_sup' (quittingRootCoordinateNashDefect r y q) (Finset.mem_univ i)
  have he := (add_le_add hn hd).trans h
  refine ⟨by linarith only [he, quittingRootCoordinateNashDefect_nonneg r y q i], ?_⟩
  rw [← max_le_iff]
  unfold quittingRootCoordinateNashDefect at he
  linarith only [he, le_abs_self (quittingRootSuccessorPayoff r y q i - x i)]

private theorem splice {q : ι → PMF Bool} {x y : Payoff ι} {e : ℝ}
    (h : wordError r x q y ≤ e) (σ : (quittingGame r).BehaviorProfile) (i : ι) :
    let τ := quittingRootThenContinuationProfile r q σ
    |quittingTerminalPayoff r τ i - x i| ≤
      e + quittingStationaryContinueMass q * |quittingTerminalPayoff r σ i - y i| ∧
    max 0 (quittingContinuationBestResponseValue r τ i - x i) ≤ e +
      quittingRootOpponentContinueMass q i *
        max 0 (quittingContinuationBestResponseValue r σ i - y i) := by
  obtain ⟨ha, hb, hc⟩ := endpoints h i
  dsimp only
  constructor
  · have heq : quittingTerminalPayoff r (quittingRootThenContinuationProfile r q σ) i -
        x i = (quittingRootSuccessorPayoff r y q i - x i) +
        quittingStationaryContinueMass q * (quittingTerminalPayoff r σ i - y i) := by
      rw [quittingTerminalPayoff_rootThenContinuation_eq, quittingRootSuccessorPayoff,
        quittingRootExpectedPayoff_eq_absorbingContribution_add,
        quittingRootExpectedPayoff_eq_absorbingContribution_add]
      ring
    rw [heq]
    refine (abs_add_le _ _).trans (add_le_add ha ?_)
    rw [abs_mul, abs_of_nonneg (quittingStationaryContinueMass_nonneg q)]
  · let v := quittingContinuationBestResponseValue r σ i
    have hm := quittingRootOpponentContinueMass_nonneg q i
    have hz := mul_nonneg hm (le_max_left (0 : ℝ) (v - y i))
    refine max_le (add_nonneg ((abs_nonneg _).trans ha) hz) ?_
    rw [quittingContinuationBestResponseValue_rootThenContinuation_eq_max,
      quittingRootQuitPayoff_continuation_invariant r _ y, sub_le_iff_le_add, max_le_iff]
    refine ⟨by linarith only [hb, hz], ?_⟩
    have heq : quittingRootContinuePayoff r
        (Function.update (quittingTerminalPayoff r σ) i v) q i =
        quittingRootContinuePayoff r y q i + quittingRootOpponentContinueMass q i *
          (v - y i) := by
      rw [← quittingRootContinuePayoff_update_add]
      unfold quittingRootContinuePayoff
      apply quittingRootExpectedPayoff_continuation_congr
      simp
    change quittingRootContinuePayoff r (Function.update (quittingTerminalPayoff r σ) i v)
      q i ≤ e + quittingRootOpponentContinueMass q i * max 0 (v - y i) + x i
    rw [heq]
    linarith only [hc, mul_le_mul_of_nonneg_left (le_max_right 0 (v - y i)) hm]

private theorem pivot_cost (hM : 1 ≤ M) (hr : ∀ S i, |r S i| ≤ M)
    (hB : M + 1 ≤ B) (hδ : 0 < δ) {q : ι → PMF Bool}
    {x : quittingRestrictedBox r B} {y : Payoff ι} {e R : ℝ}
    (h : wordError r x.val q y ≤ e) (p : ι)
    (hR : 0 ≤ R) (hR' : R ≤ 1) (hd : R * (1 - quittingRootOpponentContinueMass q p) ≤ δ)
    {v : ℝ} (hv : v ≤ quittingPunishmentValue r p + δ) :
    R * max 0 (v - x.val p) ≤ e + (M + B) * δ := by
  obtain ⟨ha, hb, _⟩ := endpoints h p
  have he := (abs_nonneg _).trans ha
  have hM0 : 0 ≤ M := by linarith
  have hm := quittingRootOpponentAbsorptionMass_nonneg q p
  have hcost : max 0 (v - x.val p) ≤ δ + e + 2 * M * quittingRootOpponentAbsorptionMass q p := by
    refine max_le (by positivity) ?_
    by_cases hp : IsQuittingAbnormalPlayer r p
    · linarith only [x.property.2 p hp, hv, he, mul_nonneg (by positivity : 0 ≤ 2 * M) hm]
    · have hs : quittingPunishmentValue r p ≤ r (quittingSingletonTerminal p) p :=
        le_of_not_gt hp
      have hq := abs_quittingRootQuitPayoff_sub_singletonReward_le_two_mul_opponentAbsorptionMass
        r y q p M hr
      linarith only [hv, hs, hb, (abs_le.mp hq).1]
  refine (mul_le_mul_of_nonneg_left hcost hR).trans ?_
  change R * quittingRootOpponentAbsorptionMass q p ≤ δ at hd
  linarith only [mul_le_mul_of_nonneg_right hR' (add_nonneg hδ.le he),
    mul_le_mul_of_nonneg_left hd hM0, mul_le_mul_of_nonneg_right hB hδ.le]

private theorem transport {c : ℕ → ℝ} {j : ℕ} {x y e b : ℝ}
    (hc : ∀ k, 0 ≤ c k) (hc' : ∀ k, c k ≤ 1) (he : 0 ≤ e)
    (h : x ≤ e + c j * y)
    (hy : (∏ k ∈ Finset.range (j + 1), c k) * y ≤ b - e) :
    (∏ k ∈ Finset.range j, c k) * x ≤ b := by
  have hp := Finset.prod_nonneg (s := Finset.range j) (fun k _ => hc k)
  have hp' := Finset.prod_le_one₀ (s := Finset.range j)
    (fun k _ => hc k) (fun k _ => hc' k)
  rw [Finset.prod_range_succ] at hy
  linarith only [hy, mul_le_mul_of_nonneg_left h hp, mul_le_mul_of_nonneg_right hp' he]

private theorem small_reach {R x y e : ℝ} (hR : 0 ≤ R) (hd : R ≤ δ)
    (hx : |x| ≤ M) (hy : |y| ≤ B) (he : 0 ≤ e) :
    R * |x - y| ≤ e + (M + B) * δ := by
  have h := (abs_sub _ _).trans (add_le_add hx hy)
  linarith only [he, mul_le_mul_of_nonneg_left h hR,
    mul_le_mul_of_nonneg_right hd ((abs_nonneg _).trans h)]

/-- The last root is reserved for bounding the cost of punishing the pivot.
Only roots strictly before the deadline are played. The charge budget includes
the reserved root, and the cap covers arbitrary behavioral deviations. -/
theorem endpoint_strategy (hM : 1 ≤ M) (hr : ∀ S i, |r S i| ≤ M)
    (hB : M + 1 ≤ B) (hρ : 0 < ρ) (hδ : 0 < δ)
    (q : ℕ → ι → PMF Bool) (u : ℕ → quittingRestrictedBox r B) (t : ℕ) (p : ι)
    (h : ∀ j ≤ t, wordError r (u j).val (q j) (u (j + 1)).val ≤
      2 * ρ * quittingRootAbsorptionMass (q j))
    (hj : (∏ j ∈ Finset.range t, quittingStationaryContinueMass (q j)) ≤ δ)
    (hn : ∀ i, i ≠ p → (∏ j ∈ Finset.range t, quittingRootOpponentContinueMass (q j) i) ≤ δ)
    (hp : (∏ j ∈ Finset.range t, quittingRootOpponentContinueMass (q j) p) *
      (1 - quittingRootOpponentContinueMass (q t) p) ≤ δ)
    (hk : (∑ j ∈ Finset.range (t + 1), quittingRootAbsorptionMass (q j)) ≤ K) :
    ∃ σ : (quittingGame r).BehaviorProfile, ∀ i,
      |quittingTerminalPayoff r σ i - (u 0).val i| ≤ 2 * ρ * K + (M + B) * δ ∧
      quittingContinuationBestResponseValue r σ i ≤
        (u 0).val i + (2 * ρ * K + (M + B) * δ) := by
  let e := fun j => 2 * ρ * quittingRootAbsorptionMass (q j)
  have he (j : ℕ) : 0 ≤ e j :=
    mul_nonneg (by positivity) (quittingRootAbsorptionMass_nonneg _)
  let b := fun j => 2 * ρ * K + (M + B) * δ - ∑ k ∈ Finset.range j, e k
  let c := fun j => quittingStationaryContinueMass (q j)
  let d := fun i j => quittingRootOpponentContinueMass (q j) i
  have hc j : 0 ≤ c j := quittingStationaryContinueMass_nonneg _
  have hc' j : c j ≤ 1 := quittingStationaryContinueMass_le_one _
  have hd i j : 0 ≤ d i j := quittingRootOpponentContinueMass_nonneg _ _
  have hd' i j : d i j ≤ 1 := quittingRootOpponentContinueMass_le_one _ _
  let P := fun j => ∃ σ : (quittingGame r).BehaviorProfile, ∀ i,
    (∏ k ∈ Finset.range j, c k) * |quittingTerminalPayoff r σ i - (u j).val i| ≤ b j ∧
    (∏ k ∈ Finset.range j, d i k) *
      max 0 (quittingContinuationBestResponseValue r σ i - (u j).val i) ≤ b j
  have hb : e t + (M + B) * δ ≤ b t := by
    have hh : (∑ j ∈ Finset.range (t + 1), e j) ≤ 2 * ρ * K := by
      simpa only [e, Finset.mul_sum] using mul_le_mul_of_nonneg_left hk
        (by positivity : 0 ≤ 2 * ρ)
    rw [Finset.sum_range_succ] at hh
    unfold b
    linarith only [hh]
  have ht : P t := by
    have : Nonempty (quittingGame r).BehaviorProfile := ⟨quittingAlwaysContinueProfile r⟩
    obtain ⟨σ, hσ⟩ := exists_lt_of_ciInf_lt (f := fun σ => quittingBestReplyValue r σ p)
      (show quittingPunishmentValue r p < quittingPunishmentValue r p + δ by linarith)
    refine ⟨σ, fun i => ⟨?_, ?_⟩⟩
    · exact (small_reach (Finset.prod_nonneg fun k _ => hc k) hj
        (abs_quittingTerminalPayoff_le r σ i hr) ((u t).property.1 i) (he t)).trans hb
    · have hR := Finset.prod_nonneg (s := Finset.range t) (fun k _ => hd i k)
      by_cases hi : i = p
      · subst i
        exact (pivot_cost hM hr hB hδ (x := u t) (h t le_rfl) p hR
          (Finset.prod_le_one₀ (fun k _ => hd p k) (fun k _ => hd' p k)) hp hσ.le).trans hb
      · refine le_trans (mul_le_mul_of_nonneg_left
          (max_le (abs_nonneg _) (le_abs_self _)) hR) ?_
        exact (small_reach hR (hn i hi) (abs_quittingContinuationBestResponseValue_le r σ i hr)
          ((u t).property.1 i) (he t)).trans hb
  have step : ∀ j < t, P (j + 1) → P j := by
    rintro j hj' ⟨σ, hσ⟩
    refine ⟨quittingRootThenContinuationProfile r (q j) σ, fun i => ?_⟩
    have hs : b (j + 1) = b j - e j := by simp [b, Finset.sum_range_succ, sub_add_eq_sub_sub]
    obtain ⟨ha, hb'⟩ := hσ i
    rw [hs] at ha hb'
    obtain ⟨h₁, h₂⟩ := splice (h j hj'.le) σ i
    exact ⟨transport hc hc' (he j) h₁ ha, transport (hd i) (hd' i) (he j) h₂ hb'⟩
  obtain ⟨σ, hσ⟩ : P 0 :=
    Nat.decreasingInduction (motive := fun j _ => P j) step ht (Nat.zero_le t)
  refine ⟨σ, fun i => ?_⟩
  have hh := hσ i
  simp only [b, Finset.range_zero, Finset.prod_empty, one_mul, Finset.sum_empty,
    sub_zero, max_le_iff] at hh
  exact ⟨hh.1, by linarith only [hh.2.2]⟩

end GameTheory.RestrictedPath
