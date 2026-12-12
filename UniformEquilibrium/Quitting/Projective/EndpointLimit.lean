import UniformEquilibrium.Quitting.Projective.EndpointStrategy
import UniformEquilibrium.Quitting.Projective.EndpointPath
import UniformEquilibrium.Quitting.Classification.FinitePlayer.Bounds
import UniformEquilibrium.Quitting.Terminal.TargetTail.TerminalUniformPayoffSelection
import UniformEquilibrium.Quitting.Root.FirstBranch

/-! # Uniform payoffs at limits of finite path outputs

The tolerance and the minimum weight can be chosen independently. Compactness
selects a common target even when no target has been specified in advance.
-/

noncomputable section

namespace GameTheory.RestrictedPath

open Filter Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : {S : Finset ι // S.Nonempty} → Payoff ι) (M ρ : ℝ)

/-- Parameter giving exactly the coordinate floors of the outer box. -/
def pathFloor (i : ι) : ℝ :=
  (if IsQuittingAbnormalPlayer r i then quittingPunishmentValue r i else -(M + 1 + 1)) + ρ

/-- Each state in the relation is a payoff vector satisfying these constraints. -/
theorem def_path_state (x : Payoff ι) :
    (∀ i, |x i| ≤ M + 1 + 1 ∧ pathFloor r M ρ i - ρ ≤ x i) ↔
      x ∈ quittingRestrictedBox r (M + 1 + 1) := by
  simp only [pathFloor, add_sub_cancel_right]
  constructor
  · exact fun hx => ⟨fun i => (hx i).1, fun i hi => by simpa [hi] using (hx i).2⟩
  · intro hx i
    refine ⟨hx.1 i, ?_⟩
    split
    · exact hx.2 i ‹_›
    · exact neg_le_of_abs_le (hx.1 i)

/-- A path is either empty at any state or a step followed by a path from its target. -/
abbrev steps := quittingFloorRobustChargedRelation r (pathFloor r M ρ) ρ (M + 1 + 1)

/-- Terminal approximations must deliver the same target for every accuracy. -/
theorem terminal_iff (v : Payoff ι) :
    (quittingGame r).IsUniformEquilibriumPayoff none v ↔
      ∀ ε : ℝ, 0 < ε → ∃ σ : (quittingGame r).BehaviorProfile,
        (quittingGame r).IsεAsymptoticNash (quittingTerminalPayoff r) ε σ ∧
        ‖quittingTerminalPayoff r σ - v‖ ≤ ε := by
  constructor
  · intro hv ε hε
    obtain ⟨σ, hn, ht⟩ :=
      exists_terminalNash_terminalPayoff_close_of_isUniformEquilibriumPayoff r v hv hε
    refine ⟨σ, hn, (pi_norm_le_iff_of_nonneg hε.le).mpr fun i => ?_⟩
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using ht i
  · intro h
    apply quittingGame_isUniformEquilibriumPayoff_of_terminalTargetAcceptance r v
    intro ε hε
    obtain ⟨σ, hn, ht⟩ := h ε hε
    refine ⟨σ, hn, fun i => ?_⟩
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      (pi_norm_le_iff_of_nonneg hε.le).mp ht i

variable {r M ρ} [Nonempty ι]

/-- Quantitative terminal payoff and deviation estimates for a single path.
The last date used for estimating the regret is the first date of punishment. -/
theorem finite_endpoint (hM : 1 ≤ M) (hr : ∀ S i, |r S i| ≤ M)
    (hρ : 0 < ρ) {m : ℕ} (hm : 2 ≤ m) {x y} (path : (steps r M ρ).Path x y)
    (hp : 2 * (m : ℝ) ≤ path.chargeSum) :
    ∃ σ : (quittingGame r).BehaviorProfile, ∀ i,
      |quittingTerminalPayoff r σ i - y.val i| ≤
        2 * ρ * (2 * (m : ℝ) + 1) + (M + (M + 1 + 1)) * (1 / (m : ℝ)) ∧
      quittingContinuationBestResponseValue r σ i ≤ y.val i +
        (2 * ρ * (2 * (m : ℝ) + 1) + (M + (M + 1 + 1)) * (1 / (m : ℝ))) := by
  obtain ⟨q, u, t, p, hu, he, hj, hn, hd, hk⟩ :=
    exists_deadline (fun s => (def_path_state r M ρ _).mp s.property) hρ hm path hp
  have hm0 : 0 < m := by omega
  rw [← hu]
  exact endpoint_strategy hM hr (lt_add_one _).le hρ (by positivity) q u t p he hj hn hd hk

/-- Every cluster point of the final outputs, as the tolerance tends to zero
and the path weight tends to infinity, is a uniform equilibrium payoff. -/
theorem uniformEquilibriumPayoff_of_endpoints (hM : 1 ≤ M) (hr : ∀ S i, |r S i| ≤ M)
    (v : Payoff ι)
    (h : ∀ ε : ℝ, 0 < ε → ∀ L : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ε ∧
      ∃ x y, ∃ p : (steps r M ρ).Path x y, L < p.chargeSum ∧ ‖y.val - v‖ ≤ ε) :
    (quittingGame r).IsUniformEquilibriumPayoff none v := by
  apply (terminal_iff r v).mpr
  intro ε hε
  let C := M + (M + 1 + 1)
  obtain ⟨m, hm⟩ := exists_nat_gt (max 2 (C / (ε / 4)))
  have hm2 : (2 : ℝ) < m := (le_max_left _ _).trans_lt hm
  have hm' : 2 ≤ m := by exact_mod_cast hm2.le
  have hm0 : (0 : ℝ) < m := by linarith
  have htail : C * (1 / (m : ℝ)) ≤ ε / 4 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hm0, mul_comm]
    exact ((div_lt_iff₀ (by positivity : 0 < ε / 4)).mp
      ((le_max_right _ _).trans_lt hm)).le
  let K := 2 * (m : ℝ) + 1
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨ρ, hρ, hsmall, x, y, p, hp, hy⟩ :=
    h (min (ε / 2) (ε / 4 / (2 * K))) (by positivity) (2 * m)
  have hcost : 2 * ρ * K + C * (1 / (m : ℝ)) ≤ ε / 2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * K)).mp (hsmall.trans (min_le_right _ _))
    linarith only [hh, htail]
  obtain ⟨σ, hσ⟩ := finite_endpoint hM hr hρ hm' p hp.le
  refine ⟨σ, ?_, ?_⟩
  · intro i τ
    have hdev := quittingTerminalPayoff_update_le_continuationBestResponseValue r σ i τ
    linarith only [hdev.trans (hσ i).2, neg_le_of_abs_le (hσ i).1, hcost]
  · rw [← dist_eq_norm]
    apply (dist_triangle _ y.val _).trans
    rw [dist_eq_norm, dist_eq_norm]
    rw [← add_halves ε]
    refine add_le_add ?_ (hy.trans (min_le_left _ _))
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ε / 2)).mpr
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact (hσ i).1.trans hcost

/-- A sequence of paths whose final outputs converge to a prescribed vector. -/
theorem uniformEquilibriumPayoff_of_tendsto (hM : 1 ≤ M) (hr : ∀ S i, |r S i| ≤ M)
    (v : Payoff ι) (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (htol : Tendsto δ atTop (nhds 0))
    {x y : ∀ n : ℕ, QuittingFloorRobustChargedState (pathFloor r M (δ n)) (δ n) (M + 1 + 1)}
    (p : ∀ n, (steps r M (δ n)).Path (x n) (y n))
    (hw : Tendsto (fun n => (p n).chargeSum) atTop atTop)
    (hv : Tendsto (fun n => (y n).val) atTop (nhds v)) :
    (quittingGame r).IsUniformEquilibriumPayoff none v := by
  apply uniformEquilibriumPayoff_of_endpoints hM hr v
  intro ε hε L
  obtain ⟨n, hn, hl, hd⟩ := ((htol.eventually (gt_mem_nhds hε)).and
    ((hw.eventually (eventually_gt_atTop L)).and ((Metric.tendsto_nhds.mp hv) ε hε))).exists
  exact ⟨δ n, hδ _, hn.le, x n, y n, p n, hl, by simpa only [dist_eq_norm] using hd.le⟩

/-- Select a convergent subsequence of outputs from paths of increasing weight. -/
theorem exists_uniformEquilibriumPayoff_of_paths (hM : 1 ≤ M) (hr : ∀ S i, |r S i| ≤ M)
    (h : ∀ ε : ℝ, 0 < ε → ∀ L : ℝ, ∃ x y, ∃ p : (steps r M ε).Path x y,
      L < p.chargeSum) :
    ∃ v, (quittingGame r).IsUniformEquilibriumPayoff none v := by
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ (n) : 0 < δ n := by unfold δ; positivity
  choose x y p hp using fun n : ℕ => h (δ n) (hδ n) n
  have hbox (n) : (y n).val ∈ quittingRestrictedBox r (M + 1 + 1) :=
    (def_path_state r M (δ n) _).mp (y n).property
  obtain ⟨v, -, φ, hφ, hv⟩ :=
    (isCompact_quittingRestrictedBox r (M + 1 + 1)).tendsto_subseq hbox
  have hsmall : Tendsto δ atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨v, uniformEquilibriumPayoff_of_tendsto hM hr v (δ ∘ φ)
    (fun _ => hδ _) (hsmall.comp hφ.tendsto_atTop) (fun n => p (φ n)) ?_ hv⟩
  have hlarge : Tendsto (fun n => (φ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  exact tendsto_atTop_mono (fun n => (hp (φ n)).le) hlarge

end GameTheory.RestrictedPath
