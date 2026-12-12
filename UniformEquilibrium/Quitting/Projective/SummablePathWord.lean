import MathUE.CompactFiniteChargedReturn
import MathUE.SummableWord
import UniformEquilibrium.Quitting.Classification.FinitePlayer.Basic
import UniformEquilibrium.Quitting.Projective.FloorRobustChargedRelation
import UniformEquilibrium.Quitting.Root.ProductRootProbabilityBridge

/-! # A chronological word from unbounded approximate paths

Read each path backwards, stopping at the first prefix with enough charge to force
a close return. The charge overshoot is at most one. This makes it possible to fix
the tolerance before requesting a path. When joining blocks we change a current
payoff, leaving the continuation of its root unchanged.
-/

noncomputable section

namespace GameTheory.RestrictedPath

open Maths.ChargedPathBudget

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {r : {S : Finset ι // S.Nonempty} → Payoff ι} {B ε : ℝ}
    {floor : Payoff ι}

/-- Sum of the sup norm Bellman residual and the worst one-stage deviation gain. -/
def wordError (r : {S : Finset ι // S.Nonempty} → Payoff ι)
    (x : Payoff ι) (q : ι → PMF Bool) (y : Payoff ι) : ℝ :=
  ‖x - quittingRootSuccessorPayoff r y q‖ +
    Finset.univ.sup' Finset.univ_nonempty (quittingRootCoordinateNashDefect r y q)

private theorem edge_error (hε : 0 < ε) (e : QuittingFloorRobustChargedEdge r floor ε B) :
    let q := quittingRootOfSimplex e.1.1.1.2
    wordError r e.1.1.2.1 q e.1.1.1.1.1 ≤ 2 * ε * quittingRootAbsorptionMass q := by
  dsimp only [wordError]
  rw [mul_assoc, two_mul]
  apply add_le_add
  · apply (pi_norm_le_iff_of_nonneg
      (mul_nonneg hε.le (quittingRootAbsorptionMass_nonneg _))).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact (e.1.2 i).1
  · exact Finset.sup'_le _ _ fun i _ => (e.1.2 i).2

private theorem reverse_path
    (box : QuittingFloorRobustChargedState floor ε B → quittingRestrictedBox r B)
    (hbox : ∀ s, (box s).val = s.val)
    (hε : 0 < ε) {s t} (p : (quittingFloorRobustChargedRelation r floor ε B).Path s t) :
    ∃ (u : ℕ → quittingRestrictedBox r B) (q : ℕ → ι → PMF Bool) (n : ℕ),
      u n = box s ∧ (∑ j ∈ Finset.range n, quittingRootAbsorptionMass (q j)) = p.chargeSum ∧
      ∀ j < n, wordError r (u j).val (q j) (u (j + 1)).val ≤
        2 * ε * quittingRootAbsorptionMass (q j) := by
  induction p with
  | nil s =>
    exact ⟨fun _ => box s, fun _ _ => PMF.pure false, 0, rfl, by simp, by simp⟩
  | cons e p ih =>
    obtain ⟨u, q, n, hu, hq, hd⟩ := ih
    let root := quittingRootOfSimplex e.1.1.1.2
    let x := (quittingFloorRobustChargedRelation r floor ε B).src e
    refine ⟨fun j => if j ≤ n then u j else box x,
      fun j => if j < n then q j else root, n + 1, by simp [x], ?_, ?_⟩
    · rw [Finset.sum_range_succ, ChargedRelation.Path.chargeSum_cons, add_comm, ← hq]
      simp only [lt_self_iff_false, ↓reduceIte]
      apply congrArg (quittingRootAbsorptionMass root + ·)
      exact Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.mp hj]
    · intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
      · simpa only [ite_eq_left hj'.le, ite_eq_left hj', ite_eq_left (Nat.succ_le_of_lt hj')] using
          hd j hj'
      · simp only [le_refl, ↓reduceIte, lt_self_iff_false, Nat.not_succ_le_self, hu, hbox]
        exact edge_error hε e

private theorem bounded_prefix {a : ℕ → ℝ} (ha : ∀ t, a t ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) {n : ℕ} (hn : L ≤ ∑ t ∈ Finset.range n, a t) :
    ∃ m ≤ n, L ≤ ∑ t ∈ Finset.range m, a t ∧ (∑ t ∈ Finset.range m, a t) ≤ L + 1 := by
  induction n with
  | zero => exact ⟨0, le_rfl, hn, by simp; linarith⟩
  | succ n ih =>
    by_cases h : L ≤ ∑ t ∈ Finset.range n, a t
    · obtain ⟨m, hm, hp⟩ := ih h
      exact ⟨m, hm.trans (Nat.le_succ _), hp⟩
    · refine ⟨n + 1, le_rfl, hn, ?_⟩
      rw [Finset.sum_range_succ]
      exact add_le_add (le_of_not_ge h) (ha n)

private theorem returns (f : ℝ → Payoff ι)
    (hf : ∀ ρ : ℝ, 0 < ρ → ∀ s : QuittingFloorRobustChargedState (f ρ) ρ B,
      s.val ∈ quittingRestrictedBox r B)
    (h : ∀ ρ : ℝ, 0 < ρ → ∀ L : ℝ, ∃ x y,
      ∃ p : (quittingFloorRobustChargedRelation r (f ρ) ρ B).Path x y, L < p.chargeSum)
    (η : ℝ) (hη : 0 < η) :
    ∃ (u : ℕ → quittingRestrictedBox r B) (q : ℕ → ι → PMF Bool) (n : ℕ),
      dist (u 0) (u n) < η ∧ 1 ≤ ∑ j ∈ Finset.range n, quittingRootAbsorptionMass (q j) ∧
      (∑ j ∈ Finset.range n, wordError r (u j).val (q j) (u (j + 1)).val) ≤ η := by
  obtain ⟨L, hL, hret⟩ := Math.exists_charge_threshold_for_close_pair_of_compact
    _ (isCompact_quittingRestrictedBox r B) η hη
  let ρ := η / (2 * (L + 1))
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨x, y, p, hp⟩ := h ρ hρ L
  obtain ⟨u, q, n, -, hq, hd⟩ :=
    reverse_path (fun s => ⟨s.val, hf ρ hρ s⟩) (fun _ => rfl) hρ p
  let a (j : ℕ) := quittingRootAbsorptionMass (q j)
  have ha (j : ℕ) : a j ≤ 1 := quittingRootAbsorptionMass_le_one _
  have ha' (j : ℕ) : 0 ≤ a j := quittingRootAbsorptionMass_nonneg _
  obtain ⟨m, hm, hmL, hLm⟩ := bounded_prefix ha hL (hp.le.trans hq.ge)
  obtain ⟨b, c, hbc, hc, hdist, hgap⟩ :=
    hret (fun j => (u j).val) a m (fun j => (u j).property) ha' ha hmL
  have hsplit : (∑ j ∈ Finset.range c, a j) = (∑ j ∈ Finset.range b, a j) +
      ∑ j ∈ Finset.range (c - b), a (b + j) := by
    simpa only [Nat.add_sub_of_le hbc.le] using Finset.sum_range_add a b (c - b)
  rw [hsplit, add_sub_cancel_left] at hgap
  refine ⟨fun j => u (b + j), fun j => q (b + j), c - b, ?_, hgap, ?_⟩
  · simp only [Nat.add_sub_of_le hbc.le, Nat.add_zero]
    exact hdist
  have hsum : (∑ j ∈ Finset.range (c - b), a (b + j)) ≤ L + 1 := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hc)
      (fun j _ _ => ha' j)
    rw [hsplit] at hle
    exact (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => ha' j)).trans (hle.trans hLm)
  calc
    _ ≤ ∑ j ∈ Finset.range (c - b), 2 * ρ * a (b + j) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.mem_range] at hj
      exact hd (b + j) (by omega)
    _ ≤ 2 * ρ * (L + 1) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = η := by unfold ρ; field_simp

/-- Unbounded absorption at every tolerance produces one chronological sequence
with divergent absorption and summable Bellman and Nash errors. -/
theorem exists_summable_word (f : ℝ → Payoff ι)
    (hf : ∀ ρ : ℝ, 0 < ρ → ∀ s : QuittingFloorRobustChargedState (f ρ) ρ B,
      s.val ∈ quittingRestrictedBox r B)
    (h : ∀ ρ : ℝ, 0 < ρ → ∀ L : ℝ, ∃ x y,
      ∃ p : (quittingFloorRobustChargedRelation r (f ρ) ρ B).Path x y, L < p.chargeSum) :
    ∃ (u : ℕ → Payoff ι) (q : ℕ → ι → PMF Bool),
      (∀ t, u t ∈ quittingRestrictedBox r B) ∧
      Filter.Tendsto (fun n => ∑ t ∈ Finset.range n, quittingRootAbsorptionMass (q t))
        Filter.atTop Filter.atTop ∧
      Summable (fun t => wordError r (u t) (q t) (u (t + 1))) := by
  let : CompactSpace (quittingRestrictedBox r B) :=
    isCompact_iff_compactSpace.mp (isCompact_quittingRestrictedBox r B)
  let d (x : quittingRestrictedBox r B) (q : ι → PMF Bool) (y : quittingRestrictedBox r B) :=
    wordError r x.val q y.val
  have hd (x q y) : 0 ≤ d x q y := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact add_nonneg (norm_nonneg _) ((quittingRootCoordinateNashDefect_nonneg r _ q i).trans
      (Finset.le_sup' _ (Finset.mem_univ i)))
  have hlip (x z q y) : d x q y ≤ dist x z + d z q y := by
    unfold d wordError
    rw [← add_assoc]
    apply add_le_add_left
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact dist_triangle x.val z.val _
  obtain ⟨u, q, ha, herr⟩ := Math.exists_summable_word_of_returns
    quittingRootAbsorptionMass d quittingRootAbsorptionMass_nonneg hd hlip (returns f hf h)
  exact ⟨fun t => (u t).val, q, fun t => (u t).property,
    (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun t => quittingRootAbsorptionMass_nonneg (q t))).mp ha, herr⟩

end GameTheory.RestrictedPath
