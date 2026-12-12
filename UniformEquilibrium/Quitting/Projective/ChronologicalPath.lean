import UniformEquilibrium.Quitting.Classification.FinitePlayer.Basic
import UniformEquilibrium.Quitting.Projective.FloorRobustChargedRelation
import UniformEquilibrium.Quitting.Root.ProductRootProbabilityBridge

/-! # Chronological reading of a finite robust path -/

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

/-- Read a path from output to input without changing its charge or step estimates. -/
theorem reverse_path
    (box : QuittingFloorRobustChargedState floor ε B → quittingRestrictedBox r B)
    (hbox : ∀ s, (box s).val = s.val)
    (hε : 0 < ε) {s t} (p : (quittingFloorRobustChargedRelation r floor ε B).Path s t) :
    ∃ (u : ℕ → quittingRestrictedBox r B) (q : ℕ → ι → PMF Bool) (n : ℕ),
      u 0 = box t ∧ u n = box s ∧
      (∑ j ∈ Finset.range n, quittingRootAbsorptionMass (q j)) = p.chargeSum ∧
      ∀ j < n, wordError r (u j).val (q j) (u (j + 1)).val ≤
        2 * ε * quittingRootAbsorptionMass (q j) := by
  induction p with
  | nil s =>
    exact ⟨fun _ => box s, fun _ _ => PMF.pure false, 0, rfl, rfl, by simp, by simp⟩
  | cons e p ih =>
    obtain ⟨u, q, n, hzero, hu, hq, hd⟩ := ih
    let root := quittingRootOfSimplex e.1.1.1.2
    let x := (quittingFloorRobustChargedRelation r floor ε B).src e
    refine ⟨fun j => if j ≤ n then u j else box x,
      fun j => if j < n then q j else root, n + 1, by simp [hzero], by simp [x], ?_, ?_⟩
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

/-- Stop on first reaching the threshold. The overshoot is at most one. -/
theorem bounded_prefix {a : ℕ → ℝ} (ha : ∀ t, a t ≤ 1)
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

end GameTheory.RestrictedPath
