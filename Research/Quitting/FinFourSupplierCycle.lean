/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import Research.Quitting.FinFourBlockWitness
import UniformEquilibrium.Quitting.Root.TerminalOpponentAdvantage

/-! # Isolated suppliers on the original raw receipts

Each selected player has only one possible supplier of strict passive gains.
A proportional insertion formula allows signed gains and losses. No other
recipient row or original solo level is constrained.
-/

noncomputable section

namespace GameTheory.BlockWitness

open _root_.Math.Probability Math.PMFProduct Math.ProbabilityMassFunction

variable (r : Table)

/-- All nonempty rival sets use the same per-row interpolation factor. -/
def SupplierRow (i j : Player) : Prop :=
  (∀ T, i ∉ T.val → j ∉ T.val → r T i ≤ solo r i) ∧
  ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ T, i ∉ T.val →
    r ⟨insert i T.val, Finset.insert_nonempty i T.val⟩ i - solo r i =
      α * (r T i - solo r i)

private theorem proportional (i j : Player) (h : SupplierRow r i j) (q : Product) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      offer r q i - solo r i = α * (wait r q i - solo r i) := by
  obtain ⟨α, hα, hα', hs⟩ := h.2
  refine ⟨α, hα, hα', ?_⟩
  unfold offer wait quittingRootContinuePayoff quittingRootQuitPayoff quittingRootExpectedPayoff
  rw [KernelGame.expect_pmfPi_update_pure, KernelGame.expect_pmfPi_update_pure]
  have hsub (f : (Player → Bool) → ℝ) :
      expect (pmfPi q) f - solo r i = expect (pmfPi q) (fun a => f a - solo r i) := by
    rw [expect_sub, expect_const]
  rw [hsub, hsub, ← expect_const_mul]
  congr 1
  funext a
  let T := quittingQuitters (Function.update a i false)
  have he : quittingQuitters (Function.update a i true) = insert i T := by
    simpa [T] using quittingQuitters_update_true_of_apply_false
      (Function.update a i false) i
  have hi : i ∉ T := by simp [T, quittingQuitters]
  unfold quittingRootPayoff
  rw [dite_eq_left (show (quittingQuitters (Function.update a i true)).Nonempty by
    rw [he]; exact Finset.insert_nonempty i _)]
  by_cases ht : T.Nonempty
  · rw [dite_eq_left ht]
    have hset : (⟨quittingQuitters (Function.update a i true), by
        rw [he]; exact Finset.insert_nonempty i _⟩ : {S : Finset Player // S.Nonempty}) =
          ⟨insert i T, Finset.insert_nonempty i T⟩ := Subtype.ext he
    rw [hset]
    exact hs ⟨T, ht⟩ hi
  · rw [dite_eq_right ht]
    have hset : (⟨quittingQuitters (Function.update a i true), by
        rw [he]; exact Finset.insert_nonempty i _⟩ : {S : Finset Player // S.Nonempty}) =
          quittingSingletonTerminal i := by
      apply Subtype.ext
      simp [he, Finset.not_nonempty_iff_eq_empty.mp ht, quittingSingletonTerminal]
    rw [hset]
    simp [solo]

private theorem active_supplier (i j : Player) (h : SupplierRow r i j) (q : Product)
    (hw : solo r i < wait r q i) : 0 < (q j true).toReal := by
  by_contra! hz
  apply hw.not_ge
  unfold wait quittingRootContinuePayoff quittingRootExpectedPayoff
  rw [KernelGame.expect_pmfPi_update_pure]
  refine le_trans ?_ (expect_const (pmfPi q) (solo r i)).le
  apply expect_mono_on_support
  intro a ha
  have hj : a j ≠ true := by
    intro he
    have hq : q j true ≠ 0 := by
      intro hzero
      apply (PMF.mem_support_iff _ _).mp ha
      rw [pmfPi_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [he, hzero])
    exact hz.not_gt (ENNReal.toReal_pos hq ((q j).apply_ne_top true))
  unfold quittingRootPayoff
  split
  · apply h.1
    · simp [quittingQuitters]
    · by_cases he : j = i
      · simp [he, quittingQuitters]
      · simp [he, quittingQuitters, hj]
  · exact le_rfl

/-- An endpoint criterion on any directed cycle of suppliers. The closure
hypothesis says that starting at any member and following the suppliers
reaches every member of the selected block. -/
theorem exists_uniformEquilibriumPayoff_of_supplier_cycle
    (S : Finset Player) (hne : S.Nonempty) (next : Player → Player)
    (hmem : ∀ i ∈ S, next i ∈ S)
    (hcycle : ∀ T : Finset Player, T ⊆ S → T.Nonempty → (∀ i ∈ T, next i ∈ T) → T = S)
    (hs : ∀ i ∈ S, SupplierRow r i (next i)) :
    ∃ payoff : State, (quittingGame r).IsUniformEquilibriumPayoff none payoff := by
  apply exists_uniformEquilibriumPayoff_of_failed_test r S hne
  rintro q u ⟨_, _, ⟨k, hk, hw, _⟩, hactive, ⟨i, hi, hdiff⟩, hneg⟩
  let T := S.filter fun j => 0 < (q j true).toReal
  have hT : T.Nonempty :=
    ⟨next k, Finset.mem_filter.mpr ⟨hmem k hk, active_supplier r _ _ (hs k hk) q hw⟩⟩
  have hgap (j : Player) (hj : j ∈ T) : offer r q j < wait r q j := by
    obtain ⟨hm, ha⟩ := Finset.mem_filter.mp hj
    obtain ⟨α, hα, hα', he⟩ := proportional r _ _ (hs j hm) q
    have ht := hactive j hm ha
    have hp : 0 < wait r q j - solo r j := by
      by_contra! hn
      linarith only [ht, he, mul_nonpos_of_nonneg_of_nonpos hα.le hn]
    linarith only [he, mul_lt_mul_of_pos_right hα' hp]
  have heq : T = S := by
    apply hcycle T (Finset.filter_subset _ _) hT
    intro j hj
    obtain ⟨hm, ha⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hmem j hm,
      active_supplier r _ _ (hs j hm) q ((hactive j hm ha).trans (hgap j hj))⟩
  have hit : i ∈ T := heq.symm ▸ hi
  have hh := hneg i hi (Finset.mem_filter.mp hit).2 (hgap i hit)
  obtain ⟨α, hα, hα', he⟩ := proportional r _ _ (hs i hi) u
  have hlt : offer r u i - solo r i < α * (offer r u i - solo r i) := by
    simpa using mul_lt_mul_of_neg_right hα' (sub_neg.mpr hh)
  exact hlt.not_ge ((mul_le_mul_of_nonneg_left (sub_le_sub hdiff le_rfl) hα.le).trans he.ge)

/-- Two selected rows suffice, leaving both other recipient rows unrestricted. -/
theorem exists_uniformEquilibriumPayoff_of_supplier_pair (a b : Player)
    (ha : SupplierRow r a b) (hb : SupplierRow r b a) :
    ∃ payoff : State, (quittingGame r).IsUniformEquilibriumPayoff none payoff := by
  let next := fun i => if i = a then b else a
  apply exists_uniformEquilibriumPayoff_of_supplier_cycle r {a, b}
    (Finset.insert_nonempty a _) next
  · intro i _
    simp only [next]
    split <;> simp
  · intro T hsub hne hclosed
    obtain ⟨i, hi⟩ := hne
    have hboth : a ∈ T ∧ b ∈ T := by
      have hn := hclosed i hi
      by_cases he : i = a
      · exact ⟨he ▸ hi, by simpa [next, he] using hn⟩
      · have hat : a ∈ T := by simpa [next, he] using hn
        exact ⟨hat, by simpa [next] using hclosed a hat⟩
    refine Finset.Subset.antisymm hsub ?_
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hboth.1
    · exact hboth.2
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simpa [next] using ha
    · by_cases he : i = a
      · simpa [next, he] using hb
      · simpa [next, he] using hb

end GameTheory.BlockWitness
