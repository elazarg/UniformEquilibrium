/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import UniformEquilibrium.ProofView.Concepts.Stochastic.Models.Quitting.SimpleBranches
import Mathlib.Topology.Order.Lattice

/-! # Signed continuation box and distance above the solo thresholds -/

noncomputable section

namespace GameTheory.QuittingNormal

open Set

abbrev State (n : ℕ) := Payoff (Fin n)
abbrev Table (n : ℕ) := {S : Finset (Fin n) // S.Nonempty} → State n

variable {n : ℕ}

/-- The vector of own singleton quitting receipts. -/
def solo (r : Table n) : State n := fun i => r (quittingSingletonTerminal i) i

def signedBox (M : ℝ) : Set (State n) :=
  Icc (fun _ => -(M + 1)) (fun _ => M + 1)

theorem mem_signedBox_iff {M : ℝ} {x : State n} :
    x ∈ signedBox M ↔ ∀ i, |x i| ≤ M + 1 := by
  constructor
  · intro hx i
    exact abs_le.mpr ⟨hx.1 i, hx.2 i⟩
  · intro hx
    exact ⟨fun i => (abs_le.mp (hx i)).1, fun i => (abs_le.mp (hx i)).2⟩

theorem solo_mem_signedBox (r : Table n) {M : ℝ} (hr : ∀ t i, |r t i| ≤ M) :
    solo r ∈ signedBox M :=
  mem_signedBox_iff.mpr fun i => (hr _ i).trans (lt_add_one M).le

variable [NeZero n]

def soloMargin (r : Table n) (x : State n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => x i - solo r i)

theorem continuous_soloMargin (r : Table n) : Continuous (soloMargin r) :=
  Continuous.finset_inf'_apply _ fun i _ => (continuous_apply i).sub continuous_const

theorem le_soloMargin_iff (r : Table n) {ξ : ℝ} {x : State n} :
    ξ ≤ soloMargin r x ↔ ∀ i, ξ ≤ x i - solo r i := by
  simp [soloMargin, Finset.le_inf'_iff]

theorem exists_eq_soloMargin (r : Table n) (x : State n) :
    ∃ i, x i - solo r i = soloMargin r x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : Fin n => x i - solo r i)
  exact ⟨i, hi.symm⟩

end GameTheory.QuittingNormal
