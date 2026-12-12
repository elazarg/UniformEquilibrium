/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import UniformEquilibrium.ProofView.Concepts.Stochastic.Models.Quitting.SimpleBranches
import Mathlib.Topology.Order.Lattice

/-! # Signed continuation box and distance above the solo thresholds -/

noncomputable section

namespace GameTheory.FourPlayer

open Set

abbrev Player := Fin 4
abbrev State := Payoff Player
abbrev Product := Player → PMF Bool
abbrev Table := {S : Finset Player // S.Nonempty} → State

/-- The vector of own singleton quitting receipts. -/
def solo (r : Table) : State := fun i => r (quittingSingletonTerminal i) i

def signedBox (M : ℝ) : Set State :=
  Icc (fun _ => -(M + 1)) (fun _ => M + 1)

theorem mem_signedBox_iff {M : ℝ} {x : State} :
    x ∈ signedBox M ↔ ∀ i, |x i| ≤ M + 1 := by
  constructor
  · intro hx i
    exact abs_le.mpr ⟨hx.1 i, hx.2 i⟩
  · intro hx
    exact ⟨fun i => (abs_le.mp (hx i)).1, fun i => (abs_le.mp (hx i)).2⟩

theorem solo_mem_signedBox (r : Table) {M : ℝ} (hr : ∀ t i, |r t i| ≤ M) :
    solo r ∈ signedBox M :=
  mem_signedBox_iff.mpr fun i => (hr _ i).trans (lt_add_one M).le

def soloMargin (r : Table) (x : State) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => x i - solo r i)

theorem continuous_soloMargin (r : Table) : Continuous (soloMargin r) :=
  Continuous.finset_inf'_apply _ fun i _ => (continuous_apply i).sub continuous_const

theorem le_soloMargin_iff (r : Table) {ξ : ℝ} {x : State} :
    ξ ≤ soloMargin r x ↔ ∀ i, ξ ≤ x i - solo r i := by
  simp [soloMargin, Finset.le_inf'_iff]

theorem exists_eq_soloMargin (r : Table) (x : State) :
    ∃ i, x i - solo r i = soloMargin r x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : Player => x i - solo r i)
  exact ⟨i, hi.symm⟩

end GameTheory.FourPlayer
