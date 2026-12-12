/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import Research.Quitting.E3Secants
import MathUE.SurvivalProduct

/-! # Coordinate derivatives of the E3 equations via exact secants -/

noncomputable section

namespace GameTheory.E3PeriodicSupport

open PeriodicSupport QuittingFinFourEndpointRows Math.Finset Function

abbrev Point := Coord active → ℝ

private theorem update_affine (x : Point) (c k : Coord active) (b : ℝ) :
    update x c b k = (1 - b) * update x c 0 k + b * update x c 1 k := by
  by_cases h : k = c <;> simp [h]; ring

private theorem mass_affine (x : Point) (c : Coord active) (t i : Fin 4)
    (S : Finset (Fin 4)) (b : ℝ) :
    opponentCoalitionMass (hazard (update x c b) t) i S =
      (1 - b) * opponentCoalitionMass (hazard (update x c 0) t) i S +
      b * opponentCoalitionMass (hazard (update x c 1) t) i S := by
  let j := Sum.elim (fun a : ↥active => a.val.2) Prod.snd c
  let f := fun (a : ℝ) (k : Fin 4) =>
    if k = i then (1 : ℝ) else if k ∈ S then hazard (update x c a) t k
    else 1 - hazard (update x c a) t k
  have he (a : ℝ) : ∏ k, f a k = f a j * ∏ k ∈ Finset.univ.erase j, f 0 k := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    have hne := (Finset.mem_erase.mp hk).1
    have hh : hazard (update x c a) t k = hazard (update x c 0) t k := by
      unfold hazard
      split
      · rename_i h
        have hc : (Sum.inl ⟨(t, k), h⟩ : Coord active) ≠ c := by
          rintro rfl
          exact hne rfl
        simp [hc]
      · rfl
    simp only [f, hh]
  have ha : f b j = (1 - b) * f 0 j + b * f 1 j := by
    have hh : hazard (update x c b) t j = (1 - b) * hazard (update x c 0) t j +
        b * hazard (update x c 1) t j := by
      unfold hazard
      split
      · exact update_affine x c _ b
      · ring
    simp only [f, hh]
    split_ifs <;> ring
  change (∏ k, f b k) = (1 - b) * (∏ k, f 0 k) + b * ∏ k, f 1 k
  rw [he b, he 0, he 1, ha]
  ring

private theorem row_affine (x : Point) (c : Coord active) (t i : Fin 4)
    (quit : Bool) (b : ℝ) :
    row (update x c b) t i quit = (1 - b) * row (update x c 0) t i quit +
      b * row (update x c 1) t i quit := by
  let term := fun (a : ℝ) (r : Fin 15) =>
    if decide (i ∈ finFourCoalitionOfRow r) = quit then
      opponentCoalitionMass (hazard (update x c a) t) i (finFourCoalitionOfRow r) *
        rows r i else 0
  have hs : ∑ r, term b r = (1 - b) * ∑ r, term 0 r + b * ∑ r, term 1 r := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    unfold term
    split
    · rw [mass_affine]; ring
    · ring
  unfold row
  dsimp only
  rw [hs]
  unfold value
  rw [update_affine x c (.inr (t, i)) b]
  split
  · ring
  · rcases c with (a | p)
    · rw [mass_affine x (.inl a) t i ∅ b]
      simp
      ring
    · have he (z : ℝ) : hazard (update x (.inr p) z) t = hazard x t := by
        funext k
        simp [hazard]
      simp only [term, he]
      rw [update_affine x (.inr p) (.inr (finRotate 4 t, i)) b]
      ring

theorem derivative_eq (x : Point) (c : Coord active) :
    fderiv ℝ (PeriodicSupport.residual reward) x (fun k => if c = k then 1 else 0) =
      PeriodicSupport.residual reward (update x c 1) -
      PeriodicSupport.residual reward (update x c 0) := by
  let e : Point := fun k => if c = k then 1 else 0
  let F : Point → Point := PeriodicSupport.residual reward
  have he : HasDerivAt (fun z : ℝ => x + z • e) e 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x)
  have h := ((differentiable_residual reward (active := active) x).hasFDerivAt)
  have hcomp : HasDerivAt (fun z : ℝ => F (x + z • e)) (fderiv ℝ F x e) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := F) 0 (by simpa using h) he
  have hf : (fun z : ℝ => F (x + z • e)) = fun z : ℝ =>
      (1 - (x c + z)) • F (update x c 0) + (x c + z) • F (update x c 1) := by
    funext z
    have hx : x + z • e = update x c (x c + z) := by
      funext k
      by_cases hk : k = c
      · simp [hk, e]
      · simp [hk, Ne.symm hk, e]
    rw [hx]
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, F]
    rcases k with (a | ⟨t, i⟩)
    · simp only [row_quit]
      exact row_affine _ _ _ _ _ _
    · simp only [row_wait]
      exact row_affine _ _ _ _ _ _
  rw [hf] at hcomp
  have hid := (hasDerivAt_id' (0 : ℝ)).const_add (x c)
  have hp := ((hid.const_sub 1).smul_const (F (update x c 0))).add
    (hid.smul_const (F (update x c 1)))
  simpa [sub_eq_add_neg, add_comm] using hcomp.unique hp

end GameTheory.E3PeriodicSupport
