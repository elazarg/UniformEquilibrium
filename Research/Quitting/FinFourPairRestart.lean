/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import Research.Quitting.FinFourBlockWitness
import UniformEquilibrium.Quitting.Root.PairedProductRoot

/-! # A second stage from positive quit offers

Select two active players and compute their new independent odds from
the old offers. Only one signed inequality per outsider remains. All
comparisons use the original table, including the actual triple rewards.
-/

noncomputable section

namespace GameTheory.BlockWitness

variable (r : Table)

/-- Gain to a from joining b's exit. -/
def joinGap (a b : Player) : ℝ :=
  r ⟨{a, b}, by simp⟩ a - r (quittingSingletonTerminal b) a

/-- Signed cost of keeping k quiet at odds u and v for a and b. -/
def outsideCost (a b k : Player) (u v : ℝ) : ℝ :=
  joinGap r k a * u + joinGap r k b * v +
    (r ⟨{k, a, b}, by simp⟩ k - r ⟨{a, b}, by simp⟩ k) * u * v

/-- A test on a single product. No continuation is used in this predicate. -/
def PairRestart (q : Product) (a b : Player) : Prop :=
  a ≠ b ∧ 0 < (q a true).toReal ∧ 0 < (q b true).toReal ∧
  0 < joinGap r a b ∧ 0 < joinGap r b a ∧
  ∀ k, k ≠ a → k ≠ b →
    outsideCost r a b k ((offer r q b - solo r b) / joinGap r b a)
      ((offer r q a - solo r a) / joinGap r a b) ≤ max (offer r q k - solo r k) 0

private theorem odds_coin (u : ℝ) (hu : 0 < u) :
    ∃ μ : PMF Bool, (μ true).toReal = u / (1 + u) := by
  exact ⟨quittingHazardCoin (u / (1 + u)) (by positivity)
    ((div_le_one (by positivity : 0 < 1 + u)).mpr (le_add_of_nonneg_left zero_le_one)),
    quittingHazardCoin_true_toReal _ _ _⟩

private theorem active_tie (s g j y v : ℝ) (hv : 0 < v)
    (he : y - s = v * (j - g)) :
    Math.PairedAffine.activeValue s j (v / (1 + v)) =
      v / (1 + v) * g + (1 - v / (1 + v)) * y := by
  unfold Math.PairedAffine.activeValue
  field_simp
  linarith only [he]

private theorem quiet_inequality (A B C a b c s y u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hc : (A - a) * u + (B - b) * v + (C - c) * u * v ≤ y - s) :
    Math.PairedAffine.bellman A B C (u / (1 + u)) (v / (1 + v)) s ≤
      Math.PairedAffine.bellman a b c (u / (1 + u)) (v / (1 + v)) y := by
  unfold Math.PairedAffine.bellman Math.PairedAffine.contribution
  rw [show 1 - u / (1 + u) = 1 / (1 + u) by field_simp; ring,
    show 1 - v / (1 + v) = 1 / (1 + v) by field_simp; ring]
  field_simp
  linarith only [hc]

/-- The signed outsider inequalities imply a literal nonblank Nash stage. -/
theorem exists_pair_root (a b : Player) (hne : a ≠ b) (y : State) (u v : ℝ)
    (hu : 0 < u) (hv : 0 < v) (ha : y a - solo r a = v * joinGap r a b)
    (hb : y b - solo r b = u * joinGap r b a)
    (hout : ∀ k, k ≠ a → k ≠ b → outsideCost r a b k u v ≤ y k - solo r k) :
    ∃ q, IsεQuittingRootNash r y 0 q ∧ 0 < quittingRootAbsorptionMass q := by
  obtain ⟨μ, hμ⟩ := odds_coin u hu
  obtain ⟨ν, hν⟩ := odds_coin v hv
  let q := PairedCycle.root a b μ ν
  refine ⟨q, (isZeroQuittingRootEndpointNash_iff_isZeroQuittingRootNash r y q).mp ?_, ?_⟩
  · intro k
    unfold quittingRootEndpointDifference
    by_cases hka : k = a
    · subst k
      have he : quittingRootQuitPayoff r y q a = quittingRootContinuePayoff r y q a := by
        rw [PairedCycle.rootQuit_first r y hne, PairedCycle.rootContinue_first r y hne, hν]
        exact active_tie _ _ _ _ v hv ha
      simp [he]
    by_cases hkb : k = b
    · subst k
      have he : quittingRootQuitPayoff r y q b = quittingRootContinuePayoff r y q b := by
        rw [PairedCycle.rootQuit_second r y hne, PairedCycle.rootContinue_second r y hne, hμ]
        simp only [Finset.pair_comm a b]
        exact active_tie _ _ _ _ u hu hb
      simp [he]
    have he : quittingRootQuitPayoff r y q k ≤ quittingRootContinuePayoff r y q k := by
      rw [PairedCycle.rootQuit_eq_bellman r y hne,
        PairedCycle.rootContinue_outside r y hne hka hkb, hμ, hν]
      exact quiet_inequality _ _ _ _ _ _ _ _ u v hu hv (hout k hka hkb)
    exact ⟨mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg (sub_nonpos.mpr he),
      by rw [show q k = PMF.pure false from PairedCycle.root_outside hka hkb μ ν]; simp⟩
  · apply (quittingRootAbsorptionMass_pos_iff_exists_quitProbability_pos q).mpr
    refine ⟨a, ?_⟩
    rw [show q a = μ from PairedCycle.root_first hne μ ν, hμ]
    positivity

/-- For each proper nonblank product with all active offers strictly
above solo, any pair passing the signed test suffices. The pair may vary
with the product. No strategy or continuation is required as an input. -/
theorem exists_uniformEquilibriumPayoff_of_pair_restart
    (htest : ∀ q, Proper q → 0 < quittingRootAbsorptionMass q →
      (∀ k, 0 < (q k true).toReal → solo r k < offer r q k) →
      ∃ a b, PairRestart r q a b) :
    ∃ payoff : State, (quittingGame r).IsUniformEquilibriumPayoff none payoff := by
  apply exists_uniformEquilibriumPayoff_of_positive_successor
  rintro x q _ hp ha hn rfl hy
  have hactive (k : Player) (hk : 0 < (q k true).toReal) : solo r k < offer r q k := by
    rw [(offer_optimal r x q hn hp k).2.2 hk]
    exact hy k
  obtain ⟨a, b, hne, hqa, hqb, hga, hgb, hout⟩ := htest q hp ha hactive
  apply exists_pair_root r a b hne _
    ((offer r q b - solo r b) / joinGap r b a) ((offer r q a - solo r a) / joinGap r a b)
    (div_pos (sub_pos.mpr (hactive b hqb)) hgb) (div_pos (sub_pos.mpr (hactive a hqa)) hga)
  · rw [div_mul_cancel₀ _ hga.ne', (offer_optimal r x q hn hp a).2.2 hqa]
  · rw [div_mul_cancel₀ _ hgb.ne', (offer_optimal r x q hn hp b).2.2 hqb]
  · intro k hka hkb
    exact (hout k hka hkb).trans (max_le
      (sub_le_sub (offer_optimal r x q hn hp k).1 le_rfl) (sub_nonneg.mpr (hy k).le))

end GameTheory.BlockWitness
