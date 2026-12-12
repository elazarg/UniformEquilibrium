import UniformEquilibrium.Quitting.Stationary.GuardedCrossedResponseStrategic
import FixedPointTheorems.brouwer

/-! # Two properly mixing players with independently oriented crossed face tests -/

noncomputable section

namespace GameTheory

open Set

variable {n : ℕ}

/-- The other players may range over their whole probability intervals. -/
def quittingProperPairBox (a b : Fin n) (lo hi : ℝ) : Set (Fin n → ℝ) :=
  Icc (fun i => if i = a ∨ i = b then lo else 0) (quittingCrossedCeiling a b hi)

/-- Each coordinate uses its mate's original Quit-minus-Wait displacement.
The nonzero row multiplier allows independent reversal of the two tests. -/
def QuittingProperPairFaces
    (reward : {S : Finset (Fin n) // S.Nonempty} → Payoff (Fin n))
    (a b : Fin n) (lo hi : ℝ) (orient : Fin n → ℝ) : Prop :=
  ∀ q ∈ quittingProperPairBox a b lo hi, ∀ i, i = a ∨ i = b →
    (q i = lo → 0 < orient i * quittingCrossedResponse reward a b q i) ∧
    (q i = hi → orient i * quittingCrossedResponse reward a b q i < 0)

/-- On the selected faces strict inward signs force an interior zero.
The other coordinates already use their original clipped maps. -/
theorem exists_quittingProperPairBox_fixed
    (reward : {S : Finset (Fin n) // S.Nonempty} → Payoff (Fin n))
    (a b : Fin n) (lo hi : ℝ) (hlo : 0 < lo) (hgap : lo < hi) (hhi : hi < 1)
    (orient : Fin n → ℝ) (hn : ∀ i, i = a ∨ i = b → orient i ≠ 0)
    (faces : QuittingProperPairFaces reward a b lo hi orient) :
    ∃ q ∈ quittingProperPairBox a b lo hi,
      (∀ i, i = a ∨ i = b → lo < q i ∧ q i < hi) ∧
      quittingDiscountedClippedMap reward 0 q = q := by
  let lower (i : Fin n) : ℝ := if i = a ∨ i = b then lo else 0
  let upper := quittingCrossedCeiling a b hi
  let field (q : Fin n → ℝ) (i : Fin n) : ℝ :=
    if i = a ∨ i = b then orient i * quittingCrossedResponse reward a b q i
    else quittingDiscountedDisplacement reward 0 q i
  let clip (q : Fin n → ℝ) (i : Fin n) := min (upper i) (max (lower i) (q i + field q i))
  let box := quittingProperPairBox a b lo hi
  have hwidth (i : Fin n) : lower i ≤ upper i := by
    simp only [lower, upper, quittingCrossedCeiling]
    split <;> linarith
  have hmap (q : Fin n → ℝ) : clip q ∈ box :=
    ⟨fun i => le_min (hwidth i) (le_max_left _ _), fun i => min_le_left _ _⟩
  have hpair : Continuous (fun q : Fin n → ℝ => ((0 : ℝ), q)) :=
    continuous_const.prodMk continuous_id
  have hd (i : Fin n) : Continuous (fun q => quittingDiscountedDisplacement reward 0 q i) := by
    let d (point : ℝ × (Fin n → ℝ)) := quittingDiscountedDisplacement reward point.1 point.2 i
    have h : Continuous d := continuous_quittingDiscountedDisplacement reward i
    change Continuous (d ∘ fun q => ((0 : ℝ), q))
    exact h.comp hpair
  have hf (i : Fin n) : Continuous (fun q => field q i) := by
    by_cases hs : i = a ∨ i = b
    · simp only [field, ite_eq_left hs, quittingCrossedResponse]
      exact continuous_const.mul (hd ((Equiv.swap a b) i))
    · simp only [field, ite_eq_right hs]
      exact hd i
  have hc : Continuous clip := continuous_pi fun i =>
    continuous_const.min (continuous_const.max ((continuous_apply i).add (hf i)))
  let f (p : box) : box := ⟨clip p.val, hmap _⟩
  obtain ⟨p, hp⟩ := brouwer_fixed_point box (convex_Icc _ _) isCompact_Icc
    ⟨_, hmap 0⟩ ⟨f, continuous_induced_rng.2 (hc.comp continuous_subtype_val)⟩
  have fixed : clip p.val = p.val := congrArg Subtype.val hp
  have core (i : Fin n) (hs : i = a ∨ i = b) :
      lo < p.val i ∧ p.val i < hi ∧ quittingCrossedResponse reward a b p.val i = 0 := by
    have hx := congrFun fixed i
    simp only [clip, upper, quittingCrossedCeiling, lower, field, ite_eq_left hs] at hx
    obtain ⟨hl, hu⟩ := faces _ p.property i hs
    have hbounds := And.intro (p.property.1 i) (p.property.2 i)
    change lower i ≤ p.val i ∧ p.val i ≤ upper i at hbounds
    simp only [lower, upper, quittingCrossedCeiling, ite_eq_left hs] at hbounds
    have hl' : lo < p.val i := by
      by_contra! h
      have he := le_antisymm h hbounds.1
      have := hl he
      grind
    have hu' : p.val i < hi := by
      by_contra! h
      have he := le_antisymm hbounds.2 h
      have := hu he
      grind
    refine ⟨hl', hu', (mul_eq_zero.mp ?_).resolve_left (hn i hs)⟩
    grind
  refine ⟨p.val, p.property, fun i hs => ⟨(core i hs).1, (core i hs).2.1⟩, ?_⟩
  funext i
  by_cases hs : i = a ∨ i = b
  · have ht : (Equiv.swap a b) i = a ∨ (Equiv.swap a b) i = b := by
      rcases hs with rfl | rfl <;> simp
    have hz := (core _ ht).2.2
    simp only [quittingCrossedResponse, Equiv.swap_apply_self] at hz
    have hb := core i hs
    simp [quittingDiscountedClippedMap, hz, max_eq_right (hlo.trans hb.1).le,
      min_eq_right (hb.2.1.trans hhi).le]
  · simpa only [clip, upper, quittingCrossedCeiling, lower, field, ite_eq_right hs,
      quittingDiscountedClippedMap] using congrFun fixed i

/-- Strict inward faces for two distinct players yield an actual stationary terminal
Nash profile and its fixed uniform-equilibrium payoff. -/
theorem exists_stationary_uniformPayoff_of_properPairFaces
    (reward : {S : Finset (Fin n) // S.Nonempty} → Payoff (Fin n))
    (a b : Fin n) (hab : a ≠ b) (lo hi : ℝ)
    (hlo : 0 < lo) (hgap : lo < hi) (hhi : hi < 1)
    (orient : Fin n → ℝ) (hn : ∀ i, i = a ∨ i = b → orient i ≠ 0)
    (faces : QuittingProperPairFaces reward a b lo hi orient) :
    ∃ root : Fin n → PMF Bool, ∃ value : Payoff (Fin n),
      (∀ i, i = a ∨ i = b → lo < hazardOfRoot root i ∧ hazardOfRoot root i < hi) ∧
      value = quittingTerminalPayoff reward (quittingStationaryProfile reward root) ∧
      (quittingGame reward).IsεAsymptoticNash
        (quittingTerminalPayoff reward) 0 (quittingStationaryProfile reward root) ∧
      (quittingGame reward).IsUniformEquilibriumPayoff none value := by
  obtain ⟨q, hq, hcore, hfixed⟩ := exists_quittingProperPairBox_fixed reward a b lo hi
    hlo hgap hhi orient hn faces
  have h0 (i : Fin n) : 0 ≤ q i := by
    have h := hq.1 i
    change (if i = a ∨ i = b then lo else 0) ≤ q i at h
    split at h <;> linarith
  have h1 (i : Fin n) : q i ≤ 1 := by
    have h := hq.2 i
    change q i ≤ (if i = a ∨ i = b then hi else 1) at h
    split at h <;> linarith
  have ha := hlo.trans (hcore a (.inl rfl)).1
  have hb := hlo.trans (hcore b (.inr rfl)).1
  have hne : q ≠ 0 := fun he => ha.ne' (congrFun he a)
  obtain ⟨root, value, hr, hmass, hactual, hbell, hends⟩ :=
    stationaryEndpointCertificate_of_nonzero_clippedMap_fixed reward q h0 h1 hne hfixed
  have hcontracts (i : Fin n) : quittingStationaryFixedOpponentsContinueMass root i < 1 := by
    by_cases h : a = i
    · subst i
      apply quittingStationaryFixedOpponentsContinueMass_lt_one_of_opponent_quit root hab.symm
      change 0 < hazardOfRoot root b
      rwa [hr]
    · apply quittingStationaryFixedOpponentsContinueMass_lt_one_of_opponent_quit root h
      change 0 < hazardOfRoot root a
      rwa [hr]
  have hsurv : quittingStationaryContinueMass root < 1 := by
    unfold quittingRootAbsorptionMass at hmass
    linarith
  exact ⟨root, value, hr.symm ▸ hcore, hactual,
    isZeroAsymptoticNash_stationary_of_fixedPoint_endpointNash_contracts
      reward root value hsurv hbell hends hcontracts,
    isUniformEquilibriumPayoff_of_stationaryEndpointCertificate_contracts
      reward root value hsurv hbell hends hcontracts⟩

end GameTheory
