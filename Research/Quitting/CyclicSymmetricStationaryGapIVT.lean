/-
Copyright (c) 2026 GameTheory contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: GameTheory contributors
-/

import UniformEquilibrium.Quitting.Stationary.RewardRowTranslation
import Research.Quitting.HostileSingletonAnchor
import FixedPointTheorems.brouwer
import Mathlib.Topology.Order.IntermediateValue
import UniformEquilibrium.Quitting.Boundary.Analytic.ChargeTangent.RegularArcLift
import UniformEquilibrium.Quitting.Root.TerminalSemanticEqualityStratum
import UniformEquilibrium.Quitting.Stationary.DiscountedAmbientDerivative
import UniformEquilibrium.Quitting.Stationary.EndpointCompiler
import UniformEquilibrium.Quitting.Stationary.GuardedCrossedResponseStrategic

/-!
# Stationary gap tests and a one-price equilibrium payoff for four players

`exists_zeroDebt_uniformPayoff_of_commonStationaryGap_signChange` turns a sign change
of the common endpoint gap on a supplied symmetric family into an exact stationary equilibrium.
`exists_stationaryUniformPayoff_of_observerGap_signChange` allows the final player's
comparison to vary while the other players are indifferent.

`oddsDenominator_sq_mul_displacement` computes the original signed comparison from rival odds.
`exists_stationaryUniformPayoff_of_coreBox_normalizedObserver` finds simultaneous core contacts
and a best response of the remaining observer by a compact convex fixed-point argument.
Its normalization permits a blank lower endpoint and a quiet observer at the upper endpoint.

`MarkedCorePair.exists_stationaryUniformPayoff_eventually_shift_corePair` applies this box
theorem to original four-player receipts. Two positive solutions of the specified singleton
matrix equations select a direction for shifting player zero's pair price on rivals one and
two. Beyond a cutoff fixed by the core, any observer row with positive singleton tangent
admits an original stationary uniform-equilibrium payoff.
`MarkedCorePair.exists_fullyProper_stationaryUniformPayoff_eventually_shift_pair` uses a
signed column of the full singleton inverse for a fully proper equilibrium along its price tail.
-/

noncomputable section

namespace GameTheory
namespace CyclicSymmetricStationaryGapIVT

open _root_.Math.Probability Math.PMFProduct Set StochasticGame

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A common continuous endpoint gap with opposite signs somewhere along an
absorbing stationary fixed-point family forces a literal exact stationary
equilibrium.  The conclusion includes the named uniform payoff and zero total
semantic debt of the executable stationary profile.

The two disjuncts in `hbracket` allow either orientation of the sign change.
No monotonicity or uniqueness is required. -/
theorem exists_zeroDebt_uniformPayoff_of_commonStationaryGap_signChange
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι)
    (root : ℝ → ι → PMF Bool) (value : ℝ → Payoff ι)
    (gap : ℝ → ℝ) (lower upper : ℝ)
    (hlowerUpper : lower ≤ upper)
    (hgapContinuous : ContinuousOn gap (Icc lower upper))
    (hbracket :
      (gap lower ≤ 0 ∧ 0 ≤ gap upper) ∨
        (gap upper ≤ 0 ∧ 0 ≤ gap lower))
    (hfixed : ∀ q ∈ Icc lower upper,
      value q = quittingRootSuccessorPayoff reward (value q) (root q))
    (hcommonGap : ∀ q ∈ Icc lower upper, ∀ who,
      quittingRootEndpointDifference reward (value q) (root q) who = gap q)
    (habsorbs : ∀ q ∈ Icc lower upper,
      quittingStationaryContinueMass (root q) < 1)
    (hcontracts : ∀ q ∈ Icc lower upper, ∀ who,
      quittingStationaryFixedOpponentsContinueMass (root q) who < 1) :
    ∃ q ∈ Icc lower upper,
      gap q = 0 ∧
        (quittingGame reward).IsεAsymptoticNash
          (quittingTerminalPayoff reward) 0
          (quittingStationaryProfile reward (root q)) ∧
        (quittingGame reward).IsUniformEquilibriumPayoff none (value q) ∧
        quittingTerminalSemanticDebtSum
          (quittingTerminalSemanticPair reward
            (quittingStationaryProfile reward (root q))) = 0 := by
  have hzero : ∃ q ∈ Icc lower upper, gap q = 0 := by
    rcases hbracket with hforward | hreverse
    · have htarget : (0 : ℝ) ∈ Icc (gap lower) (gap upper) := hforward
      exact intermediate_value_Icc hlowerUpper hgapContinuous htarget
    · have hnegativeContinuous : ContinuousOn (fun q ↦ -gap q)
          (Icc lower upper) := hgapContinuous.neg
      have htarget : (0 : ℝ) ∈
          Icc (-gap lower) (-gap upper) := by
        constructor <;> linarith
      obtain ⟨q, hq, hqzero⟩ :=
        intermediate_value_Icc hlowerUpper hnegativeContinuous htarget
      exact ⟨q, hq, by linarith⟩
  obtain ⟨q, hq, hqzero⟩ := hzero
  have hendpoint :
      IsεQuittingRootEndpointNash reward (value q) 0 (root q) := by
    intro who
    rw [hcommonGap q hq who, hqzero]
    constructor <;> norm_num
  have hnash : (quittingGame reward).IsεAsymptoticNash
      (quittingTerminalPayoff reward) 0
      (quittingStationaryProfile reward (root q)) :=
    isZeroAsymptoticNash_stationary_of_fixedPoint_endpointNash_contracts
      reward (root q) (value q) (habsorbs q hq) (hfixed q hq)
        hendpoint (hcontracts q hq)
  have huniform :
      (quittingGame reward).IsUniformEquilibriumPayoff none (value q) :=
    isUniformEquilibriumPayoff_of_stationaryEndpointCertificate_contracts
      reward (root q) (value q) (habsorbs q hq) (hfixed q hq)
        hendpoint (hcontracts q hq)
  let profile := quittingStationaryProfile reward (root q)
  have hdebtZero : ∀ who,
      quittingTerminalSemanticDebt
        (quittingTerminalSemanticPair reward profile) who = 0 := by
    intro who
    have hnonneg : 0 ≤ quittingTerminalDeviationDebt reward profile who :=
      quittingTerminalDeviationDebt_nonneg reward profile who
    have hnonpos : quittingTerminalDeviationDebt reward profile who ≤ 0 := by
      let values : Set ℝ := Set.range fun deviation :
          (quittingGame reward).BehaviorStrategy who ↦
        quittingTerminalPayoff reward
          (Function.update profile who deviation) who
      have hvalues : values.Nonempty := by
        exact ⟨quittingTerminalPayoff reward
          (Function.update profile who (profile who)) who, profile who, rfl⟩
      have hcap : quittingContinuationBestResponseValue reward profile who ≤
          quittingTerminalPayoff reward profile who := by
        unfold quittingContinuationBestResponseValue
        apply csSup_le hvalues
        rintro _ ⟨deviation, rfl⟩
        simpa [profile] using hnash who deviation
      unfold quittingTerminalDeviationDebt
      linarith
    have hliteral : quittingTerminalDeviationDebt reward profile who = 0 :=
      le_antisymm hnonpos hnonneg
    simpa [quittingTerminalSemanticDebt, quittingTerminalSemanticPair,
      quittingTerminalDeviationDebt] using hliteral
  refine ⟨q, hq, hqzero, hnash, huniform, ?_⟩
  unfold quittingTerminalSemanticDebtSum
  exact Finset.sum_eq_zero fun who _ ↦ hdebtZero who

private theorem stationaryPayoff_of_active_fixed
    {n : ℕ} (reward : {S : Finset (Fin n) // S.Nonempty} → Payoff (Fin n))
    (player : Fin n) (q : Fin n → ℝ) (hbox : ∀ i, q i ∈ Icc (0 : ℝ) 1)
    (hactive : ∀ i, ∃ j ≠ i, 0 < q j)
    (hfixed : quittingDiscountedClippedMap reward 0 q = q) :
    ∃ root : Fin n → PMF Bool, hazardOfRoot root = q ∧
      (quittingGame reward).IsεAsymptoticNash (quittingTerminalPayoff reward) 0
        (quittingStationaryProfile reward root) ∧
      (quittingGame reward).IsUniformEquilibriumPayoff none
        (quittingTerminalPayoff reward (quittingStationaryProfile reward root)) := by
  obtain ⟨j, _, hj⟩ := hactive player
  have hn : q ≠ 0 := fun he => hj.ne' (congrFun he j)
  obtain ⟨root, value, hr, hm, rfl, hb, he⟩ :=
    stationaryEndpointCertificate_of_nonzero_clippedMap_fixed reward (q)
      (fun i => (hbox i).1) (fun i => (hbox i).2) hn hfixed
  have hc (i : Fin n) : quittingStationaryFixedOpponentsContinueMass root i < 1 := by
    obtain ⟨k, hki, hk⟩ := hactive i
    apply quittingStationaryFixedOpponentsContinueMass_lt_one_of_opponent_quit root hki
    change 0 < hazardOfRoot root k
    rwa [hr]
  have hs : quittingStationaryContinueMass root < 1 := by
    unfold quittingRootAbsorptionMass at hm
    linarith
  exact ⟨root, hr,
    isZeroAsymptoticNash_stationary_of_fixedPoint_endpointNash_contracts
      reward root _ hs hb he hc,
    isUniformEquilibriumPayoff_of_stationaryEndpointCertificate_contracts
      reward root _ hs hb he hc⟩

/-- A bracketed observer gap on a curve of core contacts produces the original stationary
payoff at an interior parameter. A normalized gap may extend to blank endpoints:
only its interior zeros have to be zeros of the observer's actual displacement. -/
theorem exists_stationaryUniformPayoff_of_observerGap_signChange
    {n : ℕ} (reward : {S : Finset (Fin n) // S.Nonempty} → Payoff (Fin n))
    (observer : Fin n) (hazard : ℝ → Fin n → ℝ) (gap : ℝ → ℝ) (lo hi : ℝ)
    (horder : lo ≤ hi) (hcont : ContinuousOn gap (Icc lo hi))
    (hbracket : (gap lo < 0 ∧ 0 < gap hi) ∨ (gap hi < 0 ∧ 0 < gap lo))
    (hbox : ∀ t ∈ Ioo lo hi, ∀ i, hazard t i ∈ Icc (0 : ℝ) 1)
    (hactive : ∀ t ∈ Ioo lo hi, ∀ i, ∃ j ≠ i, 0 < hazard t j)
    (hcore : ∀ t ∈ Ioo lo hi, ∀ i ≠ observer,
      quittingDiscountedDisplacement reward 0 (hazard t) i = 0)
    (hobserver : ∀ t ∈ Ioo lo hi, gap t = 0 →
      quittingDiscountedDisplacement reward 0 (hazard t) observer = 0) :
    ∃ t ∈ Ioo lo hi, ∃ root : Fin n → PMF Bool,
      hazardOfRoot root = hazard t ∧ gap t = 0 ∧
      (quittingGame reward).IsεAsymptoticNash (quittingTerminalPayoff reward) 0
        (quittingStationaryProfile reward root) ∧
      (quittingGame reward).IsUniformEquilibriumPayoff none
        (quittingTerminalPayoff reward (quittingStationaryProfile reward root)) := by
  have hz : (0 : ℝ) ∈ gap '' Ioo lo hi :=
    hbracket.elim (fun h => intermediate_value_Ioo horder hcont h)
      (fun h => intermediate_value_Ioo' horder hcont h)
  obtain ⟨t, ht, hzero⟩ := hz
  have hfixed : quittingDiscountedClippedMap reward 0 (hazard t) = hazard t := by
    funext i
    have hd : quittingDiscountedDisplacement reward 0 (hazard t) i = 0 := by
      by_cases h : i = observer
      · exact h ▸ hobserver t ht hzero
      · exact hcore t ht i h
    simp [quittingDiscountedClippedMap, hd, (hbox t ht i).1, (hbox t ht i).2]
  obtain ⟨root, hr, hnash, hpay⟩ := stationaryPayoff_of_active_fixed reward observer
    (hazard t) (hbox t ht) (hactive t ht) hfixed
  exact ⟨t, ht, root, hr, hzero, hnash, hpay⟩

/-- The signed stationary displacement times the square of the rivals' odds denominator.
The three sums on the right are the nonempty rival weight, joining gain, and passive
receipt above the player's own singleton. Zero odds are allowed. -/
theorem oddsDenominator_sq_mul_displacement
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι)
    (u : ι → ℝ) (hu : ∀ j, 0 ≤ u j) (i : ι) :
    let rivals := Finset.univ.erase i
    let coalitions := rivals.powerset.erase ∅
    let w := fun S : Finset ι => ∏ j ∈ S, u j
    let r := weightOfReward reward
    (∏ j ∈ rivals, (1 + u j)) ^ 2 *
        quittingDiscountedDisplacement reward 0 (fun j => u j / (1 + u j)) i =
      (∑ S ∈ coalitions, w S) *
        (∑ S ∈ coalitions, w S * (r (insert i S) i - r S i)) -
          ∑ S ∈ coalitions, w S * (r S i - r {i} i) := by
  classical
  let R := Finset.univ.erase i
  let C := R.powerset.erase ∅
  let w (S : Finset ι) := ∏ j ∈ S, u j
  let z (S : Finset ι) := ∏ j ∈ S, (1 + u j)
  let r := weightOfReward reward
  let p (j : ι) := u j / (1 + u j)
  have hz (S : Finset ι) : 0 < z S :=
    Finset.prod_pos fun j _ => by linarith [hu j]
  have hc (j : ι) : 1 - p j = (1 + u j)⁻¹ := by
    dsimp [p]
    field_simp [show 1 + u j ≠ 0 by linarith [hu j]]
    ring
  have hm (S : Finset ι) (h : S ⊆ R) :
      (∏ j ∈ S, p j) * (∏ j ∈ R \ S, (1 - p j)) = w S / z R := by
    simp only [hc, p, Finset.prod_div_distrib, Finset.prod_inv_distrib]
    have hs : z (R \ S) * z S = z R := Finset.prod_sdiff h
    change w S / z S * (z (R \ S))⁻¹ = w S / z R
    rw [← hs]
    ring
  have scale (f : Finset ι → ℝ) (F : Finset (Finset ι)) (hF : F ⊆ R.powerset) :
      (∑ S ∈ F, (∏ j ∈ S, p j) * (∏ j ∈ R \ S, (1 - p j)) * f S) =
        (∑ S ∈ F, w S * f S) / z R := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun S hS => by
      rw [hm S (Finset.mem_powerset.mp (hF hS))]
      ring
  have hzsum : 1 + (∑ S ∈ C, w S) = z R := by
    simp [C, w, z, Finset.prod_one_add]
  have hsplit : r {i} i + (∑ S ∈ C, w S * r (insert i S) i) =
      ∑ S ∈ R.powerset, w S * r (insert i S) i := by
    simp [C, w]
  have hs : sigmaValue r p i =
      (r {i} i + ∑ S ∈ C, w S * r (insert i S) i) / z R := by
    rw [hsplit]
    exact scale _ _ (Finset.Subset.refl _)
  have hp : excludedValue r p i = (∑ S ∈ C, w S * r S i) / z R :=
    scale _ _ (Finset.erase_subset _ _)
  have hblank : continueMassExcl p i = (z R)⁻¹ := by
    simp [continueMassExcl, hc, z, R, Finset.prod_inv_distrib]
  change z R ^ 2 * ((1 - (1 - 0) * continueMassExcl p i) * sigmaValue r p i -
    excludedValue r p i) = (∑ S ∈ C, w S) * (∑ S ∈ C, w S * (r (insert i S) i - r S i)) -
      ∑ S ∈ C, w S * (r S i - r {i} i)
  rw [hblank, hs, hp]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sub_zero, one_mul]
  field_simp [(hz R).ne']
  rw [← hzsum]
  ring

open Filter QuittingLCPClassification
open scoped Topology

private theorem exists_negative_displacement_of_blank_tangent
    {n : ℕ} (reward : {S : Finset (Fin n) // S.Nonempty} → Payoff (Fin n))
    (o : Fin n) (q : ℝ → Fin n → ℝ) (v : Fin n → ℝ) (hblank : q 0 = 0)
    (htan : HasDerivWithinAt q v (Ioi 0) 0)
    (hgain : 0 < ∑ i, v i * quittingSingletonMatrix reward o i) :
    ∃ a ∈ Ioo (0 : ℝ) 1, quittingDiscountedDisplacement reward 0 (q a) o < 0 := by
  let d (t : ℝ) := quittingDiscountedDisplacement reward 0 (q t) o
  have hd0 : d 0 = 0 := by simp [d, hblank, quittingDiscountedDisplacement_zero]
  have hpath := (hasDerivWithinAt_const 0 (Ioi (0 : ℝ)) (0 : ℝ)).prodMk htan
  have deriv := (hasFDerivAt_quittingDiscountedDisplacement_zero reward o
    ).comp_hasDerivWithinAt_of_eq 0 hpath (by rw [hblank]; rfl)
  have hd : HasDerivWithinAt d (-(∑ i, v i * quittingSingletonMatrix reward o i)) (Ioi 0) 0 := by
    simpa [d, Function.comp_def, quittingDiscountedSingletonLinearization_apply] using deriv
  have slopeNeg := (hasDerivWithinAt_iff_tendsto_slope' (by simp) |>.mp hd).eventually_lt_const
    (show -(∑ i, v i * quittingSingletonMatrix reward o i) < 0 by linarith)
  have hex : ∃ a ∈ Ioo (0 : ℝ) 1, d a < 0 := by
    have ev : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioo (0 : ℝ) 1 ∧ d a < 0 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one),
        slopeNeg] with a ha hb hs
      change 0 < a at ha
      change a < 1 at hb
      rw [slope_def_field, hd0, sub_zero, sub_zero] at hs
      exact ⟨⟨ha, hb⟩, by by_contra! hh; exact (not_lt_of_ge (div_nonneg hh ha.le)) hs⟩
    exact ev.exists
  exact hex

/-- A core-contact curve from blank to a quiet observer pays on the original table
if its initial tangent gives that observer a positive singleton receipt. All higher
observer entries are unrestricted. At a negative terminal wait comparison an interior
contact pays; otherwise the terminal product itself pays. -/
theorem exists_stationaryUniformPayoff_of_blankTangent_quietObserver
    {n : ℕ} (reward : {S : Finset (Fin n) // S.Nonempty} → Payoff (Fin n))
    (o : Fin n) (q : ℝ → Fin n → ℝ) (v : Fin n → ℝ)
    (hcont : ContinuousOn q (Icc 0 1)) (hblank : q 0 = 0)
    (htan : HasDerivWithinAt q v (Ioi 0) 0)
    (hgain : 0 < ∑ i, v i * quittingSingletonMatrix reward o i)
    (hquiet : q 1 o = 0)
    (hbox : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ i, q t i ∈ Icc (0 : ℝ) 1)
    (hactive : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ i, ∃ j ≠ i, 0 < q t j)
    (hcore : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ i ≠ o,
      quittingDiscountedDisplacement reward 0 (q t) i = 0) :
    ∃ t ∈ Ioc (0 : ℝ) 1, ∃ root : Fin n → PMF Bool, hazardOfRoot root = q t ∧
      (quittingGame reward).IsεAsymptoticNash (quittingTerminalPayoff reward) 0
        (quittingStationaryProfile reward root) ∧
      (quittingGame reward).IsUniformEquilibriumPayoff none
        (quittingTerminalPayoff reward (quittingStationaryProfile reward root)) := by
  let d (t : ℝ) := quittingDiscountedDisplacement reward 0 (q t) o
  have h1 : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  by_cases hend : d 1 ≤ 0
  · have hf : quittingDiscountedClippedMap reward 0 (q 1) = q 1 := by
      funext i
      by_cases hi : i = o
      · subst i
        simpa [quittingDiscountedClippedMap, hquiet, d] using
          (show min (1 : ℝ) (max 0 (d 1)) = 0 by simp [hend])
      · simp [quittingDiscountedClippedMap, hcore 1 h1 i hi,
          (hbox 1 h1 i).1, (hbox 1 h1 i).2]
    exact ⟨1, h1, stationaryPayoff_of_active_fixed reward o _ (hbox 1 h1) (hactive 1 h1) hf⟩
  obtain ⟨a, ha, hneg⟩ :=
    exists_negative_displacement_of_blank_tangent reward o q v hblank htan hgain
  have dc : ContinuousOn d (Icc a 1) := by
    have hh := (differentiable_quittingDiscountedDisplacement reward o).continuous
    apply hh.comp_continuousOn (f := fun t : ℝ => ((0 : ℝ), q t))
    exact continuousOn_const.prodMk
      (hcont.mono (Icc_subset_Icc_left ha.1.le))
  have sub : Ioo a 1 ⊆ Ioc (0 : ℝ) 1 := fun t ht => ⟨ha.1.trans ht.1, ht.2.le⟩
  obtain ⟨t, ht, root, hr, _, hnash, hpay⟩ :=
    exists_stationaryUniformPayoff_of_observerGap_signChange reward o q d a 1 ha.2.le dc
      (Or.inl ⟨hneg, lt_of_not_ge hend⟩) (fun t ht => hbox t (sub ht))
      (fun t ht => hactive t (sub ht)) (fun t ht => hcore t (sub ht)) (fun _ _ h => h)
  exact ⟨t, sub ht, root, hr, hnash, hpay⟩

/-- A continuous core correction inside a box suffices in place of a selected curve
of exact roots. Its fixed points must solve the core contacts. The observer's wait
comparison need only be strict at core fixed points on the lower face; the upper
face corresponds to actual waiting by that player. -/
theorem exists_stationaryUniformPayoff_of_coreBox_normalizedObserver
    {n k : ℕ} (reward : {S : Finset (Fin n) // S.Nonempty} → Payoff (Fin n))
    (o : Fin n) (box : Set (Fin k → ℝ)) (hne : box.Nonempty)
    (hconv : Convex ℝ box) (hcompact : IsCompact box)
    (q : ℝ × (Fin k → ℝ) → Fin n → ℝ) (core : ℝ × (Fin k → ℝ) → Fin k → ℝ)
    (hc : ContinuousOn core (Icc (0 : ℝ) 1 ×ˢ box))
    (hin : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ box, core z ∈ box)
    (hprob : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ box, ∀ i, q z i ∈ Icc (0 : ℝ) 1)
    (hactive : ∀ z ∈ Ioc (0 : ℝ) 1 ×ˢ box, ∀ i, ∃ j ≠ i, 0 < q z j)
    (hcontact : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ box, core z = z.2 → ∀ i ≠ o,
      quittingDiscountedDisplacement reward 0 (q z) i = 0)
    (d : ℝ × (Fin k → ℝ) → ℝ) (hd : ContinuousOn d (Icc (0 : ℝ) 1 ×ˢ box))
    (hscale : ∀ z ∈ Ioc (0 : ℝ) 1 ×ˢ box, ∃ t > 0,
      quittingDiscountedDisplacement reward 0 (q z) o = t * d z)
    (hlower : ∀ w ∈ box, core (0, w) = w → d (0, w) < 0)
    (hupper : ∀ w ∈ box, q (1, w) o = 0) :
    ∃ z ∈ Ioc (0 : ℝ) 1 ×ˢ box, core z = z.2 ∧ ∃ root : Fin n → PMF Bool,
      hazardOfRoot root = q z ∧
      (quittingGame reward).IsεAsymptoticNash (quittingTerminalPayoff reward) 0
        (quittingStationaryProfile reward root) ∧
      (quittingGame reward).IsUniformEquilibriumPayoff none
        (quittingTerminalPayoff reward (quittingStationaryProfile reward root)) := by
  let B := Icc (0 : ℝ) 1 ×ˢ box
  let f (z : ℝ × (Fin k → ℝ)) := (min 1 (max 0 (z.1 - d z)), core z)
  have hf : ContinuousOn f B :=
    (continuousOn_const.inf (continuousOn_const.sup (continuous_fst.continuousOn.sub hd))).prodMk hc
  have hm : MapsTo f B B := fun z hz =>
    ⟨⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩, hin z hz⟩
  obtain ⟨z, heq⟩ := brouwer_fixed_point B ((convex_Icc 0 1).prod hconv)
    (isCompact_Icc.prod hcompact) (nonempty_Icc.mpr zero_le_one |>.prod hne)
    ⟨fun z => ⟨f z, hm z.property⟩,
      continuous_induced_rng.2 (continuousOn_iff_continuous_domRestrict.mp hf)⟩
  obtain ⟨⟨t, w⟩, hz⟩ := z
  have he := congrArg Subtype.val heq
  have hec : core (t, w) = w := congrArg Prod.snd he
  have het : min 1 (max 0 (t - d (t, w))) = t := congrArg Prod.fst he
  have ht : t ∈ Icc (0 : ℝ) 1 := hz.1
  have hw : w ∈ box := hz.2
  have htpos : 0 < t := by
    by_contra! h
    obtain rfl : t = 0 := le_antisymm h ht.1
    have hneg : d (0, w) < 0 := hlower _ hw hec
    grind
  have hio : (t, w) ∈ Ioc (0 : ℝ) 1 ×ˢ box := ⟨⟨htpos, ht.2⟩, hw⟩
  refine ⟨(t, w), hio, hec, stationaryPayoff_of_active_fixed reward o _ (hprob _ hz)
    (hactive _ hio) ?_⟩
  obtain ⟨rate, hrate, hD⟩ := hscale (t, w) hio
  funext i
  by_cases hi : i = o
  · subst i
    by_cases hb : t = 1
    · subst t
      have hlo : d (1, w) ≤ 0 := by grind
      simp [quittingDiscountedClippedMap, hupper w hw, hD, mul_nonpos_of_nonneg_of_nonpos hrate.le hlo]
    · have hzero : d (t, w) = 0 := by grind
      simp [quittingDiscountedClippedMap, hD, hzero, (hprob _ hz o).1, (hprob _ hz o).2]
  · simp [quittingDiscountedClippedMap, hcontact _ hz hec i hi,
      (hprob _ hz i).1, (hprob _ hz i).2]

/-- The unnormalized version uses the actual observer displacement on both faces. -/
theorem exists_stationaryUniformPayoff_of_coreBox_quietObserver
    {n k : ℕ} (reward : {S : Finset (Fin n) // S.Nonempty} → Payoff (Fin n))
    (o : Fin n) (box : Set (Fin k → ℝ)) (hne : box.Nonempty)
    (hconv : Convex ℝ box) (hcompact : IsCompact box)
    (q : ℝ × (Fin k → ℝ) → Fin n → ℝ) (core : ℝ × (Fin k → ℝ) → Fin k → ℝ)
    (hq : ContinuousOn q (Icc (0 : ℝ) 1 ×ˢ box))
    (hc : ContinuousOn core (Icc (0 : ℝ) 1 ×ˢ box))
    (hin : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ box, core z ∈ box)
    (hprob : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ box, ∀ i, q z i ∈ Icc (0 : ℝ) 1)
    (hactive : ∀ z ∈ Ioc (0 : ℝ) 1 ×ˢ box, ∀ i, ∃ j ≠ i, 0 < q z j)
    (hcontact : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ box, core z = z.2 → ∀ i ≠ o,
      quittingDiscountedDisplacement reward 0 (q z) i = 0)
    (hlower : ∀ w ∈ box, core (0, w) = w →
      quittingDiscountedDisplacement reward 0 (q (0, w)) o < 0)
    (hupper : ∀ w ∈ box, q (1, w) o = 0) :
    ∃ z ∈ Ioc (0 : ℝ) 1 ×ˢ box, core z = z.2 ∧ ∃ root : Fin n → PMF Bool,
      hazardOfRoot root = q z ∧
      (quittingGame reward).IsεAsymptoticNash (quittingTerminalPayoff reward) 0
        (quittingStationaryProfile reward root) ∧
      (quittingGame reward).IsUniformEquilibriumPayoff none
        (quittingTerminalPayoff reward (quittingStationaryProfile reward root)) := by
  let B := Icc (0 : ℝ) 1 ×ˢ box
  let d (z : ℝ × (Fin k → ℝ)) := quittingDiscountedDisplacement reward 0 (q z) o
  have hd : ContinuousOn d B := by
    apply (differentiable_quittingDiscountedDisplacement reward o).continuous.comp_continuousOn
      (f := fun z => ((0 : ℝ), q z))
    exact continuousOn_const.prodMk hq
  exact exists_stationaryUniformPayoff_of_coreBox_normalizedObserver reward o box hne hconv hcompact
    q core hc hin hprob hactive hcontact d hd (fun z _ => ⟨1, zero_lt_one, (one_mul (d z)).symm⟩)
    hlower hupper

/-- Change a passive price and its matching participating price by the same amount.
Membership is tested after deleting the recipient, so every joining increment is preserved
when the marked rival set is nonempty and excludes the recipient. -/
def shiftRivalPrice (r : {S : Finset ι // S.Nonempty} → Payoff ι)
    (i : ι) (T : Finset ι) (K : ℝ) (S : {S : Finset ι // S.Nonempty}) (h : ι) : ℝ :=
  r S h + if h = i ∧ S.val.erase i = T then K else 0

/-- Exact effect of a marked original passive price on zero-discount displacement. -/
theorem displacement_shiftRivalPrice
    (r : {S : Finset ι // S.Nonempty} → Payoff ι)
    (i : ι) (T : Finset ι) (hT : T.Nonempty) (hi : i ∉ T) (K : ℝ) (q : ι → ℝ) :
    quittingDiscountedDisplacement (shiftRivalPrice r i T K) 0 q i =
      quittingDiscountedDisplacement r 0 q i - K * continueMassExcl q i *
        ((∏ j ∈ T, q j) * ∏ j ∈ Finset.univ.erase i \ T, (1 - q j)) := by
  classical
  let R := Finset.univ.erase i
  let w (S : Finset ι) := (∏ j ∈ S, q j) * ∏ j ∈ R \ S, (1 - q j)
  have hmem : T ∈ R.powerset := Finset.mem_powerset.mpr fun a ha =>
    Finset.mem_erase.mpr ⟨fun eq => hi (eq ▸ ha), Finset.mem_univ _⟩
  have hadd (S : Finset ι) (hS : S ∈ R.powerset) :
      weightOfReward (shiftRivalPrice r i T K) (insert i S) i =
        weightOfReward r (insert i S) i + if S = T then K else 0 := by
    have hs : i ∉ S := fun hin =>
      (Finset.mem_erase.mp (Finset.mem_powerset.mp hS hin)).1 rfl
    simp [weightOfReward, shiftRivalPrice, hs]
  have hpass (S : Finset ι) (hS : S ∈ R.powerset.erase ∅) :
      weightOfReward (shiftRivalPrice r i T K) S i =
        weightOfReward r S i + if S = T then K else 0 := by
    obtain ⟨ne, sub⟩ := Finset.mem_erase.mp hS
    have hs : i ∉ S := fun hin =>
      (Finset.mem_erase.mp (Finset.mem_powerset.mp sub hin)).1 rfl
    simp [weightOfReward, shiftRivalPrice, Finset.nonempty_iff_ne_empty.mpr ne, hs]
  have expand (I : Finset (Finset ι)) (hm : T ∈ I) (f g : Finset ι → ℝ)
      (he : ∀ S ∈ I, f S = g S + if S = T then K else 0) :
      ∑ S ∈ I, w S * f S = (∑ S ∈ I, w S * g S) + w T * K := by
    calc
      _ = ∑ S ∈ I, (w S * g S + if S = T then w T * K else 0) := by
        apply Finset.sum_congr rfl
        intro S hS
        rw [he S hS]
        by_cases eq : S = T <;> simp [eq, mul_add]
      _ = _ := by simp [Finset.sum_add_distrib, hm]
  have hs : sigmaValue (weightOfReward (shiftRivalPrice r i T K)) q i =
      sigmaValue (weightOfReward r) q i + w T * K := expand _ hmem _ _ hadd
  have hp : excludedValue (weightOfReward (shiftRivalPrice r i T K)) q i =
      excludedValue (weightOfReward r) q i + w T * K :=
    expand _ (Finset.mem_erase.mpr ⟨hT.ne_empty, hmem⟩) _ _ hpass
  unfold quittingDiscountedDisplacement
  rw [hs, hp]
  change _ = _ - K * continueMassExcl q i * w T
  ring

/-- After removing the exact marked pair term, the normalized displacement differs
from its singleton linearization by at most a constant times the scale. The constant
uses only the unshifted reward table, even for unbounded changes of the marked price. -/
theorem abs_normalized_pairPrice_remainder_le
    (r : {S : Finset ι // S.Nonempty} → Payoff ι)
    (i n p : ι) (hin : i ≠ n) (hip : i ≠ p) (hnp : n ≠ p)
    (K t : ℝ) (ht : 0 < t) (b : ι → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hprob : ∀ j, t * b j ≤ 1) :
    let q := fun j => t * b j
    let T : Finset ι := {n, p}
    |quittingDiscountedDisplacement (shiftRivalPrice r i T K) 0 q i / t +
      (∑ j, b j * quittingSingletonMatrix r i j) +
        K * t * b n * b p * continueMassExcl q i *
          (∏ j ∈ Finset.univ.erase i \ T, (1 - q j))| ≤
      4 * quittingRewardBound r * t * (∑ j, b j) ^ 2 := by
  let q (j : ι) := t * b j
  let T : Finset ι := {n, p}
  have hd := displacement_shiftRivalPrice r i T (Finset.insert_nonempty _ _)
    (by simp [T, hin, hip]) K q
  have raw := abs_quittingDiscountedSingletonRemainder_le r (discount := 0) le_rfl
    (abs_reward_le_quittingRewardBound r) q (fun j => mul_nonneg ht.le (hb j)) hprob i
  have prodT : (∏ j ∈ T, q j) = t ^ 2 * b n * b p := by
    simp [T, q, hnp]
    ring
  have scaled : (∑ j, q j * quittingSingletonMatrix r i j) =
      t * ∑ j, b j * quittingSingletonMatrix r i j := by
    simp [q, Finset.mul_sum, mul_assoc]
  change |quittingDiscountedDisplacement (shiftRivalPrice r i T K) 0 q i / t +
    (∑ j, b j * quittingSingletonMatrix r i j) + _| ≤ _
  rw [hd, prodT]
  rw [quittingDiscountedSingletonRemainder, zero_mul, sub_zero, scaled,
    zero_add, show (∑ j, q j) = t * ∑ j, b j by simp [q, Finset.mul_sum]] at raw
  calc
    _ = |quittingDiscountedDisplacement r 0 q i +
        t * ∑ j, b j * quittingSingletonMatrix r i j| / t := by
      rw [← abs_of_pos ht, ← abs_div, abs_of_pos ht]
      congr 1
      field_simp
      ring
    _ ≤ _ := (div_le_iff₀ ht).mpr (by nlinarith only [raw])

/-- Uniform first-order estimate in the joint chart of the marked price and the
stationary hazards. With positive scale `t` the original price change is `c / t`.
The error tends to zero uniformly for bounded shapes and bounded normalized prices. -/
theorem abs_normalized_pairPrice_sub_affine_le
    (r : {S : Finset ι // S.Nonempty} → Payoff ι)
    (i n p : ι) (hin : i ≠ n) (hip : i ≠ p) (hnp : n ≠ p)
    (c t : ℝ) (ht : 0 < t) (b : ι → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hprob : ∀ j, t * b j ≤ 1) :
    let q := fun j => t * b j
    |quittingDiscountedDisplacement (shiftRivalPrice r i {n, p} (c / t)) 0 q i / t +
      (∑ j, b j * quittingSingletonMatrix r i j) + c * b n * b p| ≤
      t * (4 * quittingRewardBound r * (∑ j, b j) ^ 2 +
        2 * |c| * b n * b p * ∑ j, b j) := by
  let q (j : ι) := t * b j
  let s (T : Finset ι) := ∏ j ∈ T, (1 - q j)
  let R := Finset.univ.erase i
  let T := R \ {n, p}
  have q0 (j : ι) : 0 ≤ q j := mul_nonneg ht.le (hb j)
  have s0 (U : Finset ι) : 0 ≤ s U := Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hprob j)
  have s1 (U : Finset ι) : s U ≤ 1 := Finset.prod_le_one₀
    (fun j _ => sub_nonneg.mpr (hprob j)) (fun j _ => sub_le_self _ (q0 j))
  have loss (U : Finset ι) : 1 - s U ≤ t * ∑ j, b j := calc
    _ ≤ ∑ j ∈ U, q j := Math.one_sub_prod_one_sub_le_sum q U
      (fun j _ => q0 j) (fun j _ => hprob j)
    _ ≤ ∑ j, q j := Finset.sum_le_univ_sum_of_nonneg q0
    _ = _ := by simp [q, Finset.mul_sum]
  have sloss : 1 - s R * s T ≤ 2 * t * ∑ j, b j := by
    nlinarith only [loss R, loss T, mul_nonneg (sub_nonneg.mpr (s1 R)) (sub_nonneg.mpr (s1 T))]
  have sn : 0 ≤ 1 - s R * s T := by
    nlinarith only [s1 R, s0 T, s1 T, mul_nonneg (sub_nonneg.mpr (s1 R)) (s0 T)]
  let D := quittingDiscountedDisplacement (shiftRivalPrice r i {n, p} (c / t)) 0 q i / t +
    ∑ j, b j * quittingSingletonMatrix r i j
  have base := abs_normalized_pairPrice_remainder_le r i n p hin hip hnp (c / t) t ht b hb hprob
  change |D + c / t * t * b n * b p * s R * s T| ≤ _ at base
  rw [div_mul_cancel₀ c ht.ne'] at base
  change |D + c * b n * b p| ≤ _
  calc
    _ = |(D + c * b n * b p * s R * s T) + c * b n * b p * (1 - s R * s T)| := by ring_nf
    _ ≤ _ := abs_add_le ..
    _ ≤ 4 * quittingRewardBound r * t * (∑ j, b j) ^ 2 +
        |c| * b n * b p * (2 * t * ∑ j, b j) := by
      have hab : 0 ≤ |c| * b n * b p := mul_nonneg (mul_nonneg (abs_nonneg _) (hb n)) (hb p)
      rw [abs_mul, abs_of_nonneg sn, abs_mul, abs_of_nonneg (hb p), abs_mul, abs_of_nonneg (hb n)]
      exact add_le_add base (mul_le_mul_of_nonneg_left sloss hab)
    _ = _ := by ring

/-- On a compact parameter box, a jointly continuous extension with invertible affine
limit makes the preconditioned correction uniformly interior for large original scales.
The displacement error need only be controlled in value, with no derivative estimates. -/
theorem eventually_coreCorrection_interior_of_affineLimit
    {k : ℕ} {Y : Type*} [TopologicalSpace Y] (K : Set Y) (hK : IsCompact K)
    (shape : Y → Fin k → ℝ) (hs : Continuous shape)
    (A : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ)) (F : ℝ × Y → Fin k → ℝ)
    (hF : ∀ z ∈ K, ContinuousAt F (0, z))
    (hlim : ∀ z ∈ K, F (0, z) = A (shape z))
    (radius : ℝ) (hr : 0 < radius) :
    ∀ᶠ M : ℝ in atTop, ∀ z ∈ K, ‖shape z - A.symm (F (M⁻¹, z))‖ < radius := by
  suffices near : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ z ∈ K, ‖shape z - A.symm (F (e, z))‖ < radius by
    exact tendsto_inv_atTop_zero.eventually near
  apply hK.eventually_forall_of_forall_eventually
  intro z hz
  have h := ((hs.comp continuous_snd).continuousAt (x := ((0 : ℝ), z))).sub
    (A.symm.continuousAt.comp (hF z hz))
  apply h.norm.eventually_lt_const
  simpa [hlim z hz] using hr

/-- The stationary displacement divided by the common hazard scale, with its
polynomial value on the all-Continue boundary. -/
def radialDisplacement (r : {S : Finset ι // S.Nonempty} → Payoff ι)
    (t : ℝ) (b : ι → ℝ) (i : ι) : ℝ :=
  ∑ S ∈ (Finset.univ.erase i).powerset.erase ∅, quittingBlowupOpponentCoalitionSlope t b i S *
    (sigmaValue (weightOfReward r) (fun j => t * b j) i - weightOfReward r S i)

theorem continuous_radialDisplacement (r : {S : Finset ι // S.Nonempty} → Payoff ι) (i : ι) :
    Continuous fun z : ℝ × (ι → ℝ) => radialDisplacement r z.1 z.2 i := by
  unfold radialDisplacement quittingBlowupOpponentCoalitionSlope sigmaValue
  fun_prop

theorem mul_radialDisplacement (r : {S : Finset ι // S.Nonempty} → Payoff ι)
    (t : ℝ) (b : ι → ℝ) (i : ι) :
    t * radialDisplacement r t b i =
      quittingDiscountedDisplacement r 0 (fun j => t * b j) i := by
  let q (j : ι) := t * b j
  let R := Finset.univ.erase i
  let w (S : Finset ι) := (∏ j ∈ S, q j) * ∏ j ∈ R \ S, (1 - q j)
  have total : ∑ S ∈ R.powerset, w S = 1 := by
    calc
      _ = ∏ j ∈ R, (q j + (1 - q j)) := (Finset.prod_add q (fun j => 1 - q j) R).symm
      _ = 1 := by simp
  have nonempty : ∑ S ∈ R.powerset.erase ∅, w S = 1 - continueMassExcl q i := by
    have h := Finset.add_sum_erase R.powerset w (Finset.empty_mem_powerset R)
    rw [total] at h
    have hblank : w ∅ = continueMassExcl q i := by simp [w, R, continueMassExcl]
    linarith
  unfold radialDisplacement
  rw [Finset.mul_sum]
  calc
    _ = ∑ S ∈ R.powerset.erase ∅, w S * (sigmaValue (weightOfReward r) q i -
          weightOfReward r S i) := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [← mul_assoc, t_mul_quittingBlowupOpponentCoalitionSlope _ _ _ _
        (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1)]
      rfl
    _ = _ := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, nonempty]
      simp [quittingDiscountedDisplacement, q, w, R, excludedValue]

theorem radialDisplacement_zero (r : {S : Finset ι // S.Nonempty} → Payoff ι)
    (b : ι → ℝ) (i : ι) :
    radialDisplacement r 0 b i = -(∑ j, b j * quittingSingletonMatrix r i j) := by
  have path := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
    ((hasDerivAt_id (0 : ℝ)).smul_const b)
  have deriv := (hasFDerivAt_quittingDiscountedDisplacement_zero r i
    ).comp_hasDerivAt_of_eq 0 path (by simp; rfl)
  have hpoly : DifferentiableAt ℝ (fun t : ℝ => radialDisplacement r t b i) 0 := by
    unfold radialDisplacement quittingBlowupOpponentCoalitionSlope sigmaValue
    fun_prop
  have hp := (hasDerivAt_id (0 : ℝ)).mul hpoly.hasDerivAt
  have heq : (fun t : ℝ => id t * radialDisplacement r t b i) =
      fun t => quittingDiscountedDisplacement r 0 (t • b) i :=
    funext fun t => mul_radialDisplacement r t b i
  change HasDerivAt (fun t : ℝ => id t * radialDisplacement r t b i) _ 0 at hp
  rw [heq] at hp
  have hd : HasDerivAt (fun t : ℝ => quittingDiscountedDisplacement r 0 (t • b) i)
      (-(∑ j, b j * quittingSingletonMatrix r i j)) 0 := by
    simpa [Function.comp_def, quittingDiscountedSingletonLinearization_apply] using deriv
  simpa using hp.unique hd

namespace MarkedCorePair

private abbrev Reward := {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)
private abbrev Point := ℝ × (Fin 3 → ℝ)

/-- The principal three-player singleton matrix when the observer is the last owner. -/
def coreMatrix (r : Reward) : Matrix (Fin 3) (Fin 3) ℝ :=
  (quittingSingletonMatrix r).submatrix Fin.castSucc Fin.castSucc

private def shape (h a : Fin 3 → ℝ) (z : Point) : Fin 3 → ℝ :=
  (1 - z.1) • h + z.1 • a + z.2

private def fourShape (h a : Fin 3 → ℝ) (z : Point) : Fin 4 → ℝ :=
  Fin.lastCases (1 - z.1) (shape h a z)

@[simp] private theorem fourShape_last (h a : Fin 3 → ℝ) (z : Point) :
    fourShape h a z 3 = 1 - z.1 :=
  Fin.lastCases_last ..

@[simp] private theorem fourShape_cast (h a : Fin 3 → ℝ) (z : Point) (i : Fin 3) :
    fourShape h a z i.castSucc = shape h a z i :=
  Fin.lastCases_castSucc ..

private def radius (h a : Fin 3 → ℝ) (i : Fin 3) : ℝ := min (h i) (a i) / 2

private def box (h a : Fin 3 → ℝ) : Set (Fin 3 → ℝ) := Icc (-radius h a) (radius h a)

private theorem radius_pos {h a : Fin 3 → ℝ} (hh : ∀ i, 0 < h i) (ha : ∀ i, 0 < a i)
    (i : Fin 3) : 0 < radius h a i := half_pos (lt_min (hh i) (ha i))

private theorem shape_pos {h a : Fin 3 → ℝ} (hh : ∀ i, 0 < h i) (ha : ∀ i, 0 < a i)
    {z : Point} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ box h a) (i : Fin 3) : 0 < shape h a z i := by
  have lo := hz.2.1 i
  change -(min (h i) (a i) / 2) ≤ z.2 i at lo
  have ht0 := hz.1.1
  have ht1 := hz.1.2
  change 0 ≤ z.1 at ht0
  change z.1 ≤ 1 at ht1
  change 0 < (1 - z.1) * h i + z.1 * a i + z.2 i
  have bound := add_le_add
    (mul_le_mul_of_nonneg_left (min_le_left (h i) (a i)) (sub_nonneg.mpr ht1))
    (mul_le_mul_of_nonneg_left (min_le_right (h i) (a i)) ht0)
  linarith [lt_min (hh i) (ha i)]

private def rho (h a : Fin 3 → ℝ) (z : Point) : ℝ :=
  z.1 / (shape h a z 1 * shape h a z 2)

private theorem cont_shape (h a : Fin 3 → ℝ) : Continuous (shape h a) := by
  unfold shape
  fun_prop

private theorem cont_fourShape (h a : Fin 3 → ℝ) : Continuous (fourShape h a) := by
  apply continuous_pi
  intro i
  cases i using Fin.lastCases with
  | last =>
    change Continuous (fun z : Point => fourShape h a z 3)
    simp only [fourShape_last]
    fun_prop
  | cast i =>
    simp only [fourShape_cast]
    exact (continuous_apply i).comp (cont_shape h a)

private theorem contAt_rho {h a : Fin 3 → ℝ} {z : Point}
    (pos : ∀ i, 0 < shape h a z i) : ContinuousAt (rho h a) z :=
  continuous_fst.continuousAt.div
    (((continuous_apply 1).comp (cont_shape h a)).continuousAt.mul
      ((continuous_apply 2).comp (cont_shape h a)).continuousAt) (mul_pos (pos 1) (pos 2)).ne'

private def rate (h a : Fin 3 → ℝ) (δ : ℝ) (z : Point) : ℝ := δ * rho h a z

private def hazards (h a : Fin 3 → ℝ) (δ : ℝ) (z : Point) (i : Fin 4) : ℝ :=
  rate h a δ z * fourShape h a z i

private def survivalFactor (q : Fin 4 → ℝ) : ℝ :=
  continueMassExcl q 0 * ∏ j ∈ (Finset.univ.erase 0 \ {1, 2}), (1 - q j)

private def coreField (r : Reward) (h a : Fin 3 → ℝ) (s δ : ℝ) (z : Point) (i : Fin 3) : ℝ :=
  radialDisplacement r (rate h a δ z) (fourShape h a z) i.castSucc +
    if i = 0 then s * z.1 * survivalFactor (hazards h a δ z) else 0

private theorem contAt_coreField (r : Reward) {h a : Fin 3 → ℝ} (s : ℝ) (δ : ℝ)
    {z : Point} (pos : ∀ i, 0 < shape h a z i) :
    ContinuousAt (fun x : ℝ × Point => coreField r h a s x.1 x.2) (δ, z) := by
  have hr := (contAt_rho pos).comp
    (continuous_snd.continuousAt (x := (δ, z)))
  have hrate := (continuous_fst.continuousAt (x := (δ, z))).mul hr
  have hb := (cont_fourShape h a).continuousAt.comp
    (continuous_snd.continuousAt (x := (δ, z)))
  have hq : ContinuousAt (fun x : ℝ × Point => hazards h a x.1 x.2) (δ, z) :=
    continuousAt_pi.mpr fun i => hrate.mul ((continuous_apply i).continuousAt.comp hb)
  have hsf : Continuous survivalFactor := by
    unfold survivalFactor continueMassExcl
    fun_prop
  apply continuousAt_pi.mpr
  intro i
  apply ((continuous_radialDisplacement r i.castSucc).continuousAt.comp (hrate.prodMk hb)).add
  by_cases hi : i = 0
  · simp only [ite_eq_left hi]
    exact (continuousAt_const.mul (continuous_fst.comp continuous_snd).continuousAt).mul
      (hsf.continuousAt.comp hq)
  · simp only [ite_eq_right hi]
    exact continuousAt_const

private theorem coreField_zero (r : Reward) (h a : Fin 3 → ℝ) (s : ℝ)
    (hh : (coreMatrix r).mulVec h = fun i => -quittingSingletonMatrix r i.castSucc 3)
    (ha : (coreMatrix r).mulVec a = Pi.single 0 s) (z : Point) :
    coreField r h a s 0 z = -(coreMatrix r).mulVec z.2 := by
  funext i
  have ht : (∑ j, fourShape h a z j * quittingSingletonMatrix r i.castSucc j) =
      (coreMatrix r).mulVec (shape h a z) i +
        (1 - z.1) * quittingSingletonMatrix r i.castSucc 3 := by
    rw [Fin.sum_univ_castSucc]
    simp [coreMatrix, Matrix.mulVec, dotProduct, mul_comm]
  simp only [coreField, rate, zero_mul, radialDisplacement_zero, ht]
  have hz : hazards h a 0 z = 0 := by ext j; simp [hazards, rate]
  rw [hz]
  have sf : survivalFactor 0 = 1 := by simp [survivalFactor, continueMassExcl]
  rw [sf]
  simp only [shape, Matrix.mulVec_add, Matrix.mulVec_smul, hh, ha, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Pi.neg_apply, mul_one]
  by_cases hi : i = 0
  · subst i
    simp
    ring
  · simp [hi]

private def markedField (r : Reward) (b : Fin 4 → ℝ) (s w t : ℝ) (i : Fin 4) : ℝ :=
  radialDisplacement r t b i +
    if i = 0 then s * w * survivalFactor (fun j => t * b j) else 0

private theorem markedField_scale (r : Reward) (b : Fin 4 → ℝ) (s w t : ℝ) {δ : ℝ}
    (hd : 0 < δ) (balance : t * b 1 * b 2 = δ * w) (i : Fin 4) :
    quittingDiscountedDisplacement (shiftRivalPrice r 0 {1, 2} (-s / δ)) 0
      (fun j => t * b j) i = t * markedField r b s w t i := by
  have base := mul_radialDisplacement r t b i
  by_cases hi : i = 0
  · subst i
    rw [displacement_shiftRivalPrice _ _ _ (by decide) (by decide)]
    rw [← base]
    rw [Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
      Finset.prod_singleton]
    have coef (V W F : ℝ) :
        t * F - (-s / δ) * V * (t * b 1 * (t * b 2) * W) =
        t * (F + s * w * (V * W)) := by
      field_simp [hd.ne']
      linear_combination t * s * V * W * balance
    exact coef _ _ _
  · rw [quittingDiscountedDisplacement_congr_recipient r _ i
      (fun S => by simp [shiftRivalPrice, hi])]
    simpa [markedField, hi] using base.symm

private theorem field_scale (r : Reward) (h a : Fin 3 → ℝ) (s : ℝ) {δ : ℝ}
    (hd : 0 < δ) (z : Point) (pos : ∀ i, 0 < shape h a z i) (i : Fin 3) :
    quittingDiscountedDisplacement (shiftRivalPrice r 0 {1, 2} (-s / δ)) 0
      (hazards h a δ z) i.castSucc = rate h a δ z * coreField r h a s δ z i := by
  have balance : rate h a δ z * fourShape h a z 1 * fourShape h a z 2 = δ * z.1 := by
    change rate h a δ z * shape h a z 1 * shape h a z 2 = δ * z.1
    unfold rate rho
    field_simp [(pos 1).ne', (pos 2).ne']
  have eq : i.castSucc = (0 : Fin 4) ↔ i = 0 :=
    ⟨fun e => Fin.ext (congrArg (fun j : Fin 4 => j.val) e), fun e => by rw [e]; rfl⟩
  unfold coreField hazards
  simpa only [markedField, eq] using
    markedField_scale r (fourShape h a z) s z.1 (rate h a δ z) hd balance i.castSucc

private def correction (r : Reward) (h a : Fin 3 → ℝ) (s δ : ℝ) (z : Point) :=
  z.2 + (coreMatrix r)⁻¹.mulVec (coreField r h a s δ z)

private theorem correction_zero (r : Reward) (h a : Fin 3 → ℝ) (s : ℝ)
    (hh : (coreMatrix r).mulVec h = fun i => -quittingSingletonMatrix r i.castSucc 3)
    (ha : (coreMatrix r).mulVec a = Pi.single 0 s) (det : (coreMatrix r).det ≠ 0)
    (z : Point) : correction r h a s 0 z = 0 := by
  rw [correction, coreField_zero r h a s hh ha, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr det), Matrix.one_mulVec, add_neg_cancel]

private theorem field_of_fix (r : Reward) (h a : Fin 3 → ℝ) (s δ : ℝ)
    (det : (coreMatrix r).det ≠ 0) {z : Point} (fix : correction r h a s δ z = z.2) :
    coreField r h a s δ z = 0 := by
  have eq : (coreMatrix r)⁻¹.mulVec (coreField r h a s δ z) = 0 :=
    add_left_cancel (show z.2 + _ = z.2 + 0 by simpa only [add_zero, correction] using fix)
  have eq' := congrArg (coreMatrix r).mulVec eq
  simpa only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr det),
    Matrix.one_mulVec, Matrix.mulVec_zero] using eq'

private theorem contAt_correction (r : Reward) {h a : Fin 3 → ℝ} (s δ : ℝ)
    {z : Point} (pos : ∀ i, 0 < shape h a z i) :
    ContinuousAt (fun x : ℝ × Point => correction r h a s x.1 x.2) (δ, z) := by
  have hv : Continuous (fun w : Fin 3 → ℝ => (coreMatrix r)⁻¹.mulVec w) := by
    unfold Matrix.mulVec dotProduct
    fun_prop
  exact (continuous_snd.comp continuous_snd).continuousAt.add
    (hv.continuousAt.comp (contAt_coreField r s δ pos))

private theorem eventually_admissible (r : Reward) (h a : Fin 3 → ℝ) (s : ℝ)
    (hpos : ∀ i, 0 < h i) (apos : ∀ i, 0 < a i)
    (hh : (coreMatrix r).mulVec h = fun i => -quittingSingletonMatrix r i.castSucc 3)
    (ha : (coreMatrix r).mulVec a = Pi.single 0 s) (det : (coreMatrix r).det ≠ 0) :
    ∀ᶠ M : ℝ in atTop, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ box h a,
      correction r h a s M⁻¹ z ∈ box h a ∧ ∀ i, hazards h a M⁻¹ z i < 1 := by
  suffices near : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ box h a,
      correction r h a s δ z ∈ box h a ∧ ∀ i, hazards h a δ z i < 1 by
    exact tendsto_inv_atTop_zero.eventually near
  apply (isCompact_Icc.prod (isCompact_Icc (α := Fin 3 → ℝ))).eventually_forall_of_forall_eventually
  intro z hz
  have pos := shape_pos hpos apos hz
  have c := contAt_correction r s 0 pos
  have hr := (contAt_rho pos).comp (continuous_snd.continuousAt (x := ((0 : ℝ), z)))
  have hrate := (continuous_fst.continuousAt (x := ((0 : ℝ), z))).mul hr
  have hb := (cont_fourShape h a).continuousAt.comp
    (continuous_snd.continuousAt (x := ((0 : ℝ), z)))
  have qc (i : Fin 4) : ContinuousAt (fun x : ℝ × Point => hazards h a x.1 x.2 i) (0, z) :=
    hrate.mul ((continuous_apply i).continuousAt.comp hb)
  have lo (i : Fin 3) := ((continuous_apply i).continuousAt.comp c).eventually_const_lt
    (show -radius h a i < correction r h a s 0 z i by
      rw [correction_zero r h a s hh ha det]; exact neg_lt_zero.mpr (radius_pos hpos apos i))
  have hi (i : Fin 3) := ((continuous_apply i).continuousAt.comp c).eventually_lt_const
    (show correction r h a s 0 z i < radius h a i by
      rw [correction_zero r h a s hh ha det]; exact radius_pos hpos apos i)
  have qhi (i : Fin 4) := (qc i).eventually_lt_const
    (show hazards h a 0 z i < 1 by simp [hazards, rate])
  filter_upwards [Filter.eventually_all.mpr lo, Filter.eventually_all.mpr hi,
    Filter.eventually_all.mpr qhi] with x xl xu xq
  exact ⟨⟨fun i => (xl i).le, fun i => (xu i).le⟩, xq⟩

/-- A single marked pair price on three fixed core rows gives an original signed stationary
payoff at every sufficiently large scale. The fourth recipient may be chosen after that scale
whenever its original singleton tangent on the supplied positive vector is positive. -/
theorem exists_stationaryUniformPayoff_eventually_shift_corePair
    (r : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)) (h a : Fin 3 → ℝ) (s : ℝ)
    (hpos : ∀ i, 0 < h i) (apos : ∀ i, 0 < a i)
    (hh : ((quittingSingletonMatrix r).submatrix Fin.castSucc Fin.castSucc).mulVec h =
      fun i => -quittingSingletonMatrix r i.castSucc 3)
    (ha : ((quittingSingletonMatrix r).submatrix Fin.castSucc Fin.castSucc).mulVec a =
      Pi.single 0 s)
    (det : ((quittingSingletonMatrix r).submatrix Fin.castSucc Fin.castSucc).det ≠ 0) :
    ∀ᶠ M : ℝ in atTop, ∀ other : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4),
      (∀ (i : Fin 3) S, other S i.castSucc = shiftRivalPrice r 0 {1, 2} (-s * M) S i.castSucc) →
      0 < ∑ i : Fin 3, h i * quittingSingletonMatrix other 3 i.castSucc →
      ∃ root : Fin 4 → PMF Bool,
        (quittingGame other).IsεAsymptoticNash (quittingTerminalPayoff other) 0
          (quittingStationaryProfile other root) ∧
        (quittingGame other).IsUniformEquilibriumPayoff none
          (quittingTerminalPayoff other (quittingStationaryProfile other root)) := by
  filter_upwards [eventually_admissible r h a s hpos apos hh ha det,
    eventually_gt_atTop (0 : ℝ)] with M adm hM
  intro other same ht
  let δ := M⁻¹
  have hδ : 0 < δ := inv_pos.mpr hM
  let B := Icc (0 : ℝ) 1 ×ˢ box h a
  have pos {z : Point} (hz : z ∈ B) := shape_pos hpos apos hz
  have incl {z : Point} (hz : z ∈ Ioc (0 : ℝ) 1 ×ˢ box h a) : z ∈ B :=
    ⟨⟨hz.1.1.le, hz.1.2⟩, hz.2⟩
  have rat {z : Point} (hz : z ∈ Ioc (0 : ℝ) 1 ×ˢ box h a) : 0 < rate h a δ z :=
    mul_pos hδ (div_pos hz.1.1 (mul_pos (pos (incl hz) 1) (pos (incl hz) 2)))
  have ne : (box h a).Nonempty :=
    ⟨0, ⟨fun i => neg_nonpos.mpr (radius_pos hpos apos i).le,
      fun i => (radius_pos hpos apos i).le⟩⟩
  obtain ⟨z, _, _, root, _, hnash, hpay⟩ :=
    exists_stationaryUniformPayoff_of_coreBox_normalizedObserver other 3 (box h a) ne
      (convex_Icc _ _) isCompact_Icc (hazards h a δ) (correction r h a s δ)
      (fun z hz => ((contAt_correction r s δ (pos hz)).comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)
      (fun z hz => (adm z hz).1)
      (by
        intro z hz i
        refine ⟨?_, ((adm z hz).2 i).le⟩
        have hr : 0 ≤ rate h a δ z :=
          mul_nonneg hδ.le (div_nonneg hz.1.1 (mul_pos (pos hz 1) (pos hz 2)).le)
        apply mul_nonneg hr
        cases i using Fin.lastCases with
        | last => exact sub_nonneg.mpr hz.1.2
        | cast i => simpa only [fourShape_cast] using (pos hz i).le)
      (by
        intro z hz i
        have active (k : Fin 3) : 0 < hazards h a δ z k.castSucc :=
          by simpa only [hazards, fourShape_cast] using mul_pos (rat hz) (pos (incl hz) k)
        by_cases hi : i = 0
        · subst i
          exact ⟨1, by decide, active 1⟩
        · exact ⟨0, Ne.symm hi, active 0⟩)
      (by
        intro z hz fix i hi
        cases i using Fin.lastCases with
        | last => exact (hi rfl).elim
        | cast k =>
          rw [quittingDiscountedDisplacement_congr_recipient _ other _ (same k)]
          have eq := field_scale r h a s hδ z (pos hz) k
          rw [field_of_fix r h a s δ det fix] at eq
          simpa [δ] using eq)
      (fun z => radialDisplacement other (rate h a δ z) (fourShape h a z) 3)
      (by
        intro z hz
        exact ((continuous_radialDisplacement other 3).continuousAt.comp
          ((continuousAt_const.mul (contAt_rho (pos hz))).prodMk
            (cont_fourShape h a).continuousAt)).continuousWithinAt)
      (fun z hz => ⟨rate h a δ z, rat hz,
        (mul_radialDisplacement other _ _ 3).symm⟩)
      (by
        intro w _ fix
        have eq : correction r h a s δ (0, w) = correction r h a s 0 (0, w) := by
          have he : coreField r h a s δ (0, w) = coreField r h a s 0 (0, w) := by
            ext i
            simp [coreField, rate, rho]
          rw [correction, correction, he]
        rw [eq, correction_zero r h a s hh ha det] at fix
        subst w
        simpa [rate, rho, radialDisplacement_zero, Fin.sum_univ_castSucc, shape,
          quittingSingletonMatrix] using neg_lt_zero.mpr ht)
      (fun w _ => by simp [hazards])
  exact ⟨root, hnash, hpay⟩

/-- Brouwer continuation of a normalized physical displacement near a positive
solution of an invertible singleton system. The radial scale and the interpretation
of the finite-price family are supplied by the particular receipt being varied. -/
private theorem fullyProper_of_radialField (r : Reward) (R : ℝ → Reward)
    (a target : Fin 4 → ℝ) (ap : ∀ i, 0 < a i)
    (axis : (quittingSingletonMatrix r).mulVec a = target)
    (det : (quittingSingletonMatrix r).det ≠ 0)
    (N : (Fin 4 → ℝ) → ℝ) (Nc : Continuous N)
    (Np : ∀ v, (∀ i, 0 < v i) → 0 < N v)
    (F : ℝ × (Fin 4 → ℝ) → Fin 4 → ℝ)
    (Fc : ∀ x : ℝ × (Fin 4 → ℝ), (∀ i, 0 < x.2 i) → ContinuousAt F x)
    (F0 : ∀ v, (∀ i, 0 < v i) → F (0, v) = target - (quittingSingletonMatrix r).mulVec v)
    (scale : ∀ M > 0, ∀ v, (∀ i, 0 < v i) → ∀ i,
      let t := M⁻¹ / N v
      quittingDiscountedDisplacement (R M) 0 (fun j => t * v j) i = t * F (M⁻¹, v) i) :
    ∀ᶠ M : ℝ in atTop,
      ∃ root : Fin 4 → PMF Bool, (∀ i, hazardOfRoot root i ∈ Ioo (0 : ℝ) 1) ∧
        (quittingGame (R M)).IsεAsymptoticNash (quittingTerminalPayoff (R M)) 0
          (quittingStationaryProfile (R M) root) ∧
        (quittingGame (R M)).IsUniformEquilibriumPayoff none
          (quittingTerminalPayoff (R M) (quittingStationaryProfile (R M) root)) := by
  let G := quittingSingletonMatrix r
  let lo (i : Fin 4) := a i / 2
  let hi (i : Fin 4) := 2 * a i
  let B := Icc lo hi
  have lower (i) : lo i < a i := half_lt_self (ap i)
  have upper (i) : a i < hi i := by dsimp [hi]; linarith [ap i]
  have pos {v : Fin 4 → ℝ} (hv : v ∈ B) (i) : 0 < v i := (half_pos (ap i)).trans_le (hv.1 i)
  let τ (x : ℝ × (Fin 4 → ℝ)) := x.1 / N x.2
  let Q (x : ℝ × (Fin 4 → ℝ)) (i : Fin 4) := τ x * x.2 i
  let C (x : ℝ × (Fin 4 → ℝ)) := x.2 + G⁻¹.mulVec (F x)
  have tcont {x : ℝ × (Fin 4 → ℝ)} (hx : x.2 ∈ B) : ContinuousAt τ x :=
    continuous_fst.continuousAt.div (Nc.comp continuous_snd).continuousAt (Np _ (pos hx)).ne'
  have qc {x : ℝ × (Fin 4 → ℝ)} (hx : x.2 ∈ B) : ContinuousAt Q x :=
    continuousAt_pi.mpr fun i => (tcont hx).mul
      ((continuous_apply i).comp continuous_snd).continuousAt
  have cc {x : ℝ × (Fin 4 → ℝ)} (hx : x.2 ∈ B) : ContinuousAt C x := by
    have field := Fc x (pos hx)
    have lin : Continuous (fun v : Fin 4 → ℝ => G⁻¹.mulVec v) := by
      unfold Matrix.mulVec dotProduct
      fun_prop
    exact continuous_snd.continuousAt.add (lin.continuousAt.comp field)
  have center (v : Fin 4 → ℝ) (hv : v ∈ B) : C (0, v) = a := by
    change v + G⁻¹.mulVec (F (0, v)) = a
    change G.mulVec a = target at axis
    rw [F0 v (pos hv), ← axis, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr det), Matrix.one_mulVec, Matrix.one_mulVec]
    abel
  have ok : ∀ᶠ δ in nhds (0 : ℝ), ∀ v ∈ B, C (δ, v) ∈ B ∧ ∀ i, Q (δ, v) i < 1 := by
    apply (isCompact_Icc (a := lo) (b := hi)).eventually_forall_of_forall_eventually
    intro v hv
    have con := cc (x := (0, v)) hv
    have hlow (i) := ((continuous_apply i).continuousAt.comp con).eventually_const_lt
      (show lo i < C (0, v) i by rw [center v hv]; exact lower i)
    have hupp (i) := ((continuous_apply i).continuousAt.comp con).eventually_lt_const
      (show C (0, v) i < hi i by rw [center v hv]; exact upper i)
    have hq (i) := ((continuous_apply i).continuousAt.comp
      (qc (x := (0, v)) hv)).eventually_lt_const
      (show Q (0, v) i < 1 by simp [Q, τ])
    filter_upwards [Filter.eventually_all.mpr hlow, Filter.eventually_all.mpr hupp,
      Filter.eventually_all.mpr hq] with x xl xu xq
    exact ⟨⟨fun i => (xl i).le, fun i => (xu i).le⟩, xq⟩
  filter_upwards [tendsto_inv_atTop_zero.eventually ok, eventually_gt_atTop (0 : ℝ)] with M hm mp
  let δ := M⁻¹
  have dp : 0 < δ := inv_pos.mpr mp
  have cm : ContinuousOn (fun v => C (δ, v)) B := fun v hv =>
    ((cc (x := (δ, v)) hv).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨⟨v, hv⟩, fixed⟩ := brouwer_fixed_point B (convex_Icc lo hi) isCompact_Icc
    (show B.Nonempty from ⟨a, ⟨fun i => (lower i).le, fun i => (upper i).le⟩⟩)
    ⟨fun v => ⟨C (δ, v.val), (hm v.val v.property).1⟩,
      continuous_induced_rng.2 (continuousOn_iff_continuous_domRestrict.mp cm)⟩
  have fix : C (δ, v) = v := congrArg Subtype.val fixed
  let q := Q (δ, v)
  have tq : 0 < τ (δ, v) := div_pos dp (Np _ (pos hv))
  have qbox (i) : q i ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos tq (pos hv i), (hm v hv).2 i⟩
  have invZero : G⁻¹.mulVec (F (δ, v)) = 0 :=
    add_left_cancel (show v + _ = v + 0 by simpa only [C, add_zero] using fix)
  have eq : F (δ, v) = 0 := by
    have val := congrArg G.mulVec invZero
    simpa only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr det),
      Matrix.one_mulVec, Matrix.mulVec_zero] using val
  have dz (i) : quittingDiscountedDisplacement (R M) 0 q i = 0 := by
    have h := scale M mp v (pos hv) i
    change quittingDiscountedDisplacement (R M) 0 q i = τ (δ, v) * F (δ, v) i at h
    simpa only [eq, Pi.zero_apply, mul_zero] using h
  have fixed : quittingDiscountedClippedMap (R M) 0 q = q := by
    funext i
    simp [quittingDiscountedClippedMap, dz, (qbox i).1.le, (qbox i).2.le]
  obtain ⟨root, hr, hn, hp⟩ := stationaryPayoff_of_active_fixed (R M) 0 q
    (fun i => ⟨(qbox i).1.le, (qbox i).2.le⟩)
    (fun i => by
      by_cases h : i = 0
      · subst i; exact ⟨1, by decide, (qbox 1).1⟩
      · exact ⟨0, Ne.symm h, (qbox 0).1⟩) fixed
  exact ⟨root, fun i => hr ▸ qbox i, hn, hp⟩

/-- A strictly signed column of the full inverse pays one end of the same pair price by a
fully proper stationary equilibrium. The cutoff can depend on all four physical rows. -/
theorem exists_fullyProper_stationaryUniformPayoff_eventually_shift_pair (r : Reward)
    (a : Fin 4 → ℝ) (s : ℝ) (ap : ∀ i, 0 < a i)
    (axis : (quittingSingletonMatrix r).mulVec a = Pi.single 0 s)
    (det : (quittingSingletonMatrix r).det ≠ 0) :
    ∀ᶠ M : ℝ in atTop,
      let R := shiftRivalPrice r 0 {1, 2} (-s * M)
      ∃ root : Fin 4 → PMF Bool, (∀ i, hazardOfRoot root i ∈ Ioo (0 : ℝ) 1) ∧
        (quittingGame R).IsεAsymptoticNash (quittingTerminalPayoff R) 0
          (quittingStationaryProfile R root) ∧
        (quittingGame R).IsUniformEquilibriumPayoff none
          (quittingTerminalPayoff R (quittingStationaryProfile R root)) := by
  let N (v : Fin 4 → ℝ) := v 1 * v 2
  let F (x : ℝ × (Fin 4 → ℝ)) := markedField r x.2 s 1 (x.1 / N x.2)
  apply fullyProper_of_radialField r _ a _ ap axis det N (by unfold N; fun_prop)
    (fun v hv => mul_pos (hv 1) (hv 2)) F
  · intro x hx
    have tc : ContinuousAt (fun z : ℝ × (Fin 4 → ℝ) => z.1 / N z.2) x :=
      continuous_fst.continuousAt.div
      ((continuous_apply 1 |>.comp continuous_snd).continuousAt.mul
        (continuous_apply 2 |>.comp continuous_snd).continuousAt) (mul_pos (hx 1) (hx 2)).ne'
    apply continuousAt_pi.mpr
    intro i
    apply ((continuous_radialDisplacement r i).continuousAt.comp
      (tc.prodMk continuous_snd.continuousAt)).add
    by_cases ei : i = 0
    · simp only [ite_eq_left ei]
      have c : Continuous survivalFactor := by unfold survivalFactor continueMassExcl; fun_prop
      apply continuousAt_const.mul (c.continuousAt.comp (continuousAt_pi.mpr fun j =>
        tc.mul ((continuous_apply j).comp continuous_snd).continuousAt))
    · simp only [ite_eq_right ei]
      exact continuousAt_const
  · intro v _
    funext i
    simp only [F, zero_div, markedField, radialDisplacement_zero, zero_mul, mul_one]
    have sf : survivalFactor (fun _ => 0) = 1 := by simp [survivalFactor, continueMassExcl]
    rw [sf]
    simp [Matrix.mulVec, dotProduct, mul_comm, Pi.single_apply, sub_eq_neg_add]
  · intro M mp v hv i
    have bal : M⁻¹ / N v * v 1 * v 2 = M⁻¹ * 1 := by
      dsimp [N]
      field_simp [(hv 1).ne', (hv 2).ne']
    simpa [div_inv_eq_mul, F] using
      markedField_scale r v s 1 (M⁻¹ / N v) (inv_pos.mpr mp) bal i

/-- The physical change in the zero-discount comparison from modifying just one
participating pair receipt. Both the passive singleton and every other coordinate stay fixed. -/
private theorem participant_displacement (r : Reward) (M : ℝ) (q : Fin 4 → ℝ) (k : Fin 4) :
    let R := setParticipantPairReceipt r 1 0 (quittingSingletonCollisionReward r 1 0 + M)
    quittingDiscountedDisplacement R 0 q k =
      quittingDiscountedDisplacement r 0 q k +
        if k = 0 then M * (1 - continueMassExcl q 0) * q 1 * (1 - q 2) * (1 - q 3) else 0 := by
  classical
  let R := setParticipantPairReceipt r 1 0 (quittingSingletonCollisionReward r 1 0 + M)
  change quittingDiscountedDisplacement R 0 q k = _
  have weight (S : Finset (Fin 4)) (h : Fin 4) : weightOfReward R S h =
      weightOfReward r S h + if h = 0 ∧ S = {1, 0} then M else 0 := by
    by_cases hit : h = 0 ∧ S = {1, 0}
    · rcases hit with ⟨rfl, rfl⟩
      simp [weightOfReward, R, setParticipantPairReceipt, quittingSingletonCollisionReward]
    · by_cases hs : S.Nonempty <;> simp [weightOfReward, R, setParticipantPairReceipt, hit, hs]
  by_cases hk : k = 0
  · subst k
    have E : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
    have S : sigmaValue (weightOfReward R) q 0 = sigmaValue (weightOfReward r) q 0 +
        q 1 * (1 - q 2) * (1 - q 3) * M := by
      simp only [sigmaValue, weight, mul_add, Finset.sum_add_distrib]
      congr 1
      rw [E]
      have powers : ({1,2,3} : Finset (Fin 4)).powerset =
          {∅,{1},{2},{3},{1,2},{1,3},{2,3},{1,2,3}} := by decide
      rw [powers]
      have D : ({1,2,3} : Finset (Fin 4)) \ {1} = {2,3} := by decide
      simp (config := { decide := true }) [Finset.sum_insert, D]
      left
      ring
    have P : excludedValue (weightOfReward R) q 0 = excludedValue (weightOfReward r) q 0 := by
      unfold excludedValue
      apply Finset.sum_congr rfl
      intro J hJ
      have h0 : (0 : Fin 4) ∉ J := fun hj =>
        Finset.notMem_erase 0 _ ((Finset.mem_powerset.mp (Finset.mem_erase.mp hJ).2) hj)
      have ne : J ≠ {1,0} := fun eq => h0 (eq ▸ (by simp))
      simp [weight, ne]
    simp only [quittingDiscountedDisplacement, S, P, ite_true, sub_zero, one_mul]
    ring
  · have row (S : Finset (Fin 4)) : weightOfReward R S k = weightOfReward r S k := by
      simp [weight, hk]
    simp only [quittingDiscountedDisplacement, sigmaValue, excludedValue, row, hk, ite_false,
      add_zero]

private def hitSlope (t : ℝ) (v : Fin 4 → ℝ) :=
  v 1 + (1 - t * v 1) * v 2 + (1 - t * v 1) * (1 - t * v 2) * v 3

private theorem hitSlope_eq (t : ℝ) (v : Fin 4 → ℝ) :
    1 - continueMassExcl (fun j => t * v j) 0 = t * hitSlope t v := by
  have E : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
  simp (config := { decide := true }) [continueMassExcl, E, hitSlope]
  ring

/-- Increasing only player zero's original receipt on exit by players zero and one
gives a fully proper stationary equilibrium past a finite cutoff, whenever the
positive singleton axis for player zero is interior. -/
theorem eventually_uniformPayoff_setParticipantPairReceipt (r : Reward)
    (a : Fin 4 → ℝ) (ap : ∀ i, 0 < a i)
    (axis : (quittingSingletonMatrix r).mulVec a = Pi.single 0 1)
    (det : (quittingSingletonMatrix r).det ≠ 0) :
    ∀ᶠ Y : ℝ in atTop, ∃ target,
      (quittingGame (setParticipantPairReceipt r 1 0 Y)).IsUniformEquilibriumPayoff
        none target := by
  let base := quittingSingletonCollisionReward r 1 0
  let R (M : ℝ) := setParticipantPairReceipt r 1 0 (base + M)
  let N (v : Fin 4 → ℝ) := v 1 * (v 1 + v 2 + v 3)
  have Nc : Continuous N := by unfold N; fun_prop
  have Np (v : Fin 4 → ℝ) (hv : ∀ i, 0 < v i) : 0 < N v :=
    mul_pos (hv 1) (add_pos (add_pos (hv 1) (hv 2)) (hv 3))
  let t (x : ℝ × (Fin 4 → ℝ)) := x.1 / N x.2
  let coeff (x : ℝ × (Fin 4 → ℝ)) :=
    hitSlope (t x) x.2 * x.2 1 * (1 - t x * x.2 2) * (1 - t x * x.2 3) / N x.2
  let F (x : ℝ × (Fin 4 → ℝ)) (i : Fin 4) :=
    radialDisplacement r (t x) x.2 i + if i = 0 then coeff x else 0
  have eventual := fullyProper_of_radialField r R a (Pi.single 0 1) ap axis det N Nc Np F
  have fc (x : ℝ × (Fin 4 → ℝ)) (hx : ∀ i, 0 < x.2 i) : ContinuousAt F x := by
    have tc : ContinuousAt t x :=
      continuous_fst.continuousAt.div (Nc.comp continuous_snd).continuousAt (Np _ hx).ne'
    have c : ContinuousAt coeff x := by
      unfold coeff hitSlope
      fun_prop (disch := exact (Np _ hx).ne')
    apply continuousAt_pi.mpr
    intro i
    apply ((continuous_radialDisplacement r i).continuousAt.comp
      (tc.prodMk continuous_snd.continuousAt)).add
    by_cases h : i = 0 <;> simp only [h, ite_true, ite_false]
    · exact c
    · exact continuousAt_const
  have f0 (v : Fin 4 → ℝ) (hv : ∀ i, 0 < v i) :
      F (0, v) = Pi.single 0 1 - (quittingSingletonMatrix r).mulVec v := by
    have one : coeff (0, v) = 1 := by
      simp only [coeff, t, zero_div, hitSlope, zero_mul, sub_zero, one_mul, mul_one]
      rw [mul_comm, div_self (Np v hv).ne']
    funext i
    simp [F, t, radialDisplacement_zero, one, Matrix.mulVec, dotProduct, mul_comm,
      Pi.single_apply, sub_eq_neg_add]
  have scales (M : ℝ) (mp : 0 < M) (v : Fin 4 → ℝ) (hv : ∀ i, 0 < v i) (i : Fin 4) :
      let u := M⁻¹ / N v
      quittingDiscountedDisplacement (R M) 0 (fun j => u * v j) i = u * F (M⁻¹, v) i := by
    let u := M⁻¹ / N v
    change quittingDiscountedDisplacement (R M) 0 (fun j => u * v j) i = _
    rw [participant_displacement, ← mul_radialDisplacement, hitSlope_eq]
    change u * _ + (if i = 0 then _ else _) =
      u * (radialDisplacement r u v i + if i = 0 then _ else _)
    by_cases hi : i = 0
    · simp only [hi, ite_true, coeff, t]
      dsimp [u]
      field_simp [mp.ne', (Np v hv).ne']
    · simp [hi]
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (eventual fc f0 scales)
  apply Filter.eventually_atTop.mpr
  refine ⟨base + K, fun Y hY => ?_⟩
  obtain ⟨root, _, _, paid⟩ := hK (Y - base) (by linarith)
  have ident : R (Y - base) = setParticipantPairReceipt r 1 0 Y := by
    dsimp [R]
    rw [show base + (Y - base) = Y by ring]
  rw [ident] at paid
  exact ⟨_, paid⟩

/-- On this actual signed game both tails of the same original participating price
admit uniform-equilibrium payoffs. The three other players' singleton comparisons
supply the volunteer continuation on the lower tail. -/
theorem two_tails_setParticipantPairReceipt (r : Reward)
    (a : Fin 4 → ℝ) (ap : ∀ i, 0 < a i)
    (axis : (quittingSingletonMatrix r).mulVec a = Pi.single 0 1)
    (det : (quittingSingletonMatrix r).det ≠ 0)
    (blocker : Fin 4) (hb : (1 : Fin 4) ≠ blocker)
    (hblock : quittingSoloReward r blocker 1 ≤ quittingSoloReward r 1 1)
    (hfav : ∀ k : Fin 4, k ≠ 1 → k ≠ 0 → quittingSoloReward r k k < quittingSoloReward r 1 k) :
    ∃ K > (0 : ℝ), ∀ Y : ℝ, K ≤ |Y| → ∃ target,
      (quittingGame (setParticipantPairReceipt r 1 0 Y)).IsUniformEquilibriumPayoff
        none target := by
  obtain ⟨upper, hupper⟩ := Filter.eventually_atTop.mp
    (eventually_uniformPayoff_setParticipantPairReceipt r a ap axis det)
  obtain ⟨lower, hlower⟩ := exists_lowerTail_uniformPayoff_setParticipantPairReceipt
    r 1 0 blocker (by decide) hb hblock hfav
  refine ⟨max 1 (max upper (-lower)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro Y hY
  rcases le_total 0 Y with hy | hy
  · rw [abs_of_nonneg hy] at hY
    exact hupper _ ((le_max_left _ _).trans ((le_max_right _ _).trans hY))
  · rw [abs_of_nonpos hy] at hY
    have := (le_max_right upper (-lower)).trans ((le_max_right 1 _).trans hY)
    exact ⟨_, hlower _ (by linarith)⟩

namespace ParticipantCore

variable (r : Reward) (h a : Fin 3 → ℝ) (s : ℝ)

private def sumRivals (z : Point) := fourShape h a z 1 + fourShape h a z 2 + fourShape h a z 3
private def normalizer (z : Point) := fourShape h a z 1 * sumRivals h a z
private def radialRate (x : ℝ × Point) := x.1 * (x.2.1 / normalizer h a x.2)
private def hazard (x : ℝ × Point) (j : Fin 4) := radialRate h a x * fourShape h a x.2 j
private def coefficient (x : ℝ × Point) := hitSlope (radialRate h a x) (fourShape h a x.2) /
  sumRivals h a x.2 * (1 - hazard h a x 2) * (1 - hazard h a x 3)
private def field (x : ℝ × Point) (i : Fin 3) :=
  radialDisplacement r (radialRate h a x) (fourShape h a x.2) i.castSucc +
    if i = 0 then s * x.2.1 * coefficient h a x else 0
private def correct (x : ℝ × Point) := x.2.2 + (coreMatrix r)⁻¹.mulVec (field r h a s x)

private theorem geometry (r : Reward) (h a : Fin 3 → ℝ) (s : ℝ)
    (hp : ∀ i, 0 < h i) (ap : ∀ i, 0 < a i) :
    (∀ x : ℝ × Point, x.2 ∈ Icc (0 : ℝ) 1 ×ˢ box h a → ContinuousAt (correct r h a s) x) ∧
    (∀ x : ℝ × Point, x.2 ∈ Icc (0 : ℝ) 1 ×ˢ box h a → ContinuousAt (hazard h a) x) ∧
    (∀ x : ℝ × Point, x.2 ∈ Icc (0 : ℝ) 1 ×ˢ box h a → ContinuousAt (radialRate h a) x) := by
  let b := fourShape h a
  let B := Icc (0 : ℝ) 1 ×ˢ box h a
  let D := sumRivals h a
  let N := normalizer h a
  let t := radialRate h a
  let q := hazard h a
  let c := coefficient h a
  let F := field r h a s
  let C := correct r h a s
  have pos {z : Point} (hz : z ∈ B) (i : Fin 3) : 0 < b z i.castSucc :=
    by simpa only [b, fourShape_cast] using shape_pos hp ap hz i
  have Dp {z : Point} (hz : z ∈ B) : 0 < D z :=
    add_pos_of_pos_of_nonneg (add_pos (pos hz 1) (pos hz 2)) (sub_nonneg.mpr hz.1.2)
  have Np {z : Point} (hz : z ∈ B) : 0 < N z := mul_pos (pos hz 1) (Dp hz)
  have bc : Continuous b := cont_fourShape h a
  have bcj (i : Fin 4) := (continuous_apply i).comp bc
  have Dc : Continuous D := ((bcj 1).add (bcj 2)).add (bcj 3)
  have Nc : Continuous N := (bcj 1).mul Dc
  have tc {x : ℝ × Point} (hx : x.2 ∈ B) : ContinuousAt t x :=
    continuous_fst.continuousAt.mul ((continuous_fst.continuousAt.div Nc.continuousAt
      (Np hx).ne').comp continuous_snd.continuousAt)
  have qc {x : ℝ × Point} (hx : x.2 ∈ B) : ContinuousAt q x :=
    continuousAt_pi.mpr fun j => (tc hx).mul (((continuous_apply j).comp bc).comp
      continuous_snd).continuousAt
  have Cc {x : ℝ × Point} (hx : x.2 ∈ B) : ContinuousAt C x := by
    have ct := tc hx
    have cq := qc hx
    have cd := (Dc.comp continuous_snd).continuousAt (x := x)
    have cc : ContinuousAt c x := by
      have cb (j : Fin 4) := ((bcj j).comp continuous_snd).continuousAt (x := x)
      have cp (j : Fin 4) := (continuous_apply j).continuousAt.comp cq
      have step (j : Fin 4) : ContinuousAt (fun z => 1 - t z * b z.2 j) x :=
        continuousAt_const.sub (ct.mul (cb j))
      have hsum := ((cb 1).add ((step 1).mul (cb 2))).add (((step 1).mul (step 2)).mul (cb 3))
      exact (((hsum.div cd (Dp hx).ne').mul (continuousAt_const.sub (cp 2))).mul
        (continuousAt_const.sub (cp 3)))
    have fc : ContinuousAt F x := by
      apply continuousAt_pi.mpr
      intro i
      apply ((continuous_radialDisplacement r i.castSucc).continuousAt.comp
        (ct.prodMk (bc.comp continuous_snd).continuousAt)).add
      by_cases hi : i = 0
      · simp only [ite_eq_left hi]
        exact (continuousAt_const.mul (continuous_fst.comp continuous_snd).continuousAt).mul cc
      · simp only [ite_eq_right hi]
        exact continuousAt_const
    have lin : Continuous (fun v : Fin 3 → ℝ => (coreMatrix r)⁻¹.mulVec v) := by
      unfold Matrix.mulVec dotProduct
      fun_prop
    exact (continuous_snd.comp continuous_snd).continuousAt.add (lin.continuousAt.comp fc)
  exact ⟨fun _ hz => Cc hz, fun _ hz => qc hz, fun _ hz => tc hz⟩

private theorem center (r : Reward) (h a : Fin 3 → ℝ) (s : ℝ)
    (hp : ∀ i, 0 < h i) (ap : ∀ i, 0 < a i)
    (hh : (coreMatrix r).mulVec h = fun i => -quittingSingletonMatrix r i.castSucc 3)
    (ha : (coreMatrix r).mulVec a = Pi.single 0 s) (det : (coreMatrix r).det ≠ 0)
    {z : Point} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ box h a) :
    correct r h a s (0,z) = 0 := by
  let b := fourShape h a
  let B := Icc (0 : ℝ) 1 ×ˢ box h a
  let D := sumRivals h a
  let N := normalizer h a
  let c := coefficient h a
  let F := field r h a s
  let C := correct r h a s
  have pos {z : Point} (hz : z ∈ B) (i : Fin 3) : 0 < b z i.castSucc :=
    by simpa only [b, fourShape_cast] using shape_pos hp ap hz i
  have Dp {z : Point} (hz : z ∈ B) : 0 < D z :=
    add_pos_of_pos_of_nonneg (add_pos (pos hz 1) (pos hz 2)) (sub_nonneg.mpr hz.1.2)
  have Np {z : Point} (hz : z ∈ B) : 0 < N z := mul_pos (pos hz 1) (Dp hz)
  have f0 {z : Point} (hz : z ∈ B) : F (0, z) = -(coreMatrix r).mulVec z.2 := by
    rw [← coreField_zero r h a s hh ha z]
    have cv : c (0, z) = 1 := by
      simp only [c, coefficient, hazard, radialRate, zero_mul, sub_zero, hitSlope, one_mul, mul_one]
      exact div_self (Dp hz).ne'
    funext i
    have sf : survivalFactor 0 = 1 := by simp [survivalFactor, continueMassExcl]
    have hq : hazards h a 0 z = 0 := by ext j; simp [hazards, rate]
    change radialDisplacement r (radialRate h a (0,z)) (fourShape h a z) i.castSucc +
      (if i = 0 then s * z.1 * c (0,z) else 0) = coreField r h a s 0 z i
    simp [coreField, radialRate, rate, hq, cv, sf]
  have C0 {z : Point} (hz : z ∈ B) : C (0,z) = 0 := by
    rw [show C (0,z) = z.2 + (coreMatrix r)⁻¹.mulVec (F (0,z)) from rfl,
      f0 hz, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr det), Matrix.one_mulVec, add_neg_cancel]
  exact C0 hz

private theorem compact_admissible (B : Set Point) (compact : IsCompact B)
    (v : Fin 3 → ℝ) (vp : ∀ i, 0 < v i)
    (C : ℝ × Point → Fin 3 → ℝ) (Q : ℝ × Point → Fin 4 → ℝ)
    (cc : ∀ z ∈ B, ContinuousAt C (0,z)) (qc : ∀ z ∈ B, ContinuousAt Q (0,z))
    (cz : ∀ z ∈ B, C (0,z) = 0) (qz : ∀ z ∈ B, Q (0,z) = 0) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ z ∈ B, C (δ,z) ∈ Icc (-v) v ∧ ∀ i, Q (δ,z) i < 1 := by
  apply compact.eventually_forall_of_forall_eventually
  intro z hz
  have lo (i : Fin 3) := ((continuous_apply i).continuousAt.comp (cc z hz)).eventually_const_lt
    (show -v i < C (0,z) i by rw [cz z hz]; exact neg_lt_zero.mpr (vp i))
  have hi (i : Fin 3) := ((continuous_apply i).continuousAt.comp (cc z hz)).eventually_lt_const
    (show C (0,z) i < v i by rw [cz z hz]; exact vp i)
  have prob (i : Fin 4) := ((continuous_apply i).continuousAt.comp (qc z hz)).eventually_lt_const
    (show Q (0,z) i < 1 by rw [qz z hz]; exact zero_lt_one)
  filter_upwards [Filter.eventually_all.mpr lo, Filter.eventually_all.mpr hi,
    Filter.eventually_all.mpr prob] with x xl xu xq
  exact ⟨⟨fun i => (xl i).le, fun i => (xu i).le⟩, xq⟩

private theorem admissible (r : Reward) (h a : Fin 3 → ℝ) (s : ℝ)
    (hp : ∀ i, 0 < h i) (ap : ∀ i, 0 < a i)
    (hh : (coreMatrix r).mulVec h = fun i => -quittingSingletonMatrix r i.castSucc 3)
    (ha : (coreMatrix r).mulVec a = Pi.single 0 s) (det : (coreMatrix r).det ≠ 0) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ box h a,
      correct r h a s (δ,z) ∈ box h a ∧ ∀ i, hazard h a (δ,z) i < 1 := by
  apply compact_admissible _ (isCompact_Icc.prod isCompact_Icc) _ (radius_pos hp ap)
  · exact fun z hz => (geometry r h a s hp ap).1 (0,z) hz
  · exact fun z hz => (geometry r h a s hp ap).2.1 (0,z) hz
  · exact fun _ hz => center r h a s hp ap hh ha det hz
  · intro z _
    ext i
    simp [hazard, radialRate]

private theorem physical (r : Reward) (h a : Fin 3 → ℝ) (s : ℝ)
    (hp : ∀ i, 0 < h i) (ap : ∀ i, 0 < a i) (det : (coreMatrix r).det ≠ 0)
    (M : ℝ) (mp : 0 < M) (other : Reward)
    (same : ∀ (i : Fin 3) S, other S i.castSucc = setParticipantPairReceipt r 1 0
      (quittingSingletonCollisionReward r 1 0 + s * M) S i.castSucc)
    {z : Point} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ box h a) (fix : correct r h a s (M⁻¹,z) = z.2)
    (i : Fin 3) : quittingDiscountedDisplacement other 0 (hazard h a (M⁻¹,z)) i.castSucc = 0 := by
  let b := fourShape h a
  let B := Icc (0 : ℝ) 1 ×ˢ box h a
  let D := sumRivals h a
  let N := normalizer h a
  let t := radialRate h a
  let q := hazard h a
  let c := coefficient h a
  let F := field r h a s
  let C := correct r h a s
  have pos {z : Point} (hz : z ∈ B) (i : Fin 3) : 0 < b z i.castSucc :=
    by simpa only [b, fourShape_cast] using shape_pos hp ap hz i
  have Dp {z : Point} (hz : z ∈ B) : 0 < D z :=
    add_pos_of_pos_of_nonneg (add_pos (pos hz 1) (pos hz 2)) (sub_nonneg.mpr hz.1.2)
  have Np {z : Point} (hz : z ∈ B) : 0 < N z := mul_pos (pos hz 1) (Dp hz)
  let δ := M⁻¹
  have contact {z : Point} (hz : z ∈ B) (fix : C (δ,z) = z.2) (i : Fin 3) :
      quittingDiscountedDisplacement other 0 (q (δ,z)) i.castSucc = 0 := by
    have zero : (coreMatrix r)⁻¹.mulVec (F (δ,z)) = 0 :=
      add_left_cancel (show z.2 + _ = z.2 + 0 by simpa only [C,correct,F,add_zero] using fix)
    have eq := congrArg (coreMatrix r).mulVec zero
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr det),
      Matrix.one_mulVec, Matrix.mulVec_zero] at eq
    rw [quittingDiscountedDisplacement_congr_recipient _ other _ (same i), participant_displacement]
    have phys := mul_radialDisplacement r (t (δ,z)) (b z) i.castSucc
    have eqi := congrFun eq i
    change radialDisplacement r (t (δ,z)) (b z) i.castSucc +
      (if i = 0 then s * z.1 * c (δ,z) else 0) = 0 at eqi
    have ei : i.castSucc = (0 : Fin 4) ↔ i = 0 :=
      ⟨fun e => Fin.ext (congrArg (fun j : Fin 4 => j.val) e), fun e => by rw [e]; rfl⟩
    change _ = quittingDiscountedDisplacement r 0 (q (δ,z)) i.castSucc at phys
    rw [← phys]
    by_cases hi : i = 0
    · rw [ite_eq_left (ei.mpr hi)]
      rw [ite_eq_left hi] at eqi
      change _ + s * M * (1 - continueMassExcl (fun j => t (δ,z) * b z j) 0) *
        q (δ,z) 1 * (1 - q (δ,z) 2) * (1 - q (δ,z) 3) = 0
      rw [hitSlope_eq]
      have balance : M * t (δ,z) * b z 1 = z.1 / D z := by
        change M * (M⁻¹ * (z.1 / (b z 1 * D z))) * b z 1 = z.1 / D z
        have one : b z 1 ≠ 0 := (pos hz 1).ne'
        field_simp [mp.ne', (Dp hz).ne', one]
      calc
        _ = t (δ,z) * (radialDisplacement r (t (δ,z)) (b z) i.castSucc +
            s * z.1 * c (δ,z)) := by
          dsimp only [q,c,coefficient,hazard,Prod.fst,Prod.snd]
          linear_combination t (δ,z) * s * hitSlope (t (δ,z)) (b z) *
            (1 - t (δ,z) * b z 2) * (1 - t (δ,z) * b z 3) * balance
        _ = 0 := by rw [eqi,mul_zero]
    · simp only [ite_eq_right (fun e => hi (ei.mp e)), ite_eq_right hi, add_zero] at eqi ⊢
      rw [eqi,mul_zero]
  exact contact hz fix i

private theorem blank (r : Reward) (h a : Fin 3 → ℝ) (s δ : ℝ) (w : Fin 3 → ℝ) :
    correct r h a s (δ,(0,w)) = correct r h a s (0,(0,w)) := by
  have eq : field r h a s (δ,(0,w)) = field r h a s (0,(0,w)) := by
    funext i
    simp [field,radialRate]
  unfold correct
  rw [eq]

private theorem lower (r other : Reward) (h a : Fin 3 → ℝ) (s δ : ℝ)
    (hp : ∀ i, 0 < h i) (ap : ∀ i, 0 < a i)
    (hh : (coreMatrix r).mulVec h = fun i => -quittingSingletonMatrix r i.castSucc 3)
    (ha : (coreMatrix r).mulVec a = Pi.single 0 s) (det : (coreMatrix r).det ≠ 0)
    (tangent : 0 < ∑ i : Fin 3, h i * quittingSingletonMatrix other 3 i.castSucc)
    (w : Fin 3 → ℝ) (hw : w ∈ box h a) (fix : correct r h a s (δ,(0,w)) = w) :
    radialDisplacement other (radialRate h a (δ,(0,w))) (fourShape h a (0,w)) 3 < 0 := by
  rw [blank, center r h a s hp ap hh ha det (show ((0 : ℝ),w) ∈ Icc (0 : ℝ) 1 ×ˢ box h a
    from ⟨⟨le_rfl,zero_le_one⟩,hw⟩)] at fix
  subst w
  simpa [radialRate,radialDisplacement_zero,Fin.sum_univ_castSucc,shape,quittingSingletonMatrix]
    using neg_lt_zero.mpr tangent

end ParticipantCore

open ParticipantCore in
/-- A signed core axis gives a participant-price tail even if the observer's
proper equilibrium hazard reaches zero. Its entire original row may be supplied
after the core cutoff, subject to the lower-face singleton comparison. -/
theorem eventually_coreParticipantPairReceipt_freeObserver (r : Reward)
    (h a : Fin 3 → ℝ) (s : ℝ) (hp : ∀ i, 0 < h i) (ap : ∀ i, 0 < a i)
    (hh : (coreMatrix r).mulVec h = fun i => -quittingSingletonMatrix r i.castSucc 3)
    (ha : (coreMatrix r).mulVec a = Pi.single 0 s) (det : (coreMatrix r).det ≠ 0) :
    ∀ᶠ M : ℝ in atTop, ∀ other : Reward,
      (∀ (i : Fin 3) S, other S i.castSucc = setParticipantPairReceipt r 1 0
        (quittingSingletonCollisionReward r 1 0 + s * M) S i.castSucc) →
      0 < ∑ i : Fin 3, h i * quittingSingletonMatrix other 3 i.castSucc →
      ∃ target, (quittingGame other).IsUniformEquilibriumPayoff none target := by
  let b := fourShape h a
  let B := Icc (0 : ℝ) 1 ×ˢ box h a
  let D := sumRivals h a
  let N := normalizer h a
  let t := radialRate h a
  let q := hazard h a
  let C := correct r h a s
  have pos {z : Point} (hz : z ∈ B) (i : Fin 3) : 0 < b z i.castSucc :=
    by simpa only [b, fourShape_cast] using shape_pos hp ap hz i
  have Dp {z : Point} (hz : z ∈ B) : 0 < D z :=
    add_pos_of_pos_of_nonneg (add_pos (pos hz 1) (pos hz 2)) (sub_nonneg.mpr hz.1.2)
  have Np {z : Point} (hz : z ∈ B) : 0 < N z := mul_pos (pos hz 1) (Dp hz)
  filter_upwards [tendsto_inv_atTop_zero.eventually (admissible r h a s hp ap hh ha det),
    eventually_gt_atTop (0 : ℝ)]
    with M adm mp
  intro other same tangent
  let δ := M⁻¹
  have dp : 0 < δ := inv_pos.mpr mp
  have incl {z : Point} (hz : z ∈ Ioc (0 : ℝ) 1 ×ˢ box h a) : z ∈ B :=
    ⟨⟨hz.1.1.le, hz.1.2⟩, hz.2⟩
  have tp {z : Point} (hz : z ∈ Ioc (0 : ℝ) 1 ×ˢ box h a) : 0 < t (δ,z) :=
    mul_pos dp (div_pos hz.1.1 (Np (incl hz)))
  have ne : (box h a).Nonempty :=
    ⟨0, ⟨fun i => neg_nonpos.mpr (radius_pos hp ap i).le, fun i => (radius_pos hp ap i).le⟩⟩
  obtain ⟨_, _, _, root, _, _, paid⟩ :=
    exists_stationaryUniformPayoff_of_coreBox_normalizedObserver other 3 (box h a) ne
      (convex_Icc _ _) isCompact_Icc (fun z => q (δ,z)) (fun z => C (δ,z))
      (fun z hz => (((geometry r h a s hp ap).1 (δ,z) hz).comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)
      (fun z hz => (adm z hz).1)
      (by
        intro z hz i
        refine ⟨mul_nonneg (mul_nonneg dp.le (div_nonneg hz.1.1 (Np hz).le)) ?_,
          ((adm z hz).2 i).le⟩
        cases i using Fin.lastCases with
        | last => exact sub_nonneg.mpr hz.1.2
        | cast i => exact (pos hz i).le)
      (by
        intro z hz i
        have active (k : Fin 3) : 0 < q (δ,z) k.castSucc := mul_pos (tp hz) (pos (incl hz) k)
        by_cases hi : i = 0
        · subst i; exact ⟨1, by decide, active 1⟩
        · exact ⟨0, Ne.symm hi, active 0⟩)
      (by
        intro z hz fix i hi
        cases i using Fin.lastCases with
        | last => exact (hi rfl).elim
        | cast i => exact physical r h a s hp ap det M mp other same hz fix i)
      (fun z => radialDisplacement other (t (δ,z)) (b z) 3)
      (fun z hz => ((continuous_radialDisplacement other 3).continuousAt.comp
        ((((geometry r h a s hp ap).2.2 (δ,z) hz).comp
          (continuousAt_const.prodMk continuousAt_id)).prodMk
          (cont_fourShape h a).continuousAt)).continuousWithinAt)
      (fun z hz => ⟨t (δ,z), tp hz, (mul_radialDisplacement other _ _ 3).symm⟩)
      (lower r other h a s δ hp ap hh ha det tangent)
      (fun w _ => by simp [q,hazard])
  exact ⟨_,paid⟩

end MarkedCorePair

end CyclicSymmetricStationaryGapIVT
end GameTheory
