import UniformEquilibrium.Quitting.Classification.SupportwiseQuittingPremium
import UniformEquilibrium.ProofView.Cooperative.CoalitionalGame.MultilinearExtension
import UniformEquilibrium.Diagnostics.Quitting.FinFourSinglePivotActualSource
import UniformEquilibrium.Diagnostics.Quitting.TerminalSemanticPreemptedOwnerQuadraticMargin
import UniformEquilibrium.Diagnostics.Quitting.Collision.Toggles.SingletonGapFiniteCollisionBudget
import UniformEquilibrium.Quitting.Classification.LCP.ThreeCore.CapDebtBellmanReduction
import UniformEquilibrium.Diagnostics.Quitting.SilentPaddingTwoCutSource
import UniformEquilibrium.Diagnostics.Quitting.ZeroSingletonBehavioralLawProductBase
import Research.Quitting.FinFourProducerAtlas.Source
import UniformEquilibrium.Diagnostics.Quitting.TerminalSemanticLawCarrierCausalization

/-! # Same-point minimum-atom producer regeneration -/

noncomputable section

namespace GameTheory

/-- Repackage any same-fibre positive-law point as a new minimum source while
retaining the exact hard residual and displayed law coordinate. -/
def FinFourMinimumAtomProducer.regeneratedAtLawPoint
    {reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)}
    {bound : ℝ}
    (source : FinFourMinimumAtomProducer reward bound)
    (point : QuittingTerminalSemanticLawPoint (Fin 4))
    (terminal : {S : Finset (Fin 4) // S.Nonempty})
    (hpoint : point ∈ quittingTerminalSemanticLawCarrier reward)
    (hdebt : quittingTerminalSemanticDebtSum point.1 =
      quittingTerminalSemanticDebtSum source.point.1)
    (hmass : 0 < point.2 (some terminal)) :
    FinFourMinimumAtomProducer reward bound := by
  let atom : QuittingMinimumLawCausalSuffixAtom reward point := {
    terminal := terminal
    terminalMass_pos := hmass
    chronology :=
      exists_deep_nearMinimum_capNashChronologies_with_causalSuffixAtom
        reward point terminal hpoint hmass source.inf_pos
          (hdebt.trans source.debt_eq_inf)
  }
  exact {
    residual := source.residual
    point := point
    point_mem := hpoint
    semantic_mem := terminalSemanticLawCarrier_fst_mem_carrier point hpoint
    minimum := by
      intro candidate hcandidate
      rw [hdebt]
      exact source.minimum candidate hcandidate
    inf_pos := source.inf_pos
    debt_eq_inf := hdebt.trans source.debt_eq_inf
    atom := atom
  }

/-- A hard residual has a causalized minimum source whose Never mass is maximal over
all joint laws attaining the global minimum debt. -/
theorem FinFourMinimumAtomProducer.exists_maximumNever_of_hardResidual
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (bound : ℝ) (residual : FinFourQuantitativeFullSupportHardResidual reward bound) :
    ∃ source : FinFourMinimumAtomProducer reward bound, source.residual = residual ∧
      ∀ point ∈ quittingTerminalSemanticLawCarrier reward,
        quittingTerminalSemanticDebtSum point.1 = quittingTerminalDebtSumInf reward →
          point.2 none ≤ source.point.2 none := by
  obtain ⟨base, hresidual⟩ := exists_residual_eq_of_hardResidual reward bound residual
  let face : Set (QuittingTerminalSemanticLawPoint (Fin 4)) :=
    quittingTerminalSemanticLawCarrier reward ∩
      {point | quittingTerminalSemanticDebtSum point.1 = quittingTerminalDebtSumInf reward}
  have hcompact : IsCompact face :=
    (quittingTerminalSemanticLawCarrier_isCompact reward).inter_right
      (isClosed_eq (continuous_quittingTerminalSemanticDebtSum.comp continuous_fst)
        continuous_const)
  have hnonempty : face.Nonempty := ⟨base.point, base.point_mem, base.debt_eq_inf⟩
  obtain ⟨winner, hwin, hmax⟩ := hcompact.exists_isMaxOn hnonempty
    (((continuous_apply none).comp continuous_snd).continuousOn :
      ContinuousOn (fun point : QuittingTerminalSemanticLawPoint (Fin 4) ↦ point.2 none) face)
  have hdebt := hwin.2.trans base.debt_eq_inf.symm
  obtain ⟨terminal, hmass⟩ := exists_positive_finiteLawAtom_of_finFourHardResidual_minimum
    reward bound residual winner hwin.1 (by
      intro candidate hc
      rw [hdebt]
      exact base.minimum candidate hc)
  exact ⟨base.regeneratedAtLawPoint winner terminal hwin.1 hdebt hmass, hresidual,
    fun point hpoint hminimum ↦ hmax ⟨hpoint, hminimum⟩⟩

/-- A fixed increase above the largest Never mass of a minimum forces a uniform
debt excess throughout the joint carrier, including every actual restart profile. -/
theorem FinFourMinimumAtomProducer.exists_debtGap_of_maximumNever
    {reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)} {bound : ℝ}
    (source : FinFourMinimumAtomProducer reward bound)
    (hmax : ∀ point ∈ quittingTerminalSemanticLawCarrier reward,
      quittingTerminalSemanticDebtSum point.1 = quittingTerminalDebtSumInf reward →
        point.2 none ≤ source.point.2 none)
    {threshold : ℝ} (hthreshold : source.point.2 none < threshold) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ point ∈ quittingTerminalSemanticLawCarrier reward,
      threshold ≤ point.2 none →
        quittingTerminalDebtSumInf reward + gap ≤ quittingTerminalSemanticDebtSum point.1 := by
  let slice : Set (QuittingTerminalSemanticLawPoint (Fin 4)) :=
    quittingTerminalSemanticLawCarrier reward ∩ {point | threshold ≤ point.2 none}
  have hcompact : IsCompact slice :=
    (quittingTerminalSemanticLawCarrier_isCompact reward).inter_right
      (isClosed_le continuous_const ((continuous_apply none).comp continuous_snd))
  by_cases hnonempty : slice.Nonempty
  · obtain ⟨winner, hwin, hmin⟩ := hcompact.exists_isMinOn hnonempty
      (continuous_quittingTerminalSemanticDebtSum.comp continuous_fst).continuousOn
    have hle := source.minimum winner.1 (terminalSemanticLawCarrier_fst_mem_carrier winner hwin.1)
    rw [source.debt_eq_inf] at hle
    have hlt := lt_of_le_of_ne hle (fun heq ↦
      hthreshold.not_ge (hwin.2.trans (hmax winner hwin.1 heq.symm)))
    refine ⟨_, sub_pos.mpr hlt, fun point hp ht ↦ ?_⟩
    have hw : quittingTerminalSemanticDebtSum winner.1 ≤ quittingTerminalSemanticDebtSum point.1 :=
      hmin ⟨hp, ht⟩
    linarith
  · exact ⟨1, zero_lt_one, fun point hp ht ↦ (hnonempty ⟨point, hp, ht⟩).elim⟩

namespace FinFourMinimumAtomProducer

open Filter

variable {reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)}
variable {bound : ℝ}

/-- The quadratic cap margin at exact minima persists on a uniform debt sublevel
for all players, independently of the actual profile or restart date. -/
theorem exists_nearMinimum_capMargin (source : FinFourMinimumAtomProducer reward bound)
    (hbound : 0 < bound) (hreward : ∀ S who, |reward S who| ≤ bound) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ pair ∈ quittingTerminalSemanticCarrier reward,
      quittingTerminalSemanticDebtSum pair ≤ quittingTerminalDebtSumInf reward + ε →
      ∀ who, quittingTerminalDebtSumInf reward +
          quittingTerminalDebtSumInf reward ^ 2 / (16 * bound) ≤
        pair.2 who - reward (quittingSingletonTerminal who) who := by
  let m := quittingTerminalDebtSumInf reward
  let bad : Set (QuittingTerminalSemanticPair (Fin 4)) :=
    ⋃ who, {pair | pair.2 who - reward (quittingSingletonTerminal who) who ≤
      m + m ^ 2 / (16 * bound)}
  have hc : IsClosed bad := isClosed_iUnion_of_finite fun who ↦
    isClosed_le (((continuous_apply who).comp continuous_snd).sub continuous_const) continuous_const
  let slab := quittingTerminalSemanticCarrier reward ∩ bad
  have hs : IsCompact slab := (quittingTerminalSemanticCarrier_isCompact reward).inter_right hc
  have hlower (pair) (hp : pair ∈ quittingTerminalSemanticCarrier reward) :
      m ≤ quittingTerminalSemanticDebtSum pair :=
    source.debt_eq_inf.ge.trans (source.minimum pair hp)
  by_cases hex : slab.Nonempty
  · obtain ⟨p, hp, hmin⟩ :=
      hs.exists_isMinOn hex continuous_quittingTerminalSemanticDebtSum.continuousOn
    have hgt : m < quittingTerminalSemanticDebtSum p := by
      refine lt_of_le_of_ne (hlower p hp.1) ?_
      intro he
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp.2
      have hm := positive_minimum_fourPlayer_allOwner_quadraticMargins reward p hp.1
        (fun q hq ↦ he ▸ hlower q hq) (by decide) hbound hreward
        (he ▸ source.inf_pos) i
      change p.2 i - reward (quittingSingletonTerminal i) i ≤ m + m ^ 2 / (16 * bound) at hi
      have hg : m ^ 2 / (16 * bound) < m ^ 2 / (8 * bound) :=
        div_lt_div_of_pos_left (pow_pos source.inf_pos 2) (by positivity) (by linarith)
      have h := hm.1
      rw [← he] at h
      linarith
    refine ⟨(quittingTerminalSemanticDebtSum p - m) / 2, by positivity, ?_⟩
    intro q hq hnear i
    by_contra! hsmall
    have hqbad : q ∈ slab := ⟨hq, Set.mem_iUnion.mpr ⟨i, hsmall.le⟩⟩
    have h := hmin hqbad
    change quittingTerminalSemanticDebtSum p ≤ quittingTerminalSemanticDebtSum q at h
    change quittingTerminalSemanticDebtSum q ≤ m + _ at hnear
    linarith
  · refine ⟨1, zero_lt_one, fun p hp _ i ↦ ?_⟩
    by_contra! hsmall
    exact hex ⟨p, hp, Set.mem_iUnion.mpr ⟨i, hsmall.le⟩⟩

private theorem absorption_le_defect_add_collision (root : Fin 4 → PMF Bool)
    (child : QuittingTerminalSemanticPair (Fin 4)) (hbound : 0 < bound)
    (hreward : ∀ S who, |reward S who| ≤ bound) {level : ℝ} (hlevel : 0 ≤ level)
    (hcap : ∀ who, level ≤ (quittingTerminalSemanticPrefix reward root child).2 who -
      reward (quittingSingletonTerminal who) who) :
    level * quittingRootAbsorptionMass root ≤
      quittingRootTotalNashDefect reward child.2 root +
        8 * bound * quittingRootCollisionMass root := by
  have hwho (i : Fin 4) : level * (root i true).toReal ≤
      quittingRootCoordinateNashDefect reward child.2 root i +
        2 * bound * quittingRootCollisionMass root := by
    let Q := quittingRootQuitPayoff reward child.2 root i
    let W := quittingRootContinuePayoff reward child.2 root i
    have hB := congrFun (congrArg Prod.fst
      (quittingTerminalCapDebtPrefix_projection reward child root)) i
    change (quittingTerminalSemanticPrefix reward root child).2 i = max Q W at hB
    have hmargin := hcap i
    rw [hB] at hmargin
    have hquit := (le_abs_self _).trans
      (abs_quittingRootQuitPayoff_sub_singletonReward_le_two_mul_opponentAbsorptionMass
        reward child.2 root i bound hreward)
    change Q - _ ≤ _ at hquit
    have hcharge := mul_le_mul_of_nonneg_left (show level ≤ max Q W - Q +
        2 * bound * quittingRootOpponentAbsorptionMass root i by linarith) (ENNReal.toReal_nonneg
          (a := root i true))
    have hcollision := mul_le_mul_of_nonneg_left
      (quitProbability_mul_opponentAbsorptionMass_le_collisionMass root i)
      (show 0 ≤ 2 * bound by positivity)
    have hwait := mul_nonneg (ENNReal.toReal_nonneg (a := root i false))
      (sub_nonneg.mpr (le_max_right Q W))
    have hprob := quittingRoot_continueProbability_add_quitProbability root i
    rw [quittingRootCoordinateNashDefect, quittingRootSuccessorPayoff_eq_endpointMix]
    change level * _ ≤ max Q W - (_ * Q + _ * W) + _
    nlinarith only [hcharge, hcollision, hwait, congrArg (· * max Q W) hprob]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hwho i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have habs := mul_le_mul_of_nonneg_left
    (quittingRootAbsorptionMass_le_sum_quitProbability root) hlevel
  apply habs.trans
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hsum
  unfold quittingRootTotalNashDefect
  linarith

private abbrev collisionCoalitions :=
  Finset.univ.filter (fun S : {S : Finset (Fin 4) // S.Nonempty} ↦ 1 < S.val.card)

private def collisionSum (f : {S : Finset (Fin 4) // S.Nonempty} → ℝ) :=
  ∑ S ∈ collisionCoalitions, f S

private theorem collisionSum_absorbed_succ
    (profile : (quittingGame reward).BehaviorProfile) (t : ℕ) :
    collisionSum (quittingAbsorbedMass reward profile (t + 1)) =
      collisionSum (quittingAbsorbedMass reward profile t) + quittingLiveMass reward profile t *
        quittingRootCollisionMass (quittingProfileLiveRoot reward profile t) := by
  unfold collisionSum
  simp_rw [quittingAbsorbedMass_succ_eq_add_stageCoalitionMass]
  rw [Finset.sum_add_distrib]
  congr 1
  simp_rw [quittingStageCoalitionMass, quittingLiveRowCoalitionMass_eq_rootCoalitionMass]
  rw [← Finset.mul_sum, quittingRootCollisionMass_eq_sum_coalitionMass]
  congr 1
/-- For an actual profile, the initial excess debt
and collision probability pay for all absorption, provided that budget is small enough
to keep the actual restarts in the near-minimum sublevel. -/
private theorem absorption_budget (source : FinFourMinimumAtomProducer reward bound)
    (hbound : 0 < bound) (hreward : ∀ S who, |reward S who| ≤ bound)
    {ε b : ℝ} (hε : 0 < ε) (hb : 0 < b)
    (hcap : ∀ pair ∈ quittingTerminalSemanticCarrier reward,
      quittingTerminalSemanticDebtSum pair ≤ quittingTerminalDebtSumInf reward + ε →
      ∀ who, quittingTerminalDebtSumInf reward + b ≤
        pair.2 who - reward (quittingSingletonTerminal who) who)
    (profile : (quittingGame reward).BehaviorProfile)
    (hsmall : quittingTerminalDebtSum reward profile - quittingTerminalDebtSumInf reward +
        8 * bound * collisionSum (fun S ↦ quittingTerminalOutcomeMass reward profile (some S)) <
      min b ε / 2) :
    b * (1 - quittingLiveMassLimit reward profile) ≤
      quittingTerminalDebtSum reward profile - quittingTerminalDebtSumInf reward +
        8 * bound * collisionSum (fun S ↦ quittingTerminalOutcomeMass reward profile (some S)) := by
  let m := quittingTerminalDebtSumInf reward
  let D t := quittingTerminalDebtSum reward (quittingAllContinueProfileSpine reward profile t)
  let S := quittingLiveMass reward profile
  let C t := collisionSum (quittingAbsorbedMass reward profile t)
  let total := collisionSum (fun T ↦ quittingTerminalOutcomeMass reward profile (some T))
  have hCl t : C t ≤ total := Finset.sum_le_sum (fun T _ ↦
    quittingAbsorbedMass_le_limit reward profile t T)
  have hm t : m ≤ D t := quittingTerminalDebtSumInf_le _
  have hs t : 0 ≤ S t := quittingLiveMass_nonneg reward profile t
  have hle t : S t ≤ 1 := quittingLiveMass_le_one reward profile t
  have hM : 0 ≤ 8 * bound := by positivity
  change D 0 - m + 8 * bound * total < min b ε / 2 at hsmall
  have account (t : ℕ) :
      S t * (D t - m) + b * (1 - S t) ≤ D 0 - m + 8 * bound * C t := by
    induction t with
    | zero => simp [S, C, collisionSum]
    | succ t ih =>
      have htransfer := mul_le_mul_of_nonneg_left (hCl t) hM
      have hbudget : S t * (D t - m) + b * (1 - S t) ≤ D 0 - m + 8 * bound * total :=
        ih.trans (add_le_add_right htransfer _)
      have hhalf : (1 / 2 : ℝ) ≤ S t := by
        have hpay := mul_nonneg (hs t) (sub_nonneg.mpr (hm t))
        have hused : b * (1 - S t) < b / 2 := by linarith [min_le_left b ε]
        by_contra! hbad
        nlinarith [mul_pos hb (sub_pos.mpr hbad)]
      have hreach := mul_le_mul_of_nonneg_right hhalf hε.le
      have hnear : D t ≤ m + ε := by
        have hpaid : S t * (D t - m) < S t * ε := by
          linarith [mul_nonneg hb.le (sub_nonneg.mpr (hle t)), min_le_right b ε]
        by_contra! hlarge
        linarith [mul_le_mul_of_nonneg_left (show ε ≤ D t - m by linarith) (hs t)]
      let root := quittingProfileLiveRoot reward profile t
      let child := quittingTerminalSemanticPair reward
        (quittingAllContinueProfileSpine reward profile (t + 1))
      have hstep := quittingTerminalSemanticPair_spine_eq_prefix reward profile t
      have hgate := hcap _ (quittingTerminalSemanticPair_mem_carrier reward
        (quittingAllContinueProfileSpine reward profile t)) hnear
      rw [hstep] at hgate
      have hrow := absorption_le_defect_add_collision root child hbound hreward
        (add_nonneg source.inf_pos.le hb.le) hgate
      have hdebt := congrArg quittingTerminalSemanticDebtSum hstep
      rw [quittingTerminalSemanticDebtSum_prefix_eq_continueMass_mul_add_capDefect] at hdebt
      change D t = quittingStationaryContinueMass root * D (t + 1) +
        quittingRootTotalNashDefect reward child.2 root at hdebt
      have hfactor : S (t + 1) = S t * quittingStationaryContinueMass root := by
        dsimp only [S, root]
        rw [quittingLiveMass_succ, quittingJointContinueMass_eq_stationaryContinueMass]
      have hcollision := collisionSum_absorbed_succ (reward := reward) profile t
      change C (t + 1) = C t + S t * quittingRootCollisionMass root at hcollision
      change (m + b) * (1 - quittingStationaryContinueMass root) ≤ _ at hrow
      rw [hfactor, hcollision]
      nlinarith only [ih, mul_le_mul_of_nonneg_left hrow (hs t),
        congrArg (S t * ·) hdebt]
  have hfinite (t : ℕ) : b * (1 - S t) ≤ D 0 - m + 8 * bound * total := by
    have hc := mul_le_mul_of_nonneg_left (hCl t) hM
    linarith [account t, mul_nonneg (hs t) (sub_nonneg.mpr (hm t))]
  exact le_of_tendsto'
    ((tendsto_const_nhds.sub (tendsto_quittingLiveMass reward profile)).const_mul b) hfinite

/-- Near the minimum, any actual calendar with a fixed positive probability of eventual
absorption has a uniformly reached date with a uniformly positive collision probability.
The debt at that date is still at most the original profile's debt. -/
theorem exists_reached_collision_at_nearMinimum
    (source : FinFourMinimumAtomProducer reward bound)
    (hbound : 0 < bound) (hreward : ∀ S who, |reward S who| ≤ bound)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ profile : (quittingGame reward).BehaviorProfile,
      quittingTerminalDebtSum reward profile ≤ quittingTerminalDebtSumInf reward + ε →
      ρ ≤ 1 - quittingLiveMassLimit reward profile →
      ∃ t : ℕ, 1 / 2 ≤ quittingLiveMass reward profile t ∧
        quittingTerminalDebtSum reward (quittingAllContinueProfileSpine reward profile t) ≤
          quittingTerminalDebtSum reward profile ∧
        c ≤ quittingRootCollisionMass (quittingProfileLiveRoot reward profile t) := by
  let m := quittingTerminalDebtSumInf reward
  let b := m ^ 2 / (16 * bound)
  have hb : 0 < b := div_pos (pow_pos source.inf_pos 2) (by positivity)
  let k := b / (16 * bound)
  have hk : 0 < k := div_pos hb (by positivity)
  have hkb : 8 * bound * k = b / 2 := by
    dsimp only [k]
    field_simp
    ring
  obtain ⟨η, hη, hgate⟩ := source.exists_nearMinimum_capMargin hbound hreward
  let ε := min η (min (b / 8) (b * ρ / 8))
  refine ⟨ε, k ^ 2 / 6, lt_min hη (lt_min (by positivity) (by positivity)), by positivity, ?_⟩
  intro profile hnear habs
  let S := quittingLiveMass reward profile
  let D t := quittingTerminalDebtSum reward (quittingAllContinueProfileSpine reward profile t)
  let root := quittingProfileLiveRoot reward profile
  change D 0 ≤ m + ε at hnear
  have hm t : m ≤ D t := quittingTerminalDebtSumInf_le _
  have hεη : ε ≤ η := min_le_left _ _
  have hεb : ε ≤ b / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hερ : ε ≤ b * ρ / 8 := (min_le_right _ _).trans (min_le_right _ _)
  by_contra! hnone
  have account (t : ℕ) : D t + b / 4 * (1 - S t) ≤ D 0 := by
    induction t with
    | zero => simp [S]
    | succ t ih =>
      have hS := quittingLiveMass_le_one reward profile t
      change S t ≤ 1 at hS
      have hdebt : D t ≤ D 0 := by
        linarith [mul_nonneg (show 0 ≤ b / 4 by positivity) (sub_nonneg.mpr hS)]
      have hreach : 1 / 2 ≤ S t := by
        by_contra! hl
        nlinarith [hm t, mul_pos hb (sub_pos.mpr hl)]
      have hc := hnone t hreach hdebt
      let z := quittingRootAbsorptionMass (root t)
      let C := quittingRootCollisionMass (root t)
      have hC : C ≤ k * z := by
        by_cases hz : z ≤ k / 6
        · have hs := quittingRootCollisionMass_le_choose_card_mul_absorption_sq (root t)
          change C ≤ (6 : ℝ) * z ^ 2 at hs
          nlinarith [mul_nonneg (quittingRootAbsorptionMass_nonneg (root t))
            (sub_nonneg.mpr hz)]
        · change _ < _ at hc
          nlinarith [mul_pos hk (sub_pos.mpr (lt_of_not_ge hz))]
      let child := quittingTerminalSemanticPair reward
        (quittingAllContinueProfileSpine reward profile (t + 1))
      have hstep := quittingTerminalSemanticPair_spine_eq_prefix reward profile t
      have hgate' := hgate _ (quittingTerminalSemanticPair_mem_carrier reward
        (quittingAllContinueProfileSpine reward profile t))
        (show D t ≤ m + η by linarith)
      rw [hstep] at hgate'
      have hrow := absorption_le_defect_add_collision (root t) child hbound hreward
        (add_nonneg source.inf_pos.le hb.le) hgate'
      have hcharge := mul_le_mul_of_nonneg_left hC (show 0 ≤ 8 * bound by positivity)
      rw [← mul_assoc, hkb] at hcharge
      have hupdate := congrArg quittingTerminalSemanticDebtSum hstep
      rw [quittingTerminalSemanticDebtSum_prefix_eq_continueMass_mul_add_capDefect] at hupdate
      change D t = quittingStationaryContinueMass (root t) * D (t + 1) +
        quittingRootTotalNashDefect reward child.2 (root t) at hupdate
      have hzdef : quittingStationaryContinueMass (root t) = 1 - z := by
        dsimp [z, quittingRootAbsorptionMass]
        ring
      rw [hzdef] at hupdate
      change (m + b) * z ≤ quittingRootTotalNashDefect reward child.2 (root t) + 8 * bound * C
        at hrow
      have hz := quittingRootAbsorptionMass_nonneg (root t)
      have hz1 := quittingRootAbsorptionMass_le_one (root t)
      change 0 ≤ z at hz
      change z ≤ 1 at hz1
      have htail : D (t + 1) ≤ D t := by
        by_contra! h
        by_cases he : z = 0
        · rw [he] at hrow hcharge hupdate
          linarith
        have hzpos := lt_of_le_of_ne hz (Ne.symm he)
        nlinarith only [h, mul_pos hb hzpos, mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr h.le),
          hrow, hcharge, hupdate, hdebt, hnear, hεb, hz, hb,
          mul_nonneg hz (show 0 ≤ m + b / 8 - D t by linarith)]
      have hSnext : S (t + 1) = S t * (1 - z) := by
        dsimp only [S, z, root, quittingRootAbsorptionMass]
        rw [quittingLiveMass_succ, quittingJointContinueMass_eq_stationaryContinueMass]
        ring
      rw [hSnext]
      nlinarith only [ih, hrow, hcharge, hupdate, mul_nonneg hb.le hz,
        mul_nonneg hz (show 0 ≤ m + b / 8 - D (t + 1) by linarith),
        mul_nonneg (mul_nonneg hb.le hz) (sub_nonneg.mpr hS)]
  have hfin (t : ℕ) : b / 4 * (1 - S t) ≤ ε := by linarith [hm t, account t]
  have hlim := le_of_tendsto'
    ((tendsto_const_nhds.sub (tendsto_quittingLiveMass reward profile)).const_mul (b / 4)) hfin
  nlinarith [mul_le_mul_of_nonneg_left habs hb.le, mul_pos hb hρ]

/-- Every four-player hard-residual minimum law assigns positive probability to
a nonsingleton coalition on that very law. -/
theorem exists_positive_nonsingleton (source : FinFourMinimumAtomProducer reward bound)
    (hbound : 0 < bound) (hreward : ∀ S who, |reward S who| ≤ bound) :
    ∃ terminal : {S : Finset (Fin 4) // S.Nonempty},
      1 < terminal.val.card ∧ 0 < source.point.2 (some terminal) := by
  classical
  let m := quittingTerminalDebtSumInf reward
  let b := m ^ 2 / (16 * bound)
  have hb : 0 < b := div_pos (pow_pos source.inf_pos 2) (by positivity)
  obtain ⟨ε, hε, hcap⟩ := source.exists_nearMinimum_capMargin hbound hreward
  obtain ⟨profiles, hp⟩ :=
    exists_behaviorProfile_sequence_joint_tendsto_of_mem_terminalSemanticLawCarrier
      reward source.point source.point_mem
  have hlaw (outcome : QuittingTerminalOutcome (Fin 4)) :
      Tendsto (fun n ↦ quittingTerminalOutcomeMass reward (profiles n) outcome) atTop
        (nhds (source.point.2 outcome)) :=
    (((continuous_apply outcome).comp continuous_snd).tendsto source.point).comp hp
  have hν : Tendsto (fun n ↦ quittingLiveMassLimit reward (profiles n)) atTop
      (nhds (source.point.2 none)) := hlaw none
  have hD : Tendsto (fun n ↦ quittingTerminalDebtSum reward (profiles n)) atTop (nhds m) := by
    rw [show m = quittingTerminalSemanticDebtSum source.point.1 from source.debt_eq_inf.symm]
    simp only [quittingTerminalDebtSum_eq_terminalSemanticDebtSum]
    exact continuous_quittingTerminalSemanticDebtSum.tendsto _ |>.comp
      (continuous_fst.tendsto source.point |>.comp hp)
  have hmass := GameTheory.Math.Probability.mem_simplexWeights.mp
    (terminalSemanticLawCarrier_mass_mem_stdSimplex source.point source.point_mem)
  have hne : source.point.2 none < 1 := by
    have htotal := hmass.2
    rw [Fintype.sum_option] at htotal
    have hterm := Finset.single_le_sum (s := Finset.univ) (f := fun S ↦ source.point.2 (some S))
      (fun S _ ↦ hmass.1 (some S)) (Finset.mem_univ source.atom.terminal)
    linarith [source.atom.terminalMass_pos]
  by_contra! hnone
  have hzero : collisionSum (fun S ↦ source.point.2 (some S)) = 0 := by
    apply Finset.sum_eq_zero
    intro S hS
    exact le_antisymm (hnone S (Finset.mem_filter.mp hS).2) (hmass.1 _)
  let cost n := quittingTerminalDebtSum reward (profiles n) - m + 8 * bound *
    collisionSum (fun S ↦ quittingTerminalOutcomeMass reward (profiles n) (some S))
  have hC : Tendsto (fun n ↦ collisionSum
      (fun S ↦ quittingTerminalOutcomeMass reward (profiles n) (some S))) atTop (nhds 0) := by
    rw [← hzero]
    exact tendsto_finsetSum collisionCoalitions (fun S _ ↦ hlaw (some S))
  have hcost : Tendsto cost atTop (nhds 0) := by
    simpa [cost] using (hD.sub_const m).add (hC.const_mul (8 * bound))
  have hsmall := hcost.eventually_lt_const (half_pos (lt_min hb hε))
  have hbudget : ∀ᶠ n in atTop,
      b * (1 - quittingLiveMassLimit reward (profiles n)) ≤ cost n := by
    filter_upwards [hsmall] with n hn
    exact source.absorption_budget hbound hreward hε hb hcap (profiles n) hn
  have hlimit := le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub hν).const_mul b) hcost hbudget
  exact (mul_pos hb (sub_pos.mpr hne)).not_ge hlimit

end FinFourMinimumAtomProducer

/-- Every minimum joint law of a failed four-player table charges some nonsingleton,
including minima whose probability of perpetual play is zero. -/
theorem exists_positive_nonsingleton_of_finFour_minimumLaw
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (hno : ¬∃ payoff : Payoff (Fin 4),
      (quittingGame reward).IsUniformEquilibriumPayoff none payoff)
    (point : QuittingTerminalSemanticLawPoint (Fin 4))
    (hpoint : point ∈ quittingTerminalSemanticLawCarrier reward)
    (hminimum : quittingTerminalSemanticDebtSum point.1 = quittingTerminalDebtSumInf reward) :
    ∃ terminal : {S : Finset (Fin 4) // S.Nonempty},
      1 < terminal.val.card ∧ 0 < point.2 (some terminal) := by
  obtain ⟨M, hM, hreward⟩ := exists_quittingRewardBound reward
  have hbound S who : |reward S who| ≤ M + 1 := by linarith [hreward S who]
  obtain ⟨residual⟩ := nonempty_finFourQuantitativeFullSupportHardResidual_of_no_uniformPayoff
    reward hbound hno
  obtain ⟨base⟩ := FinFourMinimumAtomProducer.nonempty_of_hardResidual reward (M + 1) residual
  obtain ⟨terminal, hmass⟩ := exists_positive_finiteLawAtom_of_finFourHardResidual_minimum
    reward (M + 1) residual point hpoint (by
      intro candidate hc
      rw [hminimum, ← base.debt_eq_inf]
      exact base.minimum candidate hc)
  let source := base.regeneratedAtLawPoint point terminal hpoint
    (hminimum.trans base.debt_eq_inf.symm) hmass
  exact source.exists_positive_nonsingleton (by positivity) hbound

/-- On any failed original four-player table every sufficiently near-minimizing calendar
pays a fixed positive amount of probability to one nonsingleton coalition on a single
date, while the restart debt is still at most its initial value. At that date either the next
restart has excess debt or a one-date behavioral edit earns a uniform payoff gain. -/
theorem exists_funded_stageCoalition_of_no_uniformPayoff
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (hno : ¬∃ payoff : Payoff (Fin 4),
      (quittingGame reward).IsUniformEquilibriumPayoff none payoff) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ profile : (quittingGame reward).BehaviorProfile,
      quittingTerminalDebtSum reward profile ≤ quittingTerminalDebtSumInf reward + ε →
      ∃ (t : ℕ) (T : {S : Finset (Fin 4) // S.Nonempty}), 1 < T.val.card ∧
        1 / 2 ≤ quittingLiveMass reward profile t ∧
        quittingTerminalDebtSum reward (quittingAllContinueProfileSpine reward profile t) ≤
          quittingTerminalDebtSum reward profile ∧
        c ≤ quittingStageCoalitionMass reward profile t T ∧
        (c * quittingTerminalDebtSumInf reward / 2 ≤
            quittingSpineDebtExcess reward profile (quittingTerminalDebtSumInf reward) (t + 1) ∨
          ∃ (who : Fin 4) (action : Bool), c * quittingTerminalDebtSumInf reward / 8 ≤
            quittingTerminalPayoff reward (Function.update profile who
              (quittingStagePureEndpointBehaviorDeviation reward profile who t action)) who -
              quittingTerminalPayoff reward profile who) := by
  classical
  obtain ⟨B, hB, hR⟩ := exists_quittingRewardBound reward
  let M := B + 1
  have hM : 0 < M := by dsimp [M]; linarith
  have hbound S i : |reward S i| ≤ M := by dsimp [M]; linarith [hR S i]
  obtain ⟨residual, pivot, hpivot, _⟩ :=
    exists_finFourHardResidual_and_positiveSingletonPivot_of_no_uniformPayoff reward hbound hno
  obtain ⟨source⟩ := FinFourMinimumAtomProducer.nonempty_of_hardResidual reward M residual
  let m := quittingTerminalDebtSumInf reward
  let b := m ^ 2 / (16 * M)
  have hb : 0 < b := div_pos (pow_pos source.inf_pos 2) (by positivity)
  obtain ⟨η, hη, hcap⟩ := source.exists_nearMinimum_capMargin hM hbound
  obtain ⟨ε, c, hε, hc, hmark⟩ := source.exists_reached_collision_at_nearMinimum hM hbound
    (div_pos (half_pos hb) hM)
  refine ⟨min ε (min η (b / 2)), c / 22, lt_min hε (lt_min hη (half_pos hb)), by positivity, ?_⟩
  intro profile hnear
  have hD : quittingTerminalDebtSum reward profile ≤ m + min η (b / 2) :=
    hnear.trans (add_le_add_right (min_le_right _ _) _)
  have hgap := hcap _ (quittingTerminalSemanticPair_mem_carrier reward profile)
    (hD.trans (add_le_add_right (min_le_left _ _) _)) pivot
  have hdebt : quittingTerminalDeviationDebt reward profile pivot ≤
      quittingTerminalDebtSum reward profile :=
    Finset.single_le_sum (fun who _ ↦ quittingTerminalDeviationDebt_nonneg reward profile who)
      (Finset.mem_univ pivot)
  have hp := (le_abs_self _).trans (abs_quittingTerminalPayoff_le_absorbedMass
    reward profile pivot hbound)
  change m + b ≤ quittingContinuationBestResponseValue reward profile pivot - _ at hgap
  unfold quittingTerminalDeviationDebt at hdebt
  have hρ : b / 2 / M ≤ 1 - quittingLiveMassLimit reward profile := by
    apply (div_le_iff₀ hM).mpr
    linarith [min_le_right η (b / 2)]
  obtain ⟨t, ht, hd, hC⟩ := hmark profile
    (hnear.trans (add_le_add_right (min_le_left _ _) _)) hρ
  let root := quittingProfileLiveRoot reward profile t
  let coal := Finset.univ.filter (fun S : Finset (Fin 4) ↦ 2 ≤ S.card)
  have hcard : coal.card = 11 := by decide
  obtain ⟨T, hT, hmax⟩ := coal.exists_max_image (quittingRootCoalitionMass root)
    (Finset.card_pos.mp (by omega))
  have hTcard := (Finset.mem_filter.mp hT).2
  have hsum := Finset.sum_le_sum hmax
  change (∑ S ∈ coal, quittingRootCoalitionMass root S) ≤
    ∑ _S ∈ coal, quittingRootCoalitionMass root T at hsum
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum
  change c ≤ ∑ S ∈ coal, quittingRootCoalitionMass root S at hC
  let TT : {S : Finset (Fin 4) // S.Nonempty} := ⟨T, Finset.card_pos.mp (by omega)⟩
  have hpaid : c / 22 ≤ quittingStageCoalitionMass reward profile t TT := by
    rw [quittingStageCoalitionMass, quittingLiveRowCoalitionMass_eq_rootCoalitionMass]
    change c / 22 ≤ quittingLiveMass reward profile t * quittingRootCoalitionMass root T
    norm_num at hsum
    nlinarith only [hC, hsum,
      mul_nonneg (sub_nonneg.mpr ht) (quittingRootCoalitionMass_nonneg root T)]
  refine ⟨t, TT, hTcard, ht, hd, hpaid, ?_⟩
  have hsplit := quittingFinFourLiveWeightedCollisionTransfer_tailEscape_or_endpointGain
    reward source.point.1 profile t TT source.semantic_mem source.minimum source.minimumDebt_pos
    hTcard ((by positivity : 0 < c / 22).trans_le hpaid)
  dsimp only at hsplit
  rw [source.debt_eq_inf] at hsplit
  have hscale := mul_le_mul_of_nonneg_right hpaid source.inf_pos.le
  rcases hsplit with he | ⟨who, _, _, hg⟩
  · left
    have hnonneg : 0 ≤ quittingSpineDebtExcess reward profile m (t + 1) :=
      sub_nonneg.mpr (quittingTerminalDebtSumInf_le _)
    have hle := mul_le_of_le_one_left hnonneg (quittingLiveMass_le_one reward profile t)
    change _ ≤ quittingSpineDebtExcess reward profile m (t + 1)
    change _ ≤ quittingLiveMass reward profile t * quittingSpineDebtExcess reward profile m _ at he
    linarith
  · right
    refine ⟨who, _, le_trans ?_ hg⟩
    linarith

open Filter

private abbrev Terminal := {S : Finset (Fin 4) // S.Nonempty}

variable {reward : Terminal → Payoff (Fin 4)}

/-- Participant gains over their singleton rewards, net of the minimum-debt charge
for the additional quitters in the same first exit. -/
def quittingNetParticipantSurplus
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (terminal : {S : Finset (Fin 4) // S.Nonempty}) : ℝ :=
  (∑ i ∈ terminal.val, (reward terminal i - reward (quittingSingletonTerminal i) i)) -
    (terminal.val.card - 1 : ℝ) * quittingTerminalDebtSumInf reward

private theorem sum_terminals (f : Finset (Fin 4) → ℝ) :
    (∑ T : Terminal, f T.val) = ∑ S ∈ Finset.univ.erase ∅, f S := by
  symm
  exact Finset.sum_subtype _ (fun S ↦ by simp [Finset.nonempty_iff_ne_empty]) _

private theorem terminal_marginal (root : Fin 4 → PMF Bool) (i : Fin 4) :
    (∑ T ∈ Finset.univ.filter (fun T : Terminal ↦ i ∈ T.val), quittingRootCoalitionMass root T.val)
      = (root i true).toReal := by
  classical
  let f (S : Finset (Fin 4)) := if i ∈ S then quittingRootCoalitionMass root S else 0
  rw [Finset.sum_filter]
  change (∑ T : Terminal, f T.val) = _
  rw [sum_terminals]
  have h := Math.PMFProduct.sum_coalitionMass_supersets (quittingRootQuitRates root) {i}
  simp only [Finset.singleton_subset_iff, Finset.prod_singleton, Finset.sum_filter] at h
  change (∑ S, f S) = (root i true).toReal at h
  rw [← h, ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ ∅)]
  simp [f]

private theorem participant_surplus_balance
    (root : Fin 4 → PMF Bool) (child : QuittingTerminalSemanticPair (Fin 4)) :
    (∑ T : Terminal, quittingRootCoalitionMass root T.val *
      quittingNetParticipantSurplus reward T) =
      (∑ i, (root i true).toReal *
        (quittingRootQuitPayoff reward child.2 root i - reward (quittingSingletonTerminal i) i -
          quittingTerminalDebtSumInf reward)) +
        quittingTerminalDebtSumInf reward * quittingRootAbsorptionMass root := by
  classical
  let m := quittingTerminalDebtSumInf reward
  let P (T : Terminal) := quittingRootCoalitionMass root T.val
  let v (T : Terminal) i := reward T i - reward (quittingSingletonTerminal i) i - m
  have hm (i : Fin 4) :
      (root i true).toReal * (quittingRootQuitPayoff reward child.2 root i -
          reward (quittingSingletonTerminal i) i - m) =
        ∑ T ∈ Finset.univ.filter (fun T : Terminal ↦ i ∈ T.val), P T * v T i := by
    rw [quittingRootQuitPayoff_continuation_invariant reward child.2 0 root i, mul_sub,
      quittingQuitProbability_mul_quitPremium_eq_sum_terminalPremium,
      ← terminal_marginal root i, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun T _ ↦ (mul_sub _ _ _).symm
  have hsum : (∑ i, ∑ T ∈ Finset.univ.filter (fun T : Terminal ↦ i ∈ T.val), P T * v T i) =
      ∑ T : Terminal, P T * ∑ i ∈ T.val, v T i := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro T _
    rw [Finset.mul_sum, ← Finset.sum_filter]
    simp
  have habs : (∑ T : Terminal, P T) = quittingRootAbsorptionMass root := by
    dsimp only [P]
    rw [sum_terminals, quittingRootAbsorptionMass_eq_one_sub_continueMass]
    exact Math.PMFProduct.sum_coalitionMass_nonempty _
  rw [show quittingTerminalDebtSumInf reward = m from rfl]
  simp_rw [hm]
  rw [hsum, ← habs, mul_comm m, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T _
  dsimp only [quittingNetParticipantSurplus, v, P, m]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

private theorem participant_surplus_lower (profile : (quittingGame reward).BehaviorProfile)
    (t : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (hcap : ∀ i, quittingTerminalDebtSumInf reward + b ≤
      (quittingTerminalSemanticPair reward (quittingAllContinueProfileSpine reward profile t)).2 i -
        reward (quittingSingletonTerminal i) i) :
    let root := quittingProfileLiveRoot reward profile t
    let m := quittingTerminalDebtSumInf reward
    b * quittingRootAbsorptionMass root + m -
        quittingTerminalDebtSum reward (quittingAllContinueProfileSpine reward profile t) ≤
      ∑ T : Terminal, quittingRootCoalitionMass root T.val * quittingNetParticipantSurplus reward T
    := by
  dsimp only
  let root := quittingProfileLiveRoot reward profile t
  let child := quittingTerminalSemanticPair reward
    (quittingAllContinueProfileSpine reward profile (t + 1))
  let m := quittingTerminalDebtSumInf reward
  have hstep := quittingTerminalSemanticPair_spine_eq_prefix reward profile t
  rw [hstep] at hcap
  have hterm (i : Fin 4) : (root i true).toReal * b ≤
      (root i true).toReal * (quittingRootQuitPayoff reward child.2 root i -
        reward (quittingSingletonTerminal i) i - m) +
        quittingRootCoordinateNashDefect reward child.2 root i := by
    let Q := quittingRootQuitPayoff reward child.2 root i
    let W := quittingRootContinuePayoff reward child.2 root i
    have hB := congrFun (congrArg Prod.fst
      (quittingTerminalCapDebtPrefix_projection reward child root)) i
    change (quittingTerminalSemanticPrefix reward root child).2 i = max Q W at hB
    have hmargin := hcap i
    change m + b ≤ (quittingTerminalSemanticPrefix reward root child).2 i - _ at hmargin
    rw [hB] at hmargin
    have hpay := mul_le_mul_of_nonneg_left hmargin (ENNReal.toReal_nonneg (a := root i true))
    have hwait := mul_nonneg (ENNReal.toReal_nonneg (a := root i false))
      (sub_nonneg.mpr (le_max_right Q W))
    have hprob := congrArg (· * max Q W)
      (quittingRoot_continueProbability_add_quitProbability root i)
    rw [quittingRootCoordinateNashDefect, quittingRootSuccessorPayoff_eq_endpointMix]
    change _ ≤ (root i true).toReal * (Q - _ - m) + (max Q W - (_ * Q + _ * W))
    nlinarith only [hpay, hwait, hprob]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hterm i)
  rw [← Finset.sum_mul, Finset.sum_add_distrib] at hs
  have hscale := mul_le_mul_of_nonneg_right
    (quittingRootAbsorptionMass_le_sum_quitProbability root) hb
  have hdebt := congrArg quittingTerminalSemanticDebtSum hstep
  rw [quittingTerminalSemanticDebtSum_prefix_eq_continueMass_mul_add_capDefect] at hdebt
  change quittingTerminalDebtSum reward (quittingAllContinueProfileSpine reward profile t) =
    quittingStationaryContinueMass root * quittingTerminalSemanticDebtSum child +
      quittingRootTotalNashDefect reward child.2 root at hdebt
  have hchild : m ≤ quittingTerminalSemanticDebtSum child := quittingTerminalDebtSumInf_le _
  have hremain := mul_le_mul_of_nonneg_left hchild (quittingStationaryContinueMass_nonneg root)
  rw [participant_surplus_balance (child := child)]
  change b * quittingRootAbsorptionMass root + m - _ ≤ _ + m * quittingRootAbsorptionMass root
  unfold quittingRootAbsorptionMass at hscale ⊢
  unfold quittingRootTotalNashDefect at hdebt
  nlinarith only [hs, hscale, hdebt, hremain]

/-- A failed original table forces simultaneous physical mass and strictly positive net
participant surplus for one coalition at one reached near-minimum date. The same date
retains the next-debt or one-date payoff-gain alternative. -/
theorem exists_funded_positive_surplus_stageCoalition_of_no_uniformPayoff
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (hno : ¬∃ payoff : Payoff (Fin 4),
      (quittingGame reward).IsUniformEquilibriumPayoff none payoff) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ profile : (quittingGame reward).BehaviorProfile,
      quittingTerminalDebtSum reward profile ≤ quittingTerminalDebtSumInf reward + ε →
      ∃ (t : ℕ) (T : {S : Finset (Fin 4) // S.Nonempty}), 1 < T.val.card ∧
        1 / 2 ≤ quittingLiveMass reward profile t ∧
        quittingTerminalDebtSum reward (quittingAllContinueProfileSpine reward profile t) ≤
          quittingTerminalDebtSum reward profile ∧
        c ≤ quittingStageCoalitionMass reward profile t T ∧
        c ≤ quittingNetParticipantSurplus reward T ∧
        (c * quittingTerminalDebtSumInf reward / 2 ≤
            quittingSpineDebtExcess reward profile (quittingTerminalDebtSumInf reward) (t + 1) ∨
          ∃ (who : Fin 4) (action : Bool), c * quittingTerminalDebtSumInf reward / 8 ≤
            quittingTerminalPayoff reward (Function.update profile who
              (quittingStagePureEndpointBehaviorDeviation reward profile who t action)) who -
              quittingTerminalPayoff reward profile who) := by
  classical
  obtain ⟨B, hB, hR⟩ := exists_quittingRewardBound reward
  let M := B + 1
  have hM : 0 < M := by dsimp [M]; linarith
  have hbound S i : |reward S i| ≤ M := by dsimp [M]; linarith [hR S i]
  obtain ⟨residual⟩ := nonempty_finFourQuantitativeFullSupportHardResidual_of_no_uniformPayoff
    reward hbound hno
  obtain ⟨source⟩ := FinFourMinimumAtomProducer.nonempty_of_hardResidual reward M residual
  let m := quittingTerminalDebtSumInf reward
  let b := m ^ 2 / (16 * M)
  have hb : 0 < b := div_pos (pow_pos source.inf_pos 2) (by positivity)
  obtain ⟨η, hη, hgate⟩ := source.exists_nearMinimum_capMargin hM hbound
  obtain ⟨ε, c, hε, hc, hmark⟩ := exists_funded_stageCoalition_of_no_uniformPayoff reward hno
  let J := quittingNetParticipantSurplus reward
  let L := 1 + ∑ T : Terminal, |J T|
  have hL : 0 < L := by dsimp [L]; positivity
  let k := b * c / 30
  have hk : 0 < k := by dsimp [k]; positivity
  let a := min c (min k (k / L / 2))
  have ha : 0 < a := lt_min hc (lt_min hk (by positivity))
  refine ⟨min ε (min η (b * c / 2)), a, lt_min hε (lt_min hη (by positivity)), ha, ?_⟩
  intro profile hnear
  have hbudget : quittingTerminalDebtSum reward profile ≤ m + min η (b * c / 2) :=
    hnear.trans (add_le_add_right (min_le_right _ _) _)
  obtain ⟨t, S, _, ht, hd, hpaid, hsplit⟩ := hmark profile
    (hnear.trans (add_le_add_right (min_le_left _ _) _))
  let root := quittingProfileLiveRoot reward profile t
  let P (T : Terminal) := quittingRootCoalitionMass root T.val
  have hP0 (T : Terminal) : 0 ≤ P T := quittingRootCoalitionMass_nonneg root _
  have hPz (T : Terminal) : P T ≤ quittingRootAbsorptionMass root :=
    quittingRootCoalitionMass_le_absorptionMass_of_nonempty root T.val T.property
  have hz : c ≤ quittingRootAbsorptionMass root := by
    rw [quittingStageCoalitionMass, quittingLiveRowCoalitionMass_eq_rootCoalitionMass] at hpaid
    exact hpaid.trans ((mul_le_of_le_one_left (hP0 S) (quittingLiveMass_le_one reward profile t))
      |>.trans (hPz S))
  have hcap := hgate _ (quittingTerminalSemanticPair_mem_carrier reward
    (quittingAllContinueProfileSpine reward profile t))
    (hd.trans (hbudget.trans (add_le_add_right (min_le_left _ _) _)))
  have hbal := participant_surplus_lower profile t hb.le hcap
  change b * quittingRootAbsorptionMass root + m - _ ≤ ∑ T : Terminal, P T * J T at hbal
  obtain ⟨T, _, hmax⟩ := Finset.univ.exists_max_image (fun T : Terminal ↦ P T * J T)
    ⟨S, Finset.mem_univ S⟩
  have hsum := Finset.sum_le_sum hmax
  have hcount : Fintype.card Terminal = 15 := by decide
  simp only [Finset.sum_const, Finset.card_univ, hcount, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  have hprod : k ≤ P T * J T := by
    dsimp only [k]
    nlinarith only [hbal, hd, hbudget, hsum, min_le_right η (b * c / 2),
      mul_le_mul_of_nonneg_left hz hb.le]
  have hJpos : 0 < J T := pos_of_mul_pos_right (hk.trans_le hprod) (hP0 T)
  have hJ : k ≤ J T := hprod.trans (mul_le_of_le_one_left hJpos.le
    ((hPz T).trans (quittingRootAbsorptionMass_le_one root)))
  have hJbound : J T ≤ L := by
    have h := Finset.single_le_sum (fun t _ ↦ abs_nonneg (J t)) (Finset.mem_univ T)
    dsimp [L]
    linarith [le_abs_self (J T)]
  have hP : k / L ≤ P T := (div_le_iff₀ hL).mpr
    (hprod.trans (mul_le_mul_of_nonneg_left hJbound (hP0 T)))
  have hcard : 1 < T.val.card := by
    by_contra! h
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (show T.val.card = 1 by
      have := Finset.card_pos.mpr T.property
      omega)
    have hT : T = quittingSingletonTerminal i := Subtype.ext hi
    simp [hT, J, quittingNetParticipantSurplus, quittingSingletonTerminal] at hJpos
  have hmass : k / L / 2 ≤ quittingStageCoalitionMass reward profile t T := by
    rw [quittingStageCoalitionMass, quittingLiveRowCoalitionMass_eq_rootCoalitionMass]
    change k / L / 2 ≤ quittingLiveMass reward profile t * P T
    linarith [mul_nonneg (sub_nonneg.mpr ht) (hP0 T)]
  refine ⟨t, T, hcard, ht, hd, ((min_le_right _ _).trans (min_le_right _ _)).trans hmass,
    ((min_le_right _ _).trans (min_le_left _ _)).trans hJ, ?_⟩
  have hac : a * m ≤ c * m := mul_le_mul_of_nonneg_right (min_le_left _ _) source.inf_pos.le
  rcases hsplit with hx | ⟨who, action, hx⟩
  · left
    exact (div_le_div_of_nonneg_right hac (by norm_num)).trans hx
  · right
    exact ⟨who, action, (div_le_div_of_nonneg_right hac (by norm_num)).trans hx⟩

/-- Every joint minimum of a failed table charges a nonsingleton with strictly positive
net participant surplus. The probability and surplus floors are uniform across the
table's joint minima. -/
theorem exists_funded_positive_surplus_of_finFour_minimumLaw
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (hno : ¬∃ payoff : Payoff (Fin 4),
      (quittingGame reward).IsUniformEquilibriumPayoff none payoff) :
    ∃ c : ℝ, 0 < c ∧ ∀ point ∈ quittingTerminalSemanticLawCarrier reward,
      quittingTerminalSemanticDebtSum point.1 = quittingTerminalDebtSumInf reward →
      ∃ T : {S : Finset (Fin 4) // S.Nonempty}, 1 < T.val.card ∧
        c ≤ point.2 (some T) ∧ c ≤ quittingNetParticipantSurplus reward T := by
  classical
  obtain ⟨ε, c, hε, hc, hmark⟩ :=
    exists_funded_positive_surplus_stageCoalition_of_no_uniformPayoff reward hno
  refine ⟨c, hc, ?_⟩
  intro point hm heq
  obtain ⟨ps, hp⟩ :=
    exists_behaviorProfile_sequence_joint_tendsto_of_mem_terminalSemanticLawCarrier reward point hm
  have hD : Filter.Tendsto (fun n ↦ quittingTerminalDebtSum reward (ps n)) Filter.atTop
      (nhds (quittingTerminalDebtSumInf reward)) := by
    rw [← heq]
    simp only [quittingTerminalDebtSum_eq_terminalSemanticDebtSum]
    exact continuous_quittingTerminalSemanticDebtSum.tendsto _ |>.comp
      (continuous_fst.tendsto point |>.comp hp)
  have he := hD.eventually_lt_const (lt_add_of_pos_right _ hε)
  have hchoose : ∀ᶠ n in Filter.atTop, ∃ T : Terminal, 1 < T.val.card ∧
      c ≤ quittingTerminalOutcomeMass reward (ps n) (some T) ∧
      c ≤ quittingNetParticipantSurplus reward T := by
    filter_upwards [he] with n hn
    obtain ⟨t, T, hcard, _, _, hmass, hsur, _⟩ := hmark (ps n) hn.le
    exact ⟨T, hcard, hmass.trans (quittingStageCoalitionMass_le_terminalOutcomeMass
      reward (ps n) t T), hsur⟩
  obtain ⟨T, hT⟩ := Filter.frequently_exists.mp hchoose.frequently
  obtain ⟨_, hcard, _, hsur⟩ := hT.exists
  have hlim : Filter.Tendsto (fun n ↦ quittingTerminalOutcomeMass reward (ps n) (some T))
      Filter.atTop (nhds (point.2 (some T))) :=
    (((continuous_apply (some T)).comp continuous_snd).tendsto point).comp hp
  exact ⟨T, hcard, ge_of_tendsto_of_frequently hlim (hT.mono fun _ h ↦ h.2.1), hsur⟩


/-- At a failed signed table, the minimum total debt is strictly below every upper bound
on the eleven participant-premium sums divided by the number of additional quitters. -/
theorem quittingTerminalDebtSumInf_lt_participantPremiumBound_of_finFour_no_uniformPayoff
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (hno : ¬∃ payoff : Payoff (Fin 4),
      (quittingGame reward).IsUniformEquilibriumPayoff none payoff)
    {upper : ℝ}
    (hpremium : ∀ T : {S : Finset (Fin 4) // S.Nonempty}, 1 < T.val.card →
      (∑ i ∈ T.val, (reward T i - reward (quittingSingletonTerminal i) i)) ≤
        (T.val.card - 1 : ℝ) * upper) :
    quittingTerminalDebtSumInf reward < upper := by
  obtain ⟨c, hc, hselect⟩ := exists_funded_positive_surplus_of_finFour_minimumLaw reward hno
  obtain ⟨p, hp, _, _, hm⟩ := exists_minimum_terminalSemanticLawCarrier_of_not_uniformPayoff
    reward hno
  obtain ⟨T, hcard, _, hJ⟩ := hselect p hp hm
  have hsur := hc.trans_le hJ
  unfold quittingNetParticipantSurplus at hsur
  have hlt : (T.val.card - 1 : ℝ) * quittingTerminalDebtSumInf reward <
      (T.val.card - 1 : ℝ) * upper := by linarith [hpremium T hcard]
  have hpositive : (1 : ℝ) < T.val.card := by exact_mod_cast hcard
  exact lt_of_mul_lt_mul_left hlt (by linarith)

end GameTheory
