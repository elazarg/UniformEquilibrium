/-
Copyright (c) 2026 GameTheory contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: GameTheory contributors
-/

import Research.Quitting.SameStageEndpointMonodromy
import UniformEquilibrium.Diagnostics.Quitting.TerminalSemanticLawCarrierCausalization
import UniformEquilibrium.Diagnostics.Quitting.TerminalSemanticNonsingletonAntiDiffusion

/-!
# Anchored singleton-clock compression

This file isolates the profile-generic chronological calculation behind a
singleton terminal atom in a finite quitting game.  Starting from a fixed
behavior profile and anchor, the owner's conditional finite-stop law is
separated from the fixed prefix and the opponents' survival exposure.
Positive anchored singleton tail mass then determines its own least supported
owner date; no positive-date witness is supplied as an input.

At that least date, the source owner is already literally `Continue` between
the anchor and the date.  Replacing only that date by literal `Quit` therefore
concentrates at least the whole anchored singleton tail into one singleton
stage atom.  The replacement keeps all opponents, every off-date owner
behavior, the post-date live roots, and the owner's unrestricted continuation
best-response cap exactly unchanged.

The participation estimate also gives a sufficient condition for positive
singleton atoms on the original profile. For four players the explicit
common floor is `(1 - u)^3 * (p / 2)` when each player has participation at
least `p > 0` and hazards are at most `u < 1` on rows of reach at least `p / 2`.

This is a probability-law compression only.  It asserts no equilibrium,
near-minimality, debt, convergence, or target-side root-stack property.
-/

noncomputable section

namespace GameTheory

open _root_.Math.Probability Math.ProbabilityMassFunction
open scoped BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {reward : {S : Finset ι // S.Nonempty} → Payoff ι}

/-- The owner's conditional probability of first stopping at `offset` after
the anchor, conditional on reaching the anchor. -/
def quittingAnchoredOwnerFiniteStopMass
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor offset : ℕ) : ℝ :=
  quittingHazardStopMass
    (fun shift => quittingBehaviorLiveHazard reward (profile who) (anchor + shift))
    offset

/-- The fixed source prefix and opponent survival exposure multiplying the
owner's conditional stop atom at an anchored singleton date. -/
def quittingAnchoredSingletonExposureMass
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor offset : ℕ) : ℝ :=
  quittingHazardSurvival
      (quittingBehaviorLiveHazard reward (profile who)) anchor *
    ∏ other ∈ ({who} : Finset ι)ᶜ,
      quittingHazardSurvival
        (quittingBehaviorLiveHazard reward (profile other))
        (anchor + offset + 1)

/-- Total conditional finite-stop mass of the owner after the anchor. -/
def quittingAnchoredOwnerFiniteStopTotal
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor : ℕ) : ℝ :=
  ∑' offset, quittingAnchoredOwnerFiniteStopMass profile who anchor offset

/-- The source's total singleton mass carried at dates on or after the anchor. -/
def quittingAnchoredSingletonTailMass
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor : ℕ) : ℝ :=
  ∑' offset, quittingStageCoalitionMass reward profile (anchor + offset)
    (quittingSingletonTerminal who)

/-- The chronological singleton stage masses on and after the anchor form a
summable suffix of the complete time-disintegration series. -/
theorem summable_quittingAnchoredSingletonStageMass
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor : ℕ) :
    Summable fun offset => quittingStageCoalitionMass reward profile
      (anchor + offset) (quittingSingletonTerminal who) := by
  have hfull :=
    (hasSum_quittingStageCoalitionMass reward profile
      (quittingSingletonTerminal who)).summable
  have hshift := (summable_nat_add_iff anchor).2 hfull
  simpa [Nat.add_comm] using hshift

/-- The anchored singleton tail is nonnegative. -/
theorem quittingAnchoredSingletonTailMass_nonneg
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor : ℕ) :
    0 ≤ quittingAnchoredSingletonTailMass profile who anchor := by
  exact tsum_nonneg fun offset =>
    quittingStageCoalitionMass_nonneg reward profile (anchor + offset)
      (quittingSingletonTerminal who)

omit [DecidableEq ι] in
theorem quittingAnchoredOwnerFiniteStopMass_nonneg
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor offset : ℕ) :
    0 ≤ quittingAnchoredOwnerFiniteStopMass profile who anchor offset :=
  quittingHazardStopMass_nonneg _ _

theorem quittingAnchoredSingletonExposureMass_nonneg
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor offset : ℕ) :
    0 ≤ quittingAnchoredSingletonExposureMass profile who anchor offset := by
  apply mul_nonneg (quittingHazardSurvival_nonneg _ _)
  exact Finset.prod_nonneg fun other _ =>
    quittingHazardSurvival_nonneg
      (quittingBehaviorLiveHazard reward (profile other)) _

theorem quittingAnchoredSingletonExposureMass_le_one
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor offset : ℕ) :
    quittingAnchoredSingletonExposureMass profile who anchor offset ≤ 1 := by
  refine (mul_le_of_le_one_left ?_ (quittingHazardSurvival_le_one _ _)).trans ?_
  · exact Finset.prod_nonneg fun other _ =>
      quittingHazardSurvival_nonneg
        (quittingBehaviorLiveHazard reward (profile other)) _
  · exact Finset.prod_le_one₀
      (fun other _ => quittingHazardSurvival_nonneg
        (quittingBehaviorLiveHazard reward (profile other)) _)
      (fun other _ => quittingHazardSurvival_le_one
        (quittingBehaviorLiveHazard reward (profile other)) _)

private theorem quittingHazardSurvival_add
    (hazard : ℕ → PMF Bool) (anchor offset : ℕ) :
    quittingHazardSurvival hazard (anchor + offset) =
      quittingHazardSurvival hazard anchor *
        quittingHazardSurvival (fun shift => hazard (anchor + shift)) offset := by
  simpa [quittingHazardSurvival, Math.survivalProduct, add_assoc] using
    Math.survivalProduct_add
      (fun time => (hazard time false).toReal) 0 anchor offset

/-- Exact anchored singleton factorization `stageMass = alpha * beta`. -/
theorem quittingStageCoalitionMass_singleton_eq_anchoredOwner_mul_exposure
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor offset : ℕ) :
    quittingStageCoalitionMass reward profile (anchor + offset)
        (quittingSingletonTerminal who) =
      quittingAnchoredOwnerFiniteStopMass profile who anchor offset *
        quittingAnchoredSingletonExposureMass profile who anchor offset := by
  rw [quittingStageCoalitionMass_eq_stoppingLawProduct_mul_tailProduct]
  simp only [quittingSingletonTerminal, Finset.prod_singleton,
    quittingBehaviorStoppingLaw_some_toReal]
  rw [quittingHazardStopMass_eq_survival_mul_stop,
    quittingHazardSurvival_add]
  unfold quittingAnchoredOwnerFiniteStopMass
    quittingAnchoredSingletonExposureMass
  rw [quittingHazardStopMass_eq_survival_mul_stop]
  ring

/-- The anchored singleton tail is the sum of the factored owner/exposure
atoms. -/
theorem quittingAnchoredSingletonTailMass_eq_tsum_mul
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor : ℕ) :
    quittingAnchoredSingletonTailMass profile who anchor =
      ∑' offset, quittingAnchoredOwnerFiniteStopMass profile who anchor offset *
        quittingAnchoredSingletonExposureMass profile who anchor offset := by
  simp_rw [quittingAnchoredSingletonTailMass,
    quittingStageCoalitionMass_singleton_eq_anchoredOwner_mul_exposure]

/-- At anchor zero, the anchored tail is exactly the complete singleton
terminal-law coordinate. -/
@[simp] theorem quittingAnchoredSingletonTailMass_zero
    (profile : (quittingGame reward).BehaviorProfile) (who : ι) :
    quittingAnchoredSingletonTailMass profile who 0 =
      quittingTerminalOutcomeMass reward profile
        (some (quittingSingletonTerminal who)) := by
  rw [quittingTerminalOutcomeMass_eq_timeDisintegration]
  simp [quittingAnchoredSingletonTailMass]

omit [DecidableEq ι] in
/-- The owner's anchored conditional stop atoms have exactly the complement
of its conditional Never mass. -/
theorem quittingAnchoredOwnerFiniteStopTotal_eq_one_sub_neverMass
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor : ℕ) :
    quittingAnchoredOwnerFiniteStopTotal profile who anchor =
      1 - quittingHazardNeverMass
        (fun shift =>
          quittingBehaviorLiveHazard reward (profile who) (anchor + shift)) := by
  exact (hasSum_quittingHazardStopMass _).tsum_eq

omit [DecidableEq ι] in
theorem quittingAnchoredOwnerFiniteStopTotal_nonneg
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor : ℕ) :
    0 ≤ quittingAnchoredOwnerFiniteStopTotal profile who anchor := by
  exact tsum_nonneg fun offset =>
    quittingAnchoredOwnerFiniteStopMass_nonneg profile who anchor offset

omit [DecidableEq ι] in
theorem quittingAnchoredOwnerFiniteStopTotal_le_one
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor : ℕ) :
    quittingAnchoredOwnerFiniteStopTotal profile who anchor ≤ 1 := by
  rw [quittingAnchoredOwnerFiniteStopTotal_eq_one_sub_neverMass]
  linarith [quittingHazardNeverMass_nonneg
    (fun shift => quittingBehaviorLiveHazard reward (profile who) (anchor + shift))]

omit [DecidableEq ι] in
theorem summable_quittingAnchoredOwnerFiniteStopMass
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor : ℕ) :
    Summable fun offset =>
      quittingAnchoredOwnerFiniteStopMass profile who anchor offset :=
  (hasSum_quittingHazardStopMass _).summable

/-- As the selected date moves later, the fixed source prefix and all
opponent-survival factors can only decrease. -/
theorem antitone_quittingAnchoredSingletonExposureMass
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor : ℕ) :
    Antitone fun offset =>
      quittingAnchoredSingletonExposureMass profile who anchor offset := by
  intro first second hfirst
  unfold quittingAnchoredSingletonExposureMass
  apply mul_le_mul_of_nonneg_left _ (quittingHazardSurvival_nonneg _ _)
  apply Finset.prod_le_prod₀
  · intro other _
    exact quittingHazardSurvival_nonneg
      (quittingBehaviorLiveHazard reward (profile other)) _
  · intro other _
    apply antitone_quittingHazardSurvival
    omega

/-- Positive anchored singleton mass produces a positive owner stop atom;
the date is not an input certificate. -/
theorem exists_positive_quittingAnchoredOwnerFiniteStopMass
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor : ℕ)
    (hpositive : 0 < quittingAnchoredSingletonTailMass profile who anchor) :
    ∃ offset, 0 < quittingAnchoredOwnerFiniteStopMass profile who anchor offset := by
  by_contra hnone
  push Not at hnone
  have hzero : ∀ offset,
      quittingAnchoredOwnerFiniteStopMass profile who anchor offset = 0 :=
    fun offset => le_antisymm (hnone offset)
      (quittingAnchoredOwnerFiniteStopMass_nonneg profile who anchor offset)
  rw [quittingAnchoredSingletonTailMass_eq_tsum_mul] at hpositive
  simp [hzero] at hpositive

/-- The least positive owner stop atom and vanishing of every earlier owner
stop atom. -/
theorem exists_least_positive_quittingAnchoredOwnerFiniteStopMass
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor : ℕ)
    (hpositive : 0 < quittingAnchoredSingletonTailMass profile who anchor) :
    ∃ offset,
      0 < quittingAnchoredOwnerFiniteStopMass profile who anchor offset ∧
      ∀ earlier < offset,
        quittingAnchoredOwnerFiniteStopMass profile who anchor earlier = 0 := by
  have hexists := exists_positive_quittingAnchoredOwnerFiniteStopMass
    profile who anchor hpositive
  refine ⟨Nat.find hexists, Nat.find_spec hexists, ?_⟩
  intro earlier hearlier
  apply le_antisymm
  · apply le_of_not_gt
    intro hpositiveEarlier
    have hminimum := Nat.find_min' hexists hpositiveEarlier
    omega
  · exact quittingAnchoredOwnerFiniteStopMass_nonneg
      profile who anchor earlier

/-- Positive anchored singleton tail mass forces strictly positive total
conditional owner finite-stop mass. -/
theorem quittingAnchoredOwnerFiniteStopTotal_pos_of_tailMass_pos
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor : ℕ)
    (hpositive : 0 < quittingAnchoredSingletonTailMass profile who anchor) :
    0 < quittingAnchoredOwnerFiniteStopTotal profile who anchor := by
  obtain ⟨offset, hstop⟩ :=
    exists_positive_quittingAnchoredOwnerFiniteStopMass
      profile who anchor hpositive
  exact (summable_quittingAnchoredOwnerFiniteStopMass profile who anchor).tsum_pos
    (fun index =>
      quittingAnchoredOwnerFiniteStopMass_nonneg profile who anchor index)
    offset hstop

omit [DecidableEq ι] in
/-- Before the least supported anchored owner stop date, the fixed source
owner is already literally pure `Continue` on the live history. -/
theorem quittingProfileLiveRoot_eq_pure_false_before_anchoredOwnerSupport
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor offset : ℕ)
    (hzero : ∀ earlier < offset,
      quittingAnchoredOwnerFiniteStopMass profile who anchor earlier = 0) :
    ∀ earlier < offset,
      quittingProfileLiveRoot reward profile (anchor + earlier) who =
        PMF.pure false := by
  intro earlier hearlier
  induction earlier using Nat.strong_induction_on with
  | ind earlier ih =>
      let shiftedHazard : ℕ → PMF Bool := fun shift =>
        quittingBehaviorLiveHazard reward (profile who) (anchor + shift)
      have hsurvival : quittingHazardSurvival shiftedHazard earlier = 1 := by
        rw [quittingHazardSurvival_eq_prod]
        apply Finset.prod_eq_one
        intro prior hprior
        have hpriorLt : prior < earlier := Finset.mem_range.mp hprior
        have hpure := ih prior hpriorLt (hpriorLt.trans hearlier)
        change shiftedHazard prior = PMF.pure false at hpure
        rw [hpure]
        simp
      have hmass := hzero earlier hearlier
      change quittingHazardStopMass shiftedHazard earlier = 0 at hmass
      rw [quittingHazardStopMass_eq_survival_mul_stop, hsurvival,
        one_mul] at hmass
      change shiftedHazard earlier = PMF.pure false
      exact eq_pure_false_of_apply_true_toReal_eq_zero _ hmass

/-- Weighted domination at the first supported owner date.  This is the
literal infinite-series inequality `m ≤ A * beta_k`. -/
theorem quittingAnchoredSingletonTailMass_le_total_mul_exposure
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor offset : ℕ)
    (hzero : ∀ earlier < offset,
      quittingAnchoredOwnerFiniteStopMass profile who anchor earlier = 0) :
    quittingAnchoredSingletonTailMass profile who anchor ≤
      quittingAnchoredOwnerFiniteStopTotal profile who anchor *
        quittingAnchoredSingletonExposureMass profile who anchor offset := by
  let alpha : ℕ → ℝ := fun index =>
    quittingAnchoredOwnerFiniteStopMass profile who anchor index
  let beta : ℕ → ℝ := fun index =>
    quittingAnchoredSingletonExposureMass profile who anchor index
  have halpha0 : ∀ index, 0 ≤ alpha index := fun index =>
    quittingAnchoredOwnerFiniteStopMass_nonneg profile who anchor index
  have hbeta0 : ∀ index, 0 ≤ beta index := fun index =>
    quittingAnchoredSingletonExposureMass_nonneg profile who anchor index
  have halpha : Summable alpha :=
    summable_quittingAnchoredOwnerFiniteStopMass profile who anchor
  have hbeta : Antitone beta :=
    antitone_quittingAnchoredSingletonExposureMass profile who anchor
  have hdom : ∀ index, alpha index * beta index ≤ alpha index * beta offset := by
    intro index
    by_cases hbefore : index < offset
    · simp [alpha, hzero index hbefore]
    · exact mul_le_mul_of_nonneg_left (hbeta (Nat.le_of_not_gt hbefore))
        (halpha0 index)
  have hconstant : Summable fun index => alpha index * beta offset :=
    halpha.mul_right _
  have hweighted : Summable fun index => alpha index * beta index :=
    Summable.of_nonneg_of_le
      (fun index => mul_nonneg (halpha0 index) (hbeta0 index)) hdom hconstant
  rw [quittingAnchoredSingletonTailMass_eq_tsum_mul]
  change (∑' index, alpha index * beta index) ≤
    (∑' index, alpha index) * beta offset
  calc
    (∑' index, alpha index * beta index) ≤
        ∑' index, alpha index * beta offset :=
      hweighted.tsum_le_tsum hdom hconstant
    _ = (∑' index, alpha index) * beta offset := by rw [tsum_mul_right]

/-- The actual one-date target: only the owner is replaced, and only at the
selected anchored date, by literal `Quit`. -/
def quittingAnchoredSingletonQuitProfile
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor offset : ℕ) : (quittingGame reward).BehaviorProfile :=
  quittingLiteralOneDateProfile reward profile who (anchor + offset) true

theorem quittingAnchoredSingletonQuitProfile_at_of_ne
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor offset time : ℕ) (htime : time ≠ anchor + offset) :
    ∀ player,
      quittingAnchoredSingletonQuitProfile profile who anchor offset player time =
        profile player time := by
  intro player
  by_cases hplayer : player = who
  · subst player
    simp only [quittingAnchoredSingletonQuitProfile,
      quittingLiteralOneDateProfile, Function.update_self]
    exact quittingLiteralOneDateOverride_of_ne
      (profile who) (anchor + offset) time true htime
  · simp [quittingAnchoredSingletonQuitProfile,
      quittingLiteralOneDateProfile, Function.update_of_ne hplayer]

/-- Every opponent's complete behavior strategy is literally unchanged. -/
theorem quittingAnchoredSingletonQuitProfile_opponent_eq
    (profile : (quittingGame reward).BehaviorProfile) (who other : ι)
    (anchor offset : ℕ) (hother : other ≠ who) :
    quittingAnchoredSingletonQuitProfile profile who anchor offset other =
      profile other := by
  simp [quittingAnchoredSingletonQuitProfile,
    quittingLiteralOneDateProfile, Function.update_of_ne hother]

/-- At the selected live row, the target owner literally quits surely. -/
theorem quittingAnchoredSingletonQuitProfile_owner_root_eq_pure_true
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor offset : ℕ) :
    quittingProfileLiveRoot reward
        (quittingAnchoredSingletonQuitProfile profile who anchor offset)
        (anchor + offset) who = PMF.pure true := by
  rw [quittingAnchoredSingletonQuitProfile,
    quittingProfileLiveRoot_literalOneDateProfile]
  simp

/-- The complete post-selected-date live-root tail is copied literally. -/
theorem quittingAnchoredSingletonQuitProfile_liveRoot_tail_eq
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor offset shift : ℕ) :
    quittingProfileLiveRoot reward
        (quittingAnchoredSingletonQuitProfile profile who anchor offset)
        (anchor + offset + 1 + shift) =
      quittingProfileLiveRoot reward profile (anchor + offset + 1 + shift) := by
  exact quittingProfileLiveRoot_literalOneDateProfile_tail_eq
    profile who (anchor + offset) shift true

/-- The owner's unrestricted behavioral best-response cap is unchanged,
because the target changes only that owner's own behavior strategy. -/
theorem quittingAnchoredSingletonQuitProfile_owner_cap_eq
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor offset : ℕ) :
    quittingContinuationBestResponseValue reward
        (quittingAnchoredSingletonQuitProfile profile who anchor offset) who =
      quittingContinuationBestResponseValue reward profile who :=
  quittingContinuationBestResponseValue_literalOneDateProfile_self_eq
    reward profile who (anchor + offset) true

private theorem quittingAnchoredSingletonQuitProfile_exposure_eq
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor offset : ℕ) :
    quittingAnchoredSingletonExposureMass
        (quittingAnchoredSingletonQuitProfile profile who anchor offset)
        who anchor offset =
      quittingAnchoredSingletonExposureMass profile who anchor offset := by
  unfold quittingAnchoredSingletonExposureMass
  congr 1
  · rw [quittingHazardSurvival_eq_prod, quittingHazardSurvival_eq_prod]
    apply Finset.prod_congr rfl
    intro time htime
    have hlt : time < anchor := Finset.mem_range.mp htime
    have hne : time ≠ anchor + offset := by omega
    have hat := quittingAnchoredSingletonQuitProfile_at_of_ne
      profile who anchor offset time hne who
    change
      ((quittingAnchoredSingletonQuitProfile profile who anchor offset who)
          time (quittingLiveHist reward time) false).toReal = _
    rw [hat]
    rfl
  · apply Finset.prod_congr rfl
    intro other hother
    have hne : other ≠ who := by
      simpa using (Finset.mem_compl.mp hother)
    rw [quittingAnchoredSingletonQuitProfile_opponent_eq
      profile who other anchor offset hne]

private theorem quittingAnchoredOwnerFiniteStopMass_quitProfile_eq_one
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor offset : ℕ)
    (hcontinue : ∀ earlier < offset,
      quittingProfileLiveRoot reward profile (anchor + earlier) who =
        PMF.pure false) :
    quittingAnchoredOwnerFiniteStopMass
        (quittingAnchoredSingletonQuitProfile profile who anchor offset)
        who anchor offset = 1 := by
  unfold quittingAnchoredOwnerFiniteStopMass
  rw [quittingHazardStopMass_eq_survival_mul_stop]
  have hsurvival : quittingHazardSurvival
      (fun shift => quittingBehaviorLiveHazard reward
        (quittingAnchoredSingletonQuitProfile profile who anchor offset who)
        (anchor + shift)) offset = 1 := by
    rw [quittingHazardSurvival_eq_prod]
    apply Finset.prod_eq_one
    intro earlier hearlier
    have hlt : earlier < offset := Finset.mem_range.mp hearlier
    have hne : anchor + earlier ≠ anchor + offset := by omega
    have hat := quittingAnchoredSingletonQuitProfile_at_of_ne
      profile who anchor offset (anchor + earlier) hne who
    change
      (((quittingAnchoredSingletonQuitProfile profile who anchor offset who)
          (anchor + earlier) (quittingLiveHist reward (anchor + earlier)))
          false).toReal = 1
    rw [hat]
    have hpure := hcontinue earlier hlt
    change
      ((quittingProfileLiveRoot reward profile (anchor + earlier) who false).toReal) = 1
    rw [hpure]
    simp
  rw [hsurvival, one_mul]
  have hquit :=
    quittingAnchoredSingletonQuitProfile_owner_root_eq_pure_true
      profile who anchor offset
  change
    ((quittingProfileLiveRoot reward
      (quittingAnchoredSingletonQuitProfile profile who anchor offset)
      (anchor + offset) who true).toReal) = 1
  rw [hquit]
  simp

/-- If the source owner already continues before the selected offset, the
literal one-date target's singleton stage mass is exactly the fixed-source
exposure `beta`. -/
theorem quittingStageCoalitionMass_anchoredSingletonQuitProfile_eq_exposure
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor offset : ℕ)
    (hcontinue : ∀ earlier < offset,
      quittingProfileLiveRoot reward profile (anchor + earlier) who =
        PMF.pure false) :
    quittingStageCoalitionMass reward
        (quittingAnchoredSingletonQuitProfile profile who anchor offset)
        (anchor + offset) (quittingSingletonTerminal who) =
      quittingAnchoredSingletonExposureMass profile who anchor offset := by
  rw [quittingStageCoalitionMass_singleton_eq_anchoredOwner_mul_exposure,
    quittingAnchoredOwnerFiniteStopMass_quitProfile_eq_one
      profile who anchor offset hcontinue,
    quittingAnchoredSingletonQuitProfile_exposure_eq]
  simp

/-- At a positive selected owner atom, the division-free domination also
gives the packet's normalized lower bound `m / A ≤ beta`. -/
theorem quittingAnchoredSingletonTailMass_div_total_le_exposure
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor offset : ℕ)
    (hstop : 0 < quittingAnchoredOwnerFiniteStopMass profile who anchor offset)
    (hzero : ∀ earlier < offset,
      quittingAnchoredOwnerFiniteStopMass profile who anchor earlier = 0) :
    quittingAnchoredSingletonTailMass profile who anchor /
        quittingAnchoredOwnerFiniteStopTotal profile who anchor ≤
      quittingAnchoredSingletonExposureMass profile who anchor offset := by
  have htotalPos : 0 < quittingAnchoredOwnerFiniteStopTotal profile who anchor := by
    exact (summable_quittingAnchoredOwnerFiniteStopMass profile who anchor).tsum_pos
      (fun index =>
        quittingAnchoredOwnerFiniteStopMass_nonneg profile who anchor index)
      offset hstop
  apply (div_le_iff₀ htotalPos).2
  simpa [mul_comm] using
    quittingAnchoredSingletonTailMass_le_total_mul_exposure
      profile who anchor offset hzero

/-- Since the conditional owner finite-stop mass is at most one, the selected
exposure dominates the entire anchored singleton tail. -/
theorem quittingAnchoredSingletonTailMass_le_exposure
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor offset : ℕ)
    (hzero : ∀ earlier < offset,
      quittingAnchoredOwnerFiniteStopMass profile who anchor earlier = 0) :
    quittingAnchoredSingletonTailMass profile who anchor ≤
      quittingAnchoredSingletonExposureMass profile who anchor offset := by
  calc
    quittingAnchoredSingletonTailMass profile who anchor ≤
        quittingAnchoredOwnerFiniteStopTotal profile who anchor *
          quittingAnchoredSingletonExposureMass profile who anchor offset :=
      quittingAnchoredSingletonTailMass_le_total_mul_exposure
        profile who anchor offset hzero
    _ ≤ 1 * quittingAnchoredSingletonExposureMass profile who anchor offset :=
      mul_le_mul_of_nonneg_right
        (quittingAnchoredOwnerFiniteStopTotal_le_one profile who anchor)
        (quittingAnchoredSingletonExposureMass_nonneg profile who anchor offset)
    _ = quittingAnchoredSingletonExposureMass profile who anchor offset := one_mul _

/-- **Anchored singleton clock compression.**  Positive source singleton tail
mass produces its own least owner stop offset and an actual literal one-date
Quit target.  The displayed conjunction contains both exact target mass and
the two packet lower bounds; the structural preservation laws are the named
target-profile theorems above. -/
theorem exists_quittingAnchoredSingletonClockCompression
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    (anchor : ℕ)
    (hpositive : 0 < quittingAnchoredSingletonTailMass profile who anchor) :
    ∃ offset,
      0 < quittingAnchoredOwnerFiniteStopMass profile who anchor offset ∧
      (∀ earlier < offset,
        quittingAnchoredOwnerFiniteStopMass profile who anchor earlier = 0) ∧
      (∀ earlier < offset,
        quittingProfileLiveRoot reward profile (anchor + earlier) who =
          PMF.pure false) ∧
      quittingStageCoalitionMass reward
          (quittingAnchoredSingletonQuitProfile profile who anchor offset)
          (anchor + offset) (quittingSingletonTerminal who) =
        quittingAnchoredSingletonExposureMass profile who anchor offset ∧
      quittingAnchoredSingletonTailMass profile who anchor /
          quittingAnchoredOwnerFiniteStopTotal profile who anchor ≤
        quittingStageCoalitionMass reward
          (quittingAnchoredSingletonQuitProfile profile who anchor offset)
          (anchor + offset) (quittingSingletonTerminal who) ∧
      quittingAnchoredSingletonTailMass profile who anchor ≤
        quittingStageCoalitionMass reward
          (quittingAnchoredSingletonQuitProfile profile who anchor offset)
          (anchor + offset) (quittingSingletonTerminal who) := by
  obtain ⟨offset, hstop, hzero⟩ :=
    exists_least_positive_quittingAnchoredOwnerFiniteStopMass
      profile who anchor hpositive
  have hcontinue :=
    quittingProfileLiveRoot_eq_pure_false_before_anchoredOwnerSupport
      profile who anchor offset hzero
  have hstage :=
    quittingStageCoalitionMass_anchoredSingletonQuitProfile_eq_exposure
      profile who anchor offset hcontinue
  refine ⟨offset, hstop, hzero, hcontinue, hstage, ?_, ?_⟩
  · rw [hstage]
    exact quittingAnchoredSingletonTailMass_div_total_le_exposure
      profile who anchor offset hstop hzero
  · rw [hstage]
    exact quittingAnchoredSingletonTailMass_le_exposure
      profile who anchor offset hzero

/-- Summed post-anchor singleton mass transports exactly through a literal
finite root stack. -/
theorem tsum_quittingStageCoalitionMass_literalRootStack_postAnchor
    (roots : List (ι → PMF Bool))
    (terminal : (quittingGame reward).BehaviorProfile)
    (who : ι) (anchor : ℕ) :
    (∑' offset,
      quittingStageCoalitionMass reward
        (quittingLiteralRootStackProfile reward roots terminal)
        (roots.length + (anchor + offset)) (quittingSingletonTerminal who)) =
      quittingCapNashStackContinueProduct roots *
        quittingAnchoredSingletonTailMass terminal who anchor := by
  have hsource : HasSum
      (fun offset => quittingStageCoalitionMass reward terminal
        (anchor + offset) (quittingSingletonTerminal who))
      (quittingAnchoredSingletonTailMass terminal who anchor) :=
    (summable_quittingAnchoredSingletonStageMass terminal who anchor).hasSum
  have hscaled :=
    hsource.mul_left (quittingCapNashStackContinueProduct roots)
  have htransported : HasSum
      (fun offset => quittingStageCoalitionMass reward
        (quittingLiteralRootStackProfile reward roots terminal)
        (roots.length + (anchor + offset)) (quittingSingletonTerminal who))
      (quittingCapNashStackContinueProduct roots *
        quittingAnchoredSingletonTailMass terminal who anchor) := by
    apply HasSum.congr_fun hscaled
    intro offset
    exact quittingStageCoalitionMass_literalRootStack_add_length reward roots
      terminal (anchor + offset) (quittingSingletonTerminal who)
  exact htransported.tsum_eq

/-! ## From first-exit participation to an original singleton atom -/

omit [DecidableEq ι] in
/-- The owner's reached quit rate is bounded by the joint absorption at that date. -/
theorem quittingLiveMass_mul_ownQuitRate_le_drop
    (profile : (quittingGame reward).BehaviorProfile) (who : ι) (t : ℕ) :
    quittingLiveMass reward profile t *
      quittingRootQuitRates (quittingProfileLiveRoot reward profile t) who ≤
        quittingLiveMass reward profile t - quittingLiveMass reward profile (t + 1) := by
  rw [quittingLiveMass_succ, ← mul_one_sub]
  apply mul_le_mul_of_nonneg_left _ (quittingLiveMass_nonneg reward profile t)
  rw [quittingJointContinueMass_eq_product]
  have h := quittingQuitProbability_le_absorptionMass
    (quittingProfileLiveRoot reward profile t) who
  rw [quittingRootAbsorptionMass, quittingStationaryContinueMass_eq_prod_continueProbability] at h
  exact h

omit [DecidableEq ι] in
/-- Reached own hazards count all first exits involving the owner, including ties.
Each term is bounded by the corresponding drop in joint live mass. -/
theorem summable_quittingLiveMass_mul_ownQuitRate
    (profile : (quittingGame reward).BehaviorProfile) (who : ι) :
    Summable fun t => quittingLiveMass reward profile t *
      quittingRootQuitRates (quittingProfileLiveRoot reward profile t) who := by
  apply summable_of_sum_range_le (c := 1)
  · intro t
    exact mul_nonneg (quittingLiveMass_nonneg reward profile t) ENNReal.toReal_nonneg
  intro n
  calc
    _ ≤ ∑ t ∈ Finset.range n,
        (quittingLiveMass reward profile t - quittingLiveMass reward profile (t + 1)) := by
      apply Finset.sum_le_sum
      intro t _
      exact quittingLiveMass_mul_ownQuitRate_le_drop profile who t
    _ ≤ 1 := by
      rw [Finset.sum_range_sub']
      exact (sub_le_self _ (quittingLiveMass_nonneg reward profile n)).trans
        (quittingLiveMass_le_one reward profile 0)

/-- Above a reach cutoff, rivals' hazards at most `u` leave at least a
`(1 - u)^(card ι - 1)` fraction of first-exit participation as singleton exits.
The entire participation below the cutoff costs at most the cutoff itself.
No eventual absorption, stationarity, or crossing of the cutoff is needed. -/
theorem quittingTerminalSingletonMass_lower_of_reached_hazard_bound
    (profile : (quittingGame reward).BehaviorProfile) (who : ι)
    {cutoff u : ℝ} (hcut : 0 ≤ cutoff) (hu : u ≤ 1)
    (hbound : ∀ t, cutoff ≤ quittingLiveMass reward profile t → ∀ j, j ≠ who →
      quittingRootQuitRates (quittingProfileLiveRoot reward profile t) j ≤ u) :
    (1 - u) ^ (Fintype.card ι - 1) *
      ((∑' t, quittingLiveMass reward profile t *
        quittingRootQuitRates (quittingProfileLiveRoot reward profile t) who) - cutoff) ≤
      quittingTerminalOutcomeMass reward profile (some (quittingSingletonTerminal who)) := by
  let S := quittingLiveMass reward profile
  let x := fun t => quittingRootQuitRates (quittingProfileLiveRoot reward profile t)
  let c := (1 - u) ^ (Fintype.card ι - 1)
  let atom := fun t => quittingStageCoalitionMass reward profile t (quittingSingletonTerminal who)
  have hc : 0 ≤ c := pow_nonneg (sub_nonneg.mpr hu) _
  have hstep (t : ℕ) :
      c * (S t * x t who) ≤ atom t + c * (min cutoff (S t) - min cutoff (S (t + 1))) := by
    have hs : 0 ≤ S t := quittingLiveMass_nonneg reward profile t
    have hmono : S (t + 1) ≤ S t := quittingLiveMass_succ_le reward profile t
    by_cases h : cutoff ≤ S t
    · apply le_add_of_le_of_nonneg _ (mul_nonneg hc (sub_nonneg.mpr (min_le_min_left _ hmono)))
      have hp : c ≤ ∏ j ∈ ({who} : Finset ι)ᶜ, (1 - x t j) := by
        have hp' := Finset.prod_le_prod₀
          (s := ({who} : Finset ι)ᶜ) (f := fun _ => 1 - u) (g := fun j => 1 - x t j)
          (fun _ _ => sub_nonneg.mpr hu)
          (fun j hj => sub_le_sub_left (hbound t h j (by simpa using hj)) 1)
        simpa [Finset.card_compl, c] using hp'
      change _ ≤ quittingStageCoalitionMass reward profile t _
      rw [quittingStageCoalitionMass_eq_liveMass_mul_rootCoalitionMass]
      change _ ≤ S t * Math.PMFProduct.coalitionMass (x t) {who}
      rw [Math.PMFProduct.coalitionMass, Finset.prod_singleton, ← mul_assoc (S t),
        mul_comm c]
      exact mul_le_mul_of_nonneg_left hp (mul_nonneg hs ENNReal.toReal_nonneg)
    · rw [min_eq_right (le_of_not_ge h), min_eq_right (hmono.trans (le_of_not_ge h))]
      apply le_add_of_nonneg_of_le
        (quittingStageCoalitionMass_nonneg reward profile t (quittingSingletonTerminal who))
      apply mul_le_mul_of_nonneg_left _ hc
      exact quittingLiveMass_mul_ownQuitRate_le_drop profile who t
  have hsum (n : ℕ) :
      c * ((∑ t ∈ Finset.range n, S t * x t who) - cutoff) ≤
        ∑ t ∈ Finset.range n, atom t := by
    have h := Finset.sum_le_sum (s := Finset.range n) (fun t _ => hstep t)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_range_sub'] at h
    have hd : min cutoff (S 0) - min cutoff (S n) ≤ cutoff :=
      (sub_le_self _ (le_min hcut (quittingLiveMass_nonneg reward profile n))).trans
        (min_le_left _ _)
    rw [mul_sub, sub_le_iff_le_add]
    exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hd hc) _)
  exact le_of_tendsto_of_tendsto'
    (((summable_quittingLiveMass_mul_ownQuitRate profile who).hasSum.tendsto_sum_nat.sub_const
      cutoff).const_mul c)
    (hasSum_quittingStageCoalitionMass reward profile
      (quittingSingletonTerminal who)).tendsto_sum_nat hsum

/-- For four players, a common participation floor and a hazard bound down to
half that reach give an explicit positive lower bound for all four original
singleton outcomes of the same profile. -/
theorem finFour_quittingTerminalSingletonMass_floor_of_participation
    {table : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)}
    (profile : (quittingGame table).BehaviorProfile)
    {p u : ℝ} (hp : 0 < p) (hu : u < 1)
    (hpart : ∀ who, p ≤ ∑' t, quittingLiveMass table profile t *
      quittingRootQuitRates (quittingProfileLiveRoot table profile t) who)
    (hbound : ∀ t, p / 2 ≤ quittingLiveMass table profile t → ∀ j,
      quittingRootQuitRates (quittingProfileLiveRoot table profile t) j ≤ u) :
    0 < (1 - u) ^ 3 * (p / 2) ∧ ∀ who, (1 - u) ^ 3 * (p / 2) ≤
      quittingTerminalOutcomeMass table profile (some (quittingSingletonTerminal who)) := by
  have hc := pow_pos (sub_pos.mpr hu) 3
  refine ⟨mul_pos hc (half_pos hp), fun who => ?_⟩
  apply le_trans _ (quittingTerminalSingletonMass_lower_of_reached_hazard_bound
    profile who (half_pos hp).le hu.le (fun t ht j _ => hbound t ht j))
  apply mul_le_mul_of_nonneg_left _ hc.le
  exact le_sub_iff_add_le.mpr ((add_halves p).le.trans (hpart who))

end GameTheory
