/-
Copyright (c) 2026 GameTheory contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: GameTheory contributors
-/

import Research.Quitting.PrefixTruncationExploitability
import UniformEquilibrium.Quitting.Cycles.PeriodicFiniteReplyPrefix
import UniformEquilibrium.Quitting.Terminal.TargetTail.TerminalUniformPayoffSelection

/-!
# Purely periodic hazard words are complete on the dissipative half

Call a hazard word dissipative when every player's deleted clock vanishes,
that is when for each player the probability that nobody except possibly that
player has quit before `cutoff` tends to zero.  On a dissipative word the
truncation estimate of `Research.Quitting.PrefixTruncationExploitability` can
be driven below any prescribed tolerance by taking the cutoff late enough, and
the cheapest object agreeing with the word up to that cutoff is the word's own
prefix repeated forever.

Hence every dissipative hazard word is matched, within any positive
tolerance, by a purely periodic one
(`exists_periodic_rootSequenceExploitability_le_of_dissipative`), with no
hypothesis on the word beyond dissipativity: no bound on the period, no
regularity of the hazards, no separation of atomic from vanishing rates.  The
consequence for a screen is stated directly: a floor on maximum terminal
exploitability verified only against purely periodic hazard words already
holds against every dissipative one
(`le_rootSequenceExploitability_of_dissipative_of_periodic_floor`), and the
periodic infimum is below every dissipative word's exploitability
(`quittingPeriodicExploitabilityInf_le_of_dissipative`).

The start tests compare each dated deviation and one full period of waiting
against the renewal payoff. Under positive rival absorption, reducing just
the Wait tolerance by the rival absorption factor characterizes exact
all-behavior debt bounds. Such tests at every accuracy give a uniform payoff.
With a fixed rival survival ceiling in the open unit interval, unweighted
tests at every accuracy characterize vanishing exploitability on dissipative
words. This leaves open how to handle a player whose rivals never quit with
positive probability.
-/

noncomputable section

namespace GameTheory

open Filter _root_.Math.Probability QuittingBoundaryHolonomy
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## Dissipative hazard words -/

/-- A hazard word is dissipative when every player's deleted clock vanishes:
for each player, the probability that nobody except possibly that player has
quit before the cutoff tends to zero. -/
def QuittingDissipativeRoots (roots : ℕ → ι → PMF Bool) : Prop :=
  ∀ who : ι, Tendsto
    (fun cutoff => quittingOpponentSurvivalWeight roots who 0 cutoff)
    atTop (𝓝 0)

/-- On a dissipative word the largest deleted clock vanishes. -/
theorem tendsto_finitePlayerMax_opponentSurvivalWeight_of_dissipative
    [Nonempty ι] {roots : ℕ → ι → PMF Bool}
    (hdissipative : QuittingDissipativeRoots roots) :
    Tendsto (fun cutoff => finitePlayerMax fun who =>
        quittingOpponentSurvivalWeight roots who 0 cutoff) atTop (𝓝 0) := by
  unfold finitePlayerMax
  exact Math.Finset.tendsto_sup'_nhds_zero Finset.univ_nonempty
    (fun who cutoff => quittingOpponentSurvivalWeight roots who 0 cutoff)
    (fun who _ cutoff => quittingOpponentSurvivalWeight_nonneg roots who 0 cutoff)
    (fun who _ => hdissipative who)

/-! ## Periodizing a prefix -/

omit [Fintype ι] [DecidableEq ι] in
/-- Repeating the window `[0, window]` reproduces the source word on that
window. -/
theorem quittingPeriodizedTailWindowRoots_zero_of_lt
    (roots : ℕ → ι → PMF Bool) (window time : ℕ) (htime : time < window + 1) :
    quittingPeriodizedTailWindowRoots roots 0 window time = roots time := by
  rw [quittingPeriodizedTailWindowRoots_of_lt roots 0 window time htime,
    Nat.zero_add]

/-- **Periodizing a prefix costs at most the truncation error.**  Repeating
the window `[0, window]` forever raises maximum terminal exploitability by at
most `4M` times the largest deleted clock through that window. -/
theorem quittingRootSequenceExploitability_periodizedTailWindow_le
    [Nonempty ι]
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι)
    (roots : ℕ → ι → PMF Bool) (window : ℕ)
    {M error : ℝ}
    (hreward : ∀ terminal player, |reward terminal player| ≤ M)
    (herror : 4 * M * finitePlayerMax (fun who =>
      quittingOpponentSurvivalWeight roots who 0 (window + 1)) ≤ error) :
    quittingRootSequenceExploitability reward
        (quittingPeriodizedTailWindowRoots roots 0 window) ≤
      quittingRootSequenceExploitability reward roots + error := by
  have hbound := abs_quittingRootSequenceExploitability_sub_le_opponentSurvival
    reward (quittingPeriodizedTailWindowRoots roots 0 window) roots
    (window + 1) hreward
    (fun time htime =>
      quittingPeriodizedTailWindowRoots_zero_of_lt roots window time htime)
  have hdiff := (abs_le.mp hbound).2
  linarith

/-! ## Completeness of the purely periodic class on the dissipative half -/

/-- **Clause-(A) completeness on the dissipative half.**  Every dissipative
hazard word is matched within any positive tolerance by a purely periodic
hazard word.  No hypothesis constrains the source word: aperiodic, mixed
atomic and vanishing, or arbitrarily irregular schedules are all covered. -/
theorem exists_periodic_rootSequenceExploitability_le_of_dissipative
    [Nonempty ι]
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι)
    (roots : ℕ → ι → PMF Bool)
    (hdissipative : QuittingDissipativeRoots roots)
    {tolerance : ℝ} (htolerance : 0 < tolerance) :
    ∃ (period : ℕ) (periodic : ℕ → ι → PMF Bool),
      0 < period ∧
      (∀ time, periodic (time + period) = periodic time) ∧
      quittingRootSequenceExploitability reward periodic ≤
        quittingRootSequenceExploitability reward roots + tolerance := by
  have hreward := abs_reward_le_quittingRewardBound reward
  have hclock := tendsto_finitePlayerMax_opponentSurvivalWeight_of_dissipative
    (roots := roots) hdissipative
  have hscaled : Tendsto (fun cutoff =>
      4 * quittingRewardBound reward * finitePlayerMax fun who =>
        quittingOpponentSurvivalWeight roots who 0 cutoff) atTop (𝓝 0) := by
    simpa using hclock.const_mul (4 * quittingRewardBound reward)
  obtain ⟨cutoff, hcutoff, hone⟩ :=
    ((hscaled.eventually_le_const htolerance).and (eventually_ge_atTop 1)).exists
  obtain ⟨window, rfl⟩ : ∃ window, cutoff = window + 1 :=
    ⟨cutoff - 1, (Nat.succ_pred_eq_of_pos hone).symm⟩
  exact ⟨window + 1, quittingPeriodizedTailWindowRoots roots 0 window,
    Nat.succ_pos window,
    quittingPeriodizedTailWindowRoots_add_period roots 0 window,
    quittingRootSequenceExploitability_periodizedTailWindow_le
      reward roots window hreward hcutoff⟩

/-- A floor on maximum terminal exploitability verified against every purely
periodic hazard word already holds against every dissipative one.  A screen
validated only on the periodic class is therefore sound on the whole
dissipative half. -/
theorem le_rootSequenceExploitability_of_dissipative_of_periodic_floor
    [Nonempty ι]
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι)
    {floor : ℝ}
    (hperiodic : ∀ (period : ℕ) (periodic : ℕ → ι → PMF Bool), 0 < period →
      (∀ time, periodic (time + period) = periodic time) →
      floor ≤ quittingRootSequenceExploitability reward periodic)
    (roots : ℕ → ι → PMF Bool)
    (hdissipative : QuittingDissipativeRoots roots) :
    floor ≤ quittingRootSequenceExploitability reward roots := by
  refine le_of_forall_pos_le_add fun tolerance htolerance => ?_
  obtain ⟨period, periodic, hpos, hcycle, hmatch⟩ :=
    exists_periodic_rootSequenceExploitability_le_of_dissipative
      reward roots hdissipative htolerance
  exact (hperiodic period periodic hpos hcycle).trans hmatch

/-! ## The periodic infimum -/

/-- Infimum of maximum terminal exploitability over purely periodic hazard
words. -/
def quittingPeriodicExploitabilityInf [Nonempty ι]
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι) : ℝ :=
  sInf {value : ℝ | ∃ (period : ℕ) (periodic : ℕ → ι → PMF Bool),
    0 < period ∧ (∀ time, periodic (time + period) = periodic time) ∧
    value = quittingRootSequenceExploitability reward periodic}

theorem bddBelow_quittingPeriodicExploitability [Nonempty ι]
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι) :
    BddBelow {value : ℝ | ∃ (period : ℕ) (periodic : ℕ → ι → PMF Bool),
      0 < period ∧ (∀ time, periodic (time + period) = periodic time) ∧
      value = quittingRootSequenceExploitability reward periodic} := by
  refine ⟨0, ?_⟩
  rintro value ⟨-, periodic, -, -, rfl⟩
  exact quittingRootSequenceExploitability_nonneg reward periodic

/-- **The periodic infimum is below every dissipative word.**  On the
dissipative half, restricting the exploitability minimization to purely
periodic hazard words loses nothing. -/
theorem quittingPeriodicExploitabilityInf_le_of_dissipative
    [Nonempty ι]
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι)
    (roots : ℕ → ι → PMF Bool)
    (hdissipative : QuittingDissipativeRoots roots) :
    quittingPeriodicExploitabilityInf reward ≤
      quittingRootSequenceExploitability reward roots := by
  refine le_of_forall_pos_le_add fun tolerance htolerance => ?_
  obtain ⟨period, periodic, hpos, hcycle, hmatch⟩ :=
    exists_periodic_rootSequenceExploitability_le_of_dissipative
      reward roots hdissipative htolerance
  refine le_trans (csInf_le (bddBelow_quittingPeriodicExploitability reward)
    ⟨period, periodic, hpos, hcycle, rfl⟩) hmatch

/-! ## The same statements for behavior profiles -/

/-- **Clause-(A) completeness for behavior profiles.**  A behavior profile
whose live-path hazard word is dissipative is matched within any positive
tolerance by a purely periodic hazard word, read as a history-independent
profile.  Off-path prescriptions of the source profile play no role: by the
live-root factorization they are invisible to terminal exploitability. -/
theorem exists_periodic_quittingTerminalExploitability_le_of_dissipative
    [Nonempty ι]
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι)
    (profile : (quittingGame reward).BehaviorProfile)
    (hdissipative :
      QuittingDissipativeRoots (quittingProfileLiveRoot reward profile))
    {tolerance : ℝ} (htolerance : 0 < tolerance) :
    ∃ (period : ℕ) (periodic : ℕ → ι → PMF Bool),
      0 < period ∧
      (∀ time, periodic (time + period) = periodic time) ∧
      quittingTerminalExploitability reward
          (quittingRootSequenceProfile reward periodic 0) ≤
        quittingTerminalExploitability reward profile + tolerance := by
  rw [quittingTerminalExploitability_eq_rootSequenceExploitability
    reward profile]
  exact exists_periodic_rootSequenceExploitability_le_of_dissipative
    reward (quittingProfileLiveRoot reward profile) hdissipative htolerance

/-! ## One-period tests at the prescribed renewal payoff -/

/-- Start-of-period tests. A dated deviation may gain `error`. Waiting for the
whole period and then returning to the prescribed law may gain `waitError`.
All terms depend only on the prefix through `window`, including the default. -/
def QuittingPeriodStartTests
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι)
    (roots : ℕ → ι → PMF Bool) (window : ℕ) (who : ι)
    (error waitError : ℝ) : Prop :=
  let v := quittingWindowRestartDelivery reward roots who 0 (window + 1)
  (∀ date : Fin (window + 1),
    quittingRootSequencePureTimeTerminalValue reward roots who (some date.val) 0 ≤ error + v) ∧
  quittingLiveLedgerAccum reward roots who 0 (window + 1) +
    quittingOpponentSurvivalWeight roots who 0 (window + 1) * v ≤ waitError + v

/-- Exact all-behavior terminal debt test for a repeated prefix with signed
rewards. Only Wait needs a smaller tolerance, by the factor of rival absorption.
There is no test at a shifted phase and no uniform contraction assumption. -/
theorem quittingTerminalDeviationDebt_periodizedPrefix_le_iff_startTests
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι)
    (roots : ℕ → ι → PMF Bool) (window : ℕ) (who : ι) (error : ℝ)
    (hcontract : quittingOpponentSurvivalWeight roots who 0 (window + 1) < 1) :
    quittingTerminalDeviationDebt reward
      (quittingRootSequenceProfile reward (quittingPeriodizedTailWindowRoots roots 0 window) 0)
      who ≤ error ↔
    QuittingPeriodStartTests reward roots window who error
      ((1 - quittingOpponentSurvivalWeight roots who 0 (window + 1)) * error) := by
  have hjoint := (quittingJointSurvivalWeight_le_opponentSurvivalWeight
    roots who 0 (window + 1)).trans_lt hcontract
  have hvalue := quittingCyclicTerminalValue_tailWindow_eq_restartDelivery
    (reward := reward) roots 0 window who hjoint
  change quittingRootSequenceTerminalValue reward
    (quittingPeriodizedTailWindowRoots roots 0 window) who 0 = _ at hvalue
  rw [quittingTerminalDeviationDebt, quittingTerminalPayoff_eq_rootSequence_profileLiveRoot,
    quittingProfileLiveRoot_quittingRootSequenceProfile_zero, hvalue, sub_le_iff_le_add]
  unfold quittingContinuationBestResponseValue
  rw [sSup_range_quittingTerminalPayoff_update_eq_periodicWindow reward _ who (window + 1)
    (by simpa only [quittingProfileLiveRoot_quittingRootSequenceProfile_zero] using
      quittingPeriodizedTailWindowRoots_add_period roots 0 window)]
  rw [quittingProfileLiveRoot_quittingRootSequenceProfile_zero,
    quittingPeriodicWindowBestResponseValue, max_le_iff,
    quittingPeriodicWindowRefusalValue_periodizedPrefix_eq_div reward roots who window hcontract,
    div_le_iff₀ (sub_pos.mpr hcontract), quittingPeriodicWindowBestPhaseStop,
    Finset.sup'_le_iff, and_comm]
  unfold QuittingPeriodStartTests
  refine and_congr ?_ ?_
  · simp only [Finset.mem_univ, forall_const]
    apply forall_congr'
    intro date
    change quittingRootSequencePureTimeTerminalValue reward
      (quittingPeriodizedTailWindowRoots roots 0 window) who (some date.val) 0 ≤ _ ↔ _
    rw [quittingPureTimeValue_periodizedPrefix_firstPass reward roots who window date]
  · constructor <;> intro h <;> linarith only [h]

/-- Signed uniform payoff selection from one prefix per accuracy. The length,
payoff and rival absorption probabilities may all vary with the accuracy. -/
theorem quittingGame_exists_uniformEquilibriumPayoff_of_periodStartTests
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι)
    (htests : ∀ error : ℝ, 0 < error →
      ∃ (roots : ℕ → ι → PMF Bool) (window : ℕ), ∀ who,
        quittingOpponentSurvivalWeight roots who 0 (window + 1) < 1 ∧
        QuittingPeriodStartTests reward roots window who error
          ((1 - quittingOpponentSurvivalWeight roots who 0 (window + 1)) * error)) :
    ∃ payoff : Payoff ι, (quittingGame reward).IsUniformEquilibriumPayoff none payoff := by
  apply quittingGame_exists_uniformEquilibriumPayoff_of_terminalNash_all_errors
  intro error herr
  obtain ⟨roots, window, h⟩ := htests error herr
  let profile := quittingRootSequenceProfile reward
    (quittingPeriodizedTailWindowRoots roots 0 window) 0
  refine ⟨profile, ?_⟩
  intro who deviation
  have hdebt := (quittingTerminalDeviationDebt_periodizedPrefix_le_iff_startTests
    reward roots window who error (h who).1).mpr (h who).2
  change quittingContinuationBestResponseValue reward profile who -
    quittingTerminalPayoff reward profile who ≤ error at hdebt
  exact (quittingTerminalPayoff_update_le_continuationBestResponseValue
    reward profile who deviation).trans (sub_le_iff_le_add'.mp hdebt)

/-- With a common tolerance for all dated tests and Wait, only the Wait
comparison incurs a geometric loss on replay. -/
theorem QuittingPeriodStartTests.replay
    {reward : {S : Finset ι // S.Nonempty} → Payoff ι}
    {roots : ℕ → ι → PMF Bool} {window : ℕ} {who : ι} {error : ℝ}
    (htests : QuittingPeriodStartTests reward roots window who error error)
    (herr : 0 ≤ error)
    (hcontract : quittingOpponentSurvivalWeight roots who 0 (window + 1) < 1) :
    quittingTerminalDeviationDebt reward
      (quittingRootSequenceProfile reward (quittingPeriodizedTailWindowRoots roots 0 window) 0)
      who ≤ error / (1 - quittingOpponentSurvivalWeight roots who 0 (window + 1)) := by
  apply (quittingTerminalDeviationDebt_periodizedPrefix_le_iff_startTests
    reward roots window who _ hcontract).mpr
  rw [mul_div_cancel₀ _ (sub_pos.mpr hcontract).ne']
  refine ⟨fun date => (htests.1 date).trans (add_le_add_left ?_ _), htests.2⟩
  apply (le_div_iff₀ (sub_pos.mpr hcontract)).mpr
  exact mul_le_of_le_one_right herr
    (sub_le_self _ (quittingOpponentSurvivalWeight_nonneg roots who 0 (window + 1)))

/-- On the dissipative branch, arbitrarily small all-behavior exploitability
is equivalent to unweighted start tests on single finite prefixes. Any fixed
rival survival ceiling strictly between zero and one works. -/
theorem exists_dissipative_roots_all_errors_iff_periodStartTests
    [Nonempty ι] (reward : {S : Finset ι // S.Nonempty} → Payoff ι)
    {ceiling : ℝ} (hpos : 0 < ceiling) (hlt : ceiling < 1) :
    (∀ error : ℝ, 0 < error → ∃ roots, QuittingDissipativeRoots roots ∧
      quittingRootSequenceExploitability reward roots ≤ error) ↔
    (∀ error : ℝ, 0 < error → ∃ (roots : ℕ → ι → PMF Bool) (window : ℕ), ∀ who,
      quittingOpponentSurvivalWeight roots who 0 (window + 1) ≤ ceiling ∧
      QuittingPeriodStartTests reward roots window who error error) := by
  constructor
  · intro h error herr
    obtain ⟨roots, hdiss, hsmall⟩ := h (error / 2) (half_pos herr)
    have hclock := tendsto_finitePlayerMax_opponentSurvivalWeight_of_dissipative hdiss
    have hscaled : Tendsto (fun cutoff =>
        4 * quittingRewardBound reward * finitePlayerMax fun who =>
          quittingOpponentSurvivalWeight roots who 0 cutoff) atTop (𝓝 0) := by
      simpa using hclock.const_mul (4 * quittingRewardBound reward)
    obtain ⟨cutoff, hcut, hsurv, hone⟩ :=
      ((hscaled.eventually_le_const (half_pos herr)).and
        ((hclock.eventually_le_const hpos).and (eventually_ge_atTop 1))).exists
    obtain ⟨window, rfl⟩ : ∃ window, cutoff = window + 1 :=
      ⟨cutoff - 1, (Nat.succ_pred_eq_of_pos hone).symm⟩
    refine ⟨roots, window, fun who => ?_⟩
    have hw := (le_finitePlayerMax
      (fun j => quittingOpponentSurvivalWeight roots j 0 (window + 1)) who).trans hsurv
    have hperiod := (quittingRootSequenceExploitability_periodizedTailWindow_le
      reward roots window (abs_reward_le_quittingRewardBound reward) hcut).trans
      ((add_le_add_left hsmall _).trans (add_halves error).le)
    have htest := (quittingTerminalDeviationDebt_periodizedPrefix_le_iff_startTests
      reward roots window who error (hw.trans_lt hlt)).mp
      ((quittingTerminalDeviationDebt_le_exploitability reward _ who).trans hperiod)
    refine ⟨hw, htest.1, htest.2.trans (add_le_add_left ?_ _)⟩
    exact mul_le_of_le_one_left herr.le
      (sub_le_self _ (quittingOpponentSurvivalWeight_nonneg roots who 0 (window + 1)))
  · intro h error herr
    obtain ⟨roots, window, htest⟩ := h (error * (1 - ceiling))
      (mul_pos herr (sub_pos.mpr hlt))
    refine ⟨quittingPeriodizedTailWindowRoots roots 0 window, ?_, ?_⟩
    · intro who
      apply tendsto_zero_quittingOpponentSurvivalWeight_cyclicRootSequence
      have hweight := (htest who).1.trans_lt hlt
      rw [← quittingOpponentSurvivalWeight_periodizedPrefix,
        quittingPeriodizedTailWindowRoots, quittingOpponentSurvivalWeight_cyclicRootSequence,
        quittingCyclicPrefixWeight_card] at hweight
      exact hweight
    · rw [quittingRootSequenceExploitability, quittingTerminalExploitability_eq_max_debt]
      apply finitePlayerMax_le
      intro who
      have hw := (htest who).1.trans_lt hlt
      apply ((htest who).2.replay (mul_pos herr (sub_pos.mpr hlt)).le hw).trans
      exact (div_le_iff₀ (sub_pos.mpr hw)).mpr
        (mul_le_mul_of_nonneg_left (sub_le_sub_left (htest who).1 1) herr.le)

end GameTheory
