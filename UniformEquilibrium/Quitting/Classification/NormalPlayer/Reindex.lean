/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: UniformEquilibrium contributors
-/

import UniformEquilibrium.Quitting.Classification.AbnormalPlayers
import UniformEquilibrium.Quitting.Root.PlayerReindex

/-!
# Relabeling punishment-normal players

The behavioral punishment value is invariant under relabeling because its
equivalent stationary infimum transports along the equivalence of product rows.
-/

noncomputable section

namespace GameTheory

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem stationaryUnilateralCap_reindex (e : ι ≃ κ)
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι)
    (root : ι → PMF Bool) (who : ι) :
    quittingStationaryUnilateralCap (quittingRewardReindex e reward)
        (quittingRootReindex e root) (e who) =
      quittingStationaryUnilateralCap reward root who := by
  have hreward (row : ι → PMF Bool) :
      quittingRootAbsorbingContribution (quittingRewardReindex e reward)
          (quittingRootReindex e row) (e who) =
        quittingRootAbsorbingContribution reward row who := by
    have hzero : quittingPayoffReindex e (0 : Payoff ι) = 0 := rfl
    simpa only [quittingRootAbsorbingContribution, hzero, Equiv.symm_apply_apply] using
      quittingRootExpectedPayoff_reindex e reward 0 row (e who)
  have hmass (row : ι → PMF Bool) :
      quittingStationaryContinueMass (quittingRootReindex e row) =
        quittingStationaryContinueMass row := by
    have h := quittingRootAbsorptionMass_reindex e row
    unfold quittingRootAbsorptionMass at h
    exact sub_right_inj.mp h
  simp only [quittingStationaryUnilateralCap_eq_max_div,
    quittingStationaryFixedOpponentsQuitValue, quittingStationaryFixedOpponentsContinueReward,
    quittingStationaryFixedOpponentsContinueMass, quittingFixedOpponentsQuitValue,
    quittingFixedOpponentsContinueReward, quittingFixedOpponentsContinueMass,
    ← quittingRootReindex_update, hreward, hmass]

/-- Relabeling preserves each player's behavioral punishment value. -/
theorem quittingPunishmentValue_reindex (e : ι ≃ κ)
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι) (who : ι) :
    quittingPunishmentValue (quittingRewardReindex e reward) (e who) =
      quittingPunishmentValue reward who := by
  rw [quittingPunishmentValue_eq_stationaryPunishmentValue,
    quittingPunishmentValue_eq_stationaryPunishmentValue]
  let rows : (ι → PMF Bool) ≃ (κ → PMF Bool) := Equiv.piCongrLeft' (fun _ => PMF Bool) e
  have hrows (root : ι → PMF Bool) : rows root = quittingRootReindex e root := rfl
  unfold quittingStationaryPunishmentValue
  rw [← rows.surjective.iInf_comp]
  congr 1
  funext root
  rw [hrows, stationaryUnilateralCap_reindex]

/-- Relabeling preserves the punishment-normality of an individual player. -/
theorem isQuittingNormalPlayer_reindex_iff (e : ι ≃ κ)
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι) (who : ι) :
    IsQuittingNormalPlayer (quittingRewardReindex e reward) (e who) ↔
      IsQuittingNormalPlayer reward who := by
  unfold IsQuittingNormalPlayer
  rw [quittingPunishmentValue_reindex]
  have hcoalition :
      (quittingCoalitionEquiv e).symm (quittingSingletonTerminal (e who)) =
        quittingSingletonTerminal who := by
    apply Subtype.ext
    simp [quittingSingletonTerminal]
  simp only [quittingSoloSelfPayoff, quittingRewardReindex_apply, Equiv.symm_apply_apply]
  rw [show (⟨{e who}, Finset.singleton_nonempty (e who)⟩ :
    {S : Finset κ // S.Nonempty}) = quittingSingletonTerminal (e who) from rfl,
    hcoalition]
  rfl

end GameTheory
