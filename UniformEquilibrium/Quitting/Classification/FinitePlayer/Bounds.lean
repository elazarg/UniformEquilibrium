import UniformEquilibrium.Quitting.Classification.FinitePlayer.Basic
import UniformEquilibrium.Quitting.Bellman.Finite.PunishmentFloorForward
import UniformEquilibrium.Quitting.Classification.AbnormalSingletonFloor

/-! # Punishment bounds and closure of the restricted continuation box -/

namespace GameTheory

open QuittingSureSetOwnerRepair

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {reward : {S : Finset ι // S.Nonempty} → Payoff ι} {B : ℝ}

/-- Opponents who never quit cap any positive solo earner at her solo payoff. -/
theorem isQuittingNormalPlayer_of_solo_pos {j : ι}
    (hj : 0 < quittingSoloSelfPayoff reward j) : IsQuittingNormalPlayer reward j := by
  have h := quittingPunishmentValue_le_max_solo reward j
  rw [quittingSetReward_of_nonempty reward (Finset.singleton_nonempty j)] at h
  exact h.trans (max_le le_rfl hj.le)

/-- The same bound as for terminal rewards works for all punishment values. -/
theorem abs_quittingPunishmentValue_le_bound
    (hreward : ∀ t i, |reward t i| ≤ B) (i : ι) :
    |quittingPunishmentValue reward i| ≤ B := by
  have hsolo := hreward ⟨{i}, Finset.singleton_nonempty i⟩ i
  have hB := (abs_nonneg _).trans hsolo
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [quittingPunishmentValue_eq_stationaryPunishmentValue]
    have : Nonempty (ι → PMF Bool) := ⟨fun _ => PMF.pure false⟩
    exact le_ciInf (le_quittingStationaryUnilateralCap_of_forall_le reward i
      (neg_nonpos.mpr hB) (fun t => neg_le_of_abs_le (hreward t i)))
  · have h := quittingPunishmentValue_le_max_solo reward i
    rw [quittingSetReward_of_nonempty reward (Finset.singleton_nonempty i)] at h
    exact h.trans (max_le (abs_le.mp hsolo).2 hB)

theorem quittingPunishmentValue_mem_restrictedBox
    (hreward : ∀ t i, |reward t i| ≤ B) :
    quittingPunishmentValue reward ∈ quittingRestrictedBox reward B :=
  ⟨abs_quittingPunishmentValue_le_bound hreward, fun _ _ => le_rfl⟩

/-- Each abnormal player is distinct from the normal quitter, so Simon's singleton
bound applies to every restricted coordinate. -/
theorem quittingSolo_mem_restrictedBox
    (hreward : ∀ t i, |reward t i| ≤ B) {j : ι} (hj : IsQuittingNormalPlayer reward j) :
    reward ⟨{j}, Finset.singleton_nonempty j⟩ ∈ quittingRestrictedBox reward B := by
  refine ⟨hreward _, fun i hi => ?_⟩
  apply quittingPunishmentValue_le_soloReward_of_abnormal reward hi
  rintro rfl
  exact (not_lt_of_ge hj) hi

/-- A Nash output retains the coordinate bound and every imposed punishment floor. -/
theorem quittingRootSuccessorPayoff_mem_restrictedBox
    (hreward : ∀ t i, |reward t i| ≤ B)
    {v : Payoff ι} (hv : v ∈ quittingRestrictedBox reward B)
    {root : ι → PMF Bool} (hnash : IsεQuittingRootNash reward v 0 root) :
    quittingRootSuccessorPayoff reward v root ∈ quittingRestrictedBox reward B :=
  ⟨fun i => abs_quittingRootSuccessorPayoff_le_bound reward v root i hreward hv.1,
    fun i hi => quittingPunishmentValue_le_rootSuccessorPayoff_of_tail_ge
      reward v root i (hv.2 i hi) hnash⟩

end GameTheory
