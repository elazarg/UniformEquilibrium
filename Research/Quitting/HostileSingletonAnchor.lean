import MathUE.Finset.BernoulliBounds
import UniformEquilibrium.Quitting.Classification.AbnormalSingletonConsequences
import UniformEquilibrium.Quitting.Classification.InstantPunishmentSureQuitterPayoff
import UniformEquilibrium.Quitting.Punishment.SoloCycleCompletion
import UniformEquilibrium.Quitting.Root.OpponentCoalitionPayoff
import UniformEquilibrium.Quitting.Stationary.SingleAnchorArbitraryCompletion

/-! # Signed sure openings with a hostile singleton

The sure-opening argument in the export TWO_ARBITRARY_JOINING_REWARDS_ON_SEPARATE_DATES
only uses one scalar incentive after the rivals have solved their induced game.
At the empty rival coalition a hostile singleton bounds the refusal continuation.
All other terms are literal insertion gains, which may have either sign.
-/

noncomputable section

namespace GameTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- At any induced rival equilibrium, the average insertion gain evaluated at the
owner's own singleton level suffices for a signed uniform payoff. -/
theorem singleAnchor_uniformPayoff_of_hostileSingleton_and_meanInsertion
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι)
    (owner blocker : ι) (hne : owner ≠ blocker)
    (hblock : quittingSoloReward reward blocker owner ≤ quittingSoloSelfPayoff reward owner)
    (point : mixedPolytope (quittingBinaryForm (quittingSingleAnchorFree owner)).sig)
    (hpoint : point ∈ quittingPersistentBaseNashSet reward {owner} (quittingSingleAnchorFree owner))
    (hmean : 0 ≤ ∑ S ∈ (Finset.univ.erase owner).powerset,
      quittingOpponentCoalitionMass (quittingSingleAnchorRoot owner point) owner S *
        quittingEndpointInsertionToggle reward (quittingSoloSelfPayoff reward) owner S) :
    (quittingGame reward).IsUniformEquilibriumPayoff none
      (quittingPunishmentSureRootTarget reward (quittingSingleAnchorRoot owner point)) := by
  let root := quittingSingleAnchorRoot owner point
  let tail : Payoff ι := quittingPunishmentValue reward
  have hquit : root owner = PMF.pure true := quittingSingleAnchorRoot_anchor owner point
  have hfloor : tail owner ≤ quittingSoloSelfPayoff reward owner := by
    by_contra! hab
    obtain ⟨hlo, hhi⟩ := abnormal_singletonFloor_chain reward hab hne
    exact hlo.not_ge (hhi.trans hblock)
  have hdiff : 0 ≤ quittingRootEndpointDifference reward tail root owner := by
    rw [quittingRootEndpointDifference_eq_sum_opponentCoalitionToggle]
    refine hmean.trans (Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left ?_
      (quittingOpponentCoalitionMass_nonneg root owner S))
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp only [quittingEndpointInsertionToggle_empty]
      exact sub_le_sub_left hfloor _
    · simp only [quittingEndpointInsertionToggle_of_nonempty _ _ _ _ hS, le_refl]
  have hends : IsεQuittingRootEndpointNash reward tail 0 root := by
    intro who
    by_cases heq : who = owner
    · subst who
      simpa [hquit] using hdiff
    have hfree : who ∈ quittingSingleAnchorFree owner := by
      simp [quittingSingleAnchorFree, heq]
    have hpay := quittingPersistentBaseRoot_free_purePayoff_le reward {owner}
      (quittingSingleAnchorFree owner) (by simp) (by simp [quittingSingleAnchorFree])
      point hpoint who hfree
    have hupdate (b : Bool) : QuittingRootHasSureQuitter
        (Function.update root who (PMF.pure b)) :=
      ⟨owner, by simp [Function.update_of_ne (Ne.symm heq), hquit]⟩
    have hsame : quittingRootEndpointDifference reward tail root who =
        quittingRootEndpointDifference reward 0 root who := by
      unfold quittingRootEndpointDifference quittingRootQuitPayoff quittingRootContinuePayoff
      rw [quittingRootExpectedPayoff_eq_of_hasSureQuitter reward _ (hupdate true) tail 0 who,
        quittingRootExpectedPayoff_eq_of_hasSureQuitter reward _ (hupdate false) tail 0 who]
    rw [hsame]
    change quittingRootQuitPayoff reward 0 root who ≤
        quittingRootSuccessorPayoff reward 0 root who ∧
      quittingRootContinuePayoff reward 0 root who ≤
        quittingRootSuccessorPayoff reward 0 root who at hpay
    obtain ⟨hq, hc⟩ := hpay
    constructor <;> linarith [quittingRootQuitPayoff_sub_successorPayoff reward 0 root who,
      quittingRootContinuePayoff_sub_successorPayoff reward 0 root who]
  exact (quittingPunishmentSureRootTarget_isUniformEquilibriumPayoff_and_floor reward owner root
    hquit ((isZeroQuittingRootNash_iff_coordinateNashDefect_eq_zero reward tail root).1
      ((isεQuittingRootEndpointNash_iff_isεQuittingRootNash reward tail 0 root).1 hends))).1

/-- A raw-table producer. Rival coordinates are unrestricted. The owner's gain
from joining each nonempty rival coalition is nonnegative, and one passive
singleton is at most the owner's own singleton. -/
theorem exists_uniformPayoff_of_hostileSingleton_and_insertionDominance
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι)
    (owner blocker : ι) (hne : owner ≠ blocker)
    (hblock : quittingSoloReward reward blocker owner ≤ quittingSoloSelfPayoff reward owner)
    (hjoin : ∀ (S : Finset ι) (hS : S.Nonempty), owner ∉ S →
      reward ⟨S, hS⟩ owner ≤ reward ⟨insert owner S, Finset.insert_nonempty _ _⟩ owner) :
    ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target := by
  obtain ⟨point, hpoint⟩ := quittingPersistentBaseNashSet_nonempty reward {owner}
    (quittingSingleAnchorFree owner)
  refine ⟨_, singleAnchor_uniformPayoff_of_hostileSingleton_and_meanInsertion reward
    owner blocker hne hblock point hpoint (Finset.sum_nonneg fun S hmem ↦
      mul_nonneg (quittingOpponentCoalitionMass_nonneg _ _ _) ?_)⟩
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [quittingEndpointInsertionToggle_empty]
    exact sub_nonneg.mpr le_rfl
  · rw [quittingEndpointInsertionToggle_of_nonempty _ _ _ _ hS]
    exact sub_nonneg.mpr (hjoin S hS fun hin ↦ Finset.notMem_erase owner _
      (Finset.mem_powerset.mp hmem hin))

open Math.Finset Math.PMFProduct

/-- The owner's mean insertion gain when the mate quits, averaged over the
independent outsiders. The two volunteers' own rates do not enter this sum. -/
def quittingVolunteerJointMean
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι) (owner mate : ι) (rate : ι → ℝ) : ℝ :=
  let outsiders := (Finset.univ.erase owner).erase mate
  ∑ S ∈ outsiders.powerset, bernoulliWeight rate outsiders S *
    quittingEndpointInsertionToggle reward 0 owner (insert mate S)

private theorem endpointDifference_split_mate
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι) (tail : Payoff ι)
    (root : ι → PMF Bool) (owner mate : ι) (hne : owner ≠ mate) :
    let outsiders := (Finset.univ.erase owner).erase mate
    let rate := hazardOfRoot root
    quittingRootEndpointDifference reward tail root owner =
      (1 - rate mate) * (∑ S ∈ outsiders.powerset, bernoulliWeight rate outsiders S *
        quittingEndpointInsertionToggle reward tail owner S) +
      rate mate * quittingVolunteerJointMean reward owner mate rate := by
  let outsiders := (Finset.univ.erase owner).erase mate
  have hm : mate ∉ outsiders := Finset.notMem_erase _ _
  have hcarrier : Finset.univ.erase owner = insert mate outsiders :=
    (Finset.insert_erase (by simpa using hne.symm)).symm
  rw [quittingRootEndpointDifference_eq_sum_opponentCoalitionToggle]
  change _ = _ * (∑ S ∈ outsiders.powerset, _ * _) +
    _ * (∑ S ∈ outsiders.powerset, _ * _)
  simp only [quittingOpponentCoalitionMass, bernoulliWeight, pmfBool_false_toReal, hazardOfRoot]
  conv_lhs => rw [hcarrier, Finset.sum_powerset_insert hm]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro S hS
    have hout : mate ∉ S := fun hin ↦ hm (Finset.mem_powerset.mp hS hin)
    rw [Finset.insert_sdiff_of_notMem _ hout, Finset.prod_insert (by simp [hm])]
    ring
  · apply Finset.sum_congr rfl
    intro S hS
    have hout : mate ∉ S := fun hin ↦ hm (Finset.mem_powerset.mp hS hin)
    have hdiff : insert mate outsiders \ insert mate S = outsiders \ S := by
      ext k
      by_cases hk : k = mate <;> simp [hk, hm]
    rw [Finset.prod_insert hout, hdiff]
    simp only [quittingEndpointInsertionToggle_of_nonempty _ _ _ _ (Finset.insert_nonempty mate S)]
    ring

/-- If the mate's nonnegative joining mean implies the owner's on every
outsider product, the sure-owner rival game supplies a fixed signed uniform
payoff. Only the owner's joining gains matter on outcomes where the mate waits. -/
theorem exists_uniformPayoff_of_hostileSingleton_and_volunteerMeanImplication
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι) (owner mate blocker : ι)
    (hmate : owner ≠ mate) (hne : owner ≠ blocker)
    (hblock : quittingSoloReward reward blocker owner ≤ quittingSoloSelfPayoff reward owner)
    (hwait : ∀ (S : Finset ι) (hS : S.Nonempty), owner ∉ S → mate ∉ S →
      reward ⟨S, hS⟩ owner ≤ reward ⟨insert owner S, Finset.insert_nonempty _ _⟩ owner)
    (hjoint : ∀ rate : ι → ℝ, (∀ k, 0 ≤ rate k ∧ rate k ≤ 1) →
      0 ≤ quittingVolunteerJointMean reward mate owner rate →
      0 ≤ quittingVolunteerJointMean reward owner mate rate) :
    ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target := by
  obtain ⟨point, hpoint⟩ := quittingPersistentBaseNashSet_nonempty reward {owner}
    (quittingSingleAnchorFree owner)
  let root := quittingSingleAnchorRoot owner point
  let rate := hazardOfRoot root
  have hbox (k : ι) : 0 ≤ rate k ∧ rate k ≤ 1 :=
    ⟨hazardOfRoot_nonneg root k, hazardOfRoot_le_one root k⟩
  have hsure : hazardOfRoot root owner = 1 := by
    simp [hazardOfRoot, root, quittingSingleAnchorRoot_anchor]
  have hfree : mate ∈ quittingSingleAnchorFree owner := by
    simp [quittingSingleAnchorFree, hmate.symm]
  have hcontinue : quittingRootContinuePayoff reward 0 root mate ≤
      quittingRootSuccessorPayoff reward 0 root mate :=
    (quittingPersistentBaseRoot_free_purePayoff_le reward {owner} (quittingSingleAnchorFree owner)
      (by simp) (by simp [quittingSingleAnchorFree]) point hpoint mate hfree).2
  have hprob : 0 ≤ rate mate * quittingRootEndpointDifference reward 0 root mate := by
    change 0 ≤ (root mate true).toReal * _
    linarith [quittingRootContinuePayoff_sub_successorPayoff reward 0 root mate]
  have hmateMean : quittingRootEndpointDifference reward 0 root mate =
      quittingVolunteerJointMean reward mate owner rate := by
    simpa only [hsure, sub_self, zero_mul, one_mul, zero_add] using
      endpointDifference_split_mate reward 0 root mate owner hmate.symm
  rw [hmateMean] at hprob
  have hplayed : 0 ≤ rate mate * quittingVolunteerJointMean reward owner mate rate := by
    rcases (hbox mate).1.eq_or_lt with hzero | hpos
    · simp [← hzero]
    · exact mul_nonneg hpos.le (hjoint rate hbox (nonneg_of_mul_nonneg_right hprob hpos))
  refine ⟨_, singleAnchor_uniformPayoff_of_hostileSingleton_and_meanInsertion reward
    owner blocker hne hblock point hpoint ?_⟩
  rw [← quittingRootEndpointDifference_eq_sum_opponentCoalitionToggle]
  change 0 ≤ quittingRootEndpointDifference _ _ root _
  rw [endpointDifference_split_mate _ _ _ _ mate hmate]
  apply add_nonneg (mul_nonneg (sub_nonneg.mpr (hbox mate).2) _) hplayed
  apply Finset.sum_nonneg
  intro S hS
  have hsub := Finset.mem_powerset.mp hS
  apply mul_nonneg (bernoulliWeight_nonneg_of_bounds rate _ _ hsub fun k _ ↦ hbox k)
  rcases S.eq_empty_or_nonempty with rfl | hnonempty
  · rw [quittingEndpointInsertionToggle_empty]
    exact sub_nonneg.mpr le_rfl
  · rw [quittingEndpointInsertionToggle_of_nonempty _ _ _ _ hnonempty]
    apply sub_nonneg.mpr (hwait S hnonempty _ _)
    · exact fun hin ↦ Finset.notMem_erase owner _ (Finset.mem_erase.mp (hsub hin)).2
    · exact fun hin ↦ Finset.notMem_erase mate _ (hsub hin)

/-- A pointwise comparison of the two volunteers' insertion gains at the same
physical coalition suffices. The multiplier and all payoff comparisons may bind. -/
theorem exists_uniformPayoff_of_hostileSingleton_and_volunteerInsertionComparison
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι) (owner mate blocker : ι)
    (hmate : owner ≠ mate) (hne : owner ≠ blocker)
    (hblock : quittingSoloReward reward blocker owner ≤ quittingSoloSelfPayoff reward owner)
    (hwait : ∀ (S : Finset ι) (hS : S.Nonempty), owner ∉ S → mate ∉ S →
      reward ⟨S, hS⟩ owner ≤ reward ⟨insert owner S, Finset.insert_nonempty _ _⟩ owner)
    (scale : ℝ) (hscale : 0 ≤ scale)
    (hjoint : ∀ S : Finset ι, owner ∉ S → mate ∉ S →
      let joint : {S : Finset ι // S.Nonempty} :=
        ⟨insert owner (insert mate S), Finset.insert_nonempty _ _⟩
      scale * (reward joint mate - reward ⟨insert owner S, Finset.insert_nonempty _ _⟩ mate) ≤
        reward joint owner - reward ⟨insert mate S, Finset.insert_nonempty _ _⟩ owner) :
    ∃ target, (quittingGame reward).IsUniformEquilibriumPayoff none target := by
  apply exists_uniformPayoff_of_hostileSingleton_and_volunteerMeanImplication reward
    owner mate blocker hmate hne hblock hwait
  intro rate hbox hmateMean
  refine (mul_nonneg hscale hmateMean).trans ?_
  unfold quittingVolunteerJointMean
  rw [Finset.erase_right_comm (a := mate) (b := owner), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S hS
  have hsub := Finset.mem_powerset.mp hS
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (bernoulliWeight_nonneg_of_bounds _ _ _ hsub fun k _ ↦ hbox k)
  have ho : owner ∉ S := fun hin ↦ Finset.notMem_erase owner _ (Finset.mem_erase.mp (hsub hin)).2
  have hm : mate ∉ S := fun hin ↦ Finset.notMem_erase mate _ (hsub hin)
  simpa only [quittingEndpointInsertionToggle_of_nonempty _ _ _ _ (Finset.insert_nonempty owner S),
    quittingEndpointInsertionToggle_of_nonempty _ _ _ _ (Finset.insert_nonempty mate S),
    Finset.insert_comm mate owner] using hjoint S ho hm

/-- A literal participating pair receipt can be arbitrarily negative when the other
spectators strictly prefer the volunteer's singleton to their own. The cutoff is chosen
from singleton receipts and upper bounds on the favorable spectators' collision receipts.
Every remaining coalition receipt is unrestricted, including the volunteer's signed level. -/
theorem exists_collisionCeiling_uniformPayoff_of_single_adverse_spectator
    (owner marked blocker : ι) (hne : owner ≠ blocker)
    (solo : ι → Payoff ι) (cap : ι → ℝ)
    (hblock : solo blocker owner ≤ solo owner owner)
    (hfav : ∀ k, k ≠ owner → k ≠ marked → solo k k < solo owner k) :
    ∃ ceiling : ℝ, ∀ reward : {S : Finset ι // S.Nonempty} → Payoff ι,
      quittingSoloReward reward = solo →
      (∀ k, k ≠ owner → k ≠ marked →
        quittingSingletonCollisionReward reward owner k ≤ cap k) →
      quittingSingletonCollisionReward reward owner marked ≤ ceiling →
      (quittingGame reward).IsUniformEquilibriumPayoff none (solo owner) := by
  let ratio (k : ι) := max 0 ((cap k - solo k k) / (solo owner k - solo k k))
  let total := 1 + ∑ k, ratio k
  have htotal : 1 ≤ total := by
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ le_max_left 0 _)
  have ht : 0 < total := lt_of_lt_of_le zero_lt_one htotal
  let p := 1 / total
  have hp : 0 < p := one_div_pos.mpr ht
  have hp1 : p ≤ 1 := (div_le_one ht).2 htotal
  refine ⟨solo marked marked + total * (solo owner marked - solo marked marked), ?_⟩
  intro reward hs hc hm
  rw [← hs]
  let hazard := quittingHazardCoin p hp.le hp1
  apply isUniformEquilibriumPayoff_soloReward_of_endpointNash_of_punishmentIR reward owner hazard
  · simpa [hazard] using hp
  · apply isεQuittingRootEndpointNash_soloStationaryRoot
    intro k hko
    have hbound : quittingSingletonCollisionReward reward owner k - solo k k ≤
        total * (solo owner k - solo k k) := by
      by_cases heq : k = marked
      · subst k
        linarith
      have hgap := sub_pos.mpr (hfav k hko heq)
      have hratio : ratio k ≤ ∑ j, ratio j :=
        Finset.single_le_sum (fun j _ ↦ le_max_left 0 _ : ∀ j ∈ Finset.univ, 0 ≤ ratio j)
          (Finset.mem_univ k)
      have hr : (cap k - solo k k) / (solo owner k - solo k k) ≤ total :=
        (le_max_right 0 _).trans (hratio.trans (by dsimp [total]; linarith))
      linarith [(div_le_iff₀ hgap).1 hr, hc k hko heq]
    simp only [hazard, quittingHazardCoin_false_toReal, quittingHazardCoin_true_toReal, hs]
    have hscaled := mul_le_mul_of_nonneg_left hbound hp.le
    have hcancel : p * total = 1 := by dsimp [p]; field_simp
    rw [← mul_assoc, hcancel, one_mul] at hscaled
    linarith only [hscaled]
  · by_contra! hab
    obtain ⟨hlo, hhi⟩ := abnormal_singletonFloor_chain reward hab hne
    rw [hs] at hhi hlo
    exact hlo.not_ge (hhi.trans hblock)

/-- Overwrite exactly the indicated participant's receipt at the two-player exit. -/
def setParticipantPairReceipt
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι) (owner marked : ι) (price : ℝ)
    (S : {S : Finset ι // S.Nonempty}) (k : ι) : ℝ :=
  if k = marked ∧ S.val = {owner, marked} then price else reward S k

/-- Holding the other original receipts fixed, every price below one finite cutoff gives
the same signed singleton target. This is the volunteer half of the literal pair axis. -/
theorem exists_lowerTail_uniformPayoff_setParticipantPairReceipt
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι)
    (owner marked blocker : ι) (hd : owner ≠ marked) (hb : owner ≠ blocker)
    (hblock : quittingSoloReward reward blocker owner ≤ quittingSoloReward reward owner owner)
    (hfav : ∀ k, k ≠ owner → k ≠ marked →
      quittingSoloReward reward k k < quittingSoloReward reward owner k) :
    ∃ ceiling : ℝ, ∀ price ≤ ceiling,
      (quittingGame (setParticipantPairReceipt reward owner marked
        price)).IsUniformEquilibriumPayoff
        none (quittingSoloReward reward owner) := by
  obtain ⟨ceiling, paid⟩ := exists_collisionCeiling_uniformPayoff_of_single_adverse_spectator
    owner marked blocker hb (quittingSoloReward reward)
    (quittingSingletonCollisionReward reward owner) hblock hfav
  refine ⟨ceiling, fun price hp ↦ paid _ ?_ ?_ ?_⟩
  · funext j k
    have hS : ({j} : Finset ι) ≠ {owner, marked} := by
      intro eq
      have ho : owner ∈ ({j} : Finset ι) := eq ▸ Finset.mem_insert_self _ _
      have hm : marked ∈ ({j} : Finset ι) := eq ▸ (by simp)
      exact hd ((Finset.mem_singleton.mp ho).trans (Finset.mem_singleton.mp hm).symm)
    simp [quittingSoloReward, setParticipantPairReceipt, hS]
  · intro k _ hkm
    simp [quittingSingletonCollisionReward, setParticipantPairReceipt, hkm]
  · simpa [quittingSingletonCollisionReward, setParticipantPairReceipt] using hp

end GameTheory
