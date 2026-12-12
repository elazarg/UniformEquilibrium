import UniformEquilibrium.Quitting.Cycles.SoloPeriodicBlockCompiler
import UniformEquilibrium.Quitting.Classification.InstantPunishmentSureQuitterPayoff
import UniformEquilibrium.Quitting.Punishment.ContinueFloor
import UniformEquilibrium.Quitting.Root.OpponentCoalitionPayoff

/-! # Two unrestricted observer joining prices at W1

The input comparisons use singleton receipts and joining increments. All sixteen higher
passive receipts are free. The closed solo quadrant uses the periodic compiler. On each
complementary half-plane a different pair mixes against a sure observer. The pure-row cap
pays its refusal, giving an original signed uniform payoff throughout.
-/

noncomputable section

namespace GameTheory.FinFourTwoObserverPrices

open SoloPeriodicBlockCompiler

abbrev Reward := {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)

def donor : Fin 3 → Fin 4 := ![1, 2, 3]

def solo (r : Reward) (d i : Fin 4) : ℝ :=
  r (quittingSingletonTerminal d) i

def pair (r : Reward) (d i : Fin 4) : ℝ :=
  r ⟨{d, i}, Finset.insert_nonempty d {i}⟩ i

/-- Literal continuation from a half-hazard phase with the indicated cyclic order. -/
def cycleMean (r : Reward) (a b c i : Fin 4) : ℝ :=
  (4 * solo r a i + 2 * solo r b i + solo r c i) / 7

def values (r : Reward) : Fin 4 → Payoff (Fin 4) :=
  ![cycleMean r 1 2 3, cycleMean r 2 3 1, cycleMean r 3 1 2, cycleMean r 1 2 3]

private def coin : PMF Bool := quittingHazardCoin (1 / 2) (by norm_num) (by norm_num)

private theorem coin_mass (b : Bool) : (coin b).toReal = 1 / 2 := by
  cases b <;> norm_num [coin]

private theorem mean_bound (r : Reward) (a b c i : Fin 4) :
    |cycleMean r a b c i| ≤ quittingRewardBound r := by
  have ha := abs_le.mp (abs_reward_le_quittingRewardBound r (quittingSingletonTerminal a) i)
  have hb := abs_le.mp (abs_reward_le_quittingRewardBound r (quittingSingletonTerminal b) i)
  have hc := abs_le.mp (abs_reward_le_quittingRewardBound r (quittingSingletonTerminal c) i)
  unfold cycleMean solo
  apply abs_le.mpr
  constructor <;> linarith [ha.1, hb.1, hc.1, ha.2, hb.2, hc.2]

/-- Raw three-phase test. There are three anchor equations and nine spectator caps. -/
theorem uniformPayoff_of_threeDonorCaps (r : Reward)
    (anchor : ∀ k, solo r (donor k) (donor k) = values r k.succ (donor k))
    (cap : ∀ k i, i ≠ donor k →
      pair r (donor k) i + solo r i i ≤ solo r (donor k) i + values r k.succ i) :
    (quittingGame r).IsUniformEquilibriumPayoff none (cycleMean r 1 2 3) := by
  change (quittingGame r).IsUniformEquilibriumPayoff none (values r 0)
  apply isUniformEquilibriumPayoff_of_soloPeriodicBlock
    (w := donor) (marginal := fun _ ↦ coin) (value := values r)
  constructor
  · intro stage i
    fin_cases stage <;> apply mean_bound
  · rfl
  · intro k i
    simp only [coin_mass]
    fin_cases k <;> change _ = 1 / 2 * solo r _ i + 1 / 2 * _ <;>
      norm_num [values, donor, cycleMean] <;> ring
  · exact anchor
  · intro k i hi
    simp only [coin_mass]
    have h := cap k i hi
    unfold pair solo at h
    linarith
  · exact ⟨0, by rw [coin_mass]; norm_num⟩
  · intro i
    by_cases hi : i = donor 0
    · apply isQuittingCycleZeroDeviationMismatchAt_soloMixedRoot (phase := 1)
      · rw [hi]; decide
      · rw [coin_mass]; norm_num
    · apply isQuittingCycleZeroDeviationMismatchAt_soloMixedRoot (phase := 0) r _ _ hi
      rw [coin_mass]; norm_num

/-- The printed W1 singleton differences in donor order, with the observer first. -/
def singletonOffsets : Fin 3 → Fin 4 → ℝ :=
  ![![-1, 0, 2, -1], ![-1, -1, 0, 2], ![3, 2, -1, 0]]

/-- Largest centered joint receipts tolerated by each spectator of the solo cycle. -/
def pairCeilings : Fin 3 → Fin 4 → ℝ :=
  ![![-6 / 7, 0, 2, 0], ![2 / 7, 0, 0, 2], ![18 / 7, 2, 0, 0]]

/-- The entire closed solo quadrant, including its two tariff boundaries. In row
zero the centered pair ceilings give joining increments at most 1/7 and -3/7
against donors 1 and 3. Own levels and all higher passive receipts are free. -/
theorem uniformPayoff_of_W1_pairCeilings (r : Reward)
    (hs : ∀ k i, solo r (donor k) i = solo r i i + singletonOffsets k i)
    (hp : ∀ k i, i ≠ donor k → pair r (donor k) i ≤ solo r i i + pairCeilings k i) :
    (quittingGame r).IsUniformEquilibriumPayoff none (cycleMean r 1 2 3) := by
  have h1 (i) := hs 0 i
  have h2 (i) := hs 1 i
  have h3 (i) := hs 2 i
  change ∀ i, solo r 1 i = _ at h1
  change ∀ i, solo r 2 i = _ at h2
  change ∀ i, solo r 3 i = _ at h3
  apply uniformPayoff_of_threeDonorCaps
  · intro k
    have ha := h1 (donor k)
    have hb := h2 (donor k)
    have hc := h3 (donor k)
    fin_cases k <;>
      norm_num [values, donor, cycleMean, singletonOffsets] at ha hb hc ⊢ <;> linarith
  · intro k i hi
    have h := hp k i hi
    have ha := h1 i
    have hb := h2 i
    have hc := h3 i
    fin_cases k <;> fin_cases i <;>
      norm_num [values, donor, cycleMean, singletonOffsets, pairCeilings] at * <;> linarith

/-- The two sure-observer faces differ only by exchange of the outer donors. -/
inductive Face where
  | first
  | third
deriving DecidableEq

def Face.actor : Face → Fin 4
  | .first => 1
  | .third => 3

def Face.spectator : Face → Fin 4
  | .first => 3
  | .third => 1

private def tenthOdds : PMF Bool :=
  quittingHazardCoin (1 / 11) (by norm_num) (by norm_num)

private def Face.root : Face → Fin 4 → PMF Bool
  | .first => ![PMF.pure true, tenthOdds, tenthOdds, PMF.pure false]
  | .third => ![PMF.pure true, PMF.pure false, tenthOdds, tenthOdds]

/-- The raw increment of joining a nonempty set; only nonempty inputs are used below. -/
def join (r : Reward) (i : Fin 4) (S : Finset (Fin 4)) : ℝ :=
  quittingEndpointInsertionToggle r 0 i S

private theorem toggle_join (r : Reward) (v : Payoff (Fin 4)) (i : Fin 4)
    (S : Finset (Fin 4)) (h : S.Nonempty) :
    quittingEndpointInsertionToggle r v i S = join r i S := by
  simp [join, quittingEndpointInsertionToggle_of_nonempty, h]

private def Face.weightedToggle (f : Face) (r : Reward) (v : Payoff (Fin 4)) (i : Fin 4) : ℝ :=
  if i = 0 then
    100 * (solo r 0 0 - v 0) + 10 * join r 0 {f.actor} +
      10 * join r 0 {2} + join r 0 {f.actor, 2}
  else if i = f.actor then
    11 * (10 * join r i {0} + join r i {0, 2})
  else if i = 2 then
    11 * (10 * join r i {0} + join r i {0, f.actor})
  else
    100 * join r i {0} + 10 * join r i {0, f.actor} +
      10 * join r i {0, 2} + join r i {0, f.actor, 2}

private theorem Face.endpoint (f : Face) (r : Reward) (v : Payoff (Fin 4)) (i : Fin 4) :
    121 * quittingRootEndpointDifference r v f.root i = f.weightedToggle r v i := by
  fin_cases i
  · change 121 * quittingRootEndpointDifference r v f.root 0 = f.weightedToggle r v 0
    rw [quittingRootEndpointDifference_eq_sum_opponentCoalitionToggle]
    unfold quittingOpponentCoalitionMass
    rw [show Finset.univ.erase (0 : Fin 4) = {1, 2, 3} by decide]
    rw [show ({1, 2, 3} : Finset (Fin 4)).powerset =
      {∅, {1}, {2}, {3}, {1, 2}, {1, 3}, {2, 3}, {1, 2, 3}} by decide]
    cases f <;>
      simp +decide [Face.root, Face.weightedToggle, Face.actor, tenthOdds, solo,
        quittingEndpointInsertionToggle_empty, toggle_join, Finset.sdiff_insert,
        Finset.sdiff_singleton_eq_erase, Finset.erase_insert_of_ne,
        Finset.pair_comm (3 : Fin 4) 2] <;> ring
  · change 121 * quittingRootEndpointDifference r v f.root 1 = f.weightedToggle r v 1
    rw [quittingRootEndpointDifference_eq_sum_opponentCoalitionToggle]
    unfold quittingOpponentCoalitionMass
    rw [show Finset.univ.erase (1 : Fin 4) = {0, 2, 3} by decide]
    rw [show ({0, 2, 3} : Finset (Fin 4)).powerset =
      {∅, {0}, {2}, {3}, {0, 2}, {0, 3}, {2, 3}, {0, 2, 3}} by decide]
    cases f <;>
      simp +decide [Face.root, Face.weightedToggle, Face.actor, tenthOdds,
        quittingEndpointInsertionToggle_empty, toggle_join, Finset.sdiff_insert,
        Finset.sdiff_singleton_eq_erase, Finset.erase_insert_of_ne,
        Finset.pair_comm (3 : Fin 4) 2] <;> ring
  · change 121 * quittingRootEndpointDifference r v f.root 2 = f.weightedToggle r v 2
    rw [quittingRootEndpointDifference_eq_sum_opponentCoalitionToggle]
    unfold quittingOpponentCoalitionMass
    rw [show Finset.univ.erase (2 : Fin 4) = {0, 1, 3} by decide]
    rw [show ({0, 1, 3} : Finset (Fin 4)).powerset =
      {∅, {0}, {1}, {3}, {0, 1}, {0, 3}, {1, 3}, {0, 1, 3}} by decide]
    cases f <;>
      simp +decide [Face.root, Face.weightedToggle, Face.actor, tenthOdds,
        quittingEndpointInsertionToggle_empty, toggle_join, Finset.sdiff_insert,
        Finset.sdiff_singleton_eq_erase, Finset.erase_insert_of_ne] <;> ring
  · change 121 * quittingRootEndpointDifference r v f.root 3 = f.weightedToggle r v 3
    rw [quittingRootEndpointDifference_eq_sum_opponentCoalitionToggle]
    unfold quittingOpponentCoalitionMass
    rw [show Finset.univ.erase (3 : Fin 4) = {0, 1, 2} by decide]
    rw [show ({0, 1, 2} : Finset (Fin 4)).powerset =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} by decide]
    cases f <;>
      simp +decide [Face.root, Face.weightedToggle, Face.actor, tenthOdds,
        quittingEndpointInsertionToggle_empty, toggle_join, Finset.sdiff_insert,
        Finset.sdiff_singleton_eq_erase, Finset.erase_insert_of_ne] <;> ring

/-- Direct finite signed sure-observer test. The two proper hazards are 1/11.
The punishment cap is computed from the literal singleton-2 refusal. -/
theorem Face.uniformPayoff (f : Face) (r : Reward)
    (hactor : 10 * join r f.actor {0} + join r f.actor {0, 2} = 0)
    (htwo : 10 * join r 2 {0} + join r 2 {0, f.actor} = 0)
    (hquiet : 100 * join r f.spectator {0} + 10 * join r f.spectator {0, f.actor} +
      10 * join r f.spectator {0, 2} + join r f.spectator {0, f.actor, 2} ≤ 0)
    (howner : 100 * (max (pair r 2 0) (solo r 2 0) - solo r 0 0) ≤
      10 * join r 0 {f.actor} + 10 * join r 0 {2} + join r 0 {f.actor, 2}) :
    (quittingGame r).IsUniformEquilibriumPayoff none
      (quittingPunishmentSureRootTarget r f.root) := by
  let v : Payoff (Fin 4) := fun i ↦ quittingPunishmentValue r i
  have hcap : v 0 ≤ max (pair r 2 0) (solo r 2 0) := by
    have h := quittingPunishmentValue_le_pureRowCap r 0 ({2} : Finset (Fin 4))
    simpa [v, pair, solo, QuittingSureSetOwnerRepair.quittingSetReward,
      quittingSingletonTerminal, Finset.pair_comm (0 : Fin 4) 2] using h
  have hnash : IsεQuittingRootEndpointNash r v 0 f.root := by
    intro i
    have h := f.endpoint r v i
    cases f <;> fin_cases i <;>
      norm_num [Face.root, Face.actor, Face.spectator, Face.weightedToggle, tenthOdds]
        at hactor htwo hquiet howner h ⊢ <;> (try apply And.intro) <;> linarith
  apply (quittingPunishmentSureRootTarget_isUniformEquilibriumPayoff_and_floor r 0 f.root
    (by cases f <;> rfl) _).1
  exact (isZeroQuittingRootNash_iff_coordinateNashDefect_eq_zero r v f.root).1
    ((isZeroQuittingRootEndpointNash_iff_isZeroQuittingRootNash r v f.root).1 hnash)

private theorem join_singleton (r : Reward) (i d : Fin 4) :
    join r i {d} = pair r d i - solo r d i := by
  simp [join, quittingEndpointInsertionToggle_of_nonempty, pair, solo,
    quittingSingletonTerminal, Finset.pair_comm i d]

/-- Native W1 calibration for the entire two-price plane. No hypothesis concerns
either observer join at donors 1 and 3, or any higher passive receipt. -/
structure PlaneData (r : Reward) : Prop where
  singleton : ∀ k i, solo r (donor k) i = solo r i i + singletonOffsets k i
  corePair : ∀ k i, i ≠ 0 → i ≠ donor k →
    pair r (donor k) i ≤ solo r i i + pairCeilings k i
  againstObserver : ∀ i, i ≠ 0 → join r i {0} = 1
  mixed : ∀ i d, i ≠ 0 → d ≠ 0 → i ≠ d → join r i {0, d} = -10
  spectator : ∀ f : Face, join r f.spectator {0, f.actor, 2} ≤ -1
  observerTwo : join r 0 {2} = -1
  observerMixed : ∀ f : Face, -1 ≤ join r 0 {f.actor, 2}

private def Face.threshold : Face → ℝ
  | .first => 1 / 7
  | .third => -3 / 7

/-- At every finite value of both observer joining prices the original game
has a uniform-equilibrium payoff, with all sixteen higher passive prices free. -/
theorem exists_uniformPayoff_of_W1_twoObserverPrices (r : Reward) (h : PlaneData r) :
    ∃ y, (quittingGame r).IsUniformEquilibriumPayoff none y := by
  have htwo := h.observerTwo
  have hs2 := h.singleton 1 0
  norm_num [donor, singletonOffsets] at hs2
  by_cases hlow : ∀ f : Face, join r 0 {f.actor} ≤ f.threshold
  · refine ⟨_, uniformPayoff_of_W1_pairCeilings r h.singleton ?_⟩
    intro k i hi
    by_cases hz : i = 0
    · subst i
      have ha := hlow .first
      have hc := hlow .third
      have hs := h.singleton k 0
      fin_cases k <;>
        norm_num [Face.actor, Face.threshold, join_singleton, donor, singletonOffsets,
          pairCeilings] at ha hc htwo hs ⊢ <;> linarith
    · exact h.corePair k i hz hi
  · push Not at hlow
    obtain ⟨f, hf⟩ := hlow
    refine ⟨_, f.uniformPayoff r ?_ ?_ ?_ ?_⟩
    · rw [h.againstObserver, h.mixed] <;> first | (solve | norm_num) | cases f <;> decide
    · rw [h.againstObserver, h.mixed] <;> first | (solve | norm_num) | cases f <;> decide
    · have hs := h.spectator f
      rw [h.againstObserver, h.mixed, h.mixed] <;>
        first | linarith | cases f <;> decide
    · have hm := h.observerMixed f
      have hj := htwo
      rw [join_singleton] at hj
      rw [max_eq_right (by linarith : pair r 2 0 ≤ solo r 2 0)]
      cases f <;> norm_num [Face.threshold] at hf <;> linarith

private def passive (own : Payoff (Fin 4)) (higher : Finset (Fin 4) → Payoff (Fin 4))
    (S : Finset (Fin 4)) (i : Fin 4) : ℝ :=
  if S = {0} then own i + ![0, -1, -1, -1] i
  else if S = {1} then own i + singletonOffsets 0 i
  else if S = {2} then own i + singletonOffsets 1 i
  else if S = {3} then own i + singletonOffsets 2 i
  else higher S i

private def calibratedJoin (t₁ t₃ : ℝ) (i : Fin 4) (S : Finset (Fin 4)) : ℝ :=
  if i = 0 then
    if S = {1} then t₁ else if S = {3} then t₃ else -1
  else if S = {0} then 1
  else if 0 ∈ S ∧ S.card = 2 then -10
  else if S = {(![0, 2, 3, 1] : Fin 4 → Fin 4) i} then 1
  else -1

/-- Concrete original rewards. The table reads exactly four nonsingleton
passive entries per player from `higher`; they are independent signed inputs.
The two other free parameters are the observer increments against 1 and 3. -/
def planeReward (own : Payoff (Fin 4)) (higher : Finset (Fin 4) → Payoff (Fin 4))
    (t₁ t₃ : ℝ) : Reward := fun S i ↦
  if i ∈ S.val then
    if S.val.erase i = ∅ then own i
    else passive own higher (S.val.erase i) i + calibratedJoin t₁ t₃ i (S.val.erase i)
  else passive own higher S.val i

private theorem plane_join (own : Payoff (Fin 4)) (higher : Finset (Fin 4) → Payoff (Fin 4))
    (t₁ t₃ : ℝ) (i : Fin 4) (S : Finset (Fin 4)) (hs : S.Nonempty) (hi : i ∉ S) :
    join (planeReward own higher t₁ t₃) i S = calibratedJoin t₁ t₃ i S := by
  simp [join, quittingEndpointInsertionToggle_of_nonempty, hs, planeReward,
    Finset.erase_insert hi, hi, hs.ne_empty]

/-- All real pairs of prices, all higher passive receipts and all four own
singleton rewards can vary independently in one signed original-game theorem. -/
theorem exists_uniformPayoff_planeReward (own : Payoff (Fin 4))
    (higher : Finset (Fin 4) → Payoff (Fin 4)) (t₁ t₃ : ℝ) :
    ∃ y, (quittingGame (planeReward own higher t₁ t₃)).IsUniformEquilibriumPayoff none y := by
  apply exists_uniformPayoff_of_W1_twoObserverPrices
  constructor
  · intro k i
    fin_cases k <;> fin_cases i <;>
      norm_num [solo, donor, planeReward, passive, quittingSingletonTerminal, singletonOffsets]
  · intro k i hz hi
    rw [show pair (planeReward own higher t₁ t₃) (donor k) i =
      join (planeReward own higher t₁ t₃) i {donor k} +
        solo (planeReward own higher t₁ t₃) (donor k) i by rw [join_singleton]; ring]
    rw [plane_join _ _ _ _ _ _ (by simp) (by simpa using hi)]
    fin_cases k <;> fin_cases i <;>
      norm_num [solo, donor, planeReward, passive, calibratedJoin, singletonOffsets,
        pairCeilings, quittingSingletonTerminal] at *
  · intro i hi
    rw [plane_join _ _ _ _ _ _ (by simp) (by simpa using hi)]
    simp [calibratedJoin, hi]
  · intro i d hi hd hid
    rw [plane_join _ _ _ _ _ _ (by simp) (by simp [hi, hid])]
    have hpair : ({0, d} : Finset (Fin 4)) ≠ {0} := by
      intro heq
      have hm : d ∈ ({0, d} : Finset (Fin 4)) := by simp
      exact hd (Finset.mem_singleton.mp (heq ▸ hm))
    simp [calibratedJoin, hi, hpair, Ne.symm hd]
  · intro f
    cases f <;>
      simp +decide [Face.spectator, Face.actor, plane_join, calibratedJoin]
  · norm_num [plane_join, calibratedJoin]
  · intro f
    cases f <;> simp +decide [Face.actor, plane_join, calibratedJoin]

end GameTheory.FinFourTwoObserverPrices
