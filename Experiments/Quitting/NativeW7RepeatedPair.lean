import UniformEquilibrium.Quitting.Cycles.PeriodThreeClearedGapData
import UniformEquilibrium.Quitting.Examples.Cyclic.FourPlayerOverlappingPeriodThreeSemanticBridge

/-! # A repeated pair and a solo at native W7

Roles in order are B, A, D, C. Coalition row indices are the nonzero binary
masks minus one. The original centered benchmark and the independent interval
replay are in `math/experiments/FIN4_W7_REPEATED_PAIR_AND_SOLO.py`. The
certificate here eliminates the other four hazards rationally and isolates one
root of a cubic. Reproduce with
`LEAN_NUM_THREADS=1 lake --quiet --iofail build Experiments.Quitting.NativeW7RepeatedPair`.
-/

noncomputable section

namespace GameTheory.NativeW7RepeatedPair

open FourPlayerOverlappingPeriodThree QuittingFinFourEndpointRows
open Math.Finset Math.PMFProduct

/-- Centered native W7 table with the 31 unreachable higher receipts supplied freely. -/
def coordinates (free : RewardCoordinates) (row : Fin 15) : Payoff (Fin 4) :=
  let f := free row
  match row.val with
  | 0 => ![0, -1, -2, 1]
  | 1 => ![-2, 0, 3, 1]
  | 2 => ![-4, 0, f 2, f 3]
  | 3 => ![3, 3, 0, -1]
  | 4 => ![1, f 1, -10, f 3]
  | 5 => ![3, 5, -17, -35]
  | 6 => ![-5, f 1, f 2, f 3]
  | 7 => ![-1, -2, -1, 0]
  | 8 => ![f 0, f 1, f 2, -19]
  | 9 => ![f 0, f 1, f 2, 3]
  | 11 => ![f 0, f 1, f 2, 2]
  | 13 => ![f 0, f 1, f 2, -15]
  | _ => f

/-- The centered reward on actual nonempty quitter coalitions. -/
def reward (free : RewardCoordinates) := rewardOfCoordinates (coordinates free)

private def pair (a d : ℝ) : Fin 4 → ℝ := ![0, a, d, 0]
private def solo (b : ℝ) : Fin 4 → ℝ := ![b, 0, 0, 0]

private def pairQuit (a d : ℝ) : Payoff (Fin 4) :=
  ![-4*a+d-2*a*d, 5*d, -17*a, 3*a+2*d-20*a*d]

private def pairWait (a d : ℝ) (v : Payoff (Fin 4)) : Payoff (Fin 4) :=
  ![-2*a+3*d+2*a*d+(1-a)*(1-d)*v 0, 3*d+(1-d)*v 1,
    3*a+(1-a)*v 2, a-d-35*a*d+(1-a)*(1-d)*v 3]

private def soloQuit (b : ℝ) : Payoff (Fin 4) := ![0, 0, -10*b, -19*b]

private def soloWait (b : ℝ) (v : Payoff (Fin 4)) : Payoff (Fin 4) :=
  ![v 0, -b+(1-b)*v 1, -2*b+(1-b)*v 2, b+(1-b)*v 3]

private theorem sum15 (f : Fin 15 → ℝ) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 +
      (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + f 14))))))))))))) := by
  simp [Fin.sum_univ_succ]

private theorem prod4 (f : Fin 4 → ℝ) : ∏ i, f i = f 0 * (f 1 * (f 2 * f 3)) := by
  simp [Fin.prod_univ_succ]

private theorem pair_offers (free : RewardCoordinates) (a d : ℝ) (v : Payoff (Fin 4))
    (who : Fin 4) :
    sigmaValue (weightOfReward (reward free)) (pair a d) who = pairQuit a d who ∧
    gammaValue (weightOfReward (reward free)) (pair a d) who (v who) = pairWait a d v who := by
  rw [sigmaValue_eq_pureQuitEndpointRowSum, gammaValue, excludedValue_eq_excludedEndpointRowSum]
  simp only [pureQuitEndpointRowSum, excludedEndpointRowSum, reward,
    weightOfReward_rewardOfCoordinates_coalitionOfRow, sum15]
  fin_cases who <;>
    norm_num [pair, pairQuit, pairWait, coordinates, opponentCoalitionMass,
      prod4, finFourCoalitionOfRow] <;> constructor <;> ring

private theorem solo_offers (free : RewardCoordinates) (b : ℝ) (v : Payoff (Fin 4))
    (who : Fin 4) :
    sigmaValue (weightOfReward (reward free)) (solo b) who = soloQuit b who ∧
    gammaValue (weightOfReward (reward free)) (solo b) who (v who) = soloWait b v who := by
  rw [sigmaValue_eq_pureQuitEndpointRowSum, gammaValue, excludedValue_eq_excludedEndpointRowSum]
  simp only [pureQuitEndpointRowSum, excludedEndpointRowSum, reward,
    weightOfReward_rewardOfCoordinates_coalitionOfRow, sum15]
  fin_cases who <;>
    norm_num [solo, soloQuit, soloWait, coordinates, opponentCoalitionMass,
      prod4, finFourCoalitionOfRow] <;> first | (constructor <;> ring) | ring

/-- The exact contact polynomial on the first hazard of A. -/
def contact (p : ℝ) := 106488*p^3 - 334338*p^2 + 1452157*p - 18207

private theorem exists_root : ∃ p ∈ Set.Icc (12574/10^6 : ℝ) (12575/10^6), contact p = 0 := by
  apply intermediate_value_Icc (by norm_num) (f := contact) (by unfold contact; fun_prop)
  constructor <;> norm_num [contact]


private def nextA (p : ℝ) := 20*p / (17*(1-p))
private def firstD (p : ℝ) := 370*p / (3*(119+116*p))
private def nextD (p : ℝ) := 148*p / (357-22*p)
private def soloB (p : ℝ) := p*(111+629*p) / ((17-37*p)*(2-17*p))

/-- The actual three-date hazard word at a contact root. -/
def hazard (p : ℝ) : Fin 3 → Fin 4 → ℝ :=
  ![pair p (firstD p), pair (nextA p) (nextD p), solo (soloB p)]

/-- Centered phase values. The last coordinate solves the observer's three
waiting recursions, including the return from the solo date to the first pair. -/
def value (p : ℝ) : Fin 3 → Payoff (Fin 4) :=
  ![![0, 5*firstD p, -17*p, (8364*p^2-796*p+77)/(133-288*p)],
    ![-44*p*(p+9)/((1-p)*(357-22*p)), 5*nextD p, -17*nextA p,
      (-718704*p^3+4381262*p^2-255647*p+27489)/((1-p)*(357-22*p)*(133-288*p))],
    ![0, -soloB p+5*firstD p*(1-soloB p), -2*soloB p-17*p*(1-soloB p),
      (243864*p^2-13273*p+1309)/((17-37*p)*(133-288*p))]]

private def wait (p : ℝ) (v : Payoff (Fin 4)) : Fin 3 → Payoff (Fin 4) :=
  ![pairWait p (firstD p) v, pairWait (nextA p) (nextD p) v, soloWait (soloB p) v]

private def quit (p : ℝ) : Fin 3 → Payoff (Fin 4) :=
  ![pairQuit p (firstD p), pairQuit (nextA p) (nextD p), soloQuit (soloB p)]

private theorem offers (free : RewardCoordinates) (p : ℝ) (v : Payoff (Fin 4))
    (phase : Fin 3) (who : Fin 4) :
    sigmaValue (weightOfReward (reward free)) (hazard p phase) who = quit p phase who ∧
    gammaValue (weightOfReward (reward free)) (hazard p phase) who (v who) =
      wait p v phase who := by
  fin_cases phase
  · exact pair_offers free _ _ v who
  · exact pair_offers free _ _ v who
  · exact solo_offers free _ v who

private theorem phase_rates {p : ℝ} (hp : 0 < p) (hu : p < 13/1000) :
    (0 < firstD p ∧ firstD p < 1) ∧ (0 < nextA p ∧ nextA p < 1) ∧
    (0 < nextD p ∧ nextD p < 1) ∧ (0 < soloB p ∧ soloB p < 1) := by
  have h₁ : 0 < 1-p := by linarith
  have h₂ : 0 < 357-22*p := by linarith
  have h₃ : 0 < 17-37*p := by linarith
  have h₄ : 0 < 2-17*p := by linarith
  unfold firstD nextA nextD soloB
  refine ⟨⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩,
    ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩,
    ⟨by positivity, (div_lt_one h₂).2 (by linarith)⟩,
    by positivity, (div_lt_one (by positivity)).2 ?_⟩
  nlinarith

private theorem wait_eq {p : ℝ} (hp : 0 < p) (hu : p < 13/1000) (hz : contact p = 0)
    (phase : Fin 3) (who : Fin 4) :
    wait p (value p (finRotate 3 phase)) phase who = value p phase who := by
  have h₁ : 0 < 1-p := by linarith
  have h₂ : 0 < 357-22*p := by linarith
  have h₃ : 0 < 17-37*p := by linarith
  have h₄ : 0 < 2-17*p := by linarith
  have h₅ : 0 < 133-288*p := by linarith
  have h₆ : 0 < 119+116*p := by positivity
  suffices h : wait p (value p (finRotate 3 phase)) phase who - value p phase who =
      if phase = 1 ∧ who = 1 then
        -259*p*contact p / (3*(2-17*p)*(357-22*p)*(17-37*p)*(119+116*p)) else 0 by
    apply sub_eq_zero.mp
    simpa only [hz, mul_zero, zero_div, ite_self] using h
  fin_cases phase <;> fin_cases who <;>
    norm_num [wait, value, pairWait, soloWait, firstD, nextD, nextA, soloB, contact,
      finRotate_apply] <;>
    field_simp (disch := first | positivity | linarith) <;> ring

private def margin (p : ℝ) : Fin 3 → Payoff (Fin 4) :=
  ![![2*p*(1066*p+529)/(3*(119+116*p)), 0, 0,
      (1080144*p^3+4075856*p^2-498239*p+27489)/(3*(119+116*p)*(133-288*p))],
    ![8*p*(741*p+2414)/(17*(1-p)*(357-22*p)), 0, 0,
      (-1829232*p^3+5342238*p^2-462595*p+27489)/((1-p)*(357-22*p)*(133-288*p))],
    ![0, 37*p*(629-30813*p-5916*p^2)/(3*(2-17*p)*(17-37*p)*(119+116*p)),
      10*p*(1309*p+31)/((17-37*p)*(2-17*p)),
      2*(1309+115849*p+847730*p^2-3793788*p^3)/((17-37*p)*(2-17*p)*(133-288*p))]]

private theorem quit_margin {p : ℝ} (hp : 0 < p) (hu : p < 13/1000)
    (phase : Fin 3) (who : Fin 4) :
    value p phase who - quit p phase who = margin p phase who := by
  have h₁ : 0 < 1-p := by linarith
  have h₂ : 0 < 357-22*p := by linarith
  have h₃ : 0 < 17-37*p := by linarith
  have h₄ : 0 < 2-17*p := by linarith
  have h₅ : 0 < 133-288*p := by linarith
  have h₆ : 0 < 119+116*p := by positivity
  fin_cases phase <;> fin_cases who <;>
    norm_num [value, quit, margin, pairQuit, soloQuit, firstD, nextD, nextA, soloB] <;>
    field_simp (disch := first | positivity | linarith) <;> ring

private theorem margin_nonneg {p : ℝ} (hp : 0 < p) (hu : p < 13/1000)
    (phase : Fin 3) (who : Fin 4) : 0 ≤ margin p phase who := by
  have h₁ : 0 < 1-p := by linarith
  have h₂ : 0 < 357-22*p := by linarith
  have h₃ : 0 < 17-37*p := by linarith
  have h₄ : 0 < 2-17*p := by linarith
  have h₅ : 0 < 133-288*p := by linarith
  have hp2 := pow_le_pow_left₀ hp.le hu.le 2
  have hp3 := pow_le_pow_left₀ hp.le hu.le 3
  have hC₀ : 0 ≤ 1080144*p^3+4075856*p^2-498239*p+27489 := by
    linarith [sq_nonneg p, pow_nonneg hp.le 3]
  have hC₁ : 0 ≤ -(1829232*p^3)+5342238*p^2-462595*p+27489 := by linarith [sq_nonneg p]
  have hA : 0 ≤ 629-30813*p-5916*p^2 := by linarith
  have hC₂ : 0 ≤ 1309+115849*p+847730*p^2-3793788*p^3 := by linarith [sq_nonneg p]
  fin_cases phase <;> fin_cases who <;> norm_num [margin] <;> positivity

private theorem played_margin (p : ℝ) (phase : Fin 3) (who : Fin 4) :
    hazard p phase who * margin p phase who = 0 := by
  fin_cases phase <;> fin_cases who <;> simp [hazard, pair, solo, margin]

/-- At a contact root the prescribed pair, pair, solo product cycle has exact
policy values and one-step Nash comparisons, and contracts under each player's
unilateral replacement. The same hazard word serves every completion. -/
theorem nashBellmanCycle_of_contact (free : RewardCoordinates) {p : ℝ}
    (hbox : p ∈ Set.Icc (12574/10^6 : ℝ) (12575/10^6)) (hz : contact p = 0) :
    ∃ (h0 : ∀ t i, 0 ≤ hazard p t i) (h1 : ∀ t i, hazard p t i ≤ 1),
      let cycle := quittingBlockCycle (hazard p) h0 h1
      (∀ t, value p t = quittingRootSuccessorPayoff (reward free) (value p (finRotate 3 t))
        (cycle t)) ∧
      (∀ t, IsεQuittingRootNash (reward free) (value p (finRotate 3 t)) 0 (cycle t)) ∧
      ∀ i, (∏ t : Fin 3, quittingStationaryFixedOpponentsContinueMass (cycle t) i) < 1 := by
  have hp : 0 < p := by linarith [hbox.1]
  have hu : p < 13/1000 := by linarith [hbox.2]
  obtain ⟨hd, ha', hd', hb⟩ := phase_rates hp hu
  have hunit (t : Fin 3) (i : Fin 4) : 0 ≤ hazard p t i ∧ hazard p t i ≤ 1 := by
    fin_cases t <;> fin_cases i <;> simp [hazard, pair, solo] <;>
      constructor <;> linarith [hd.1, hd.2, ha'.1, ha'.2, hd'.1, hd'.2, hb.1, hb.2]
  let cycle := quittingBlockCycle (hazard p) (fun t i ↦ (hunit t i).1) (fun t i ↦ (hunit t i).2)
  have hcontracts (i : Fin 4) :
      (∏ t : Fin 3, quittingStationaryFixedOpponentsContinueMass (cycle t) i) < 1 := by
    by_cases heq : i = 1
    · apply prod_fixedOpponentsContinueMass_quittingBlockCycle_lt_one_of_pos _ _ i 2 0
        (by subst i; decide)
      exact hd.1
    · apply prod_fixedOpponentsContinueMass_quittingBlockCycle_lt_one_of_pos _ _ i 1 0 (Ne.symm heq)
      exact hp
  have hends (t : Fin 3) (i : Fin 4) :
      quittingRootQuitPayoff (reward free) (value p (finRotate 3 t)) (cycle t) i =
          value p t i - margin p t i ∧
        quittingRootContinuePayoff (reward free) (value p (finRotate 3 t)) (cycle t) i =
          value p t i := by
    rw [quittingRootQuitPayoff_eq_sigmaValue, quittingRootContinuePayoff_eq_gammaValue]
    simp only [cycle, hazardOfRoot_quittingBlockCycle]
    obtain ⟨hq, hw⟩ := offers free p (value p (finRotate 3 t)) t i
    exact ⟨hq.trans (by linarith [quit_margin hp hu t i]), hw.trans (wait_eq hp hu hz t i)⟩
  have hpolicy (t : Fin 3) : value p t =
      quittingRootSuccessorPayoff (reward free) (value p (finRotate 3 t)) (cycle t) := by
    funext i
    rw [quittingRootSuccessorPayoff_eq_endpointMix, (hends t i).1, (hends t i).2]
    simp only [cycle, quittingBlockCycle_true, quittingBlockCycle_false]
    linarith only [played_margin p t i]
  have hnash (t : Fin 3) :
      IsεQuittingRootNash (reward free) (value p (finRotate 3 t)) 0 (cycle t) := by
    apply (isεQuittingRootEndpointNash_iff_isεQuittingRootNash _ _ _ _).mp
    apply (isεQuittingRootEndpointNash_iff_purePayoff_le _ _ _ _).mpr
    intro i
    rw [← hpolicy t, (hends t i).1, (hends t i).2, add_zero]
    exact ⟨sub_le_self _ (margin_nonneg hp hu t i), le_rfl⟩
  exact ⟨fun t i ↦ (hunit t i).1, fun t i ↦ (hunit t i).2, hpolicy, hnash, hcontracts⟩

/-- A single contact root works at every signed own-singleton level and every
completion of the 31 unused higher receipts. The terminal target is the first
phase value translated back into the original payoff units. -/
theorem exists_repeatedPairSolo_uniformPayoff :
    ∃ p ∈ Set.Icc (12574/10^6 : ℝ) (12575/10^6), contact p = 0 ∧
      ∀ (free : RewardCoordinates) (shift : Payoff (Fin 4)),
        (quittingGame fun S who ↦ reward free S who + shift who).IsUniformEquilibriumPayoff
          none (fun who ↦ value p 0 who + shift who) := by
  obtain ⟨p, hbox, hz⟩ := exists_root
  refine ⟨p, hbox, hz, ?_⟩
  intro free shift
  obtain ⟨h0, h1, hpolicy, hnash, hcontracts⟩ := nashBellmanCycle_of_contact free hbox hz
  let cycle := quittingBlockCycle (hazard p) h0 h1
  have hvalue := eq_quittingCyclicTerminalValue_of_rootSuccessorPayoff
    (reward free) cycle (value p) hpolicy hcontracts
  have hequilibrium := isUniformEquilibriumPayoff_playerwiseAffine_of_periodicNashBellmanConditions
    (reward free) (fun _ ↦ 1) shift cycle (value p) 0 (fun _ ↦ zero_lt_one) hpolicy hnash hcontracts
  rw [← hvalue] at hequilibrium
  change (quittingGame fun S who ↦ 1 * reward free S who + shift who).IsUniformEquilibriumPayoff
    none (fun who ↦ 1 * value p 0 who + shift who) at hequilibrium
  have hreward : (fun S who ↦ 1 * reward free S who + shift who) =
      (fun S who ↦ reward free S who + shift who) := by
    funext S who
    rw [one_mul]
  apply (congrArg (fun r ↦ (quittingGame r).IsUniformEquilibriumPayoff
    none (fun who ↦ value p 0 who + shift who)) hreward).mp
  simpa only [one_mul] using hequilibrium

/-- The complete benchmark from the W7 separation example, centered by recipient. -/
def benchmarkCoordinates : RewardCoordinates :=
  ![![0, -1, -2, 1],
    ![-2, 0, 3, 1],
    ![-4, 0, -1898, -5],
    ![3, 3, 0, -1],
    ![1, 55, -10, -5],
    ![3, 5, -17, -35],
    ![-5, 57, -1918, 12],
    ![-1, -2, -1, 0],
    ![11, 24, 55, -19],
    ![3, -1, 5, 3],
    ![58, -5798, 55, -40],
    ![1, 5, -221, 2],
    ![-19, 35, 7, -2],
    ![35, 6, -215, -15],
    ![38, 38, -25, 9]]

/-- The original W7 game with own singleton rewards one, in role order B,A,D,C. -/
theorem benchmark_has_uniformPayoff :
    ∃ target, (quittingGame fun S who ↦ rewardOfCoordinates benchmarkCoordinates S who + 1)
      |>.IsUniformEquilibriumPayoff none target := by
  obtain ⟨p, _, _, h⟩ := exists_repeatedPairSolo_uniformPayoff
  have htable : coordinates benchmarkCoordinates = benchmarkCoordinates := by
    funext row who
    fin_cases row <;> fin_cases who <;> rfl
  have heq : reward benchmarkCoordinates = rewardOfCoordinates benchmarkCoordinates :=
    congrArg rewardOfCoordinates htable
  refine ⟨fun who ↦ value p 0 who + 1, ?_⟩
  apply (congrArg (fun r ↦ (quittingGame fun S who ↦ r S who + 1).IsUniformEquilibriumPayoff
    none (fun who ↦ value p 0 who + 1)) heq).mp
  exact h benchmarkCoordinates (fun _ ↦ 1)

end GameTheory.NativeW7RepeatedPair
