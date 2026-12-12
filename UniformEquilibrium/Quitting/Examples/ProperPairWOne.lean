import UniformEquilibrium.Quitting.Stationary.ProperPairBox
import UniformEquilibrium.Quitting.Root.FinFourEndpointRowSum
import UniformEquilibrium.Quitting.Examples.GuardedCrossedResponseTables

/-! # The two controlled rows and all outsider completions of the printed W1 example -/

noncomputable section

namespace GameTheory.ProperPairWOne

open QuittingFinFourEndpointRows Math.Finset GuardedCrossedResponseExamples

/-- All sixty finite rewards, including the own singleton level one. -/
def printedReward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4) :=
  fun S => match coalitionCode S.val with
    | 1 => ![1, 0, 0, 0]
    | 2 => ![0, 1, 3, 0]
    | 3 => ![-99, -1, 1, 0]
    | 4 => ![0, 0, 1, 3]
    | 5 => ![-99, 1, 1, 0]
    | 6 => ![1, 1, 2, 1]
    | 7 => ![-99, 2, 0, 0]
    | 8 => ![4, 3, 0, 1]
    | 9 => ![7, 1, 1, -1]
    | 10 => ![4, 2, 1, 101]
    | 11 => ![7, 0, 1, -1]
    | 12 => ![4, 1, 1, 101]
    | 13 => ![7, 1, 2, -1]
    | 14 => ![4, 2, 0, 101]
    | 15 => ![7, 2, 0, -1]
    | _ => 0

/-- The literal table realizes the printed off-diagonal singleton magnitudes. -/
theorem printedReward_singletonMatrix :
    QuittingLCPClassification.quittingSingletonMatrix printedReward =
      !![0, -1, -1, 3; -1, 0, -1, 2; -1, 2, 0, -1; -1, -1, 2, 0] := by
  ext row column
  fin_cases row <;> fin_cases column <;>
    norm_num +decide [QuittingLCPClassification.quittingSingletonMatrix,
      printedReward, coalitionCode]

/-- Replace all rewards of the two outsider rows. -/
def completion (other : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)) :
    {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4) :=
  fun S i => if i = 0 ∨ i = 3 then printedReward S i else other S i

private def outsiderMass (q : Fin 4 → ℝ) := 1 - (1 - q 1) * (1 - q 2)

private def passive (u v : ℝ) (q : Fin 4 → ℝ) :=
  u * q 1 * (1 - q 2) + v * q 2 * (1 - q 1)

private def waitGain (g L s v P : ℝ) :=
  s * g + (1 - s) * P - (s + (1 - s) * v) * (2 * g * s + (1 - s) * L * v)

private theorem row0 (other : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (q : Fin 4 → ℝ) :
    quittingDiscountedDisplacement (completion other) 0 q 0 =
      -waitGain (3) (-100) (q 3) (outsiderMass q) (passive (-1) (-1) q) := by
  unfold quittingDiscountedDisplacement
  rw [sigmaValue_eq_pureQuitEndpointRowSum, excludedValue_eq_excludedEndpointRowSum,
    continueMassExcl, show Finset.univ.erase (0 : Fin 4) = {1, 2, 3} by decide]
  simp only [pureQuitEndpointRowSum, excludedEndpointRowSum, Fin.sum_univ_succ]
  simp +decide [opponentCoalitionMass, finFourCoalitionOfRow, Fin.prod_univ_succ]
  norm_num +decide [weightOfReward, completion, printedReward, coalitionCode, Finset.prod_insert]
  unfold waitGain outsiderMass passive
  ring

private theorem row3 (other : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (q : Fin 4 → ℝ) :
    quittingDiscountedDisplacement (completion other) 0 q 3 =
      -waitGain (-1) (100) (q 0) (outsiderMass q) (passive (-1) (2) q) := by
  unfold quittingDiscountedDisplacement
  rw [sigmaValue_eq_pureQuitEndpointRowSum, excludedValue_eq_excludedEndpointRowSum,
    continueMassExcl, show Finset.univ.erase (3 : Fin 4) = {0, 1, 2} by decide]
  simp only [pureQuitEndpointRowSum, excludedEndpointRowSum, Fin.sum_univ_succ]
  simp +decide [opponentCoalitionMass, finFourCoalitionOfRow, Fin.prod_univ_succ]
  norm_num +decide [weightOfReward, completion, printedReward, coalitionCode, Finset.prod_insert]
  unfold waitGain outsiderMass passive
  ring

private theorem inward (g v P : ℝ) (hg : 1 ≤ g) (hg' : g ≤ 3)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hP : -2 * v ≤ P) (hP' : P ≤ 2 * v) :
    0 < waitGain g (-100) (1 / 4) v P ∧ waitGain g (-100) (999 / 1000) v P < 0 := by
  unfold waitGain
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hg') hv, sq_nonneg v]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hv') hv, mul_nonneg (show 0 ≤ g by linarith) hv]

/-- The four strict face tests hold at the rational endpoints of the printed packet. -/
theorem faces (other : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)) :
    QuittingProperPairFaces (completion other) 0 3 (1 / 4) (999 / 1000)
      (fun i => if i = 0 then 1 else -1) := by
  intro q hq i hi
  have h1 := And.intro (hq.1 1) (hq.2 1)
  have h2 := And.intro (hq.1 2) (hq.2 2)
  norm_num [quittingCrossedCeiling] at h1 h2
  have h10 : 0 ≤ q 1 * (1 - q 2) := mul_nonneg h1.1 (sub_nonneg.mpr h2.2)
  have h01 : 0 ≤ q 2 * (1 - q 1) := mul_nonneg h2.1 (sub_nonneg.mpr h1.2)
  have h11 : 0 ≤ q 1 * q 2 := mul_nonneg h1.1 h2.1
  have h00 := mul_nonneg (sub_nonneg.mpr h1.2) (sub_nonneg.mpr h2.2)
  have hv : 0 ≤ outsiderMass q := by unfold outsiderMass; nlinarith
  have hv' : outsiderMass q ≤ 1 := by unfold outsiderMass; linarith
  rcases hi with rfl | rfl
  · have hf := inward 1 (outsiderMass q) (-passive (-1) 2 q) (by norm_num)
      (by norm_num) hv hv' (by unfold outsiderMass passive; nlinarith)
        (by unfold outsiderMass passive; nlinarith)
    simp only [quittingCrossedResponse, Equiv.swap_apply_left, row3]
    norm_num
    constructor <;> intro h <;> rw [h] <;> unfold waitGain at * <;> linarith
  · have hf := inward 3 (outsiderMass q) (passive (-1) (-1) q) (by norm_num)
      (by norm_num) hv hv' (by unfold outsiderMass passive; nlinarith)
        (by unfold outsiderMass passive; nlinarith)
    simp only [quittingCrossedResponse, Equiv.swap_apply_right, row0]
    norm_num
    exact ⟨fun h => h ▸ hf.1, fun h => h ▸ hf.2⟩

/-- Every completion of these two actual W1 rows has a stationary exact terminal Nash
equilibrium with both controlled hazards strictly between one quarter and 999/1000. -/
theorem exists_stationary_uniformPayoff
    (other : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4)) :
    ∃ root : Fin 4 → PMF Bool, ∃ value : Payoff (Fin 4),
      (∀ i, i = 0 ∨ i = 3 →
        1 / 4 < hazardOfRoot root i ∧ hazardOfRoot root i < 999 / 1000) ∧
      value = quittingTerminalPayoff (completion other)
        (quittingStationaryProfile (completion other) root) ∧
      (quittingGame (completion other)).IsεAsymptoticNash
        (quittingTerminalPayoff (completion other))
        0 (quittingStationaryProfile (completion other) root) ∧
      (quittingGame (completion other)).IsUniformEquilibriumPayoff none value := by
  apply exists_stationary_uniformPayoff_of_properPairFaces (completion other) 0 3
    (by decide) _ _ (by norm_num) (by norm_num) (by norm_num) _ _ (faces other)
  intro i _
  split <;> norm_num

@[simp] theorem completion_printedReward : completion printedReward = printedReward := by
  funext S i
  simp [completion]

end GameTheory.ProperPairWOne
