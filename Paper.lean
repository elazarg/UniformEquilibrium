/-
Copyright (c) 2026 UniformEquilibrium contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
AI systems generated the manuscript, the mathematical work and the formalization.
Elazar Gershuni steered the work.
-/

import Lean.Util.CollectAxioms
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Order.ExtrClosure
import UniformEquilibrium.Quitting.Classification.FinitePlayer.Existence
import UniformEquilibrium.Quitting.Projective.EndpointLimit
import UniformEquilibrium.Quitting.Punishment.ContinueFloor
import UniformEquilibrium.Quitting.Punishment.OwnerSoloCertification
import UniformEquilibrium.Quitting.Punishment.SoloQuitterEquilibrium

/-!
# Uniform equilibrium payoffs in finite quitting games

Compare `GameTheory.Paper.uniform_equilibrium` with Theorem 1 of the manuscript.
Its only game data are the real rewards of nonempty quitting coalitions. The profile
and threshold are chosen together after the accuracy and before any horizon or deviation.
The preceding `def_` theorems expose the state transitions, independence of play and
payoff conventions. The remaining statements follow the paper's section order.

## Reading guide

* Section 2. `uniform_equilibrium`, `terminal`.
* Section 3. `offers`, `box_output`, `box_singleton`, `box_normal`.
* Section 4. `finite_endpoint`, `endpoints`, `endpoint_limit`, `paths`, `Remark6.waiting_gain`.
* Section 5. `smooth`, `unbounded_paths`.
* Section 6. `impossible`, `local_derivative`, `local_separation`, `degree`,
  `component_minimum`, `minimum_degree`, `passage`, `lower_component_step`.

For the final contradiction, `Math.Topology.CriticalLevel.no_potential` starts
above the maximum of the potential. It uses `lower_degree_one_component` with
the same decrement at every level. The induction is in `descent_false`.

The proof of Theorem 1 is in `UniformEquilibrium.Quitting.Classification.FinitePlayer.Existence`.
Statements below identify changes of coordinates, variants and alternative proof steps.
The correspondence with the printed mathematics is for the reader to judge. Lean checks
each formal statement and the final command checks its transitive axiom dependencies.
Run `LEAN_NUM_THREADS=1 lake --quiet --iofail build Paper` from the repository root.
-/

noncomputable section

namespace GameTheory.Paper

section Model

open StochasticGame _root_.Math.Probability Math.PMFProduct

/-! ## The game and the uniform payoff (`sec:model`)

The live state is `none`. The Boolean action `true` means Quit. A history at index `t`
contains the first `t` completed stages, so the next date in the paper is `t + 1`. -/

variable {ι : Type} [Fintype ι] (r : {S : Finset ι // S.Nonempty} → ι → ℝ)

theorem def_live (a : ι → Bool) :
    (quittingGame r).stagePayoff none a = 0 ∧
    (quittingGame r).transition none a =
      if h : ({i | a i = true} : Finset ι).Nonempty then PMF.pure (some ⟨_, h⟩)
      else PMF.pure none := ⟨rfl, rfl⟩

theorem def_absorbed (S : {S : Finset ι // S.Nonempty}) (a : ι → Bool) :
    (quittingGame r).stagePayoff (some S) a = r S ∧
    (quittingGame r).transition (some S) a = PMF.pure (some S) := ⟨rfl, rfl⟩

theorem def_behavior (i : ι) :
    (quittingGame r).BehaviorStrategy i =
      ((t : ℕ) → (quittingGame r).Hist t → PMF Bool) := rfl

theorem def_independence (σ : (quittingGame r).BehaviorProfile)
    {t : ℕ} (h : (quittingGame r).Hist t) :
    (quittingGame r).stageActionDist σ h = pmfPi (fun i => σ i t h) := rfl

theorem def_terminal_payoff (σ : (quittingGame r).BehaviorProfile) (i : ι) :
    quittingTerminalPayoff r σ i =
      ∑ S, quittingAbsorbedMassLimit r σ S * r S i := rfl

theorem def_average_payoff (σ : (quittingGame r).BehaviorProfile) (T : ℕ) (i : ι) :
    (quittingGame r).finiteAveragePayoff none T σ i =
      (T : ℝ)⁻¹ * expect ((quittingGame r).histDist σ none T)
        (fun h => (quittingGame r).totalPayoff i h) := rfl

theorem average_tends_to_terminal (σ : (quittingGame r).BehaviorProfile) (i : ι) :
    Filter.Tendsto (fun T => (quittingGame r).finiteAveragePayoff none T σ i)
      Filter.atTop (nhds (quittingTerminalPayoff r σ i)) :=
  tendsto_finiteAveragePayoff_quittingGame r σ i

variable [DecidableEq ι]

/-- Theorem 1 (`thm:main`, `eq:uniform`). The norm on `ι → ℝ` is the sup norm.
The player type may be empty. The target precedes the choice of accuracy. -/
theorem uniform_equilibrium :
    ∃ v : ι → ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ (σ : (quittingGame r).BehaviorProfile) (T₀ : ℕ), 1 ≤ T₀ ∧
        ∀ T : ℕ, T₀ ≤ T →
          ‖(quittingGame r).finiteAveragePayoff none T σ - v‖ ≤ ε ∧
          ∀ i (τ : (quittingGame r).BehaviorStrategy i),
            (quittingGame r).finiteAveragePayoff none T (Function.update σ i τ) i ≤
              (quittingGame r).finiteAveragePayoff none T σ i + ε :=
  quittingGame_exists_uniformEquilibriumPayoff_explicit r

/-- The library tests the same accuracy coordinatewise. -/
theorem def_uniform_payoff (v : ι → ℝ) :
    (quittingGame r).IsUniformEquilibriumPayoff none v ↔
      ∀ ε : ℝ, 0 < ε → ∃ (σ : (quittingGame r).BehaviorProfile) (T₀ : ℕ), ∀ T, T₀ ≤ T →
        (∀ i (τ : (quittingGame r).BehaviorStrategy i),
          (quittingGame r).finiteAveragePayoff none T (Function.update σ i τ) i ≤
            (quittingGame r).finiteAveragePayoff none T σ i + ε) ∧
        ∀ i, |(quittingGame r).finiteAveragePayoff none T σ i - v i| ≤ ε := Iff.rfl

theorem def_minmax (i : ι) :
    quittingPunishmentValue r i =
      ⨅ σ : (quittingGame r).BehaviorProfile, ⨆ τ : (quittingGame r).BehaviorStrategy i,
        quittingTerminalPayoff r (Function.update σ i τ) i := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem def_solo (j : ι) :
    quittingSoloReward r j = r ⟨{j}, Finset.singleton_nonempty j⟩ := rfl

theorem def_normal (i : ι) :
    IsQuittingNormalPlayer r i ↔
      quittingPunishmentValue r i ≤ r ⟨{i}, Finset.singleton_nonempty i⟩ i := Iff.rfl

theorem def_abnormal (i : ι) :
    IsQuittingAbnormalPlayer r i ↔ quittingSoloReward r i i < quittingPunishmentValue r i :=
  Iff.rfl

/-- Lemma 2 (`lem:terminal`). Every behavioral deviation is tested in terminal payoff. -/
theorem terminal (v : Payoff ι) :
    (quittingGame r).IsUniformEquilibriumPayoff none v ↔
      ∀ ε : ℝ, 0 < ε → ∃ σ : (quittingGame r).BehaviorProfile,
        (∀ i (τ : (quittingGame r).BehaviorStrategy i),
          quittingTerminalPayoff r (Function.update σ i τ) i ≤
            quittingTerminalPayoff r σ i + ε) ∧
        ‖quittingTerminalPayoff r σ - v‖ ≤ ε :=
  RestrictedPath.terminal_iff r v

/-! ### One-stage games

A product `q` is given by its Boolean marginals. The quit probability is `(q i true).toReal`. -/

variable (q : ι → PMF Bool) (x : ι → ℝ)

omit [DecidableEq ι] in
theorem def_absorption :
    quittingRootAbsorptionMass q = 1 - ∏ i, (q i false).toReal :=
  congrArg (1 - ·) (quittingStationaryContinueMass_eq_prod_continueProbability q)

omit [DecidableEq ι] in
theorem def_output (i : ι) :
    quittingRootSuccessorPayoff r x q i =
      expect (pmfPi q) (fun a =>
        if h : (quittingQuitters a).Nonempty then r ⟨_, h⟩ i else x i) := rfl

theorem def_offers (i : ι) :
    quittingRootQuitPayoff r x q i =
        quittingRootSuccessorPayoff r x (Function.update q i (PMF.pure true)) i ∧
    quittingRootContinuePayoff r x q i =
        quittingRootSuccessorPayoff r x (Function.update q i (PMF.pure false)) i := ⟨rfl, rfl⟩

theorem nash_iff_regret_le (ε : ℝ) :
    IsεQuittingRootNash r x ε q ↔
      ∀ i, max (quittingRootQuitPayoff r x q i) (quittingRootContinuePayoff r x q i) -
        quittingRootSuccessorPayoff r x q i ≤ ε := by
  rw [← isεQuittingRootEndpointNash_iff_isεQuittingRootNash,
    isεQuittingRootEndpointNash_iff_purePayoff_le]
  simp only [sub_le_iff_le_add', max_le_iff]

/-! ## Lower bounds on continuation payoffs (`sec:bounds`) -/

theorem zero_solo (h : ∀ i, quittingSoloReward r i i ≤ 0) :
    (quittingGame r).IsUniformEquilibriumPayoff none 0 :=
  quittingGame_isUniformEquilibriumPayoff_zero_of_zeroSolo r h

theorem normal_of_positive_solo (j : ι) (hj : 0 < quittingSoloReward r j j) :
    IsQuittingNormalPlayer r j :=
  isQuittingNormalPlayer_of_solo_pos hj

/-- Use radius `B = M + k` for the paper's box `Bₖ`. -/
theorem def_restricted_box (B : ℝ) :
    quittingRestrictedBox r B =
      {v | (∀ i, |v i| ≤ B) ∧ ∀ i, quittingSoloReward r i i < quittingPunishmentValue r i →
        quittingPunishmentValue r i ≤ v i} := rfl

theorem box_properties (B : ℝ) (hr : ∀ S i, |r S i| ≤ B) :
    quittingPunishmentValue r ∈ quittingRestrictedBox r B ∧
      IsCompact (quittingRestrictedBox r B) ∧ Convex ℝ (quittingRestrictedBox r B) :=
  ⟨quittingPunishmentValue_mem_restrictedBox hr, isCompact_quittingRestrictedBox r B,
    convex_quittingRestrictedBox r B⟩

/-- Lemma 3 (`lem:offers`, `eq:floor`). At least one offer meets the minmax value. -/
theorem offers (i : ι) :
    quittingPunishmentValue r i ≤
      max (quittingRootQuitPayoff r (quittingPunishmentValue r) q i)
        (quittingRootContinuePayoff r (quittingPunishmentValue r) q i) := by
  simpa only [sub_zero] using quittingPunishmentValue_sub_le_rootEndpointMax r
    (quittingPunishmentValue r) q i 0 le_rfl (sub_zero _).le

/-- Lemma 4(i) (`lem:box`). Equilibrium outputs preserve the box. -/
theorem box_output (B : ℝ) (hr : ∀ S i, |r S i| ≤ B)
    (hx : x ∈ quittingRestrictedBox r B) (hq : IsεQuittingRootNash r x 0 q) :
    quittingRootSuccessorPayoff r x q ∈ quittingRestrictedBox r B :=
  quittingRootSuccessorPayoff_mem_restrictedBox hr hx hq

/-- Lemma 4(ii) (`lem:box`). Simon's singleton bound. -/
theorem box_singleton (i j : ι) (hi : IsQuittingAbnormalPlayer r i) (hne : i ≠ j) :
    quittingPunishmentValue r i ≤ quittingSoloReward r j i :=
  quittingPunishmentValue_le_soloReward_of_abnormal r hi hne

/-- Lemma 4(ii) (`lem:box`), consequence for normal quitters. -/
theorem box_normal (B : ℝ) (hr : ∀ S i, |r S i| ≤ B) (j : ι) (hj : IsQuittingNormalPlayer r j) :
    quittingSoloReward r j ∈ quittingRestrictedBox r B :=
  quittingSolo_mem_restrictedBox hr hj

end Model

/-! ## From finite sequences to behavioral play (`sec:paths`)

The library subtracts the tolerance from its floor parameter. Adding it back here
keeps the outer box fixed, even on the faces where an abnormal player's payoff equals
the punishment value. We write the outer radius as `M + 1 + 1`. -/

section Paths

open Classical Maths.ChargedPathBudget

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : {S : Finset ι // S.Nonempty} → Payoff ι) (M ρ : ℝ)

/-- Parameter giving exactly the coordinate floors of the outer box. -/
abbrev pathFloor := RestrictedPath.pathFloor r M ρ

/-- Each state in the relation is a payoff vector satisfying these constraints. -/
theorem def_path_state (x : Payoff ι) :
    (∀ i, |x i| ≤ M + 1 + 1 ∧ pathFloor r M ρ i - ρ ≤ x i) ↔
      x ∈ quittingRestrictedBox r (M + 1 + 1) :=
  RestrictedPath.def_path_state r M ρ x

/-- Equation (4.1), `eq:step`. The edge stores a pair of boxed vectors and the product
of Boolean distributions in simplex coordinates. It also carries the floor
inequalities of `def_path_state` at both endpoints. -/
theorem def_step (x y : QuittingRobustChargedState ι (M + 1 + 1))
    (p : QuittingRootSimplex ι) :
    IsQuittingFloorFreeRobustEdge r ρ (M + 1 + 1) x p y ↔
      let q := quittingRootOfSimplex p
      ∀ i, |y.val i - quittingRootSuccessorPayoff r x.val q i| ≤
          ρ * quittingRootAbsorptionMass q ∧
        quittingRootCoordinateNashDefect r x.val q i ≤ ρ * quittingRootAbsorptionMass q :=
  Iff.rfl

/-- A path is either empty at any state or a step followed by a path from its target. -/
abbrev steps := RestrictedPath.steps r M ρ

/-- The empty path has zero weight. -/
theorem def_weight_nil (x) :
    (ChargedRelation.Path.nil x : (steps r M ρ).Path x x).chargeSum = 0 := rfl

/-- Prepending a step adds the conditional absorption probability, without a survival factor. -/
theorem def_weight_cons (e) {y} (p : (steps r M ρ).Path ((steps r M ρ).tgt e) y) :
    (ChargedRelation.Path.cons e p).chargeSum =
      quittingRootAbsorptionMass (quittingRootOfSimplex e.val.val.1.2) + p.chargeSum := rfl

/-- The terminal best response ranges over all behavioral strategies, including ones
that reach the punishment date with positive probability when prescribed play cannot. -/
theorem def_best_response (σ : (quittingGame r).BehaviorProfile) (i : ι) :
    quittingContinuationBestResponseValue r σ i =
      sSup (Set.range fun τ : (quittingGame r).BehaviorStrategy i =>
        quittingTerminalPayoff r (Function.update σ i τ) i) := rfl

/-- The estimate in the proof of Proposition 5. The error is
`2ρ(2m+1) + (2M+2)/m`. The second bound is on the supremum over all deviations. -/
theorem finite_endpoint [Nonempty ι] (hM : 1 ≤ M) (hr : ∀ S i, |r S i| ≤ M)
    (hρ : 0 < ρ) {m : ℕ} (hm : 2 ≤ m) {x y} (p : (steps r M ρ).Path x y)
    (hp : 2 * (m : ℝ) ≤ p.chargeSum) :
    let E := 2 * ρ * (2 * (m : ℝ) + 1) + (M + (M + 1 + 1)) * (1 / (m : ℝ))
    ∃ σ : (quittingGame r).BehaviorProfile, ∀ i,
      |quittingTerminalPayoff r σ i - y.val i| ≤ E ∧
      quittingContinuationBestResponseValue r σ i ≤ y.val i + E :=
  RestrictedPath.finite_endpoint hM hr hρ hm p hp

/-- Proposition 5 (`prop:paths`). For any accuracy and weight threshold, there is
a path at most that far from the target at its final output, with tolerance at most
that accuracy and weight above the threshold. A convergent subsequence of outputs
as in the paper supplies all these witnesses. -/
theorem endpoints [Nonempty ι] (hM : 1 ≤ M) (hr : ∀ S i, |r S i| ≤ M)
    (v : Payoff ι)
    (h : ∀ ε : ℝ, 0 < ε → ∀ L : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ε ∧
      ∃ x y, ∃ p : (steps r M ρ).Path x y, L < p.chargeSum ∧ ‖y.val - v‖ ≤ ε) :
    (quittingGame r).IsUniformEquilibriumPayoff none v :=
  RestrictedPath.uniformEquilibriumPayoff_of_endpoints hM hr v h

/-- Proposition 5 in sequential form. Apply to any convergent subsequence of outputs.
The path is read backwards in play, so the target is the limit of the `y` coordinates. -/
theorem endpoint_limit [Nonempty ι] (hM : 1 ≤ M) (hr : ∀ S i, |r S i| ≤ M)
    (v : Payoff ι) (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n)
    (htol : Filter.Tendsto δ Filter.atTop (nhds 0))
    {x y : ∀ n : ℕ, QuittingFloorRobustChargedState (pathFloor r M (δ n)) (δ n) (M + 1 + 1)}
    (p : ∀ n, (steps r M (δ n)).Path (x n) (y n))
    (hw : Filter.Tendsto (fun n => (p n).chargeSum) Filter.atTop Filter.atTop)
    (hv : Filter.Tendsto (fun n => (y n).val) Filter.atTop (nhds v)) :
    (quittingGame r).IsUniformEquilibriumPayoff none v :=
  RestrictedPath.uniformEquilibriumPayoff_of_tendsto hM hr v δ hδ htol p hw hv

/-- Proposition 5, existence by compactness of the box of endpoints. -/
theorem paths [Nonempty ι] (hM : 1 ≤ M) (hr : ∀ S i, |r S i| ≤ M)
    (h : ∀ ε : ℝ, 0 < ε → ∀ L : ℝ, ∃ x y, ∃ p : (steps r M ε).Path x y,
      L < p.chargeSum) :
    ∃ v, (quittingGame r).IsUniformEquilibriumPayoff none v :=
  RestrictedPath.exists_uniformEquilibriumPayoff_of_paths hM hr h

end Paths

namespace Remark6

open QuittingSureSetOwnerRepair

/-! ### Remark 6. Why the lower bound matters

Players 1 and 2 have indices 0 and 1. The first player quits with probability one half
and the second waits. The continuation is the first player's solo vector. -/

def r (S : {S : Finset (Fin 2) // S.Nonempty}) : Fin 2 → ℝ :=
  if S.val = {0} then ![-1, 0] else if S.val = {1} then ![0, 1] else ![0, -1]

def coin := quittingHazardCoin (1 / 2) (by norm_num) (by norm_num)
def q := quittingSoloStationaryRoot (0 : Fin 2) coin
def x := quittingSoloReward r 0

theorem offers :
    quittingRootQuitPayoff r x q 0 = -1 ∧ quittingRootContinuePayoff r x q 0 = -1 ∧
    quittingRootQuitPayoff r x q 1 = 0 ∧ quittingRootContinuePayoff r x q 1 = 0 := by
  have h : (1 : Fin 2) ≠ 0 := by decide
  unfold q
  rw [quittingRootQuitPayoff_soloStationaryRoot_owner,
    quittingRootContinuePayoff_soloStationaryRoot_owner,
    quittingRootQuitPayoff_soloStationaryRoot_other r h,
    quittingRootContinuePayoff_soloStationaryRoot_other r h]
  norm_num [x, coin, quittingSoloReward, quittingSingletonCollisionReward, r,
    show ({0, 1} : Finset (Fin 2)) ≠ {0} by decide,
    show ({0, 1} : Finset (Fin 2)) ≠ {1} by decide]

theorem fixed_point :
    quittingRootSuccessorPayoff r x q = x ∧ IsεQuittingRootNash r x 0 q ∧
    quittingRootAbsorptionMass q = 1 / 2 := by
  have hx := quittingRootSuccessorPayoff_soloStationaryRoot_self r 0 coin
  refine ⟨hx, ?_, by simp [q, quittingRootAbsorptionMass_soloStationaryRoot, coin]⟩
  rw [← isεQuittingRootEndpointNash_iff_isεQuittingRootNash,
    isεQuittingRootEndpointNash_iff_purePayoff_le]
  change quittingRootSuccessorPayoff r x q = x at hx
  rw [hx]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := offers
  intro i
  fin_cases i <;> norm_num [h₁, h₂, h₃, h₄] <;> norm_num [x, quittingSoloReward, r]

theorem infinite_weight : ¬ Summable (fun _ : ℕ => quittingRootAbsorptionMass q) := by
  rw [summable_const_iff, fixed_point.2.2]
  norm_num

theorem waiting_gain :
    let σ := quittingStationaryProfile r q
    quittingTerminalPayoff r (Function.update σ 0 (quittingAlwaysContinueProfile r 0)) 0 -
      quittingTerminalPayoff r σ 0 = 1 := by
  have heq : Function.update (quittingStationaryProfile r q) 0
      (quittingAlwaysContinueProfile r 0) = quittingAlwaysContinueProfile r := by
    funext i
    fin_cases i <;> rfl
  dsimp only
  rw [heq, quittingTerminalPayoff_quittingAlwaysContinue, q,
    quittingTerminalPayoff_soloStationary r 0 0 coin (by norm_num [coin])]
  norm_num [quittingSoloReward, r]

theorem minmax : quittingPunishmentValue r 0 = 0 := by
  apply le_antisymm
  · have h := quittingPunishmentValue_le_max_solo r 0
    rw [quittingSetReward_of_nonempty r (Finset.singleton_nonempty 0)] at h
    norm_num [r] at h
    exact h
  · refine le_trans ?_ (quittingContinueFloor_le_quittingPunishmentValue r 0)
    refine _root_.Math.Finset.le_insertMin le_rfl fun S hS => ?_
    have h := Finset.disjoint_singleton_right.mp (mem_quittingSurvivorTerminals.mp hS)
    have hne : S.val ≠ {0} := fun e => h (e.symm ▸ Finset.mem_singleton_self 0)
    simp [r, hne]
    split <;> norm_num

theorem excluded (B : ℝ) : x ∉ quittingRestrictedBox r B := by
  have h : IsQuittingAbnormalPlayer r 0 := by
    norm_num [IsQuittingAbnormalPlayer, minmax, quittingSoloSelfPayoff, r]
  intro hx
  have := hx.2 0 h
  norm_num [minmax, x, quittingSoloReward, r] at this

theorem new_face (B : ℝ) (hB : 1 ≤ B) :
    quittingSoloReward r 1 ∈ quittingRestrictedBox r B ∧
    quittingSoloReward r 1 0 = quittingPunishmentValue r 0 := by
  refine ⟨quittingSolo_mem_restrictedBox ?_ (isQuittingNormalPlayer_of_solo_pos ?_), ?_⟩
  · intro S i
    apply le_trans _ hB
    unfold r
    split_ifs <;> fin_cases i <;> norm_num
  · norm_num [quittingSoloSelfPayoff, r]
  · norm_num [quittingSoloReward, r, minmax]

theorem immediate_exit :
    let σ := quittingStationaryProfile r (quittingSoloStationaryRoot 1 (PMF.pure true))
    (quittingGame r).IsεAsymptoticNash (quittingTerminalPayoff r) 0 σ ∧
    quittingTerminalPayoff r σ = quittingSoloReward r 1 ∧
    (quittingGame r).IsUniformEquilibriumPayoff none (quittingSoloReward r 1) := by
  intro σ
  have hpay : quittingTerminalPayoff r σ = quittingSoloReward r 1 :=
    funext fun i => quittingTerminalPayoff_soloStationary r 1 i (PMF.pure true) (by simp)
  suffices h : (quittingGame r).IsεAsymptoticNash (quittingTerminalPayoff r) 0 σ from
    ⟨h, hpay, hpay ▸ quittingGame_isUniformEquilibriumPayoff_of_terminalNash_exact r σ h⟩
  refine isεAsymptoticNash_soloStationary_exact r 1 (PMF.pure true)
    (by simp) (by norm_num [quittingSoloReward, r]) ?_
  intro i hi
  fin_cases i
  · norm_num [quittingSoloReward, quittingSingletonCollisionReward, r,
      show ({1, 0} : Finset (Fin 2)) ≠ {0} by decide,
      show ({1, 0} : Finset (Fin 2)) ≠ {1} by decide]
  · exact (hi rfl).elim

end Remark6

/-! ## A smooth function from bounded path weights (`sec:smoothing`) -/

section Smoothing

open scoped ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : {S : Finset ι // S.Nonempty} → Payoff ι) (M ρ : ℝ)

/-- Proposition 7 (`prop:smooth`), including the full absorption decrease of
(5.1), `eq:potential`, for every equilibrium on the closed inner box. The kernel uses
radius `min ρ 1 / 4`, so the bound `ρ ≤ 1` is unnecessary. -/
theorem smooth (hr : ∀ S i, |r S i| ≤ M) (hρ : 0 < ρ)
    (h : ∃ L : ℝ, ∀ x y, ∀ p : (steps r M ρ).Path x y, p.chargeSum ≤ L) :
    ∃ H : Payoff ι → ℝ, ContDiff ℝ ∞ H ∧
      ∀ x ∈ quittingRestrictedBox r (M + 1), ∀ q, IsεQuittingRootNash r x 0 q →
        H (quittingRootSuccessorPayoff r x q) + quittingRootAbsorptionMass q ≤ H x :=
  RestrictedPath.smooth r M ρ hr hρ h

/-- The abstract's unbounded path conclusion in the positive solo case.
Number the players by `Fin n` as in the degree argument. Propositions 7 and 8
supply exactly the hypothesis of Proposition 5. -/
theorem unbounded_paths {n : ℕ} [NeZero n]
    (reward : {S : Finset (Fin n) // S.Nonempty} → Payoff (Fin n))
    (hr : ∀ S i, |reward S i| ≤ M) (hpos : ∃ j, 0 < QuittingNormal.solo reward j)
    (hρ : 0 < ρ) (L : ℝ) :
    ∃ x y, ∃ p : (steps reward M ρ).Path x y, L < p.chargeSum :=
  RestrictedPath.unbounded_paths M ρ reward hr hpos hρ L

end Smoothing

/-! ## The degree of equilibria returning to a component (`sec:degree`)

Use players `Fin n` and **untranslated** continuation payoffs throughout this section.
Thus `x` here is the paper's `x + s`, the domain is `B_*`, and `H` here is its `H₀`.
The minimum margin subtracts the singleton receipts. This change leaves quit
probabilities and the residual unchanged. -/

section Degree

open QuittingNormal Math.Topology Math.Topology.CriticalLevel Filter Topology

variable {n : ℕ} (r : Table n) {M : ℝ} {H : State n → ℝ}

/-- Proposition 8 (`prop:impossible`). Multiply the potential by a smooth cutoff
equal to one on the box. Closure under root outputs preserves the inequality.
The remaining lemmas use the resulting global C¹ formulation directly. -/
theorem impossible [NeZero n] (hr : ∀ t i, |r t i| ≤ M) (hpos : ∃ j, 0 < solo r j) :
    ¬ ∃ (U : Set (State n)) (H : State n → ℝ), IsOpen U ∧
      quittingRestrictedBox r (M + 1) ⊆ U ∧ ContDiffOn ℝ 1 H U ∧
      IsQuittingRestrictedExactRootPotential r (M + 1) H := by
  rintro ⟨U, H, hU, hsub, hH, hpot⟩
  have hclosed := (isCompact_quittingRestrictedBox r (M + 1)).isClosed
  obtain ⟨V, hv, hKV, hVU⟩ := normal_exists_closure_subset hclosed hU hsub
  obtain ⟨f, hf, _, hs, he⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1) hv hclosed hKV
  have hglobal : ContDiff ℝ 1 (fun x => f x * H x) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact hf.contDiffAt.mul (hH.contDiffAt (hU.mem_nhds hx))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
      (show x ∈ (closure V)ᶜ from fun h => hx (hVU h))] with y hy
    have hfy : f y = 0 := by
      rw [← Function.notMem_support, hs]
      exact fun h => hy (subset_closure h)
    exact (congrArg (· * H y) hfy).trans (zero_mul _)
  apply QuittingFinite.no_exactRootPotential r hr hpos hglobal
  intro x hx q hq
  have hy := quittingRootSuccessorPayoff_mem_restrictedBox
    (fun t i => (hr t i).trans (lt_add_one M).le) hx hq
  simpa only [(he _).mp hx, (he _).mp hy, one_mul] using hpot x hx q hq

/-- The margin `m` in untranslated coordinates. -/
theorem def_soloMargin [NeZero n] (x : State n) :
    soloMargin r x = Finset.univ.inf' Finset.univ_nonempty (fun i => x i - solo r i) := rfl

/-- Lemma 9 (`lem:local`), first assertion (`eq:derivative`). -/
theorem local_derivative (hr : ∀ t i, |r t i| ≤ M) (hH : ContDiff ℝ 1 H)
    (hpot : IsQuittingRestrictedExactRootPotential r (M + 1) H)
    {x : State n} (hx : x ∈ quittingRestrictedBox r (M + 1))
    (hs : ∀ i, solo r i ≤ x i) (j : Fin n) (hj : x j = solo r j) :
    fderiv ℝ H x (quittingSoloReward r j - x) ≤ -1 := by
  have hK := QuittingFinite.restricted_passageBox r hr
  have hd := quittingSingletonFace_drift_of_upperCone (reward := r) hr (lt_add_one M) x j
    (fun i => ⟨hs i, (hK.subset hx).2 i⟩) hj (fderiv ℝ H x)
    (hH.differentiable one_ne_zero x).hasFDerivAt
    (fun y hxy hy => hpot y (hK.upper x hx y (mem_signedBox_iff.mpr hy) hxy))
  rwa [← neg_sub, map_neg, neg_le_neg_iff]

/-- The clipped residual, with `sigmaValue` and `gammaValue` the Quit and Continue offers. -/
theorem def_hazardResidual (x q : State n) (i : Fin n) :
    hazardResidual r x q i = q i - min 1 (max 0 (q i +
      (sigmaValue (weightOfReward r) q i - gammaValue (weightOfReward r) q i (x i)))) :=
  rfl

/-- The untranslated output `Y + s`. -/
theorem def_hazardOutput (x q : State n) (i : Fin n) :
    hazardOutput r x q i = q i * sigmaValue (weightOfReward r) q i +
      (1 - q i) * gammaValue (weightOfReward r) q i (x i) := rfl

/-- The absorption probability `a`. -/
theorem def_hazardCharge (q : State n) :
    hazardCharge q = 1 - ∏ i, (1 - q i) := rfl

/-- Zeros lie in the cube and represent precisely exact Nash roots. -/
theorem residual_zero_iff (x q : State n) :
    hazardResidual r x q = 0 ↔
      ∃ hq : q ∈ hazardCube, IsεQuittingRootNash r x 0 (rootOfHazard q hq.1 hq.2) := by
  constructor
  · intro hz
    have hq := hazardResidual_zero_mem_cube r hz
    exact ⟨hq, (hazardResidual_eq_zero_iff_isZeroNash r x q hq).mp hz⟩
  · rintro ⟨hq, he⟩
    exact (hazardResidual_eq_zero_iff_isZeroNash r x q hq).mpr he

/-- Lemma 9 (`lem:local`), second assertion. The bound holds on the whole signed box. -/
theorem local_separation [NeZero n] (M ξ : ℝ) (hξ : 0 < ξ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ signedBox M, ξ ≤ soloMargin r x →
      ∀ q, hazardResidual r x q = 0 → q ≠ 0 → δ ≤ hazardCharge q :=
  hazardCharge_uniform_lower_bound r M ξ hξ

/-- An isolating open set computes the degree of the selected roots. -/
theorem def_selectedDegree (f : State n → State n) (A U : Set (State n))
    (ho : IsOpen U) (hb : Bornology.IsBounded U) (hc : ContinuousOn f (closure U))
    (hz : ∀ q ∈ frontier U, f q ≠ 0) (he : ∀ q, f q = 0 → (q ∈ U ↔ q ∈ A)) :
    selectedDegree f A = ambientDegree f U 0 ho hb hc hz :=
  selectedDegree_eq_ambientDegree f A U ho hb hc hz he

/-- `eq:total`. Selecting every zero gives degree one. -/
theorem total_degree (x : State n) :
    selectedDegree (hazardResidual r x) Set.univ = 1 := by
  apply selectedDegree_eq_one_of_total _ _
    ((continuous_hazardResidual r).comp (continuous_const.prodMk continuous_id))
  · intro q
    change q - hazardResidual r x q ∈ hazardCube
    rw [hazardResidual, sub_sub_cancel]
    exact hazardSelfMap_mem_cube r x q
  · exact fun _ _ => Set.mem_univ _

/-- Transport a family indexed by time to vector parameters. -/
private theorem degree_aux (τ : State n → unitInterval) (hτ : Continuous τ)
    (F : unitInterval → State n → State n)
    (hF : Continuous (fun p : unitInterval × State n => F p.1 p.2))
    (hbox : ∀ t q, F t q = 0 → q ∈ Set.Icc 0 1)
    (A : unitInterval → Set (State n))
    (hstable : ∀ t q, F t q = 0 →
      ∀ᶠ p : unitInterval × State n in 𝓝 (t, q), F p.1 p.2 = 0 →
        (p.2 ∈ A p.1 ↔ q ∈ A t)) (v w : State n) :
    selectedDegree (F (τ v)) (A (τ v)) = selectedDegree (F (τ w)) (A (τ w)) := by
  let P : State n × State n → unitInterval × State n := fun p => (τ p.1, p.2)
  have hp : Continuous P := by unfold P; fun_prop
  refine selectedDegree_eq_of_isPreconnected (fun u => F (τ u)) (hF.comp hp)
    (fun u => hbox (τ u)) Set.univ isPreconnected_univ (fun u => A (τ u))
    ?_ (Set.mem_univ v) (Set.mem_univ w)
  intro u _ q hq
  have ht : Tendsto P (𝓝 (u, q)) (𝓝 (τ u, q)) := hp.tendsto (u, q)
  exact (ht.eventually (hstable (τ u) q hq)).mono fun _ h _ => h

private theorem degree_time (F : unitInterval → State n → State n) [NeZero n]
    (hF : Continuous (fun p : unitInterval × State n => F p.1 p.2))
    (hbox : ∀ t q, F t q = 0 → q ∈ Set.Icc 0 1)
    (A : unitInterval → Set (State n))
    (hstable : ∀ t q, F t q = 0 →
      ∀ᶠ p : unitInterval × State n in 𝓝 (t, q), F p.1 p.2 = 0 →
        (p.2 ∈ A p.1 ↔ q ∈ A t)) (s t : unitInterval) :
    selectedDegree (F s) (A s) = selectedDegree (F t) (A t) := by
  let τ : State n → unitInterval := fun v => Set.projIcc 0 1 zero_le_one (v 0)
  have hτ : Continuous τ := by unfold τ; fun_prop
  have ht (u : unitInterval) : τ (fun _ => u.val) = u :=
    Set.projIcc_of_mem zero_le_one u.property
  have he := degree_aux τ hτ F hF hbox A hstable (fun _ => s.val) (fun _ => t.val)
  rwa [ht, ht] at he

private theorem continuous_along_path (F : State n → State n → State n)
    (hF : Continuous (fun p : State n × State n => F p.1 p.2))
    (x : unitInterval → State n) (hx : Continuous x) :
    Continuous (fun p : unitInterval × State n => F (x p.1) p.2) := by
  have hc : Continuous (fun p : unitInterval × State n => (x p.1, p.2)) := by fun_prop
  exact hF.comp hc

/-- Lemma 10 (`lem:degree`). Membership in the selection is locally constant on
the zero graph. The path can revisit the same input with a different selection.
The proof uses one coordinate of a vector parameter as time, clipped to [0,1]. -/
theorem degree [NeZero n] (x : unitInterval → State n) (hx : Continuous x)
    (A : unitInterval → Set (State n))
    (hstable : ∀ t q, hazardResidual r (x t) q = 0 →
      ∀ᶠ p : unitInterval × State n in 𝓝 (t, q), hazardResidual r (x p.1) p.2 = 0 →
        (p.2 ∈ A p.1 ↔ q ∈ A t)) (s t : unitInterval) :
    selectedDegree (hazardResidual r (x s)) (A s) =
      selectedDegree (hazardResidual r (x t)) (A t) := by
  refine degree_time (fun u => hazardResidual r (x u)) ?_ ?_ A hstable s t
  · exact continuous_along_path (hazardResidual r) (continuous_hazardResidual r) x hx
  · intro t q h
    exact hazardResidual_zero_mem_cube r (x := x t) (q := q) h

/-- Lemma 11 (`lem:min`), attainment. Lean works with path components of strict sublevels. -/
theorem component_minimum (K : Set (State n)) (hK : IsCompact K) (hc : Convex ℝ K)
    (hH : Continuous H) (h : ℝ) (b : State n) (hb : b ∈ sublevel K H h) :
    ∃ z ∈ pathComponentIn (sublevel K H h) b,
      IsMinOn H (closure (pathComponentIn (sublevel K H h) b)) z := by
  obtain ⟨z, hz, hmin⟩ := exists_component_minimum hK hc hH hb
  exact ⟨z, hz, hmin.closure hH.continuousOn⟩

/-- Lemma 11 (`lem:min`), degree at a minimum in the component. The proof
excludes zero margin using the local minimum bound of Lemma 12. The descent
step transports the degree of the nonzero roots returning to the lower component. -/
theorem minimum_degree [NeZero n] (hr : ∀ t i, |r t i| ≤ M) (hH : ContDiff ℝ 1 H)
    (hpot : IsQuittingRestrictedExactRootPotential r (M + 1) H)
    (h : ℝ) (b z : State n) (hb : b ∈ sublevel (quittingRestrictedBox r (M + 1)) H h)
    (V : Set (State n)) (hV : V = pathComponentIn (sublevel (quittingRestrictedBox r
      (M + 1)) H h) b) (hz : z ∈ closure V) (hmin : IsMinOn H (closure V) z) :
    z ∈ V ∧ soloMargin r z ≠ 0 ∧
    (∀ q, hazardResidual r z q = 0 → q ≠ 0 → hazardOutput r z q ∉ closure V) ∧
    selectedDegree (hazardResidual r z) {q | hazardOutput r z q ∈ V} =
      if soloMargin r z < 0 then 0 else 1 := by
  have hsub : V ⊆ quittingRestrictedBox r (M + 1) := by
    rw [hV]
    exact fun _ hx => (pathComponentIn_subset hx).1
  have hbV : b ∈ V := hV.symm ▸ mem_pathComponentIn_self hb
  have hz' : z ∈ sublevel (quittingRestrictedBox r (M + 1)) H h :=
    ⟨closure_minimal hsub (isCompact_quittingRestrictedBox _ _).isClosed hz,
      (hmin (subset_closure hbV)).trans_lt hb.2⟩
  obtain ⟨x, hx, hxV⟩ := mem_closure_iff_nhds.mp hz _
    (eventually_component (convex_quittingRestrictedBox r _) hH.continuous hz' b)
  have hzV := (hx (hsub hxV)).mp (hV ▸ hxV)
  have hzmem : z ∈ V := hV.symm ▸ hzV
  have hlocal := localMin_of_component (convex_quittingRestrictedBox r _) hH.continuous hz'
    (by rw [pathComponentIn_congr hzV, ← hV]; exact fun _ hy => hmin (subset_closure hy))
  obtain ⟨_, _, hη, _, hbound, _⟩ := exists_uniform_passage_on r hr
    (QuittingFinite.restricted_passageBox r hr) hH hpot
  have hm : soloMargin r z ≠ 0 := fun he =>
    (hη.trans (hbound z hz'.1 hlocal he.ge)).ne he.symm
  have hdrop (q) (hq : hazardResidual r z q = 0) (hne : q ≠ 0) :
      H (hazardOutput r z q) < H z := by
    have hc := hazardResidual_zero_mem_cube r hq
    refine (lt_add_of_pos_right _ (hazardCharge_pos r hq hne)).trans_le ?_
    unfold hazardOutput
    rw [quittingHazardBellmanPayoff_eq_rootSuccessorPayoff r q z hc.1 hc.2,
      hazardCharge_eq_absorptionMass q hc]
    exact hpot z hz'.1 _ ((hazardResidual_eq_zero_iff_isZeroNash r z q hc).mp hq)
  have hout := fun q hq hne hy => (hdrop q hq hne).not_ge (hmin hy)
  refine ⟨hzmem, hm, hout, ?_⟩
  have honly : ∀ q, hazardOutput r z q ∈ V → hazardResidual r z q = 0 → q = 0 :=
    fun q hy hq => Classical.byContradiction fun hne => hout q hq hne (subset_closure hy)
  split
  · rename_i hneg
    apply selectedDegree_eq_zero
    intro q hy hq
    obtain rfl := honly q hy hq
    exact hneg.not_ge ((le_soloMargin_iff r).mpr fun i =>
      sub_nonneg.mpr ((hazardResidual_blank_iff r z).mp hq i))
  · rename_i hnonneg
    have hpos := lt_of_le_of_ne (le_of_not_gt hnonneg) (Ne.symm hm)
    have hpair : Continuous (fun q : State n => (z, q)) := continuous_const.prodMk continuous_id
    apply selectedDegree_eq_one_of_blank _ _ ((continuous_hazardResidual r).comp hpair)
      _ _ honly
    · exact (hpair.tendsto 0).eventually (hazardResidual_eventually_eq_snd r
        (fun i => sub_pos.mp (hpos.trans_le ((le_soloMargin_iff r).mp le_rfl i))))
    · change hazardOutput r z 0 ∈ V
      rw [hazardOutput_blank]
      exact hzmem

/-- Lemma 12 (`lem:passage`). Local minima on the box include component minima by
`localMin_of_component`. Tilt the solo reward vector by lowering its owner's
coordinate. The marked point separates the high-margin part of the segment from
the part with a guaranteed drop, ending at zero margin. -/
theorem passage [NeZero n] (hr : ∀ t i, |r t i| ≤ M) (hH : ContDiff ℝ 1 H)
    (hpot : IsQuittingRestrictedExactRootPotential r (M + 1) H) :
    let K := quittingRestrictedBox r (M + 1)
    ∃ η γ : ℝ, 0 < η ∧ 0 < γ ∧
      (∀ z ∈ K, IsLocalMinOn H K z → 0 ≤ soloMargin r z → η < soloMargin r z) ∧
      ∀ x ∈ K, soloMargin r x = η → ∃ b y,
        JoinedIn {w | w ∈ K ∧ η / 2 ≤ soloMargin r w ∧ H w ≤ H x} x b ∧
        JoinedIn {w | w ∈ K ∧ H w ≤ H x - γ} b y ∧ soloMargin r y = 0 :=
  exists_uniform_passage_on r hr (QuittingFinite.restricted_passageBox r hr) hH hpot

/-- Section 6.4, the induction step of Proposition 8. One positive decrement works for
every level and every component of degree one meeting the nonpositive margin. The point
marking a component is where we compute its degree. -/
theorem lower_component_step [NeZero n] (hr : ∀ t i, |r t i| ≤ M) (hH : ContDiff ℝ 1 H)
    (hpot : IsQuittingRestrictedExactRootPotential r (M + 1) H) :
    let K := quittingRestrictedBox r (M + 1)
    let P := DegreeOneComponent K H (soloMargin r) (hazardResidual r) (hazardOutput r)
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ h p, P h p → ∃ b, P (h - Δ) b ∧
      pathComponentIn (sublevel K H (h - Δ)) b ⊆ pathComponentIn (sublevel K H h) p := by
  intro K P
  have hK := QuittingFinite.restricted_passageBox r hr
  obtain ⟨η, γ, hη, hγ, hmin, hpass⟩ := passage r hr hH hpot
  obtain ⟨δ, hδ, hsep⟩ := local_separation r M (η / 2) (half_pos hη)
  refine ⟨min γ δ, lt_min hγ hδ, ?_⟩
  intro h p hp
  refine lower_degree_one_component K H (soloMargin r) (hazardResidual r) (hazardOutput r)
    hazardCharge η γ hK.compact hK.convex hH.continuous (continuous_soloMargin r)
    (continuous_hazardResidual r) (continuous_hazardOutput r)
    (sub_hazardResidual_mem_cube r) (fun _ _ => hazardResidual_blank_ne_of_neg r)
    (fun _ _ => hazardResidual_eq_snd_of_pos r) (fun x _ => hazardOutput_blank r x)
    (fun _ _ _ hq => hazardCharge_pos r hq)
    (fun _ hx _ hq => ⟨QuittingFinite.hazardOutput_mem_restrictedBox r hr hx hq,
      HasExactRootDrift.hazard hpot hx hq⟩) hη hγ hmin ?_ hδ
    (fun x hx => hsep x (hK.subset hx)) hp
  intro x hx hm
  obtain ⟨b, y, hxb, hby, hy⟩ := hpass x hx hm
  exact ⟨b, y, hxb, hby, hy.le⟩

end Degree

end GameTheory.Paper

end

/-! ## Transitive axiom audit

Check every local declaration, including private helpers, against Lean's standard axioms.
Requiring the main theorem among the local declarations also guards against an empty audit.
-/

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let localNames := (← getEnv).constants.foldStage2 (fun acc name _ => acc.push name) #[]
  unless localNames.contains ``GameTheory.Paper.uniform_equilibrium do
    throwError "The paper audit did not find the main theorem in this module"
  for name in localNames do
    for dependency in ← Lean.collectAxioms name do
      unless allowed.contains dependency do
        throwError "Paper audit failed for {name} on forbidden axiom {dependency}"
