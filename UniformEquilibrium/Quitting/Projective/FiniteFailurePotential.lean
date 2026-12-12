import UniformEquilibrium.Quitting.Projective.FloorRobustCapacitySmoothing
import UniformEquilibrium.Quitting.Projective.RobustChargedRelationPacketAdapter
import UniformEquilibrium.Quitting.Projective.ExactRootPotentialRestriction
import UniformEquilibrium.Quitting.Root.ProductRootProbabilityBridge
import UniformEquilibrium.Quitting.Classification.FinitePlayer.Bounds

/-! # Restricted smooth descent from failure of a uniform equilibrium payoff

An abnormal player's punishment floor is imposed along the whole path. For each normal
player a large punishment deficit falls by a fixed amount at every step. Discarding a
bounded initial segment therefore gives packets with all the required floors.
-/

noncomputable section

namespace GameTheory

open Maths.ChargedPathBudget

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {reward : {S : Finset ι // S.Nonempty} → Payoff ι}
    {floor : Payoff ι} {B ε τ : ℝ}

namespace RestrictedPath

private abbrev relation (reward : {S : Finset ι // S.Nonempty} → Payoff ι)
    (floor : Payoff ι) (ε B : ℝ) :=
  quittingFloorRobustChargedRelation reward floor ε B

private def DebtBound (reward : {S : Finset ι // S.Nonempty} → Payoff ι)
    (τ B : ℝ) (n : ℕ) (x : Payoff ι) : Prop :=
  ∀ i, quittingPunishmentValue reward i - x i ≤ τ + n * (τ ^ 2 / (8 * B))

private theorem next_debt
    (hB : 0 < B) (hr : ∀ t i, |reward t i| ≤ B)
    (hf : ∀ i, IsQuittingAbnormalPlayer reward i → quittingPunishmentValue reward i ≤ floor i)
    (hτ : 0 < τ) (hε : 0 < ε) (hsmall : 2 * ε ≤ min (τ / 2) (τ ^ 2 / (8 * B)))
    (e : QuittingFloorRobustChargedEdge reward floor ε B) {n : ℕ}
    (h : DebtBound reward τ B (n + 1) e.1.1.1.1.1) :
    DebtBound reward τ B n e.1.1.2.1 := by
  intro i
  by_cases hbad : τ < quittingPunishmentValue reward i - e.1.1.2.1 i
  · have hnormal : IsQuittingNormalPlayer reward i := by
      apply le_of_not_gt
      intro ha
      linarith [hf i ha, (e.2 i).2, hsmall.trans (min_le_left _ _)]
    let root := quittingRootOfSimplex e.1.1.1.2
    let x := e.1.1.1.1.1
    let y := e.1.1.2.1
    have hbell : |y i - quittingRootSuccessorPayoff reward x root i| ≤
        ε * quittingRootAbsorptionMass root := (e.1.2 i).1
    have hreg : quittingRootCoordinateNashDefect reward x root i ≤
        ε * quittingRootAbsorptionMass root := (e.1.2 i).2
    unfold quittingRootCoordinateNashDefect at hreg
    have hscale := mul_le_of_le_one_right hε.le (quittingRootAbsorptionMass_le_one root)
    have hmax : max (quittingRootQuitPayoff reward x root i)
        (quittingRootContinuePayoff reward x root i) ≤ y i + 2 * ε := by
      linarith [neg_le_of_abs_le hbell]
    have hd := quittingEndpointError_punishmentDebtDrop_gt reward x y root i
      hB hr hnormal hτ hsmall (le_max_left _ _ |>.trans hmax)
        (le_max_right _ _ |>.trans hmax) hbad
    specialize h i
    rw [Nat.cast_succ] at h
    change quittingPunishmentValue reward i - y i ≤ _
    linarith only [h, hd]
  · exact (le_of_not_gt hbad).trans (le_add_of_nonneg_right (by positivity))

private def project {s t}
    (p : (relation reward floor ε B).Path s t) :
    (quittingFloorFreeRobustChargedRelation reward ε B).Path
      s.forgetFloor t.forgetFloor :=
  match p with
  | .nil x => .nil x.forgetFloor
  | .cons e rest => .cons e.1 (project rest)

private theorem project_charge {s t}
    (p : (relation reward floor ε B).Path s t) :
    (project p).chargeSum = p.chargeSum := by
  induction p with
  | nil => rfl
  | cons e rest ih =>
    exact congrArg (fun z => (relation reward floor ε B).charge e + z) ih

private theorem project_floor
    (hB : 0 < B)
    (hstep : ∀ (e : QuittingFloorRobustChargedEdge reward floor ε B) (n : ℕ),
      DebtBound reward τ B (n + 1) e.1.1.1.1.1 → DebtBound reward τ B n e.1.1.2.1)
    {s t} (p : (relation reward floor ε B).Path s t)
    (h : DebtBound reward τ B 0 s.1) (time : ℕ) :
    DebtBound reward τ B 0 (quittingRobustChargedPathValue (project p) time).1 := by
  induction p generalizing time with
  | nil => exact h
  | cons e rest ih =>
    cases time with
    | zero => exact h
    | succ time =>
      apply ih _ time
      apply hstep e 0
      intro i
      specialize h i
      simp only [Nat.cast_zero, zero_mul, add_zero] at h
      exact h.trans (le_add_of_nonneg_right (by positivity))

private theorem packet_of_path
    (hstep : ∀ (e : QuittingFloorRobustChargedEdge reward floor ε B) (n : ℕ),
      DebtBound reward τ B (n + 1) e.1.1.1.1.1 → DebtBound reward τ B n e.1.1.2.1)
    (hB : 0 < B) (hle : ε ≤ τ)
    {c : ℝ} (hc : 0 ≤ c) {s t} (p : (relation reward floor ε B).Path s t)
    (n : ℕ) (h : DebtBound reward τ B n s.1) (hcharge : c + n ≤ p.chargeSum) :
    Nonempty (QuittingAbsorptionWeightedForwardPacket reward
      (quittingForwardPacketCoordinateBox B) τ c) := by
  induction n generalizing s with
  | zero =>
    let packet := quittingRobustChargedPathToFloorFreePacket (project p)
    refine ⟨packet.dropInitialRows 0 (Nat.zero_le _) hle ?_ ?_⟩
    · intro time _ _ i
      have hi := project_floor hB hstep p h time i
      simp only [Nat.cast_zero, zero_mul, add_zero] at hi
      exact sub_le_comm.mp hi
    · rw [Nat.Ico_zero_eq_range]
      apply le_trans _ packet.chargeTarget_le
      rw [project_charge]
      simpa using hcharge
  | succ n ih =>
    cases p with
    | nil =>
      rw [ChargedRelation.Path.chargeSum_nil, Nat.cast_succ] at hcharge
      linarith [Nat.cast_nonneg (α := ℝ) n]
    | cons e rest =>
      apply ih rest (hstep e n h)
      rw [ChargedRelation.Path.chargeSum_cons, Nat.cast_succ] at hcharge
      have he : (relation reward floor ε B).charge e ≤ 1 :=
        quittingRootAbsorptionMass_le_one _
      linarith

/-- Any floors covering abnormal players suffice. The remaining players satisfy the
punishment inequalities after dropping a bounded initial segment of each path. -/
theorem exists_uniformEquilibriumPayoff_of_unbounded_varyingFloorPaths [Nonempty ι]
    (f : ℝ → Payoff ι)
    (hB : 0 < B) (hr : ∀ t i, |reward t i| ≤ B)
    (hf : ∀ ε, 0 < ε → ∀ i, IsQuittingAbnormalPlayer reward i →
      quittingPunishmentValue reward i ≤ f ε i)
    (hunbounded : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ¬ (quittingFloorRobustChargedRelation reward (f ε) ε B).HasFiniteBudget) :
    ∃ payoff : Payoff ι, (quittingGame reward).IsUniformEquilibriumPayoff none payoff := by
  apply quittingGame_exists_uniformEquilibriumPayoff_of_absorptionWeightedPackets reward B hB hr
  intro τ hτ c hc
  let κ := τ ^ 2 / (8 * B)
  have hκ : 0 < κ := by unfold κ; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((B + B) / κ)
  have hn' := (div_lt_iff₀ hκ).mp hn
  let ε := min 1 (min (τ / 2) κ / 2)
  have hε : 0 < ε := lt_min zero_lt_one (by positivity)
  have hsmall : 2 * ε ≤ min (τ / 2) κ := by
    linarith [show ε ≤ min (τ / 2) κ / 2 from min_le_right _ _]
  have hle : ε ≤ τ := by linarith [hsmall.trans (min_le_left _ _)]
  have hu := hunbounded ε hε (min_le_left _ _)
  change ¬ BddAbove (relation reward (f ε) ε B).pathCharges at hu
  obtain ⟨_, ⟨s, t, p, rfl⟩, hcharge⟩ := not_bddAbove_iff.mp hu (c + n)
  refine packet_of_path (fun e _ => next_debt hB hr (hf ε hε) hτ hε hsmall e)
    hB hle hc p n ?_ hcharge.le
  intro i
  change quittingPunishmentValue reward i - s.1 i ≤ τ + n * κ
  linarith [le_of_abs_le (abs_quittingPunishmentValue_le_bound hr i),
    neg_le_of_abs_le (s.2 i).1]

/-- Any floors covering abnormal players suffice. The remaining players satisfy the
punishment inequalities after dropping a bounded initial segment of each path. -/
theorem exists_uniformEquilibriumPayoff_of_unbounded_floorPaths [Nonempty ι]
    (hB : 0 < B) (hr : ∀ t i, |reward t i| ≤ B)
    (hf : ∀ i, IsQuittingAbnormalPlayer reward i → quittingPunishmentValue reward i ≤ floor i)
    (hunbounded : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ¬ (quittingFloorRobustChargedRelation reward floor ε B).HasFiniteBudget) :
    ∃ payoff : Payoff ι, (quittingGame reward).IsUniformEquilibriumPayoff none payoff :=
  exists_uniformEquilibriumPayoff_of_unbounded_varyingFloorPaths
    (fun _ => floor) hB hr (fun _ _ => hf) hunbounded

open scoped ContDiff
open Math.OneSidedCapacitySmoothing

/-- Smooth descent up to the boundary of the restricted box. Only the translated
edge needs the outer floor, so the kernel can start at a point on that floor. -/
theorem exists_smoothPotential_of_finiteBudget
    (hr : ∀ t i, |reward t i| ≤ B)
    (hε : 0 < ε)
    (hf : ∀ x ∈ quittingRestrictedBox reward B, ∀ i, floor i - ε ≤ x i)
    (hcap : (quittingFloorRobustChargedRelation reward floor ε (B + 1)).HasFiniteBudget) :
    ∃ H, ContDiff ℝ ∞ H ∧ IsQuittingRestrictedExactRootPotential reward B H := by
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  let kernel := canonicalOneSidedSmoothKernel (coordinate := ι) (δ / 4) (by positivity)
  have hint := (integrable_quittingFloorRobustCapacityZeroExtension hcap).locallyIntegrable
  refine ⟨_, kernel.contDiff_average _ hint, ?_⟩
  intro x hx root hnash
  have hy := quittingRootSuccessorPayoff_mem_restrictedBox hr hx hnash
  let source : QuittingRobustChargedState ι B := ⟨x, hx.1⟩
  let target : QuittingRobustChargedState ι B :=
    ⟨quittingRootSuccessorPayoff reward x root, hy.1⟩
  let e : QuittingRobustChargedEdge reward (δ / 4) B :=
    ⟨((source, quittingSimplexOfRoot root), target),
      isQuittingFloorFreeRobustEdge_of_exactRoot reward (by positivity) hr source root hnash⟩
  rw [add_comm]
  apply kernel.charge_add_average_le_average _ hint
  intro d hd
  have hs := kernel.shift_mem d hd
  let translated := QuittingRobustChargedEdge.vectorTranslate e (-d) hδ.le (min_le_right _ _)
    (fun i => (hs i).1.le) (fun i => (hs i).2.le)
  have hscale : δ * quittingRobustChargedEdgeAbsorption translated.1 ≤
      ε * quittingRobustChargedEdgeAbsorption translated.1 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (quittingRootAbsorptionMass_nonneg _)
  let edge : QuittingFloorRobustChargedEdge reward floor ε (B + 1) :=
    ⟨⟨translated.1, fun i => ⟨(translated.2 i).1.trans hscale, (translated.2 i).2.trans hscale⟩⟩,
      fun i => ⟨(hf x hx i).trans (le_add_of_nonneg_right (hs i).1.le),
        (hf _ hy i).trans (le_add_of_nonneg_right (hs i).1.le)⟩⟩
  let R := quittingFloorRobustChargedRelation reward floor ε (B + 1)
  have hval (v : QuittingFloorRobustChargedState floor ε (B + 1)) :
      quittingFloorRobustCapacityZeroExtension reward floor ε (B + 1) v.1 = R.value v :=
    Subtype.val_injective.extend_apply R.value (fun _ => 0) v
  have h := (R.value_isBoundedPotential hcap).isPotential edge
  rw [← hval, ← hval, add_comm] at h
  have hc : R.charge edge = quittingRootAbsorptionMass root :=
    congrArg quittingRootAbsorptionMass (quittingRootOfSimplex_simplexOfRoot root)
  rw [hc] at h
  simp only [sub_eq_add_neg]
  exact h

end RestrictedPath

/-- Failure of a uniform payoff yields smooth descent on the restricted continuation
box. Only abnormal players are subject to a punishment floor at an exact root. -/
theorem exists_restrictedExactRootPotential_of_failure [Nonempty ι]
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι) (M : ℝ)
    (hreward : ∀ t i, |reward t i| ≤ M)
    (hfail : ¬ ∃ payoff : Payoff ι, (quittingGame reward).IsUniformEquilibriumPayoff none payoff) :
    ∃ H, ContDiff ℝ 1 H ∧ IsQuittingRestrictedExactRootPotential reward (M + 1) H := by
  classical
  have hM : 0 ≤ M := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (abs_nonneg _).trans (hreward ⟨{i}, Finset.singleton_nonempty i⟩ i)
  let B := M + 1
  have hr : ∀ t i, |reward t i| ≤ B := fun t i => (hreward t i).trans (lt_add_one M).le
  let floor : Payoff ι := fun i =>
    if IsQuittingAbnormalPlayer reward i then quittingPunishmentValue reward i else -B
  have hf : ∀ i, IsQuittingAbnormalPlayer reward i → quittingPunishmentValue reward i ≤ floor i :=
    fun i hi => by simp [floor, hi]
  have hbudget : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      (quittingFloorRobustChargedRelation reward floor ε (B + 1)).HasFiniteBudget := by
    by_contra! hu
    apply hfail
    apply RestrictedPath.exists_uniformEquilibriumPayoff_of_unbounded_floorPaths
      (B := B + 1) (by unfold B; positivity) _ hf hu
    exact fun t i => (hr t i).trans (lt_add_one B).le
  obtain ⟨ε, hε, _, hcap⟩ := hbudget
  obtain ⟨H, hs, hp⟩ := RestrictedPath.exists_smoothPotential_of_finiteBudget
    hr hε (fun x hx i => by
      apply (sub_le_self _ hε.le).trans
      unfold floor
      split
      · exact hx.2 i ‹_›
      · exact neg_le_of_abs_le (hx.1 i)) hcap
  exact ⟨H, hs.of_le (by norm_num), hp⟩

end GameTheory
