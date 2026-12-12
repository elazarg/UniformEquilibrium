import UniformEquilibrium.Quitting.Projective.AbsorptionWeightedForwardPacket
import UniformEquilibrium.Quitting.Root.AbsorptionWeightedRootPurification
import UniformEquilibrium.Quitting.Root.EndpointOpponentStability
import UniformEquilibrium.Quitting.Root.BoundedEndpoint
import UniformEquilibrium.Quitting.Projective.FiniteForwardProjectiveLasso
import UniformEquilibrium.Quitting.Projective.Lasso

/-! # Exact finite repair of absorption-weighted forward packets -/

noncomputable section

namespace GameTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open _root_.Math.Probability

/-- The coordinate box used by the exact repaired packet. -/
def quittingForwardPacketCoordinateBox (B : ℝ) : Set (Payoff ι) :=
  {value | ∀ player, |value player| ≤ B}

/-- Purify every packet row using its original annotation and threshold `Bρ`. -/
def QuittingAbsorptionWeightedForwardPacket.purifiedRoots
    {reward : {S : Finset ι // S.Nonempty} → Payoff ι}
    {carrier : Set (Payoff ι)} {tolerance chargeTarget : ℝ}
    (packet : QuittingAbsorptionWeightedForwardPacket reward carrier
      tolerance chargeTarget) (B ρ : ℝ) (time : ℕ) : ι → PMF Bool :=
  quittingSupportPurifiedRoot reward (packet.value time) (B * ρ) (packet.roots time)

/-- Recompute the repaired annotations exactly forward, retaining the original
first annotation. -/
def QuittingAbsorptionWeightedForwardPacket.repairedValue
    {reward : {S : Finset ι // S.Nonempty} → Payoff ι}
    {carrier : Set (Payoff ι)} {tolerance chargeTarget : ℝ}
    (packet : QuittingAbsorptionWeightedForwardPacket reward carrier
      tolerance chargeTarget) (B ρ : ℝ) : ℕ → Payoff ι
  | 0 => packet.value 0
  | time + 1 => quittingRootSuccessorPayoff reward
      (packet.repairedValue B ρ time) (packet.purifiedRoots B ρ time)

@[simp] theorem QuittingAbsorptionWeightedForwardPacket.repairedValue_zero
    {reward : {S : Finset ι // S.Nonempty} → Payoff ι}
    {carrier : Set (Payoff ι)} {tolerance chargeTarget B ρ : ℝ}
    (packet : QuittingAbsorptionWeightedForwardPacket reward carrier
      tolerance chargeTarget) :
    packet.repairedValue B ρ 0 = packet.value 0 := rfl

theorem QuittingAbsorptionWeightedForwardPacket.repairedValue_succ
    {reward : {S : Finset ι // S.Nonempty} → Payoff ι}
    {carrier : Set (Payoff ι)} {tolerance chargeTarget B ρ : ℝ}
    (packet : QuittingAbsorptionWeightedForwardPacket reward carrier
      tolerance chargeTarget) (time : ℕ) :
    packet.repairedValue B ρ (time + 1) =
      quittingRootSuccessorPayoff reward
        (packet.repairedValue B ρ time)
        (packet.purifiedRoots B ρ time) := rfl

/-- The local recurrence behind the length-independent repair bound. -/
theorem absorptionWeightedRepair_oneStep_error_le
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι)
    (oldValue repairedValue nextValue : Payoff ι)
    (root : ι → PMF Bool) {B ρ e : ℝ}
    (hB : 0 < B) (hρ : 0 < ρ)
    (hreward : ∀ terminal player, |reward terminal player| ≤ B)
    (hold : ∀ player, |oldValue player| ≤ B)
    (hcurrent : ∀ player, |repairedValue player - oldValue player| ≤ e)
    (hbellman : ∀ player,
      |nextValue player - quittingRootSuccessorPayoff reward oldValue root player| ≤
        B * ρ ^ 2 * quittingRootAbsorptionMass root)
    (hregret : ∀ player,
      quittingRootCoordinateNashDefect reward oldValue root player ≤
        B * ρ ^ 2 * quittingRootAbsorptionMass root) :
    ∀ player,
      |quittingRootSuccessorPayoff reward repairedValue
          (quittingSupportPurifiedRoot reward oldValue (B * ρ) root) player -
        nextValue player| ≤
      quittingStationaryContinueMass
          (quittingSupportPurifiedRoot reward oldValue (B * ρ) root) * e +
        B * (ρ ^ 2 + 2 * Fintype.card ι * ρ) * quittingRootAbsorptionMass root := by
  let purified := quittingSupportPurifiedRoot reward oldValue (B * ρ) root
  have hclose := supportPurifiedRoot_coordinate_close_of_weighted_regret
    reward oldValue root hB hρ hregret
  intro player
  have htail := quittingRootSuccessorPayoff_sub_eq_continueMass_mul
    reward repairedValue oldValue purified player
  have htailAbs :
      |quittingRootSuccessorPayoff reward repairedValue purified player -
        quittingRootSuccessorPayoff reward oldValue purified player| ≤
        quittingStationaryContinueMass purified * e := by
    rw [htail, abs_mul, abs_of_nonneg (quittingStationaryContinueMass_nonneg purified)]
    exact mul_le_mul_of_nonneg_left (hcurrent player)
      (quittingStationaryContinueMass_nonneg purified)
  have hroot := abs_quittingRootSuccessorPayoff_sub_of_quitProbability_close
    reward oldValue purified root player hreward hold hclose
  have htriangle := abs_sub_le
    (quittingRootSuccessorPayoff reward repairedValue purified player)
    (quittingRootSuccessorPayoff reward oldValue purified player)
    (quittingRootSuccessorPayoff reward oldValue root player)
  have htriangle' := abs_sub_le
    (quittingRootSuccessorPayoff reward repairedValue purified player)
    (quittingRootSuccessorPayoff reward oldValue root player)
    (nextValue player)
  have ha := quittingRootAbsorptionMass_nonneg root
  have hρ0 := hρ.le
  have hroot' :
      |quittingRootSuccessorPayoff reward oldValue purified player -
        quittingRootSuccessorPayoff reward oldValue root player| ≤
        2 * Fintype.card ι * B * ρ * quittingRootAbsorptionMass root := by
    convert hroot using 1
    ring_nf
  calc
    _ ≤ |quittingRootSuccessorPayoff reward repairedValue purified player -
          quittingRootSuccessorPayoff reward oldValue purified player| +
        |quittingRootSuccessorPayoff reward oldValue purified player -
          quittingRootSuccessorPayoff reward oldValue root player| +
        |quittingRootSuccessorPayoff reward oldValue root player - nextValue player| := by
      exact htriangle'.trans (add_le_add htriangle le_rfl)
    _ ≤ quittingStationaryContinueMass purified * e +
        2 * Fintype.card ι * B * ρ * quittingRootAbsorptionMass root +
        B * ρ ^ 2 * quittingRootAbsorptionMass root := by
      exact add_le_add (add_le_add htailAbs hroot') (by simpa [abs_sub_comm] using hbellman player)
    _ = _ := by ring

/-- Exact forward recomputation remains uniformly within `(4n + 1)Bρ` of every
used annotation, independently of packet length. -/
theorem QuittingAbsorptionWeightedForwardPacket.repairedValue_close
    {reward : {S : Finset ι // S.Nonempty} → Payoff ι}
    {carrier : Set (Payoff ι)} {chargeTarget B ρ : ℝ}
    (packet : QuittingAbsorptionWeightedForwardPacket reward carrier
      (B * ρ ^ 2) chargeTarget)
    (hB : 0 < B) (hρ : 0 < ρ) (hρmax : ρ ≤ 1 / 2 ∧ Fintype.card ι * ρ ≤ 1 / 2)
    (hreward : ∀ terminal player, |reward terminal player| ≤ B)
    (hcarrier : ∀ value ∈ carrier, ∀ player, |value player| ≤ B) :
    ∀ time, time ≤ packet.horizon → ∀ player,
      |packet.repairedValue B ρ time player - packet.value time player| ≤
        (4 * (Fintype.card ι : ℝ) + 1) * B * ρ := by
  intro time htime
  induction time with
  | zero =>
      intro player
      simp only [repairedValue_zero, sub_self, abs_zero]
      positivity
  | succ time ih =>
      have htimeLt : time < packet.horizon := by omega
      have hcurrent := ih (Nat.le_of_succ_le htime)
      have honeStep := absorptionWeightedRepair_oneStep_error_le
        reward (packet.value time) (packet.repairedValue B ρ time)
          (packet.value (time + 1)) (packet.roots time) hB hρ hreward
          (hcarrier _ (packet.value_mem time (Nat.le_of_succ_le htime)))
          hcurrent (packet.bellman time htimeLt) (packet.regret time htimeLt)
      intro player
      rw [packet.repairedValue_succ]
      refine (honeStep player).trans ?_
      have hhalf := half_absorption_le_supportPurifiedRoot
        reward (packet.value time) (packet.roots time) hB hρ hρmax.2
          (packet.regret time htimeLt)
      have ha := quittingRootAbsorptionMass_nonneg (packet.roots time)
      have hcontinue := quittingStationaryContinueMass_nonneg
        (packet.purifiedRoots B ρ time)
      change quittingRootAbsorptionMass (packet.roots time) / 2 ≤
        quittingRootAbsorptionMass (packet.purifiedRoots B ρ time) at hhalf
      have hscale := mul_le_mul_of_nonneg_left hhalf
        (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * Fintype.card ι + 1) hB.le) hρ.le)
      dsimp only [QuittingAbsorptionWeightedForwardPacket.purifiedRoots]
        at hscale hcontinue
      unfold quittingRootAbsorptionMass at hhalf
      unfold quittingRootAbsorptionMass at hscale
      have hfactor : ρ ^ 2 + 2 * Fintype.card ι * ρ ≤
          (4 * (Fintype.card ι : ℝ) + 1) * ρ / 2 := by nlinarith [hρmax.1]
      have hlocal := mul_le_mul_of_nonneg_left hfactor
        (mul_nonneg hB.le ha)
      unfold quittingRootAbsorptionMass at hlocal
      rw [quittingRootAbsorptionMass]
      calc
        _ ≤ quittingStationaryContinueMass
              (quittingSupportPurifiedRoot reward (packet.value time)
                (B * ρ) (packet.roots time)) * ((4 * (Fintype.card ι : ℝ) + 1) * B * ρ) +
            (4 * (Fintype.card ι : ℝ) + 1) * B * ρ *
              ((1 - quittingStationaryContinueMass (packet.roots time)) / 2) := by
          nlinarith
        _ ≤ (4 * (Fintype.card ι : ℝ) + 1) * B * ρ := by nlinarith

/-- Exact recomputation stays in the same coordinate box. -/
theorem QuittingAbsorptionWeightedForwardPacket.repairedValue_mem_coordinateBox
    {reward : {S : Finset ι // S.Nonempty} → Payoff ι}
    {carrier : Set (Payoff ι)} {tolerance chargeTarget B ρ : ℝ}
    (packet : QuittingAbsorptionWeightedForwardPacket reward carrier
      tolerance chargeTarget)
    (hreward : ∀ terminal player, |reward terminal player| ≤ B)
    (hcarrier : ∀ value ∈ carrier, ∀ player, |value player| ≤ B) :
    ∀ time, time ≤ packet.horizon →
      packet.repairedValue B ρ time ∈ quittingForwardPacketCoordinateBox B := by
  intro time htime
  induction time with
  | zero =>
      exact hcarrier _ (packet.value_mem 0 (Nat.zero_le _))
  | succ time ih =>
      intro player
      rw [packet.repairedValue_succ]
      exact abs_quittingRootSuccessorPayoff_le_bound reward
        (packet.repairedValue B ρ time) (packet.purifiedRoots B ρ time)
        player hreward (ih (Nat.le_of_succ_le htime))

/-- Weighted error at scale B times rho squared becomes an exact forward
packet with error (8n + 2) times B times rho, while retaining half the charge. -/
def QuittingAbsorptionWeightedForwardPacket.repair
    {reward : {S : Finset ι // S.Nonempty} → Payoff ι}
    {carrier : Set (Payoff ι)} {chargeTarget B ρ : ℝ}
    (packet : QuittingAbsorptionWeightedForwardPacket reward carrier
      (B * ρ ^ 2) chargeTarget)
    (hB : 0 < B) (hρ : 0 < ρ) (hρmax : ρ ≤ 1 / 2 ∧ Fintype.card ι * ρ ≤ 1 / 2)
    (hreward : ∀ terminal player, |reward terminal player| ≤ B)
    (hcarrier : ∀ value ∈ carrier, ∀ player, |value player| ≤ B) :
    QuittingFiniteForwardPacket reward (quittingForwardPacketCoordinateBox B)
      ((8 * (Fintype.card ι : ℝ) + 2) * B * ρ) (chargeTarget / 2) := {
  roots := packet.purifiedRoots B ρ
  value := packet.repairedValue B ρ
  horizon := packet.horizon
  value_mem := packet.repairedValue_mem_coordinateBox hreward hcarrier
  policy := fun time _ ↦ packet.repairedValue_succ time
  support := by
    intro time htime
    have horiginal :=
      isSupportApproxNash_supportPurifiedRoot_of_weighted_regret
        reward (packet.value time) (packet.roots time) hB hρ hreward
          (hcarrier _ (packet.value_mem time htime.le))
          (packet.regret time htime)
    have htransfer := isQuittingRootSupportApproxNash_of_tail_close
      reward (packet.purifiedRoots B ρ time) (packet.value time)
        (packet.repairedValue B ρ time) horiginal
        (packet.repairedValue_close hB hρ hρmax hreward hcarrier time htime.le)
    exact fun player ↦ by
      have h := htransfer player
      constructor
      · intro hplayed
        have := h.1 hplayed
        nlinarith [mul_pos hB hρ]
      · intro hplayed
        have := h.2 hplayed
        nlinarith [mul_pos hB hρ]
  rational := by
    intro target time htime
    have hfloor := packet.rational target time htime
    have hclose := packet.repairedValue_close
      hB hρ hρmax hreward hcarrier time htime target
    rw [abs_le] at hclose
    have hsq : ρ ^ 2 ≤ ρ := by nlinarith [hρmax.1]
    linarith [mul_le_mul_of_nonneg_left hsq hB.le,
      show 0 ≤ (Fintype.card ι : ℝ) * B * ρ by positivity]
  chargeTarget_le := by
    have hrow : ∀ time ∈ Finset.range packet.horizon,
        quittingRootAbsorptionMass (packet.roots time) / 2 ≤
          quittingRootAbsorptionMass (packet.purifiedRoots B ρ time) := by
      intro time htime
      exact half_absorption_le_supportPurifiedRoot reward
        (packet.value time) (packet.roots time) hB hρ hρmax.2
          (packet.regret time (Finset.mem_range.mp htime))
    have hsum := Finset.sum_le_sum hrow
    calc
      chargeTarget / 2 ≤
          (∑ time ∈ Finset.range packet.horizon,
            quittingRootAbsorptionMass (packet.roots time)) / 2 :=
        div_le_div_of_nonneg_right packet.chargeTarget_le (by norm_num)
      _ = ∑ time ∈ Finset.range packet.horizon,
          quittingRootAbsorptionMass (packet.roots time) / 2 := by
        rw [Finset.sum_div]
      _ ≤ _ := hsum }

/-- Every used root of the repaired packet differs coordinatewise from its
input root by at most rho times the input row absorption. -/
theorem QuittingAbsorptionWeightedForwardPacket.repair_root_coordinate_close
    {reward : {S : Finset ι // S.Nonempty} → Payoff ι}
    {carrier : Set (Payoff ι)} {chargeTarget B ρ : ℝ}
    (packet : QuittingAbsorptionWeightedForwardPacket reward carrier
      (B * ρ ^ 2) chargeTarget)
    (hB : 0 < B) (hρ : 0 < ρ) (hρmax : ρ ≤ 1 / 2 ∧ Fintype.card ι * ρ ≤ 1 / 2)
    (hreward : ∀ terminal player, |reward terminal player| ≤ B)
    (hcarrier : ∀ value ∈ carrier, ∀ player, |value player| ≤ B)
    (time : ℕ) (htime : time < packet.horizon) (player : ι) :
    |((packet.repair hB hρ hρmax hreward hcarrier).roots time player true).toReal -
        (packet.roots time player true).toReal| ≤
      ρ * quittingRootAbsorptionMass (packet.roots time) := by
  exact supportPurifiedRoot_coordinate_close_of_weighted_regret
    reward (packet.value time) (packet.roots time) hB hρ
      (packet.regret time htime) player

@[simp] theorem QuittingAbsorptionWeightedForwardPacket.repair_horizon
    {reward : {S : Finset ι // S.Nonempty} → Payoff ι}
    {carrier : Set (Payoff ι)} {chargeTarget B ρ : ℝ}
    (packet : QuittingAbsorptionWeightedForwardPacket reward carrier
      (B * ρ ^ 2) chargeTarget)
    (hB : 0 < B) (hρ : 0 < ρ) (hρmax : ρ ≤ 1 / 2 ∧ Fintype.card ι * ρ ≤ 1 / 2)
    (hreward : ∀ terminal player, |reward terminal player| ≤ B)
    (hcarrier : ∀ value ∈ carrier, ∀ player, |value player| ≤ B) :
    (packet.repair hB hρ hρmax hreward hcarrier).horizon = packet.horizon := rfl

@[simp] theorem QuittingAbsorptionWeightedForwardPacket.repair_value_zero
    {reward : {S : Finset ι // S.Nonempty} → Payoff ι}
    {carrier : Set (Payoff ι)} {chargeTarget B ρ : ℝ}
    (packet : QuittingAbsorptionWeightedForwardPacket reward carrier
      (B * ρ ^ 2) chargeTarget)
    (hB : 0 < B) (hρ : 0 < ρ) (hρmax : ρ ≤ 1 / 2 ∧ Fintype.card ι * ρ ≤ 1 / 2)
    (hreward : ∀ terminal player, |reward terminal player| ≤ B)
    (hcarrier : ∀ value ∈ carrier, ∀ player, |value player| ≤ B) :
    (packet.repair hB hρ hρmax hreward hcarrier).value 0 = packet.value 0 := rfl

/-- The repaired packet value is within `(4 * (Fintype.card ι : ℝ) + 1) * B * ρ` of
the input annotation at every displayed time. -/
theorem QuittingAbsorptionWeightedForwardPacket.repair_value_close
    {reward : {S : Finset ι // S.Nonempty} → Payoff ι}
    {carrier : Set (Payoff ι)} {chargeTarget B ρ : ℝ}
    (packet : QuittingAbsorptionWeightedForwardPacket reward carrier
      (B * ρ ^ 2) chargeTarget)
    (hB : 0 < B) (hρ : 0 < ρ) (hρmax : ρ ≤ 1 / 2 ∧ Fintype.card ι * ρ ≤ 1 / 2)
    (hreward : ∀ terminal player, |reward terminal player| ≤ B)
    (hcarrier : ∀ value ∈ carrier, ∀ player, |value player| ≤ B)
    (time : ℕ) (htime : time ≤ packet.horizon) (player : ι) :
    |(packet.repair hB hρ hρmax hreward hcarrier).value time player -
        packet.value time player| ≤ (4 * (Fintype.card ι : ℝ) + 1) * B * ρ := by
  exact packet.repairedValue_close hB hρ hρmax hreward hcarrier
    time htime player

/-- Repair retains at least half of the full displayed absorption charge,
not merely half of a requested lower bound. -/
theorem QuittingAbsorptionWeightedForwardPacket.half_total_charge_le_repair_total_charge
    {reward : {S : Finset ι // S.Nonempty} → Payoff ι}
    {carrier : Set (Payoff ι)} {chargeTarget B ρ : ℝ}
    (packet : QuittingAbsorptionWeightedForwardPacket reward carrier
      (B * ρ ^ 2) chargeTarget)
    (hB : 0 < B) (hρ : 0 < ρ) (hρmax : ρ ≤ 1 / 2 ∧ Fintype.card ι * ρ ≤ 1 / 2)
    (hreward : ∀ terminal player, |reward terminal player| ≤ B)
    (hcarrier : ∀ value ∈ carrier, ∀ player, |value player| ≤ B) :
    (∑ time ∈ Finset.range packet.horizon,
        quittingRootAbsorptionMass (packet.roots time)) / 2 ≤
      ∑ time ∈ Finset.range
          (packet.repair hB hρ hρmax hreward hcarrier).horizon,
        quittingRootAbsorptionMass
          ((packet.repair hB hρ hρmax hreward hcarrier).roots time) := by
  rw [packet.repair_horizon hB hρ hρmax hreward hcarrier, Finset.sum_div]
  apply Finset.sum_le_sum
  intro time htime
  exact half_absorption_le_supportPurifiedRoot reward
    (packet.value time) (packet.roots time) hB hρ hρmax.2
      (packet.regret time (Finset.mem_range.mp htime))

end GameTheory
