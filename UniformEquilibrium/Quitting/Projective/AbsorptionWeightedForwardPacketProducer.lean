import UniformEquilibrium.Quitting.Projective.AbsorptionWeightedForwardPacketRepair

/-! # Weighted and exact finite forward-packet producers -/

noncomputable section

namespace GameTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Exact forward packets of every positive accuracy and nonnegative charge,
inside one coordinate box fixed before both parameters. -/
def HasExactFiniteForwardPackets
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι)
    (B : ℝ) : Prop :=
  ∀ supportError, 0 < supportError → ∀ chargeTarget, 0 ≤ chargeTarget →
    Nonempty (QuittingFiniteForwardPacket reward
      (quittingForwardPacketCoordinateBox B) supportError chargeTarget)

/-- Absorption-weighted packets of every positive tolerance and nonnegative
charge, inside one coordinate box fixed before both parameters. -/
def HasAbsorptionWeightedFiniteForwardPackets
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι)
    (B : ℝ) : Prop :=
  ∀ tolerance, 0 < tolerance → ∀ chargeTarget, 0 ≤ chargeTarget →
    Nonempty (QuittingAbsorptionWeightedForwardPacket reward
      (quittingForwardPacketCoordinateBox B) tolerance chargeTarget)

private def QuittingFiniteForwardPacket.weakenSupportError
    {reward : {S : Finset ι // S.Nonempty} → Payoff ι}
    {carrier : Set (Payoff ι)} {oldError newError chargeTarget : ℝ}
    (packet : QuittingFiniteForwardPacket reward carrier oldError chargeTarget)
    (hle : oldError ≤ newError) :
    QuittingFiniteForwardPacket reward carrier newError chargeTarget := {
  roots := packet.roots
  value := packet.value
  horizon := packet.horizon
  value_mem := packet.value_mem
  policy := packet.policy
  support := fun time htime player ↦ by
    obtain ⟨hquit, hcontinue⟩ := packet.support time htime player
    exact ⟨fun hplayed ↦ by linarith [hquit hplayed],
      fun hplayed ↦ by linarith [hcontinue hplayed]⟩
  rational := fun target time htime ↦ by
    have := packet.rational target time htime
    linarith
  chargeTarget_le := packet.chargeTarget_le }

/-- A weighted producer in one fixed box yields exact packets in that same
box for every requested accuracy and charge. -/
theorem hasExactFiniteForwardPackets_of_absorptionWeighted
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι)
    (B : ℝ) (hB : 0 < B)
    (hreward : ∀ terminal player, |reward terminal player| ≤ B)
    (hweighted : HasAbsorptionWeightedFiniteForwardPackets reward B) :
    HasExactFiniteForwardPackets reward B := by
  intro supportError herror chargeTarget hcharge
  let C := (8 * (Fintype.card ι : ℝ) + 2) * B
  have hC : 0 < C := by unfold C; positivity
  let ρ := min (1 / (2 * ((Fintype.card ι : ℝ) + 1))) (supportError / C)
  have hρ : 0 < ρ := lt_min (by positivity) (div_pos herror hC)
  have hρmax : ρ ≤ 1 / 2 ∧ Fintype.card ι * ρ ≤ 1 / 2 := by
    have h : ρ * (2 * ((Fintype.card ι : ℝ) + 1)) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
    constructor <;> linarith [show 0 ≤ (Fintype.card ι : ℝ) * ρ by positivity]
  have hrepairError : C * ρ ≤ supportError :=
    (le_div_iff₀' hC).mp (min_le_right _ _)
  obtain ⟨weighted⟩ := hweighted (B * ρ ^ 2) (mul_pos hB (sq_pos_of_pos hρ))
    (2 * chargeTarget) (mul_nonneg (by norm_num) hcharge)
  have hbox : ∀ value ∈ quittingForwardPacketCoordinateBox (ι := ι) B,
      ∀ player, |value player| ≤ B := fun _ hvalue ↦ hvalue
  let repaired := weighted.repair hB hρ hρmax hreward hbox
  have hchargeEq : (2 * chargeTarget) / 2 = chargeTarget := by ring
  rw [hchargeEq] at repaired
  exact ⟨repaired.weakenSupportError hrepairError⟩

omit [Fintype ι] [DecidableEq ι] in
theorem isCompact_quittingForwardPacketCoordinateBox (B : ℝ) :
    IsCompact (quittingForwardPacketCoordinateBox (ι := ι) B) := by
  have hcompact := isCompact_univ_pi (ι := ι)
    (fun _ ↦ (isCompact_Icc : IsCompact (Set.Icc (-B) B : Set ℝ)))
  convert hcompact using 1
  ext value
  simp only [quittingForwardPacketCoordinateBox, Set.mem_ofPred_eq,
    Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, abs_le]

/-- The existing finite charged-closing consumer turns the weighted producer
into a fixed uniform-equilibrium payoff. -/
theorem quittingGame_exists_uniformEquilibriumPayoff_of_absorptionWeightedPackets
    [Nonempty ι]
    (reward : {S : Finset ι // S.Nonempty} → Payoff ι)
    (B : ℝ) (hB : 0 < B)
    (hreward : ∀ terminal player, |reward terminal player| ≤ B)
    (hweighted : HasAbsorptionWeightedFiniteForwardPackets reward B) :
    ∃ payoff : Payoff ι,
      (quittingGame reward).IsUniformEquilibriumPayoff none payoff :=
  quittingGame_exists_uniformEquilibriumPayoff_of_finiteForwardPackets
    reward (quittingForwardPacketCoordinateBox B)
      (isCompact_quittingForwardPacketCoordinateBox B)
      (hasExactFiniteForwardPackets_of_absorptionWeighted
        reward B hB hreward hweighted)

end GameTheory
