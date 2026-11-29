/-
Copyright (c) 2026 GameTheory contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: GameTheory contributors
-/

import UniformEquilibrium.SpecialCases.ZeroSum.MertensNeyman.AccountStrategyPuiseux
import UniformEquilibrium.ProofView.Concepts.Stochastic.ZeroSum.DiscountedShapleyAlgebraic
import UniformEquilibrium.ProofView.Concepts.Stochastic.Transform.Payoff.AffinePayoff
import UniformEquilibrium.VanishingDiscount.Analytic.Accounting.AnalyticBellmanExistence
import MathUE.AlgebraicSelection
import MathUE.WeierstrassCurve

/-!
# Algebraic Shapley and selection capstones for the account controller

This module assembles the algebraic discounted-value and Puiseux selection
interfaces into the final uniform-equilibrium conclusions. It also derives the
physical stationary-kernel drift bounds for the canonical discounted value.
-/

noncomputable section

namespace GameTheory
namespace StochasticGame
namespace MertensNeymanAccount

open Filter _root_.Math.Probability Math.PMFProduct Topology

theorem isUniformEquilibriumPayoff_of_puiseux_discountedValue_of_value_zeroSum
    {G : StochasticGame (Fin 2)}
    [Finite G.State] [∀ i, Finite (G.Act i)]
    {x : ℝ → G.StationaryMixedProfile}
    {v : ℝ → G.State → Payoff (Fin 2)}
    {β lam0 : G.State → ℝ} {v' : G.State → ℝ → ℝ}
    (target : G.State → ℝ) (s₀ : G.State)
    (hpayLower : ∀ z a, 0 ≤ G.stagePayoff z a 0)
    (hpayUpper : ∀ z a, G.stagePayoff z a 0 ≤ 1)
    (hvalueLower : ∀ lam z, 0 ≤ v lam z 0)
    (hvalueUpper : ∀ lam z, v lam z 0 ≤ 1)
    (hF : ∀ lam, 0 < lam → lam ≤ 1 →
      G.IsDiscountedStationaryBellmanEq
        (1 - lam) (x lam) (v lam))
    (hzs : G.IsZeroSum)
    (hVzs : ∀ lam z, v lam z 1 = -v lam z 0)
    (hβ : ∀ z, 0 < β z) (hlam0 : ∀ z, 0 < lam0 z)
    (hderiv : ∀ z lam, 0 < lam → lam < lam0 z →
      HasDerivAt (fun u => v u z 0) (v' z lam) lam)
    (hbound : ∀ z lam, 0 < lam → lam < lam0 z →
      |v' z lam| ≤ lam ^ (β z - 1) / lam0 z)
    (hlimit : ∀ z,
      Tendsto (fun lam => v lam z 0)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (target z))) :
    G.IsUniformEquilibriumPayoff s₀
      (fun who => if who = 0 then target s₀ else -target s₀) := by
  have hrow :
      G.IsOneSidedGuaranteeCertificate s₀ 0 (target s₀) :=
    rowAccount_isOneSidedGuaranteeCertificate_of_puiseux_of_tendsto
      target s₀ hpayLower hpayUpper hvalueLower hvalueUpper
      hF hzs hVzs hβ hlam0 hderiv hbound hlimit
  have hpayLowerOne : ∀ z a, -1 ≤ G.stagePayoff z a 1 := by
    intro z a
    rw [hzs z a]
    nlinarith [hpayUpper z a]
  have hpayUpperOne : ∀ z a, G.stagePayoff z a 1 ≤ 0 := by
    intro z a
    rw [hzs z a]
    nlinarith [hpayLower z a]
  have hvalueLowerOne : ∀ lam z, -1 ≤ v lam z 1 := by
    intro lam z
    rw [hVzs lam z]
    nlinarith [hvalueUpper lam z]
  have hvalueUpperOne : ∀ lam z, v lam z 1 ≤ 0 := by
    intro lam z
    rw [hVzs lam z]
    nlinarith [hvalueLower lam z]
  have hderivOne : ∀ z lam, 0 < lam → lam < lam0 z →
      HasDerivAt (fun u => v u z 1) (-v' z lam) lam := by
    intro z lam hlam hlam0
    apply (hderiv z lam hlam hlam0).neg.congr_of_eventuallyEq
    filter_upwards [] with u
    exact hVzs u z
  have hboundOne : ∀ z lam, 0 < lam → lam < lam0 z →
      |-v' z lam| ≤ lam ^ (β z - 1) / lam0 z := by
    intro z lam hlam hlam0
    simpa using hbound z lam hlam hlam0
  have hlimitOne : ∀ z,
      Tendsto (fun lam => v lam z 1)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (𝓝 (-target z)) := by
    intro z
    simpa only [hVzs] using (hlimit z).neg
  have hcol :
      G.IsOneSidedGuaranteeCertificate s₀ 1 (-target s₀) := by
    simpa using
      colAccount_isOneSidedGuaranteeCertificate_of_puiseux_of_tendsto
        (fun z => -target z) s₀
        hpayLowerOne hpayUpperOne
        hvalueLowerOne hvalueUpperOne
        hF hzs hVzs hβ hlam0 hderivOne hboundOne hlimitOne
  exact isUniformEquilibriumPayoff_of_oneSidedGuarantees
    hzs s₀ (target s₀) hrow hcol

/-- Conditional two-player zero-sum uniform-value theorem from a discounted
Bellman family and a Puiseux envelope for player zero.

No separate zero-sum hypothesis on the selected value family is needed.
On the natural rate domain, every zero-sum discounted Bellman equilibrium
has antisymmetric values by
`IsDiscountedStationaryBellmanEq.value_zeroSum`; outside that domain the
unused player-one coordinate is normalized to the negative of player zero. -/
theorem isUniformEquilibriumPayoff_of_puiseux_discountedValue
    {G : StochasticGame (Fin 2)}
    [Finite G.State] [∀ i, Finite (G.Act i)]
    {x : ℝ → G.StationaryMixedProfile}
    {v : ℝ → G.State → Payoff (Fin 2)}
    {β lam0 : G.State → ℝ} {v' : G.State → ℝ → ℝ}
    (target : G.State → ℝ) (s₀ : G.State)
    (hpayLower : ∀ z a, 0 ≤ G.stagePayoff z a 0)
    (hpayUpper : ∀ z a, G.stagePayoff z a 0 ≤ 1)
    (hvalueLower : ∀ lam z, 0 ≤ v lam z 0)
    (hvalueUpper : ∀ lam z, v lam z 0 ≤ 1)
    (hF : ∀ lam, 0 < lam → lam ≤ 1 →
      G.IsDiscountedStationaryBellmanEq
        (1 - lam) (x lam) (v lam))
    (hzs : G.IsZeroSum)
    (hβ : ∀ z, 0 < β z) (hlam0 : ∀ z, 0 < lam0 z)
    (hderiv : ∀ z lam, 0 < lam → lam < lam0 z →
      HasDerivAt (fun u => v u z 0) (v' z lam) lam)
    (hbound : ∀ z lam, 0 < lam → lam < lam0 z →
      |v' z lam| ≤ lam ^ (β z - 1) / lam0 z)
    (hlimit : ∀ z,
      Tendsto (fun lam => v lam z 0)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (target z))) :
    G.IsUniformEquilibriumPayoff s₀
      (fun who => if who = 0 then target s₀ else -target s₀) := by
  let vz : ℝ → G.State → Payoff (Fin 2) :=
    fun lam z who => if who = 0 then v lam z 0 else -v lam z 0
  have hvz_zero (lam : ℝ) (z : G.State) : vz lam z 0 = v lam z 0 := by
    simp [vz]
  have hvz_one (lam : ℝ) (z : G.State) : vz lam z 1 = -vz lam z 0 := by
    simp [vz]
  have hFz : ∀ lam, 0 < lam → lam ≤ 1 →
      G.IsDiscountedStationaryBellmanEq
        (1 - lam) (x lam) (vz lam) := by
    intro lam hlam hlam1
    have hEq := hF lam hlam hlam1
    have hEqzs :
        ∀ z, v lam z 1 = -v lam z 0 :=
      hEq.value_zeroSum (by linarith) (by linarith) hzs
    have hvz : vz lam = v lam := by
      funext z who
      fin_cases who
      · exact hvz_zero lam z
      · change -v lam z 0 = v lam z 1
        exact (hEqzs z).symm
    rwa [hvz]
  apply
    isUniformEquilibriumPayoff_of_puiseux_discountedValue_of_value_zeroSum
      (v := vz) target s₀ hpayLower hpayUpper
  · intro lam z
    simpa [hvz_zero] using hvalueLower lam z
  · intro lam z
    simpa [hvz_zero] using hvalueUpper lam z
  · exact hFz
  · exact hzs
  · exact hvz_one
  · exact hβ
  · exact hlam0
  · intro z lam hlam hlam0'
    simpa only [hvz_zero] using hderiv z lam hlam hlam0'
  · exact hbound
  · intro z
    simpa only [hvz_zero] using hlimit z

/-- A genuine coordinatewise Puiseux reparameterization discharges both
analytic hypotheses of the zero-sum account theorem.

For every state coordinate, `v(λ) = g(λ^q)` with `q > 0`, a regular factor
continuous at zero, and a bounded derivative of that factor supplies:

* the account derivative envelope, by
  `Math.puiseuxDerivativeEnvelope_of_rpow_reparam`;
* the right limit `g(0)`, by `Math.tendsto_zero_of_rpow_reparam`.

This theorem makes the Puiseux data and discounted Bellman family sufficient;
it does not require a separate game-facing convergence or derivative
estimate. -/
theorem isUniformEquilibriumPayoff_of_puiseux_reparam_discountedValue
    {G : StochasticGame (Fin 2)}
    [Finite G.State] [∀ i, Finite (G.Act i)]
    {x : ℝ → G.StationaryMixedProfile}
    {v : ℝ → G.State → Payoff (Fin 2)}
    (q ρ K : G.State → ℝ)
    (g g' : G.State → ℝ → ℝ)
    (s₀ : G.State)
    (hpayLower : ∀ z a, 0 ≤ G.stagePayoff z a 0)
    (hpayUpper : ∀ z a, G.stagePayoff z a 0 ≤ 1)
    (hvalueLower : ∀ lam z, 0 ≤ v lam z 0)
    (hvalueUpper : ∀ lam z, v lam z 0 ≤ 1)
    (hF : ∀ lam, 0 < lam → lam ≤ 1 →
      G.IsDiscountedStationaryBellmanEq
        (1 - lam) (x lam) (v lam))
    (hzs : G.IsZeroSum)
    (hq : ∀ z, 0 < q z)
    (hρ : ∀ z, 0 < ρ z)
    (hK : ∀ z, 0 ≤ K z)
    (hreparam : ∀ z lam, lam ∈ Set.Ioo (0 : ℝ) (ρ z) →
      v lam z 0 = g z (lam ^ q z))
    (hgcontinuous : ∀ z, ContinuousAt (g z) 0)
    (hgderiv : ∀ z lam, lam ∈ Set.Ioo (0 : ℝ) (ρ z) →
      HasDerivAt (g z) (g' z (lam ^ q z)) (lam ^ q z))
    (hgbound : ∀ z lam, lam ∈ Set.Ioo (0 : ℝ) (ρ z) →
      |g' z (lam ^ q z)| ≤ K z) :
    G.IsUniformEquilibriumPayoff s₀
      (fun who => if who = 0 then g s₀ 0 else -g s₀ 0) := by
  have hEnvelope : ∀ z, ∃ lam0 : ℝ, 0 < lam0 ∧
      ∀ lam, 0 < lam → lam < lam0 →
        HasDerivAt (fun u => v u z 0)
            (g' z (lam ^ q z) *
              (q z * lam ^ (q z - 1))) lam ∧
          |g' z (lam ^ q z) *
              (q z * lam ^ (q z - 1))| ≤
            lam ^ (q z - 1) / lam0 := by
    intro z
    exact Math.puiseuxDerivativeEnvelope_of_rpow_reparam
      (hq z) (hρ z) (hK z)
      (hreparam z) (hgderiv z) (hgbound z)
  choose lam0 hlam0 hEnvelope using hEnvelope
  let v' : G.State → ℝ → ℝ := fun z lam =>
    g' z (lam ^ q z) * (q z * lam ^ (q z - 1))
  have hderiv : ∀ z lam, 0 < lam → lam < lam0 z →
      HasDerivAt (fun u => v u z 0) (v' z lam) lam := by
    intro z lam hlam hlam0'
    exact (hEnvelope z lam hlam hlam0').1
  have hbound : ∀ z lam, 0 < lam → lam < lam0 z →
      |v' z lam| ≤ lam ^ (q z - 1) / lam0 z := by
    intro z lam hlam hlam0'
    exact (hEnvelope z lam hlam hlam0').2
  have hlimit : ∀ z,
      Tendsto (fun lam => v lam z 0)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (g z 0)) := by
    intro z
    exact Math.tendsto_zero_of_rpow_reparam
      (hq z) (hρ z) (hreparam z) (hgcontinuous z)
  exact isUniformEquilibriumPayoff_of_puiseux_discountedValue
    (fun z => g z 0) s₀
    hpayLower hpayUpper hvalueLower hvalueUpper
    hF hzs hq hlam0 hderiv hbound hlimit

/-- A coordinatewise algebraic branch that becomes regular after a positive
power reparameterization yields the zero-sum uniform payoff.

Unlike `isUniformEquilibriumPayoff_of_puiseux_reparam_discountedValue`, this
theorem does not ask for a derivative function or a derivative bound for the
regular factors. A polynomial relation with a simple limiting root supplies
that calculus data through
`Math.puiseuxDerivativeEnvelope_of_regular_reparam_polynomial_root`. -/
theorem isUniformEquilibriumPayoff_of_regular_reparam_algebraic_discountedValue
    {G : StochasticGame (Fin 2)}
    [Finite G.State] [∀ i, Finite (G.Act i)]
    {x : ℝ → G.StationaryMixedProfile}
    {v : ℝ → G.State → Payoff (Fin 2)}
    (P : G.State → Polynomial (Polynomial ℝ))
    (q ρw ρg : G.State → ℝ)
    (g : G.State → ℝ → ℝ)
    (s₀ : G.State)
    (hpayLower : ∀ z a, 0 ≤ G.stagePayoff z a 0)
    (hpayUpper : ∀ z a, G.stagePayoff z a 0 ≤ 1)
    (hvalueLower : ∀ lam z, 0 ≤ v lam z 0)
    (hvalueUpper : ∀ lam z, v lam z 0 ≤ 1)
    (hF : ∀ lam, 0 < lam → lam ≤ 1 →
      G.IsDiscountedStationaryBellmanEq
        (1 - lam) (x lam) (v lam))
    (hzs : G.IsZeroSum)
    (hq : ∀ z, 0 < q z)
    (hρw : ∀ z, 0 < ρw z)
    (hρg : ∀ z, 0 < ρg z)
    (hreparam : ∀ z lam, lam ∈ Set.Ioo (0 : ℝ) (ρw z) →
      v lam z 0 = g z (lam ^ q z))
    (hgcontinuousAt : ∀ z, ContinuousAt (g z) 0)
    (hgcontinuousOn : ∀ z,
      ContinuousOn (g z) (Set.Ioo 0 (ρg z)))
    (hgroot : ∀ z t, t ∈ Set.Ioo (0 : ℝ) (ρg z) →
      Math.bivEval (P z) t (g z t) = 0)
    (hgregular : ∀ z,
      Math.bivEval (Polynomial.derivative (P z)) 0 (g z 0) ≠ 0) :
    G.IsUniformEquilibriumPayoff s₀
      (fun who => if who = 0 then g s₀ 0 else -g s₀ 0) := by
  let g' : G.State → ℝ → ℝ := fun z t =>
    -(Math.bivEval (Math.bivDerivLam (P z)) t (g z t)) /
      Math.bivEval (Polynomial.derivative (P z)) t (g z t)
  have hEnvelope : ∀ z, ∃ lam0 : ℝ, 0 < lam0 ∧
      ∀ lam, 0 < lam → lam < lam0 →
        HasDerivAt (fun u => v u z 0)
            (g' z (lam ^ q z) *
              (q z * lam ^ (q z - 1))) lam ∧
          |g' z (lam ^ q z) *
              (q z * lam ^ (q z - 1))| ≤
            lam ^ (q z - 1) / lam0 := by
    intro z
    exact Math.puiseuxDerivativeEnvelope_of_regular_reparam_polynomial_root
      (P := P z) (w := fun lam => v lam z 0) (g := g z)
      (hq z) (hρw z) (hρg z)
      (hreparam z) (hgcontinuousAt z) (hgcontinuousOn z)
      (hgroot z) (hgregular z)
  choose lam0 hlam0 hEnvelope using hEnvelope
  let v' : G.State → ℝ → ℝ := fun z lam =>
    g' z (lam ^ q z) * (q z * lam ^ (q z - 1))
  have hderiv : ∀ z lam, 0 < lam → lam < lam0 z →
      HasDerivAt (fun u => v u z 0) (v' z lam) lam := by
    intro z lam hlam hlam0'
    exact (hEnvelope z lam hlam hlam0').1
  have hbound : ∀ z lam, 0 < lam → lam < lam0 z →
      |v' z lam| ≤ lam ^ (q z - 1) / lam0 z := by
    intro z lam hlam hlam0'
    exact (hEnvelope z lam hlam hlam0').2
  have hlimit : ∀ z,
      Tendsto (fun lam => v lam z 0)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (g z 0)) := by
    intro z
    exact Math.tendsto_zero_of_rpow_reparam
      (hq z) (hρw z) (hreparam z) (hgcontinuousAt z)
  exact isUniformEquilibriumPayoff_of_puiseux_discountedValue
    (fun z => g z 0) s₀
    hpayLower hpayUpper hvalueLower hvalueUpper
    hF hzs hq hlam0 hderiv hbound hlimit

/-- Regular algebraic discounted-value branches yield the zero-sum
uniform payoff without a Newton--Puiseux construction.

If each selected value coordinate extends continuously to `λ = 0`, remains a
root of a bivariate polynomial for positive small rates, and is a simple root
at `(0, v(0))`, then
`Math.puiseuxDerivativeEnvelope_of_regular_polynomial_root` supplies the
account envelope with exponent `1`. Continuity supplies the limit. Coordinates
singular at the limiting point do not satisfy this theorem's regularity
hypothesis. -/
theorem isUniformEquilibriumPayoff_of_regular_algebraic_discountedValue
    {G : StochasticGame (Fin 2)}
    [Finite G.State] [∀ i, Finite (G.Act i)]
    {x : ℝ → G.StationaryMixedProfile}
    {v : ℝ → G.State → Payoff (Fin 2)}
    (P : G.State → Polynomial (Polynomial ℝ))
    (ρ : G.State → ℝ)
    (s₀ : G.State)
    (hpayLower : ∀ z a, 0 ≤ G.stagePayoff z a 0)
    (hpayUpper : ∀ z a, G.stagePayoff z a 0 ≤ 1)
    (hvalueLower : ∀ lam z, 0 ≤ v lam z 0)
    (hvalueUpper : ∀ lam z, v lam z 0 ≤ 1)
    (hF : ∀ lam, 0 < lam → lam ≤ 1 →
      G.IsDiscountedStationaryBellmanEq
        (1 - lam) (x lam) (v lam))
    (hzs : G.IsZeroSum)
    (hρ : ∀ z, 0 < ρ z)
    (hcontinuousAt : ∀ z,
      ContinuousAt (fun lam => v lam z 0) 0)
    (hcontinuousOn : ∀ z,
      ContinuousOn (fun lam => v lam z 0)
        (Set.Ioo 0 (ρ z)))
    (hroot : ∀ z lam, lam ∈ Set.Ioo (0 : ℝ) (ρ z) →
      Math.bivEval (P z) lam (v lam z 0) = 0)
    (hregular : ∀ z,
      Math.bivEval (Polynomial.derivative (P z)) 0 (v 0 z 0) ≠ 0) :
    G.IsUniformEquilibriumPayoff s₀
      (fun who => if who = 0 then v 0 s₀ 0 else -v 0 s₀ 0) := by
  let v' : G.State → ℝ → ℝ := fun z lam =>
    -(Math.bivEval (Math.bivDerivLam (P z)) lam (v lam z 0)) /
      Math.bivEval (Polynomial.derivative (P z)) lam (v lam z 0)
  have hEnvelope : ∀ z, ∃ lam0 : ℝ, 0 < lam0 ∧
      ∀ lam, 0 < lam → lam < lam0 →
        HasDerivAt (fun u => v u z 0) (v' z lam) lam ∧
          |v' z lam| ≤ lam ^ ((1 : ℝ) - 1) / lam0 := by
    intro z
    exact Math.puiseuxDerivativeEnvelope_of_regular_polynomial_root
      (hρ z) (hcontinuousAt z) (hcontinuousOn z)
      (hroot z) (hregular z)
  choose lam0 hlam0 hEnvelope using hEnvelope
  have hderiv : ∀ z lam, 0 < lam → lam < lam0 z →
      HasDerivAt (fun u => v u z 0) (v' z lam) lam := by
    intro z lam hlam hlam0'
    exact (hEnvelope z lam hlam hlam0').1
  have hbound : ∀ z lam, 0 < lam → lam < lam0 z →
      |v' z lam| ≤ lam ^ ((1 : ℝ) - 1) / lam0 z := by
    intro z lam hlam hlam0'
    exact (hEnvelope z lam hlam hlam0').2
  have hlimit : ∀ z,
      Tendsto (fun lam => v lam z 0)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (v 0 z 0)) := by
    intro z
    exact (hcontinuousAt z).tendsto.mono_left inf_le_left
  exact isUniformEquilibriumPayoff_of_puiseux_discountedValue
    (fun z => v 0 z 0) s₀
    hpayLower hpayUpper hvalueLower hvalueUpper
    hF hzs (fun _ => zero_lt_one) hlam0
    hderiv hbound hlimit

/-- The canonical rate-parameterized discounted Shapley payoff admits one
stationary Bellman profile at every natural rate `0 < λ ≤ 1`. The fixed-rate
profile is supplied by the Fink–Shapley identification theorem; finite choice
assembles the profiles into a total family. -/
theorem exists_discountedShapleyRateBellmanProfileFamily
    (G : StochasticGame (Fin 2))
    [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)]
    (hpayLower : ∀ z a, 0 ≤ G.stagePayoff z a 0)
    (hpayUpper : ∀ z a, G.stagePayoff z a 0 ≤ 1)
    (hzs : G.IsZeroSum) :
    ∃ x : ℝ → G.StationaryMixedProfile,
      ∀ lam, 0 < lam → lam ≤ 1 →
        G.IsDiscountedStationaryBellmanEq
          (1 - lam) (x lam) (G.discountedShapleyRatePayoff lam) := by
  have hpayAbs : ∀ s a who, |G.stagePayoff s a who| ≤ (1 : ℝ) := by
    intro s a who
    fin_cases who
    · change |G.stagePayoff s a 0| ≤ 1
      rw [abs_le]
      exact ⟨by linarith [hpayLower s a], hpayUpper s a⟩
    · change |G.stagePayoff s a 1| ≤ 1
      rw [hzs s a, abs_neg, abs_le]
      exact ⟨by linarith [hpayLower s a], hpayUpper s a⟩
  let x₀ : G.StationaryMixedProfile :=
    fun _ who =>
      PMF.pure (Classical.choice (inferInstance : Nonempty (G.Act who)))
  have hex (lam : ℝ) :
      ∃ x : G.StationaryMixedProfile,
        0 < lam → lam ≤ 1 →
          G.IsDiscountedStationaryBellmanEq
            (1 - lam) x (G.discountedShapleyRatePayoff lam) := by
    by_cases hlam : 0 < lam ∧ lam ≤ 1
    · obtain ⟨x, hx⟩ :=
        G.exists_isDiscountedStationaryBellmanEq_discountedShapleyValue
          (discountFactorOfRate_lt_one hlam.1)
          1 zero_le_one hpayAbs hzs
      have hvalue :
          (fun s who =>
            if who = 0 then
              G.discountedShapleyValue
                (discountFactorOfRate_lt_one hlam.1) s
            else
              -G.discountedShapleyValue
                (discountFactorOfRate_lt_one hlam.1) s) =
            G.discountedShapleyRatePayoff lam := by
        funext s who
        fin_cases who <;>
          simp [discountedShapleyRatePayoff,
            G.discountedShapleyRateValue_eq hlam.1]
      rw [coe_discountFactorOfRate hlam.2, hvalue] at hx
      exact ⟨x, fun _ _ => hx⟩
    · exact ⟨x₀, fun hlam0 hlam1 => (hlam ⟨hlam0, hlam1⟩).elim⟩
  choose x hx using hex
  exact ⟨x, hx⟩

/-- A bounded canonical discounted-value coordinate has a right limit when it
lies on a nondegenerate bivariate algebraic branch. Positive-rate continuity
and boundedness are supplied by the Shapley fixed-point theory. -/
theorem exists_discountedShapleyRateValue_limit_of_polynomial_root
    (G : StochasticGame (Fin 2))
    [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)]
    (hpayLower : ∀ z a, 0 ≤ G.stagePayoff z a 0)
    (hpayUpper : ∀ z a, G.stagePayoff z a 0 ≤ 1)
    (hzs : G.IsZeroSum)
    (P : G.State → Polynomial (Polynomial ℝ))
    (ρ : G.State → ℝ)
    (hρ : ∀ z, 0 < ρ z)
    (hρle : ∀ z, ρ z ≤ 1)
    (hP : ∀ z, P z ≠ 0)
    (hroot : ∀ z l, l ∈ Set.Ioo (0 : ℝ) (ρ z) →
      Math.bivEval (P z) l
        (G.discountedShapleyRateValue l z) = 0)
    (hRv : ∀ z,
      Polynomial.resultant (P z)
        (Polynomial.derivative (P z)) ≠ 0)
    (hRlam : ∀ z,
      Polynomial.resultant (P z)
        (Math.bivDerivLam (P z)) ≠ 0) :
    ∃ L : G.State → ℝ, ∀ z,
      Tendsto
        (fun l => G.discountedShapleyRateValue l z)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (L z)) := by
  have hexists (z : G.State) :
      ∃ L : ℝ,
        Tendsto
          (fun l => G.discountedShapleyRateValue l z)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 L) := by
    have hcontinuous :
        ContinuousOn
          (fun l => G.discountedShapleyRateValue l z)
          (Set.Ioo (0 : ℝ) (ρ z)) :=
      (G.continuousOn_discountedShapleyRateValue_apply
        hzs hpayLower hpayUpper z).mono (by
          intro l hl
          exact ⟨hl.1, hl.2.le.trans (hρle z)⟩)
    apply Math.exists_tendsto_nhdsWithin_zero_of_polynomial_root
      (hρ z) hcontinuous
      (hP z) (hroot z) (hRv z) (hRlam z)
      (C := (1 : ℝ))
    intro l _hl
    rw [abs_le]
    constructor
    · have hnonneg :=
        G.discountedShapleyRateValue_nonneg
          hzs hpayLower l z
      linarith
    · exact G.discountedShapleyRateValue_le_one
        hzs hpayLower hpayUpper l z
  choose L hL using hexists
  exact ⟨L, hL⟩

/-- Coordinatewise bivariate relations for the canonical discounted Shapley
value reduce to distinguished formal equations centered at a proposed endpoint.

Taking primitive parts removes parameter-only factors. Weierstrass preparation
then supplies a distinguished polynomial times a formal unit, while the
centered canonical branch continues to satisfy the primitive equation on a
smaller positive-rate interval. -/
theorem exists_weierstrassFactorizations_discountedShapleyRateValue
    (G : StochasticGame (Fin 2))
    [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)]
    (P : G.State → Polynomial (Polynomial ℝ))
    (ρ L : G.State → ℝ)
    (hρ : ∀ z, 0 < ρ z)
    (hP : ∀ z, P z ≠ 0)
    (hroot : ∀ z l, l ∈ Set.Ioo (0 : ℝ) (ρ z) →
      Math.bivEval (P z) l
        (G.discountedShapleyRateValue l z) = 0) :
    ∃ (f : G.State → Polynomial (PowerSeries ℝ))
        (h : G.State → PowerSeries (PowerSeries ℝ))
        (r : G.State → ℝ),
      ∀ z,
        (Math.bivPolynomialToIteratedPowerSeries
          (Math.translateBivPolynomialValue (P z) (L z)).primPart
            ).IsWeierstrassFactorization (f z) (h z) ∧
        r z ∈ Set.Ioc (0 : ℝ) (ρ z) ∧
        ∀ l ∈ Set.Ioo (0 : ℝ) (r z),
          Math.bivEval
              (Math.translateBivPolynomialValue (P z) (L z)).primPart
              l (G.discountedShapleyRateValue l z - L z) = 0 := by
  have hexists (z : G.State) :
      ∃ (fz : Polynomial (PowerSeries ℝ))
          (hz : PowerSeries (PowerSeries ℝ)) (rz : ℝ),
        (Math.bivPolynomialToIteratedPowerSeries
          (Math.translateBivPolynomialValue (P z) (L z)).primPart
            ).IsWeierstrassFactorization fz hz ∧
        rz ∈ Set.Ioc (0 : ℝ) (ρ z) ∧
        ∀ l ∈ Set.Ioo (0 : ℝ) rz,
          Math.bivEval
              (Math.translateBivPolynomialValue (P z) (L z)).primPart
              l (G.discountedShapleyRateValue l z - L z) = 0 :=
    Math.exists_weierstrassFactorization_and_centered_primitive_branch_on_Ioo
      (P z) (hP z)
      (w := fun l => G.discountedShapleyRateValue l z)
      (L z) (ρ z) (hρ z) (hroot z)
  choose f h r hdata using hexists
  exact ⟨f, h, r, hdata⟩

/-- Regular coordinatewise algebraic branches of the canonical discounted
Shapley value produce the zero-sum uniform payoff.

The stationary Bellman family, value bounds, and positive-rate continuity are
constructed internally. The hypotheses retain only the coordinate equations,
their right limits, and simplicity of the limiting roots. -/
theorem isUniformEquilibriumPayoff_of_regular_algebraic_discountedShapleyRateValue
    (G : StochasticGame (Fin 2))
    [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)]
    (P : G.State → Polynomial (Polynomial ℝ))
    (ρ L : G.State → ℝ)
    (s₀ : G.State)
    (hpayLower : ∀ z a, 0 ≤ G.stagePayoff z a 0)
    (hpayUpper : ∀ z a, G.stagePayoff z a 0 ≤ 1)
    (hzs : G.IsZeroSum)
    (hρ : ∀ z, 0 < ρ z)
    (hρle : ∀ z, ρ z ≤ 1)
    (hlimit : ∀ z,
      Tendsto
        (fun l => G.discountedShapleyRateValue l z)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (L z)))
    (hroot : ∀ z l, l ∈ Set.Ioo (0 : ℝ) (ρ z) →
      Math.bivEval (P z) l
        (G.discountedShapleyRateValue l z) = 0)
    (hregular : ∀ z,
      Math.bivEval (Polynomial.derivative (P z)) 0 (L z) ≠ 0) :
    G.IsUniformEquilibriumPayoff s₀
      (fun who => if who = 0 then L s₀ else -L s₀) := by
  let g : G.State → ℝ → ℝ := fun z l =>
    if 0 < l then G.discountedShapleyRateValue l z else L z
  obtain ⟨x, hx⟩ :=
    exists_discountedShapleyRateBellmanProfileFamily G
      hpayLower hpayUpper hzs
  have h :=
    isUniformEquilibriumPayoff_of_regular_reparam_algebraic_discountedValue
      P (fun _ => (1 : ℝ)) ρ ρ g s₀
      hpayLower hpayUpper
      (fun l z =>
        G.discountedShapleyRateValue_nonneg hzs hpayLower l z)
      (fun l z =>
        G.discountedShapleyRateValue_le_one
          hzs hpayLower hpayUpper l z)
      hx hzs (fun _ => zero_lt_one) hρ hρ
      (by
        intro z l hl
        simp [g, hl.1])
      (by
        intro z
        rw [Metric.continuousAt_iff]
        intro ε hε
        obtain ⟨δ, hδ, hclose⟩ :=
          (Metric.tendsto_nhdsWithin_nhds.mp (hlimit z)) ε hε
        refine ⟨δ, hδ, ?_⟩
        intro l hl
        by_cases hl0 : 0 < l
        · simpa [g, hl0] using hclose hl0 hl
        · simpa [g, hl0] using hε)
      (by
        intro z
        refine ((G.continuousOn_discountedShapleyRateValue_apply
          hzs hpayLower hpayUpper z).mono ?_).congr ?_
        · intro l hl
          exact ⟨hl.1, hl.2.le.trans (hρle z)⟩
        · intro l hl
          simp [g, hl.1])
      (by
        intro z l hl
        simpa [g, hl.1] using hroot z l hl)
      (by
        intro z
        simpa [g] using hregular z)
  simpa [g] using h

/-- A ramified simple polynomial factor for every canonical discounted
Shapley coordinate produces the zero-sum uniform payoff.

This is the canonical game-facing Newton--Puiseux endpoint: the hypotheses
describe only the positive-power reparameterization and its regular algebraic
factor. The factor derivative, account envelope, value bounds, and stationary
Bellman family are derived internally. -/
theorem isUniformEquilibriumPayoff_of_regular_reparam_algebraic_discountedShapleyRateValue
    (G : StochasticGame (Fin 2))
    [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)]
    (P : G.State → Polynomial (Polynomial ℝ))
    (q ρw ρg : G.State → ℝ)
    (g : G.State → ℝ → ℝ)
    (s₀ : G.State)
    (hpayLower : ∀ z a, 0 ≤ G.stagePayoff z a 0)
    (hpayUpper : ∀ z a, G.stagePayoff z a 0 ≤ 1)
    (hzs : G.IsZeroSum)
    (hq : ∀ z, 0 < q z)
    (hρw : ∀ z, 0 < ρw z)
    (hρg : ∀ z, 0 < ρg z)
    (hreparam : ∀ z l, l ∈ Set.Ioo (0 : ℝ) (ρw z) →
      G.discountedShapleyRateValue l z = g z (l ^ q z))
    (hgcontinuousAt : ∀ z, ContinuousAt (g z) 0)
    (hgcontinuousOn : ∀ z,
      ContinuousOn (g z) (Set.Ioo 0 (ρg z)))
    (hgroot : ∀ z t, t ∈ Set.Ioo (0 : ℝ) (ρg z) →
      Math.bivEval (P z) t (g z t) = 0)
    (hgregular : ∀ z,
      Math.bivEval
        (Polynomial.derivative (P z)) 0 (g z 0) ≠ 0) :
    G.IsUniformEquilibriumPayoff s₀
      (fun who =>
        if who = 0 then g s₀ 0 else -g s₀ 0) := by
  obtain ⟨x, hx⟩ :=
    exists_discountedShapleyRateBellmanProfileFamily G
      hpayLower hpayUpper hzs
  exact
    isUniformEquilibriumPayoff_of_regular_reparam_algebraic_discountedValue
      P q ρw ρg g s₀ hpayLower hpayUpper
      (fun l z =>
        G.discountedShapleyRateValue_nonneg hzs hpayLower l z)
      (fun l z =>
        G.discountedShapleyRateValue_le_one
          hzs hpayLower hpayUpper l z)
      hx hzs hq hρw hρg
      (fun z l hl => by simpa using hreparam z l hl)
      hgcontinuousAt hgcontinuousOn hgroot hgregular

/-- An analytic Puiseux reparameterization of every canonical discounted
Shapley coordinate produces the zero-sum uniform payoff.

This theorem consumes the literal output of the classical convergent
Newton--Puiseux expansion. Analyticity supplies the factor derivative,
its local bound, and continuity at the origin; the canonical Shapley theory
supplies the Bellman family and value bounds. -/
theorem isUniformEquilibriumPayoff_of_analytic_reparam_discountedShapleyRateValue
    (G : StochasticGame (Fin 2))
    [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)]
    (q ρ : G.State → ℝ)
    (g : G.State → ℝ → ℝ)
    (s₀ : G.State)
    (hpayLower : ∀ z a, 0 ≤ G.stagePayoff z a 0)
    (hpayUpper : ∀ z a, G.stagePayoff z a 0 ≤ 1)
    (hzs : G.IsZeroSum)
    (hq : ∀ z, 0 < q z)
    (hρ : ∀ z, 0 < ρ z)
    (hreparam : ∀ z l, l ∈ Set.Ioo (0 : ℝ) (ρ z) →
      G.discountedShapleyRateValue l z = g z (l ^ q z))
    (hganalytic : ∀ z, AnalyticAt ℝ (g z) 0) :
    G.IsUniformEquilibriumPayoff s₀
      (fun who =>
        if who = 0 then g s₀ 0 else -g s₀ 0) := by
  obtain ⟨x, hx⟩ :=
    exists_discountedShapleyRateBellmanProfileFamily G
      hpayLower hpayUpper hzs
  have hEnvelope : ∀ z, ∃ lam0 : ℝ, 0 < lam0 ∧
      ∀ l, 0 < l → l < lam0 →
        HasDerivAt
            (fun u => G.discountedShapleyRateValue u z)
            (deriv (g z) (l ^ q z) *
              (q z * l ^ (q z - 1))) l ∧
          |deriv (g z) (l ^ q z) *
              (q z * l ^ (q z - 1))| ≤
            l ^ (q z - 1) / lam0 := by
    intro z
    exact Math.puiseuxDerivativeEnvelope_of_analytic_rpow_reparam
      (hq z) (hρ z) (hreparam z) (hganalytic z)
  choose lam0 hlam0 hEnvelope using hEnvelope
  let v' : G.State → ℝ → ℝ := fun z l =>
    deriv (g z) (l ^ q z) *
      (q z * l ^ (q z - 1))
  have hderiv : ∀ z l, 0 < l → l < lam0 z →
      HasDerivAt
        (fun u => G.discountedShapleyRatePayoff u z 0)
        (v' z l) l := by
    intro z l hl hl0
    simpa only [discountedShapleyRatePayoff_zero] using
      (hEnvelope z l hl hl0).1
  have hbound : ∀ z l, 0 < l → l < lam0 z →
      |v' z l| ≤ l ^ (q z - 1) / lam0 z := by
    intro z l hl hl0
    exact (hEnvelope z l hl hl0).2
  have hlimit : ∀ z,
      Tendsto
        (fun l => G.discountedShapleyRatePayoff l z 0)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (𝓝 (g z 0)) := by
    intro z
    simpa only [discountedShapleyRatePayoff_zero] using
      Math.tendsto_zero_of_rpow_reparam
        (hq z) (hρ z) (hreparam z)
        (hganalytic z).continuousAt
  exact isUniformEquilibriumPayoff_of_puiseux_discountedValue
    (v := G.discountedShapleyRatePayoff)
    (x := x) (β := q) (lam0 := lam0) (v' := v')
    (fun z => g z 0) s₀ hpayLower hpayUpper
    (fun l z =>
      G.discountedShapleyRateValue_nonneg
        hzs hpayLower l z)
    (fun l z =>
      G.discountedShapleyRateValue_le_one
        hzs hpayLower hpayUpper l z)
    hx hzs hq hlam0 hderiv hbound hlimit

/-- The analytic Puiseux boundary for an arbitrary finite zero-sum payoff
scale.

An absolute bound `C` defines the positive affine normalization
`normalizedZeroSumPayoff`, whose row payoffs lie in `[0,1]`. An analytic
ramified representation of that normalized game's canonical discounted
Shapley value therefore yields a uniform payoff for the original game. -/
theorem isUniformEquilibriumPayoff_of_normalized_analytic_reparam_discountedShapleyRateValue
    (G : StochasticGame (Fin 2))
    [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)]
    (C : ℝ)
    (hC : ∀ z a, |G.stagePayoff z a 0| ≤ C)
    (q ρ : G.State → ℝ)
    (g : G.State → ℝ → ℝ)
    (s₀ : G.State)
    (hzs : G.IsZeroSum)
    (hq : ∀ z, 0 < q z)
    (hρ : ∀ z, 0 < ρ z)
    (hreparam : ∀ z l, l ∈ Set.Ioo (0 : ℝ) (ρ z) →
      (G.normalizedZeroSumPayoff C).discountedShapleyRateValue l z =
        g z (l ^ q z))
    (hganalytic : ∀ z, AnalyticAt ℝ (g z) 0) :
    G.IsUniformEquilibriumPayoff s₀
      (fun who =>
        if who = 0 then (2 * C + 1) * g s₀ 0 - C
        else -((2 * C + 1) * g s₀ 0 - C)) := by
  let a : G.JointAct :=
    fun i => Classical.choice (inferInstance : Nonempty (G.Act i))
  have hC0 : 0 ≤ C :=
    (abs_nonneg (G.stagePayoff s₀ a 0)).trans (hC s₀ a)
  have hc : 0 < 1 / (2 * C + 1) :=
    normalizedZeroSumPayoff_scale_pos hC0
  have hnorm :
      (G.normalizedZeroSumPayoff C).IsUniformEquilibriumPayoff s₀
        (fun who => if who = 0 then g s₀ 0 else -g s₀ 0) :=
    isUniformEquilibriumPayoff_of_analytic_reparam_discountedShapleyRateValue
      (G.normalizedZeroSumPayoff C) q ρ g s₀
      (G.normalizedZeroSumPayoff_stagePayoff_zero_nonneg C hC)
      (G.normalizedZeroSumPayoff_stagePayoff_zero_le_one C hC)
      (G.normalizedZeroSumPayoff_isZeroSum C hzs)
      hq hρ hreparam hganalytic
  have hback :=
    G.isUniformEquilibriumPayoff_of_affinePayoff
      (1 / (2 * C + 1)) hc
      (fun who => if who = 0 then C / (2 * C + 1)
        else -C / (2 * C + 1))
      s₀ (fun who => if who = 0 then g s₀ 0 else -g s₀ 0) hnorm
  convert hback using 1
  funext who
  fin_cases who
  · simp
    field_simp
  · simp
    field_simp
    ring

/-- Nondegenerate coordinate polynomials reduce the canonical zero-sum
discounted-value problem to an explicit endpoint dichotomy: either every
limiting root is simple and the account construction yields a uniform payoff,
or a named state has a singular limiting root. -/
theorem discountedShapleyRateValue_regular_or_singular_limit
    (G : StochasticGame (Fin 2))
    [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)]
    (P : G.State → Polynomial (Polynomial ℝ))
    (ρ : G.State → ℝ)
    (s₀ : G.State)
    (hpayLower : ∀ z a, 0 ≤ G.stagePayoff z a 0)
    (hpayUpper : ∀ z a, G.stagePayoff z a 0 ≤ 1)
    (hzs : G.IsZeroSum)
    (hρ : ∀ z, 0 < ρ z)
    (hρle : ∀ z, ρ z ≤ 1)
    (hP : ∀ z, P z ≠ 0)
    (hroot : ∀ z l, l ∈ Set.Ioo (0 : ℝ) (ρ z) →
      Math.bivEval (P z) l
        (G.discountedShapleyRateValue l z) = 0)
    (hRv : ∀ z,
      Polynomial.resultant (P z)
        (Polynomial.derivative (P z)) ≠ 0)
    (hRlam : ∀ z,
      Polynomial.resultant (P z)
        (Math.bivDerivLam (P z)) ≠ 0) :
    (∃ L : G.State → ℝ,
        (∀ z,
          Tendsto
            (fun l => G.discountedShapleyRateValue l z)
            (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (L z))) ∧
        G.IsUniformEquilibriumPayoff s₀
          (fun who => if who = 0 then L s₀ else -L s₀)) ∨
      ∃ (L : G.State → ℝ) (z : G.State),
        (∀ y,
          Tendsto
            (fun l => G.discountedShapleyRateValue l y)
            (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (L y))) ∧
        Math.bivEval
          (Polynomial.derivative (P z)) 0 (L z) = 0 := by
  obtain ⟨L, hL⟩ :=
    exists_discountedShapleyRateValue_limit_of_polynomial_root
      G hpayLower hpayUpper hzs P ρ hρ hρle hP
      hroot hRv hRlam
  by_cases hregular : ∀ z,
      Math.bivEval
        (Polynomial.derivative (P z)) 0 (L z) ≠ 0
  · left
    exact ⟨L, hL,
      isUniformEquilibriumPayoff_of_regular_algebraic_discountedShapleyRateValue
        G P ρ L s₀ hpayLower hpayUpper hzs
        hρ hρle hL hroot hregular⟩
  · right
    simp only [not_forall, not_not] at hregular
    obtain ⟨z, hz⟩ := hregular
    exact ⟨L, z, hL, hz⟩

/-- A sufficient discounted-value selection package for the two-player
zero-sum account construction.

It contains a stationary discounted Bellman family on the natural rate domain
and a coordinatewise Puiseux reparameterization of player zero's value.
The analytic account envelope and limiting payoff are deliberately absent:
they are derived from these fields by
`isUniformEquilibriumPayoff_of_puiseux_reparam_discountedValue`.

Its fields state the Bewley--Kohlberg/Newton--Puiseux selection interface used
by the verification theorem below. -/
structure PuiseuxDiscountedValueSelection
    (G : StochasticGame (Fin 2))
    [Finite G.State] [∀ i, Finite (G.Act i)] where
  x : ℝ → G.StationaryMixedProfile
  v : ℝ → G.State → Payoff (Fin 2)
  q : G.State → ℝ
  ρ : G.State → ℝ
  K : G.State → ℝ
  g : G.State → ℝ → ℝ
  g' : G.State → ℝ → ℝ
  valueLower : ∀ lam z, 0 ≤ v lam z 0
  valueUpper : ∀ lam z, v lam z 0 ≤ 1
  bellman : ∀ lam, 0 < lam → lam ≤ 1 →
    G.IsDiscountedStationaryBellmanEq
      (1 - lam) (x lam) (v lam)
  exponent_pos : ∀ z, 0 < q z
  radius_pos : ∀ z, 0 < ρ z
  derivativeBound_nonneg : ∀ z, 0 ≤ K z
  reparam : ∀ z lam, lam ∈ Set.Ioo (0 : ℝ) (ρ z) →
    v lam z 0 = g z (lam ^ q z)
  regular_continuousAt_zero : ∀ z, ContinuousAt (g z) 0
  regular_hasDerivAt : ∀ z lam,
    lam ∈ Set.Ioo (0 : ℝ) (ρ z) →
      HasDerivAt (g z) (g' z (lam ^ q z)) (lam ^ q z)
  regular_derivative_bound : ∀ z lam,
    lam ∈ Set.Ioo (0 : ℝ) (ρ z) →
      |g' z (lam ^ q z)| ≤ K z

/-- Construct the complete semantic selection package from a coordinatewise
Puiseux reparameterization of the canonical discounted Shapley value.

The stationary Bellman family and the `[0,1]` value bounds are derived
internally. Thus the remaining input is exactly the
Bewley–Kohlberg/Newton–Puiseux branch data for the canonical row value. -/
theorem exists_puiseuxDiscountedValueSelection_of_discountedShapleyRateValue_reparam
    (G : StochasticGame (Fin 2))
    [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)]
    (hpayLower : ∀ z a, 0 ≤ G.stagePayoff z a 0)
    (hpayUpper : ∀ z a, G.stagePayoff z a 0 ≤ 1)
    (hzs : G.IsZeroSum)
    (q ρ K : G.State → ℝ)
    (g g' : G.State → ℝ → ℝ)
    (hq : ∀ z, 0 < q z)
    (hρ : ∀ z, 0 < ρ z)
    (hK : ∀ z, 0 ≤ K z)
    (hreparam : ∀ z lam, lam ∈ Set.Ioo (0 : ℝ) (ρ z) →
      G.discountedShapleyRateValue lam z = g z (lam ^ q z))
    (hgcontinuous : ∀ z, ContinuousAt (g z) 0)
    (hgderiv : ∀ z lam, lam ∈ Set.Ioo (0 : ℝ) (ρ z) →
      HasDerivAt (g z) (g' z (lam ^ q z)) (lam ^ q z))
    (hgbound : ∀ z lam, lam ∈ Set.Ioo (0 : ℝ) (ρ z) →
      |g' z (lam ^ q z)| ≤ K z) :
    ∃ S : PuiseuxDiscountedValueSelection G,
      S.v = G.discountedShapleyRatePayoff ∧ S.g = g := by
  obtain ⟨x, hx⟩ :=
    exists_discountedShapleyRateBellmanProfileFamily G
      hpayLower hpayUpper hzs
  refine ⟨{
    x := x
    v := G.discountedShapleyRatePayoff
    q := q
    ρ := ρ
    K := K
    g := g
    g' := g'
    valueLower := ?_
    valueUpper := ?_
    bellman := hx
    exponent_pos := hq
    radius_pos := hρ
    derivativeBound_nonneg := hK
    reparam := ?_
    regular_continuousAt_zero := hgcontinuous
    regular_hasDerivAt := hgderiv
    regular_derivative_bound := hgbound
  }, rfl, rfl⟩
  · intro lam z
    simpa using
      G.discountedShapleyRateValue_nonneg hzs hpayLower lam z
  · intro lam z
    simpa using
      G.discountedShapleyRateValue_le_one
        hzs hpayLower hpayUpper lam z
  · intro z lam hlam
    simpa using hreparam z lam hlam

/-- A `PuiseuxDiscountedValueSelection` produces the normalized zero-sum
uniform payoff. -/
theorem PuiseuxDiscountedValueSelection.isUniformEquilibriumPayoff
    {G : StochasticGame (Fin 2)}
    [Finite G.State] [∀ i, Finite (G.Act i)]
    (S : PuiseuxDiscountedValueSelection G)
    (s₀ : G.State)
    (hpayLower : ∀ z a, 0 ≤ G.stagePayoff z a 0)
    (hpayUpper : ∀ z a, G.stagePayoff z a 0 ≤ 1)
    (hzs : G.IsZeroSum) :
    G.IsUniformEquilibriumPayoff s₀
      (fun who => if who = 0 then S.g s₀ 0 else -S.g s₀ 0) := by
  exact isUniformEquilibriumPayoff_of_puiseux_reparam_discountedValue
    S.q S.ρ S.K S.g S.g' s₀
    hpayLower hpayUpper S.valueLower S.valueUpper
    S.bellman hzs
    S.exponent_pos S.radius_pos S.derivativeBound_nonneg
    S.reparam S.regular_continuousAt_zero
    S.regular_hasDerivAt S.regular_derivative_bound

/-- A coordinatewise Puiseux reparameterization of the canonical discounted
Shapley value is sufficient for the normalized zero-sum uniform payoff.

All stationary-profile, Bellman, value-bound, and zero-sum-identification
data are constructed internally. This is the direct game-facing
Bewley–Kohlberg/Newton–Puiseux boundary. -/
theorem isUniformEquilibriumPayoff_of_discountedShapleyRateValue_reparam
    (G : StochasticGame (Fin 2))
    [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)]
    (s₀ : G.State)
    (hpayLower : ∀ z a, 0 ≤ G.stagePayoff z a 0)
    (hpayUpper : ∀ z a, G.stagePayoff z a 0 ≤ 1)
    (hzs : G.IsZeroSum)
    (q ρ K : G.State → ℝ)
    (g g' : G.State → ℝ → ℝ)
    (hq : ∀ z, 0 < q z)
    (hρ : ∀ z, 0 < ρ z)
    (hK : ∀ z, 0 ≤ K z)
    (hreparam : ∀ z lam, lam ∈ Set.Ioo (0 : ℝ) (ρ z) →
      G.discountedShapleyRateValue lam z = g z (lam ^ q z))
    (hgcontinuous : ∀ z, ContinuousAt (g z) 0)
    (hgderiv : ∀ z lam, lam ∈ Set.Ioo (0 : ℝ) (ρ z) →
      HasDerivAt (g z) (g' z (lam ^ q z)) (lam ^ q z))
    (hgbound : ∀ z lam, lam ∈ Set.Ioo (0 : ℝ) (ρ z) →
      |g' z (lam ^ q z)| ≤ K z) :
    G.IsUniformEquilibriumPayoff s₀
      (fun who => if who = 0 then g s₀ 0 else -g s₀ 0) := by
  obtain ⟨S, _hSv, hSg⟩ :=
    exists_puiseuxDiscountedValueSelection_of_discountedShapleyRateValue_reparam
      G hpayLower hpayUpper hzs q ρ K g g'
      hq hρ hK hreparam hgcontinuous hgderiv hgbound
  have h := S.isUniformEquilibriumPayoff
    s₀ hpayLower hpayUpper hzs
  rwa [hSg] at h

/-- Existence-facing zero-sum wrapper from a discounted-value selection
package. -/
theorem exists_uniformEquilibriumPayoff_of_puiseuxDiscountedValueSelection
    {G : StochasticGame (Fin 2)}
    [Finite G.State] [∀ i, Finite (G.Act i)]
    (S : PuiseuxDiscountedValueSelection G)
    (s₀ : G.State)
    (hpayLower : ∀ z a, 0 ≤ G.stagePayoff z a 0)
    (hpayUpper : ∀ z a, G.stagePayoff z a 0 ≤ 1)
    (hzs : G.IsZeroSum) :
    ∃ u : Payoff (Fin 2), G.IsUniformEquilibriumPayoff s₀ u := by
  exact ⟨fun who =>
      if who = 0 then S.g s₀ 0 else -S.g s₀ 0,
    S.isUniformEquilibriumPayoff s₀ hpayLower hpayUpper hzs⟩

end MertensNeymanAccount

open Set

/-- The row coordinate of any analytic Bellman germ is the canonical discounted value
after inverting the germ's exact power of the branch parameter. -/
theorem AnalyticBellmanGerm.discountedShapleyRateValue_eq
    {G : StochasticGame (Fin 2)} [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, DecidableEq (G.Act i)] [∀ i, Nonempty (G.Act i)]
    (germ : G.AnalyticBellmanGerm) (hzs : G.IsZeroSum)
    {l : ℝ} (hl : l ∈ Ioo 0 (min 1 (germ.radius ^ germ.ramification))) (s : G.State) :
    G.discountedShapleyRateValue l s =
      germ.assignment (l ^ (germ.ramification : ℝ)⁻¹) (.val s 0) := by
  let t := l ^ (germ.ramification : ℝ)⁻¹
  have ht : 0 < t := Real.rpow_pos_of_pos hl.1 _
  have htn : t ^ germ.ramification = l :=
    Real.rpow_inv_natCast_pow hl.1.le germ.ramification_pos.ne'
  have htr : t < germ.radius := by
    by_contra! h
    have hpow := pow_le_pow_left₀ germ.radius_pos.le h germ.ramification
    rw [htn] at hpow
    exact (not_le_of_gt (hl.2.trans_le (min_le_right _ _))) hpow
  have hβ := discountFactorOfRate_lt_one hl.1
  have hl1 : l ≤ 1 := hl.2.le.trans (min_le_left _ _)
  have hB := germ.isDiscountedStationaryBellmanEq (show t ∈ Ioo 0 germ.radius from ⟨ht, htr⟩)
  have hcoe : (discountFactorOfRate l : ℝ) = 1 - t ^ germ.ramification := by
    rw [coe_discountFactorOfRate hl1, htn]
  rw [← hcoe] at hB
  rw [G.discountedShapleyRateValue_eq hl.1]
  exact (congrFun (hB.rowValue_eq_discountedShapleyValue hβ hzs) s).symm

/-- All state coordinates of the finite zero-sum discounted value are analytic in one
common positive fractional power of the current-stage discount rate. -/
theorem exists_analytic_reparam_discountedShapleyRateValue
    (G : StochasticGame (Fin 2)) [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)] (hzs : G.IsZeroSum) :
    ∃ q ρ : ℝ, 0 < q ∧ 0 < ρ ∧ ∃ f : G.State → ℝ → ℝ,
      (∀ s, AnalyticAt ℝ (f s) 0) ∧
      ∀ l ∈ Ioo (0 : ℝ) ρ, ∀ s, G.discountedShapleyRateValue l s = f s (l ^ q) := by
  classical
  obtain ⟨germ⟩ := analyticBellmanGermExistence.forGame G
  have hq : 0 < (germ.ramification : ℝ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast germ.ramification_pos)
  exact ⟨_, _, hq, lt_min zero_lt_one (pow_pos germ.radius_pos _),
    fun s t => germ.assignment t (.val s 0), fun s => germ.analytic_coordinate (.val s 0),
    fun _ hl s => germ.discountedShapleyRateValue_eq hzs hl s⟩

/-- One power and one positive radius bound the actual Shapley value derivative at all
states simultaneously. The payoffs may have arbitrary signs. -/
theorem exists_deriv_bound_discountedShapleyRateValue
    (G : StochasticGame (Fin 2)) [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)] (hzs : G.IsZeroSum) :
    ∃ q ρ : ℝ, 0 < q ∧ 0 < ρ ∧ ∀ l ∈ Ioo (0 : ℝ) ρ, ∀ s,
      DifferentiableAt ℝ (fun r => G.discountedShapleyRateValue r s) l ∧
      |deriv (fun r => G.discountedShapleyRateValue r s) l| ≤ l ^ (q - 1) / ρ := by
  classical
  cases isEmpty_or_nonempty G.State with
  | inl h => exact ⟨1, 1, zero_lt_one, zero_lt_one, fun _ _ s => isEmptyElim s⟩
  | inr h =>
    obtain ⟨q, η, hq, hη, f, hf, hr⟩ :=
      G.exists_analytic_reparam_discountedShapleyRateValue hzs
    have hb s := _root_.Math.puiseuxDerivativeEnvelope_of_analytic_rpow_reparam
      hq hη (fun l hl => hr l hl s) (hf s)
    choose ρ hρ hbound using hb
    obtain ⟨s₀, _, hs₀⟩ := Finset.exists_min_image Finset.univ ρ Finset.univ_nonempty
    refine ⟨q, ρ s₀, hq, hρ s₀, fun l hl s => ?_⟩
    have hle := hs₀ s (Finset.mem_univ s)
    obtain ⟨hd, hderiv⟩ := hbound s l hl.1 (hl.2.trans_le hle)
    refine ⟨hd.differentiableAt, hd.deriv.symm ▸ hderiv.trans ?_⟩
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hl.1.le _) (hρ s₀) hle


open _root_.Math.Probability Math.PMFProduct Math.ProbabilityMassFunction Filter Topology

/-- The row coordinate of a zero-sum Bellman solution satisfies both mixed local saddle
inequalities. -/
theorem IsDiscountedStationaryBellmanEq.localMatrix_saddle
    {G : StochasticGame (Fin 2)} [Fintype G.State] [∀ i, Fintype (G.Act i)]
    {β : ℝ} {x : G.StationaryMixedProfile} {V : G.State → Payoff (Fin 2)}
    (hB : G.IsDiscountedStationaryBellmanEq β x V) (hzs : G.IsZeroSum)
    (hV : ∀ s, V s 1 = -V s 0) (s : G.State) :
    let A := fun i j => G.discountedAuxPayoff β V s (G.pairJointAct i j) 0
    (∀ z, MinimaxLoomis.E A z (stdSimplexEquiv (x s 1)) ≤ V s 0) ∧
      (∀ z, V s 0 ≤ MinimaxLoomis.E A (stdSimplexEquiv (x s 0)) z) := by
  classical
  let A := fun i j => G.discountedAuxPayoff β V s (G.pairJointAct i j) 0
  have hEU (r : Convexity.StdSimplex ℝ (G.Act 0)) (c : Convexity.StdSimplex ℝ (G.Act 1)) :
      G.discountedAuxEU β V s
        (G.pairMixedActionProfile (stdSimplexEquiv.symm r) (stdSimplexEquiv.symm c)) 0 =
        MinimaxLoomis.E A r c :=
    G.expect_pairSimplex_eq_wsum r c (fun a => G.discountedAuxPayoff β V s a 0)
  constructor
  · intro z
    let d := (stdSimplexEquiv (α := G.Act 0)).symm z
    have h := hB.1 s 0 d
    rw [hB.2 s 0] at h
    have he := hEU z (stdSimplexEquiv (x s 1))
    rw [Equiv.symm_apply_apply] at he
    rw [← he]
    have hm : Function.update (x s) 0 d = G.pairMixedActionProfile d (x s 1) := by
      funext who
      fin_cases who <;> simp [pairMixedActionProfile]
    rwa [hm] at h
  · intro z
    let d := (stdSimplexEquiv (α := G.Act 1)).symm z
    have h := hB.row_discountedAuxEU_ge hzs hV s d
    have he := hEU (stdSimplexEquiv (x s 0)) z
    rw [Equiv.symm_apply_apply] at he
    rw [← he]
    have hm : Function.update (x s) 1 d = G.pairMixedActionProfile (x s 0) d := by
      funext who
      fin_cases who <;> simp [pairMixedActionProfile]
    rwa [hm] at h

/-- An analytic Bellman germ yields continuous stationary saddles for the canonical value on a
positive interval of discount rates. -/
theorem exists_continuous_discountedShapleyRateSaddles
    (G : StochasticGame (Fin 2)) [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)] (hzs : G.IsZeroSum) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ x : ℝ → G.StationaryMixedProfile,
      ∀ l ∈ Ioo (0 : ℝ) ρ,
        (∀ s who a, ContinuousAt (fun t => (stdSimplexEquiv (x t s who)).weights a) l) ∧
        ∀ s, let A := fun i j => l * G.rowStagePayoff s i j +
                (1 - l) * expect (G.pairTransition s i j) (G.discountedShapleyRateValue l)
             (∀ z, MinimaxLoomis.E A z (stdSimplexEquiv (x l s 1)) ≤
                 G.discountedShapleyRateValue l s) ∧
             (∀ z, G.discountedShapleyRateValue l s ≤
                 MinimaxLoomis.E A (stdSimplexEquiv (x l s 0)) z) := by
  classical
  obtain ⟨germ⟩ := analyticBellmanGermExistence.forGame G
  let n := germ.ramification
  have hn : 0 < n := germ.ramification_pos
  let p : ℝ → ℝ := fun l => l ^ (n : ℝ)⁻¹
  have hpcont (l : ℝ) : ContinuousAt p l :=
    Real.continuousAt_rpow_const l _ (Or.inr (inv_nonneg.mpr (Nat.cast_nonneg _)))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp germ.analytic_assignment.eventually_analyticAt
  let r := min ε germ.radius
  let ρ := min 1 (r ^ n)
  have hr : 0 < r := lt_min hε germ.radius_pos
  have hρ : 0 < ρ := lt_min zero_lt_one (pow_pos hr _)
  have hp (l : ℝ) (hl : l ∈ Ioo (0 : ℝ) ρ) :
      p l ∈ Ioo (0 : ℝ) r := by
    refine ⟨Real.rpow_pos_of_pos hl.1 _, ?_⟩
    by_contra! h
    have hpow := pow_le_pow_left₀ hr.le h n
    have htn : (p l) ^ n = l := Real.rpow_inv_natCast_pow hl.1.le hn.ne'
    rw [htn] at hpow
    exact (not_le_of_gt (hl.2.trans_le (min_le_right _ _))) hpow
  have hpr (l : ℝ) (hl : l ∈ Ioo (0 : ℝ) ρ) : p l ∈ Ioo (0 : ℝ) germ.radius :=
    ⟨(hp l hl).1, (hp l hl).2.trans_le (min_le_right _ _)⟩
  let x (l : ℝ) : G.StationaryMixedProfile :=
    if hl : l ∈ Ioo (0 : ℝ) ρ then G.bellmanDecodeProfile (germ.solution _ (hpr l hl))
    else fun _ _ => PMF.pure (Classical.arbitrary _)
  refine ⟨ρ, hρ, x, ?_⟩
  intro l hl
  constructor
  · intro s who a
    have hag : AnalyticAt ℝ germ.assignment (p l) := by
      apply hball
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos (hp l hl).1] using
        (hp l hl).2.trans_le (min_le_left _ _)
    have hproj : Continuous (fun w : BellmanVar G → ℝ => w (.mix s who a)) :=
      continuous_apply _
    have hc : ContinuousAt (fun t => germ.assignment (p t) (.mix s who a)) l :=
      hproj.continuousAt.comp (hag.continuousAt.comp (hpcont l))
    have heq : (fun t => (stdSimplexEquiv (x t s who)).weights a) =ᶠ[𝓝 l]
        (fun t => germ.assignment (p t) (.mix s who a)) := by
      filter_upwards [Ioo_mem_nhds hl.1 hl.2] with t ht
      change ((x t s who) a).toReal = _
      simpa only [x, dite_eq_left ht] using G.bellmanDecodeProfile_apply_toReal
        (germ.solution _ (hpr t ht)) s who a
    exact (continuousAt_congr heq).2 hc
  · intro s
    let V := G.bellmanDecodeValue (germ.assignment (p l))
    have htn : (p l) ^ n = l := Real.rpow_inv_natCast_pow hl.1.le hn.ne'
    have hB : G.IsDiscountedStationaryBellmanEq (1 - l) (x l) V := by
      have hb := germ.isDiscountedStationaryBellmanEq (hpr l hl)
      change G.IsDiscountedStationaryBellmanEq (1 - (p l) ^ n)
        (G.bellmanDecodeProfile (germ.solution _ (hpr l hl))) V at hb
      rw [htn] at hb
      simpa only [x, dite_eq_left hl] using hb
    have hl1 : l ≤ 1 := hl.2.le.trans (min_le_left _ _)
    have hβ := discountFactorOfRate_lt_one hl.1
    have hB' : G.IsDiscountedStationaryBellmanEq (discountFactorOfRate l : ℝ) (x l) V := by
      simpa only [coe_discountFactorOfRate hl1] using hB
    have hv : (fun z => V z 0) = G.discountedShapleyRateValue l := by
      rw [G.discountedShapleyRateValue_eq hl.1]
      exact hB'.rowValue_eq_discountedShapleyValue hβ hzs
    have hVzs := hB.value_zeroSum (by linarith : 0 ≤ 1 - l) (by linarith [hl.1] : 1 - l < 1) hzs
    have h := hB.localMatrix_saddle hzs hVzs s
    have hmatrix :
        (fun i j => G.discountedAuxPayoff (1 - l) V s (G.pairJointAct i j) 0) =
          (fun i j => l * G.rowStagePayoff s i j +
            (1 - l) * expect (G.pairTransition s i j) (G.discountedShapleyRateValue l)) := by
      funext i j
      change (1 - (1 - l)) * _ + (1 - l) * expect _ (fun z => V z 0) = _
      rw [show 1 - (1 - l) = l by ring, hv]
      rfl
    dsimp only at h ⊢
    rw [hmatrix, congrFun hv s] at h
    exact h

/-- Derivative of the local discounted matrix entry for the original transition kernel. -/
theorem hasDerivAt_discounted_local_entry
    (G : StochasticGame (Fin 2)) [Fintype G.State]
    {V : ℝ → G.State → ℝ} {D : G.State → ℝ} {l : ℝ}
    (hV : ∀ z, HasDerivAt (fun t => V t z) (D z) l)
    (s : G.State) (i : G.Act 0) (j : G.Act 1) :
    HasDerivAt
      (fun t => t * G.rowStagePayoff s i j +
        (1 - t) * _root_.Math.Probability.expect (G.pairTransition s i j) (V t))
      (G.rowStagePayoff s i j - _root_.Math.Probability.expect (G.pairTransition s i j) (V l)
        + (1 - l) * _root_.Math.Probability.expect (G.pairTransition s i j) D) l := by
  have he := _root_.Math.Probability.hasDerivAt_expect_finite (G.pairTransition s i j) hV
  have h := (hasDerivAt_mul_const (x := l) (G.rowStagePayoff s i j)).add
    (((hasDerivAt_id' l).const_sub 1).mul he)
  convert h using 1; ring

/-- A single family of discounted saddles satisfies the differentiated local Bellman identity
at every state for all sufficiently small positive discount rates. -/
theorem exists_selected_discounted_local_drift
    (G : StochasticGame (Fin 2)) [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)] (hzs : G.IsZeroSum) :
    let V := G.discountedShapleyRateValue
    let D := fun l s => deriv (fun t => V t s) l
    let K := fun (x : G.StationaryMixedProfile) (w : G.State → ℝ) s =>
      MinimaxLoomis.E (fun i j => expect (G.pairTransition s i j) w)
        (stdSimplexEquiv (x s 0)) (stdSimplexEquiv (x s 1))
    ∃ x : ℝ → G.StationaryMixedProfile, ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ s,
      (V l s - K (x l) (V l) s = l * (D l s - (1 - l) * K (x l) (D l) s)) ∧
      let A := fun i j => l * G.rowStagePayoff s i j +
        (1 - l) * expect (G.pairTransition s i j) (V l)
      (∀ z, MinimaxLoomis.E A z (stdSimplexEquiv (x l s 1)) ≤ V l s) ∧
        (∀ z, V l s ≤ MinimaxLoomis.E A (stdSimplexEquiv (x l s 0)) z) := by
  classical
  let V := G.discountedShapleyRateValue
  let D := fun l s => deriv (fun t => V t s) l
  obtain ⟨ρ, hρ, x, hs⟩ := G.exists_continuous_discountedShapleyRateSaddles hzs
  obtain ⟨_, η, _, hη, hd⟩ := G.exists_deriv_bound_discountedShapleyRateValue hzs
  have he (r : ℝ) (hr : 0 < r) : ∀ᶠ l in 𝓝[>] (0 : ℝ), l ∈ Ioo 0 r :=
    Ioo_mem_nhdsGT hr
  refine ⟨x, ?_⟩
  filter_upwards [he ρ hρ, he η hη] with l hl hle
  have hD (s : G.State) : HasDerivAt (fun t => V t s) (D l s) l :=
    (hd l hle s).1.hasDerivAt
  intro s
  let A := fun t i j =>
    t * G.rowStagePayoff s i j + (1-t) * expect (G.pairTransition s i j) (V t)
  let B := fun i j => G.rowStagePayoff s i j - expect (G.pairTransition s i j) (V l) +
    (1 - l) * expect (G.pairTransition s i j) (D l)
  let xr := fun t => stdSimplexEquiv (x t s 0)
  let yc := fun t => stdSimplexEquiv (x t s 1)
  have hA (i j) : HasDerivAt (fun t => A t i j) (B i j) l :=
    G.hasDerivAt_discounted_local_entry hD s i j
  have hs' : ∀ᶠ t in 𝓝 l,
      (∀ z, MinimaxLoomis.E (A t) z (yc t) ≤ V t s) ∧
        (∀ z, V t s ≤ MinimaxLoomis.E (A t) (xr t) z) := by
    filter_upwards [Ioo_mem_nhds hl.1 hl.2] with t ht
    exact (hs t ht).2 s
  have hder := MinimaxLoomis.hasDerivAt_value_of_continuous_saddles
    hA ((hs l hl).1 s 0) ((hs l hl).1 s 1) hs'
  have hval : V l s = MinimaxLoomis.E (A l) (xr l) (yc l) :=
    le_antisymm (hs'.self_of_nhds.2 _) (hs'.self_of_nhds.1 _)
  refine ⟨?_, (hs l hl).2 s⟩
  exact MinimaxLoomis.discounted_local_expected_drift l (V l s) (D l s)
    (G.rowStagePayoff s) (fun i j => expect (G.pairTransition s i j) (V l))
    (fun i j => expect (G.pairTransition s i j) (D l)) (xr l) (yc l)
    hval hder.deriv

/-- The next-state law of the game under the independent actions of a stationary profile. -/
noncomputable def stationaryStateKernel
    (G : StochasticGame (Fin 2)) (x : G.StationaryMixedProfile) (s : G.State) : PMF G.State :=
  (pmfPi (x s)).bind (G.transition s)

/-- The physical one-step expectation equals the mixed continuation matrix payoff. -/
theorem expect_stationaryStateKernel
    (G : StochasticGame (Fin 2)) [Fintype G.State] [∀ i, Fintype (G.Act i)]
    (x : G.StationaryMixedProfile) (s : G.State) (V : G.State → ℝ) :
    expect (G.stationaryStateKernel x s) V =
      MinimaxLoomis.E (fun i j => expect (G.pairTransition s i j) V)
        (stdSimplexEquiv (x s 0)) (stdSimplexEquiv (x s 1)) := by
  have hpair : G.pairMixedActionProfile (x s 0) (x s 1) = x s := by
    funext who
    fin_cases who <;> rfl
  rw [stationaryStateKernel, expect_bind]
  simpa only [Equiv.symm_apply_apply, hpair, MinimaxLoomis.E, pairTransition] using
    G.expect_pairSimplex_eq_wsum (stdSimplexEquiv (x s 0)) (stdSimplexEquiv (x s 1))
      (fun a => expect (G.transition s a) V)

/-- Iterating the statewise derivative identity gives a drift estimate with the sup norm of the
derivative vector. -/
theorem abs_stationary_expected_derivative_drift_le
    (G : StochasticGame (Fin 2)) [Fintype G.State] [∀ i, Fintype (G.Act i)]
    (x : G.StationaryMixedProfile) (V D : G.State → ℝ) {l : ℝ} (hl : 0 ≤ l)
    (hstep : ∀ s, V s - MinimaxLoomis.E (fun i j => expect (G.pairTransition s i j) V)
      (stdSimplexEquiv (x s 0)) (stdSimplexEquiv (x s 1)) =
      l * (D s - (1 - l) * MinimaxLoomis.E (fun i j => expect (G.pairTransition s i j) D)
        (stdSimplexEquiv (x s 0)) (stdSimplexEquiv (x s 1))))
    (s : G.State) (n : ℕ) :
    |V s - expect (Math.PMFIter.iter (G.stationaryStateKernel x) n s) V| ≤
      (2 + (n : ℝ) * l) * l * ‖D‖ := by
  apply Math.PMFIter.abs_expect_iter_derivative_drift_le _ _ _ hl _ s n
  intro z
  simpa only [expect_stationaryStateKernel] using hstep z

/-- For every finite zero-sum game, one family of local discounted saddles has polynomially
small expected value drift over every bounded multiple of the inverse discount rate. The
displayed estimates hold for every step count. Catoni, Oliu-Barton and Ziliotto derive the
equivalent occupation formula in Section 3, p. 8 (arXiv:1811.04518). -/
theorem exists_selected_stationary_expected_value_power
    (G : StochasticGame (Fin 2)) [Fintype G.State] [∀ i, Fintype (G.Act i)]
    [∀ i, Nonempty (G.Act i)] (hzs : G.IsZeroSum) :
    ∃ (x : ℝ → G.StationaryMixedProfile) (q C : ℝ), 0 < q ∧ 0 < C ∧
      ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ s,
        let V := G.discountedShapleyRateValue
        let A := fun i j => l * G.rowStagePayoff s i j +
          (1 - l) * expect (G.pairTransition s i j) (V l)
        ((∀ z, MinimaxLoomis.E A z (stdSimplexEquiv (x l s 1)) ≤ V l s) ∧
          (∀ z, V l s ≤ MinimaxLoomis.E A (stdSimplexEquiv (x l s 0)) z)) ∧
        ∀ n,
          let drift := |V l s -
            expect (Math.PMFIter.iter (G.stationaryStateKernel (x l)) n s) (V l)|
          drift ≤ (2 + (n : ℝ) * l) * l * ‖fun z => deriv (fun t => V t z) l‖ ∧
          drift ≤ (2 + (n : ℝ) * l) * (C * l ^ q) := by
  classical
  let V := G.discountedShapleyRateValue
  let D := fun l s => deriv (fun t => V t s) l
  obtain ⟨x, hx⟩ := G.exists_selected_discounted_local_drift hzs
  obtain ⟨q, ρ, hq, hρ, hbound⟩ := G.exists_deriv_bound_discountedShapleyRateValue hzs
  let C := ρ⁻¹
  have hC : 0 < C := inv_pos.mpr hρ
  refine ⟨x, q, C, hq, hC, ?_⟩
  filter_upwards [hx, Ioo_mem_nhdsGT hρ] with l hstep hl
  have hDn : ‖D l‖ ≤ C * l ^ (q - 1) :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hl.1.le _))).mpr
      fun s => by
        simpa only [D, V, C, Real.norm_eq_abs, div_eq_mul_inv, mul_comm] using
          (hbound l hl s).2
  have hp : l * l ^ (q - 1) = l ^ q := by
    calc
      l * l ^ (q - 1) = l ^ (1 : ℝ) * l ^ (q - 1) := by rw [Real.rpow_one]
      _ = l ^ (1 + (q - 1)) := (Real.rpow_add hl.1 _ _).symm
      _ = l ^ q := by rw [show (1 : ℝ) + (q - 1) = q by ring]
  intro s
  refine ⟨(hstep s).2, ?_⟩
  intro n
  have hr := G.abs_stationary_expected_derivative_drift_le (x l) (V l) (D l)
    hl.1.le (fun z => (hstep z).1) s n
  refine ⟨hr, hr.trans ?_⟩
  calc
    _ ≤ (2 + (n : ℝ) * l) * l * (C * l ^ (q - 1)) :=
      mul_le_mul_of_nonneg_left hDn (by have hlpos := hl.1; positivity)
    _ = (2 + (n : ℝ) * l) * (C * l ^ q) := by rw [← hp]; ring

end StochasticGame
end GameTheory
