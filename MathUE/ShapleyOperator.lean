/-
Copyright (c) 2025 GameTheory contributors. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: GameTheory contributors
-/
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import MathUE.Minimax.MinimaxLoomis
import MathUE.Minimax.Loomis
import MathUE.Probability
import MathUE.PMFIter

/-!
# The Shapley Operator and Discounted Values

The Shapley operator of a two-player zero-sum stochastic game in matrix
form: for a continuation value `v`, play at each state the one-shot matrix
game whose entries are the stage payoff plus `β` times the expected
continuation value, and take its maxmin value (`MinimaxLoomis.lam0`).

Nonexpansiveness of the matrix-game value in its entries
(`MinimaxLoomis.abs_lam0_sub_le_of_entrywise_abs_le`) makes the operator a
`β`-contraction in the sup metric, so for `β < 1` the discounted value
equation has a unique solution by the Banach fixed point theorem — the
existence and uniqueness of discounted values (Shapley 1953).  Optimal
stationary strategies and the vanishing-discount analysis toward uniform
values (Mertens–Neyman 1981) build on this.

## Main definitions

* `Math.ShapleyOperator.shapleyOperator` — the discounted one-shot
  evaluation operator

## Main results

* `Math.ShapleyOperator.lipschitzWith_shapleyOperator` — the operator is
  `β`-Lipschitz in the continuation value
* `Math.ShapleyOperator.existsUnique_fixedPoint_shapleyOperator` —
  **Shapley's theorem**: the discounted value equation has a unique
  solution for every discount factor `β < 1`
-/

namespace Math
namespace ShapleyOperator

open _root_.Math.Probability MinimaxLoomis
open scoped NNReal

variable {S I J : Type*} [Fintype S] [Fintype I] [Fintype J]
  [Nonempty I] [Nonempty J]

/-- The Shapley operator of the stochastic matrix game with stage payoffs
`u` and transitions `q` at discount factor `β`: evaluate at each state the
one-shot matrix game of current payoff plus discounted expected
continuation value. -/
noncomputable def shapleyOperator (u : S → I → J → ℝ)
    (q : S → I → J → PMF S) (β : ℝ) (v : S → ℝ) : S → ℝ :=
  fun s => lam0 (fun i j => u s i j + β * expect (q s i j) v)

/-- Statewise Lipschitz bound for the Shapley operator. -/
theorem abs_shapleyOperator_sub_le (u : S → I → J → ℝ)
    (q : S → I → J → PMF S) {β : ℝ} (hβ0 : 0 ≤ β) (v w : S → ℝ) (s : S) :
    |shapleyOperator u q β v s - shapleyOperator u q β w s| ≤
      β * dist v w := by
  apply abs_lam0_sub_le_of_entrywise_abs_le
  intro i j
  have hE : |expect (q s i j) v - expect (q s i j) w| ≤ dist v w := by
    rw [← expect_sub]
    refine abs_expect_le_of_abs_le _ _ fun s' => ?_
    have hcoord := dist_le_pi_dist v w s'
    rwa [Real.dist_eq] at hcoord
  calc |(u s i j + β * expect (q s i j) v) -
        (u s i j + β * expect (q s i j) w)|
      = β * |expect (q s i j) v - expect (q s i j) w| := by
        rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ0]
    _ ≤ β * dist v w := mul_le_mul_of_nonneg_left hE hβ0

/-- The Shapley operator is `β`-Lipschitz in the continuation value under
the sup metric. -/
theorem lipschitzWith_shapleyOperator (u : S → I → J → ℝ)
    (q : S → I → J → PMF S) (β : ℝ≥0) :
    LipschitzWith β (shapleyOperator u q (β : ℝ)) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  rw [dist_pi_le_iff (by positivity)]
  intro s
  rw [Real.dist_eq]
  exact abs_shapleyOperator_sub_le u q β.coe_nonneg v w s

/-- The Shapley operator is a contraction for `β < 1`. -/
theorem contractingWith_shapleyOperator (u : S → I → J → ℝ)
    (q : S → I → J → PMF S) {β : ℝ≥0} (hβ : β < 1) :
    ContractingWith β (shapleyOperator u q (β : ℝ)) :=
  ⟨hβ, lipschitzWith_shapleyOperator u q β⟩

omit [Fintype S] in
/-- **Shapley's theorem (1953), value-equation form**: for every discount
factor `β < 1` the discounted value equation of a finite two-player
zero-sum stochastic game has a unique solution. -/
theorem existsUnique_fixedPoint_shapleyOperator [Finite S]
    (u : S → I → J → ℝ)
    (q : S → I → J → PMF S) {β : ℝ≥0} (hβ : β < 1) :
    ∃! v : S → ℝ, shapleyOperator u q (β : ℝ) v = v := by
  let : Fintype S := Fintype.ofFinite S
  have hc := contractingWith_shapleyOperator u q hβ
  exact ⟨ContractingWith.fixedPoint (shapleyOperator u q (β : ℝ)) hc,
    hc.fixedPoint_isFixedPt,
    fun v hv => hc.fixedPoint_unique hv⟩

/-- The discounted value: the unique fixed point of the Shapley operator. -/
noncomputable def discountedValue (u : S → I → J → ℝ)
    (q : S → I → J → PMF S) {β : ℝ≥0} (hβ : β < 1) : S → ℝ :=
  ContractingWith.fixedPoint (shapleyOperator u q (β : ℝ))
    (contractingWith_shapleyOperator u q hβ)

/-- The discounted value solves the Shapley equation. -/
theorem shapleyOperator_discountedValue (u : S → I → J → ℝ)
    (q : S → I → J → PMF S) {β : ℝ≥0} (hβ : β < 1) :
    shapleyOperator u q (β : ℝ) (discountedValue u q hβ) =
      discountedValue u q hβ :=
  (contractingWith_shapleyOperator u q hβ).fixedPoint_isFixedPt

/-- The discounted value at a state is the maxmin value of its auxiliary
one-shot matrix game. -/
theorem discountedValue_eq_lam0 (u : S → I → J → ℝ)
    (q : S → I → J → PMF S) {β : ℝ≥0} (hβ : β < 1) (s : S) :
    discountedValue u q hβ s =
      lam0 (fun i j =>
        u s i j + (β : ℝ) * expect (q s i j) (discountedValue u q hβ)) :=
  (congrFun (shapleyOperator_discountedValue u q hβ) s).symm

/-- Row player's one-shot optimality certificate at the discounted value:
a mixed action guaranteeing the value against every column of the
auxiliary game. -/
theorem exists_row_optimal_discountedValue (u : S → I → J → ℝ)
    (q : S → I → J → PMF S) {β : ℝ≥0} (hβ : β < 1) (s : S) :
    ∃ xx : Convexity.StdSimplex ℝ I, ∀ j : J,
      discountedValue u q hβ s ≤
        wsum xx (fun i =>
          u s i j + (β : ℝ) * expect (q s i j) (discountedValue u q hβ)) := by
  obtain ⟨xx, hxx⟩ := exists_xx_lam0
    (fun i j => u s i j + (β : ℝ) * expect (q s i j) (discountedValue u q hβ))
  refine ⟨xx, fun j => ?_⟩
  rw [discountedValue_eq_lam0 u q hβ s]
  exact hxx j

/-- Column player's one-shot optimality certificate at the discounted
value: a mixed action capping the payoff by the value against every row of
the auxiliary game. -/
theorem exists_col_optimal_discountedValue (u : S → I → J → ℝ)
    (q : S → I → J → PMF S) {β : ℝ≥0} (hβ : β < 1) (s : S) :
    ∃ yy : Convexity.StdSimplex ℝ J, ∀ i : I,
      wsum yy (fun j =>
        u s i j + (β : ℝ) * expect (q s i j) (discountedValue u q hβ)) ≤
        discountedValue u q hβ s := by
  obtain ⟨yy, hyy⟩ := exists_yy_mu0
    (fun i j => u s i j + (β : ℝ) * expect (q s i j) (discountedValue u q hβ))
  refine ⟨yy, fun i => ?_⟩
  rw [discountedValue_eq_lam0 u q hβ s, Loomis.minmax_from_general]
  exact hyy i

/-- A stage payoff bound bounds the (unnormalized) discounted value by the
geometric-series total `U / (1 - β)`. -/
theorem abs_discountedValue_le (u : S → I → J → ℝ) (q : S → I → J → PMF S)
    {β : ℝ≥0} (hβ : β < 1) {U : ℝ} (hU : ∀ s i j, |u s i j| ≤ U) (s : S) :
    |discountedValue u q hβ s| ≤ U / (1 - (β : ℝ)) := by
  set v := discountedValue u q hβ
  have hβ1 : (β : ℝ) < 1 := by exact_mod_cast hβ
  have h1β : (0 : ℝ) < 1 - (β : ℝ) := by linarith
  have hU0 : 0 ≤ U :=
    (abs_nonneg _).trans (hU s (Classical.arbitrary I) (Classical.arbitrary J))
  have hstep : ∀ s' : S, |v s'| ≤ U + (β : ℝ) * ‖v‖ := by
    intro s'
    have hpt : v s' =
        lam0 (fun i j => u s' i j + (β : ℝ) * expect (q s' i j) v) :=
      (congrFun (shapleyOperator_discountedValue u q hβ) s').symm
    rw [hpt]
    refine abs_lam0_le fun i j => ?_
    have hE : |expect (q s' i j) v| ≤ ‖v‖ := by
      refine abs_expect_le_of_abs_le _ _ fun s'' => ?_
      have hc := norm_le_pi_norm v s''
      rwa [Real.norm_eq_abs] at hc
    calc |u s' i j + (β : ℝ) * expect (q s' i j) v|
        ≤ |u s' i j| + |(β : ℝ) * expect (q s' i j) v| := abs_add_le _ _
      _ ≤ U + (β : ℝ) * ‖v‖ := by
          rw [abs_mul, abs_of_nonneg β.coe_nonneg]
          exact add_le_add (hU s' i j)
            (mul_le_mul_of_nonneg_left hE β.coe_nonneg)
  have hnorm : ‖v‖ ≤ U + (β : ℝ) * ‖v‖ := by
    refine (pi_norm_le_iff_of_nonneg
      (add_nonneg hU0 (mul_nonneg β.coe_nonneg (norm_nonneg v)))).mpr
      fun s' => ?_
    rw [Real.norm_eq_abs]
    exact hstep s'
  have hMU : ‖v‖ * (1 - (β : ℝ)) ≤ U := by nlinarith [hnorm]
  have hvs : |v s| ≤ ‖v‖ := by
    have hc := norm_le_pi_norm v s
    rwa [Real.norm_eq_abs] at hc
  exact hvs.trans ((le_div_iff₀ h1β).mpr hMU)

end ShapleyOperator
end Math

namespace MinimaxLoomis
open Filter Topology

/-- The derivative of a finite matrix value evaluates the entry derivatives at a
continuous selection of local saddles. The two players may have moving supports. -/
theorem hasDerivAt_value_of_continuous_saddles
    {I J : Type*} [Fintype I] [Fintype J]
    {A : ℝ → I → J → ℝ} {A' : I → J → ℝ} {u : ℝ → ℝ} {l : ℝ}
    {x : ℝ → Convexity.StdSimplex ℝ I} {y : ℝ → Convexity.StdSimplex ℝ J}
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) l)
    (hx : ∀ i, ContinuousAt (fun t => (x t).weights i) l)
    (hy : ∀ j, ContinuousAt (fun t => (y t).weights j) l)
    (hsaddle : ∀ᶠ t in 𝓝 l, (∀ z, E (A t) z (y t) ≤ u t) ∧
      (∀ z, u t ≤ E (A t) (x t) z)) :
    HasDerivAt u (E A' (x l) (y l)) l := by
  let S := fun t i j => slope (fun r => A r i j) l t
  let low := fun t => E (S t) (x l) (y t)
  let high := fun t => E (S t) (x t) (y l)
  let F := 𝓝[≠] l
  have hlow : Tendsto low F (𝓝 (E A' (x l) (y l))) := by
    apply tendsto_finsetSum
    intro i _
    apply tendsto_const_nhds.mul
    apply tendsto_finsetSum
    intro j _
    exact ((hy j).tendsto.mono_left nhdsWithin_le_nhds).mul (hA i j).tendsto_slope
  have hhigh : Tendsto high F (𝓝 (E A' (x l) (y l))) := by
    apply tendsto_finsetSum
    intro i _
    apply ((hx i).tendsto.mono_left nhdsWithin_le_nhds).mul
    apply tendsto_finsetSum
    intro j _
    exact tendsto_const_nhds.mul (hA i j).tendsto_slope
  have hquot (t : ℝ) (p : Convexity.StdSimplex ℝ I) (q : Convexity.StdSimplex ℝ J) :
      E (S t) p q = (E (A t) p q - E (A l) p q) / (t - l) := by
    simp [E, S, slope_def_field, div_eq_mul_inv, wsum, dotProduct, mul_sub,
      sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
  have hboth : ∀ᶠ t in F, min (low t) (high t) ≤ slope u l t ∧
      slope u l t ≤ max (low t) (high t) := by
    filter_upwards [hsaddle.filter_mono nhdsWithin_le_nhds] with t ht
    have h0 := hsaddle.self_of_nhds
    have hlower := sub_le_sub (ht.1 (x l)) (h0.2 (y t))
    have hupper := sub_le_sub (ht.2 (y l)) (h0.1 (x t))
    dsimp only [low, high]
    rw [hquot, hquot, slope_def_field]
    by_cases hsg : 0 ≤ t - l
    · exact ⟨(min_le_left _ _).trans (div_le_div_of_nonneg_right hlower hsg),
        (div_le_div_of_nonneg_right hupper hsg).trans (le_max_right _ _)⟩
    · have hneg := lt_of_not_ge hsg
      exact ⟨(min_le_right _ _).trans ((div_le_div_right_of_neg hneg).mpr hupper),
        ((div_le_div_right_of_neg hneg).mpr hlower).trans (le_max_left _ _)⟩
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply Filter.Tendsto.squeeze' (by simpa using hlow.min hhigh)
      (by simpa using hlow.max hhigh)
  · exact hboth.mono fun t h => h.1
  · exact hboth.mono fun t h => h.2

end MinimaxLoomis

namespace Math

/-- Along a frozen discounted transition, the derivative terms cancel at adjacent dates.
Here `u k` and `du k` are the expected value and its frozen derivative after `k` steps. -/
theorem discounted_derivative_telescope {l : ℝ} {u du : ℕ → ℝ}
    (hstep : ∀ k, u k - u (k + 1) = l * (du k - (1 - l) * du (k + 1)))
    (n : ℕ) :
    u 0 - u n = l * (du 0 - du n) + l ^ 2 * ∑ k ∈ Finset.range n, du (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [hstep n]

/-- A bounded differentiated continuation controls every prefix through time C / l. -/
theorem abs_discounted_derivative_drift_le {l C bound : ℝ} {u du : ℕ → ℝ}
    (hl : 0 ≤ l)
    (hstep : ∀ k, u k - u (k + 1) = l * (du k - (1 - l) * du (k + 1)))
    (hbound : ∀ k, |du k| ≤ bound) {n : ℕ} (htime : (n : ℝ) * l ≤ C) :
    |u 0 - u n| ≤ (2 + C) * l * bound := by
  rw [discounted_derivative_telescope hstep n]
  have h0 : 0 ≤ bound := (abs_nonneg _).trans (hbound 0)
  have hd : |du 0 - du n| ≤ 2 * bound :=
    (abs_sub _ _).trans (by linarith [hbound 0, hbound n])
  have hs : |∑ k ∈ Finset.range n, du (k + 1)| ≤ n * bound := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Finset.range n, bound := Finset.sum_le_sum fun k _ => hbound (k + 1)
      _ = _ := by simp
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ l * (2 * bound) + l ^ 2 * (n * bound) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hl, abs_of_nonneg (sq_nonneg l)]
      exact add_le_add (mul_le_mul_of_nonneg_left hd hl)
        (mul_le_mul_of_nonneg_left hs (sq_nonneg l))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right htime (mul_nonneg hl h0)]

end Math

namespace Math.Probability

/-- A finite expectation differentiates entrywise. -/
theorem hasDerivAt_expect_finite {S : Type*} [Fintype S]
    (p : PMF S) {V : ℝ → S → ℝ} {D : S → ℝ} {l : ℝ}
    (hV : ∀ z, HasDerivAt (fun t => V t z) (D z) l) :
    HasDerivAt (fun t => expect p (V t)) (expect p D) l := by
  simp only [expect_eq_sum]
  exact HasDerivAt.fun_sum fun z _ => (hV z).const_mul ((p z).toReal)

end Math.Probability

namespace MinimaxLoomis

variable {I J : Type*} [Fintype I] [Fintype J]

/-- A mixed matrix payoff is additive in the payoff matrix. -/
theorem E_matrices_add (A B : I → J → ℝ)
    (x : Convexity.StdSimplex ℝ I) (y : Convexity.StdSimplex ℝ J) :
    E (fun i j => A i j + B i j) x y = E A x y + E B x y := by
  simp [E, wsum, dotProduct, mul_add, Finset.sum_add_distrib]

/-- A mixed matrix payoff preserves differences of payoff matrices. -/
theorem E_matrices_sub (A B : I → J → ℝ)
    (x : Convexity.StdSimplex ℝ I) (y : Convexity.StdSimplex ℝ J) :
    E (fun i j => A i j - B i j) x y = E A x y - E B x y := by
  simp [E, wsum, dotProduct, mul_sub, Finset.sum_sub_distrib]

/-- A mixed matrix payoff preserves scalar multiples of the payoff matrix. -/
theorem E_matrix_const_mul (c : ℝ) (A : I → J → ℝ)
    (x : Convexity.StdSimplex ℝ I) (y : Convexity.StdSimplex ℝ J) :
    E (fun i j => c * A i j) x y = c * E A x y := by
  have hrow (i : I) : wsum y (fun j => c * A i j) = c * wsum y (A i) :=
    wsum_smul y c (A i)
  unfold E
  simp_rw [hrow]
  exact wsum_smul x c _

/-- Combining a local Bellman identity with its saddle derivative eliminates the stage reward. -/
theorem discounted_local_expected_drift
    (l u du : ℝ) (g PV PD : I → J → ℝ)
    (x : Convexity.StdSimplex ℝ I) (y : Convexity.StdSimplex ℝ J)
    (hval : u = E (fun i j => l * g i j + (1 - l) * PV i j) x y)
    (hder : du = E (fun i j => g i j - PV i j + (1 - l) * PD i j) x y) :
    u - E PV x y = l * (du - (1 - l) * E PD x y) := by
  rw [hval, hder, E_matrices_add, E_matrix_const_mul, E_matrix_const_mul,
    E_matrices_add, E_matrices_sub, E_matrix_const_mul]
  ring

end MinimaxLoomis

namespace Math.PMFIter

open Math.Probability

/-- The pointwise differentiated Bellman identity bounds the drift under every iterate of a
frozen physical kernel. -/
theorem abs_expect_iter_derivative_drift_le
    {S : Type*} [Fintype S] (κ : S → PMF S) (V D : S → ℝ)
    {l : ℝ} (hl : 0 ≤ l)
    (hstate : ∀ s, V s - expect (κ s) V = l * (D s - (1 - l) * expect (κ s) D))
    (s : S) (n : ℕ) :
    |V s - expect (iter κ n s) V| ≤ (2 + (n : ℝ) * l) * l * ‖D‖ := by
  have hrec (k : ℕ) :
      expect (iter κ k s) V - expect (iter κ (k + 1) s) V =
      l * (expect (iter κ k s) D - (1 - l) * expect (iter κ (k + 1) s) D) := by
    have h := congrArg (expect (iter κ k s)) (funext hstate)
    simpa only [expect_sub, expect_const_mul, expect_iter_succ] using h
  have hbd (k : ℕ) : |expect (iter κ k s) D| ≤ ‖D‖ := by
    apply abs_expect_le_of_abs_le
    intro z
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm D z
  have h := Math.abs_discounted_derivative_drift_le
    (u := fun k => expect (iter κ k s) V) (du := fun k => expect (iter κ k s) D)
    hl hrec hbd (n := n) (le_refl ((n : ℝ) * l))
  simpa only [iter_zero, expect_pure] using h

end Math.PMFIter
