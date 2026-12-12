import UniformEquilibrium.Quitting.Classification.LCP.SingletonDegreeCriterion
import UniformEquilibrium.Diagnostics.Quitting.FinFourAuxiliaryDiscountedLocalization
import UniformEquilibrium.Quitting.Stationary.ResponseInvariantQuotientNormalCompletion
import UniformEquilibrium.Quitting.Stationary.ResponseInvariantQuotientTotalDegree
import UniformEquilibrium.Quitting.Stationary.GuardedCrossedResponseRawResidual
import MathUE.Finset.BernoulliBounds
import MathUE.Topology.AmbientDegreeHomotopyNormalization

/-!
# Original four-player noUE forces full singleton R0 and degree one

The actual four-player residual supplies full R0. The generic finite-player
degree criterion then applies to that matrix under the same original-game
no-equilibrium hypothesis. A one-owner cylinder with outward joining guards
then forces an original uniform payoff by a relative degree calculation.
-/

noncomputable section

namespace GameTheory

open _root_.Math.LinearProgramming QuittingLCPClassification

/-- Original four-player noUE supplies full R0 and degree one for the original
singleton matrix, with no auxiliary no-equilibrium hypothesis. -/
theorem finFour_singleton_r0Degree_eq_one_of_no_uniformPayoff
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (hno : ¬ ∃ payoff : Payoff (Fin 4),
      (quittingGame reward).IsUniformEquilibriumPayoff none payoff) :
    ∃ hR0 : IsR0Matrix (quittingSingletonMatrix reward),
      r0Degree (quittingSingletonMatrix reward) hR0 = 1 := by
  have hR0 := finFour_isR0Matrix_quittingSingletonMatrix_of_no_uniformPayoff reward hno
  exact ⟨hR0, singleton_r0Degree_eq_one_of_no_uniformPayoff reward hR0 hno⟩

open Set _root_.Math _root_.Math.Topology _root_.Math.LinearProgramming
open QuittingLCPClassification ThreeCoreAmbientCarrierElimination

/-- A positive quitting displacement of one owner on the rival cap boundary, and
an incompatible rival response on its sure face, force an original signed uniform
payoff. Both tests evaluate the actual zero-discount response polynomial. -/
theorem exists_uniformEquilibriumPayoff_of_oneOwner_stationaryCylinder
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (owner : Fin 4) (radius : ℝ) (hpos : 0 < radius) (hlt : radius < 1)
    (hwall : ∀ x ∈ Icc (0 : Fin 4 → ℝ) 1,
      (∀ j ≠ owner, x j ≤ radius) → (∃ j ≠ owner, x j = radius) →
      0 < quittingDiscountedDisplacement reward 0 x owner)
    (hface : ∀ x ∈ Icc (0 : Fin 4 → ℝ) 1, x owner = 1 →
      (∀ j ≠ owner, x j ≤ radius) → ∃ j ≠ owner,
        0 < quittingDiscountedDisplacement reward 0 x j ∨
          (0 < x j ∧ quittingDiscountedDisplacement reward 0 x j < 0)) :
    ∃ payoff, (quittingGame reward).IsUniformEquilibriumPayoff none payoff := by
  by_contra hno
  obtain ⟨hR0, hdegree⟩ := finFour_singleton_r0Degree_eq_one_of_no_uniformPayoff reward hno
  have hmatrix : quittingResponseQuotientMatrix reward id id = quittingSingletonMatrix reward := by
    ext i j
    simp [quittingResponseQuotientMatrix, quittingSingletonBlockRowSum]
  have hR : IsR0Matrix (quittingResponseQuotientMatrix reward id id) := hmatrix ▸ hR0
  obtain ⟨rad, hrad, _, _, hi, hindex⟩ :=
    exists_globalQuotient_originIsolation_localDegree_eq_r0Degree reward id id (fun _ => rfl) hR
  have hone : r0Degree (quittingResponseQuotientMatrix reward id id) hR = 1 := by
    simpa only [hmatrix] using hdegree
  let B := quittingQuotientStationaryClippedMap reward id id
  have hB : Continuous B := continuous_quittingQuotientStationaryClippedMap reward id id
  have hphysical (x : Fin 4 → ℝ) : B x ∈ Icc (0 : Fin 4 → ℝ) 1 :=
    quittingQuotientStationaryClippedMap_mem_unitCube reward id id x
  have hf (x : Fin 4 → ℝ) (j : Fin 4) :
      B x j = min 1 (max 0 (x j + quittingDiscountedDisplacement reward 0 x j)) := rfl
  have honly (x : Fin 4 → ℝ) (hfixed : B x = x) : x = 0 := by
    by_contra hx
    have hinv : QuittingResponseInvariantOnUnitCube reward (id : Fin 4 → Fin 4) := by
      intro p hp i j hij
      exact congrArg _ hij
    obtain ⟨root, value, _, habs, _, hb, hnash, _⟩ :=
      exists_original_stationaryBellmanRoot_of_nonzero_quotientFixedPoint
        reward id id (fun _ => rfl) hinv x hx hfixed
    have hcore := normalCore_eq_univ_of_fourPlayer_not_exists_uniformEquilibriumPayoff
      reward (by norm_num) hno
    exact hno (exists_uniformEquilibriumPayoff_of_stationaryBellmanRoot_of_normality
      reward root value habs hb hnash (all_punishmentNormal_of_normalCore_eq_univ reward hcore))
  let upper : Fin 4 → ℝ := fun i => if i = owner then 3 / 2 else radius
  let region : Set (Fin 4 → ℝ) := {x | ∀ i, -1 < x i ∧ x i < upper i}
  have hopen : IsOpen region := by
    change IsOpen {x : Fin 4 → ℝ | ∀ i, x ∈ (fun y : Fin 4 → ℝ => y i) ⁻¹' Ioo (-1) (upper i)}
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
  have hsub : region ⊆ Icc (fun _ => -1) upper :=
    fun _ hx => ⟨fun i => (hx i).1.le, fun i => (hx i).2.le⟩
  have hcl := closure_minimal hsub isClosed_Icc
  have hbounded : Bornology.IsBounded region := isCompact_Icc.isBounded.subset hsub
  have hzero : (0 : Fin 4 → ℝ) ∈ region := by
    intro i
    simp only [Pi.zero_apply, upper]
    split_ifs <;> constructor <;> linarith
  let H (p : ℝ × (Fin 4 → ℝ)) : Fin 4 → ℝ := fun i =>
    if i = owner then (1 - p.1) * B p.2 i + p.1 else B p.2 i
  have hH : Continuous H := by
    apply continuous_pi
    intro i
    by_cases heq : i = owner <;> simp [H, heq] <;> fun_prop
  let F (p : ℝ × (Fin 4 → ℝ)) := p.2 - H p
  have hF : Continuous F := continuous_snd.sub hH
  have hfixedInfo (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Fin 4 → ℝ)
      (hx : x ∈ closure region) (heq : F (t, x) = 0) :
      x ∈ Icc (0 : Fin 4 → ℝ) 1 ∧ (∀ j ≠ owner, x j ≤ radius) ∧ x owner < 1 := by
    have he : x = H (t, x) := sub_eq_zero.mp heq
    have hr (j : Fin 4) (hj : j ≠ owner) : x j = B x j := by
      simpa only [H, ite_eq_right hj] using congrFun he j
    have ho : x owner = (1 - t) * B x owner + t := by
      simpa only [H, ite_eq_left rfl] using congrFun he owner
    have hc : x ∈ Icc (0 : Fin 4 → ℝ) 1 := by
      constructor
      · intro j
        by_cases hj : j = owner
        · subst j
          rw [ho]
          exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ((hphysical x).1 owner)) ht.1
        · rw [hr j hj]
          exact (hphysical x).1 j
      · intro j
        by_cases hj : j = owner
        · subst j
          have hb : B x owner ≤ 1 := (hphysical x).2 owner
          change x owner ≤ 1
          nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hb)]
        · rw [hr j hj]
          exact (hphysical x).2 j
    have hcap (j : Fin 4) (hj : j ≠ owner) : x j ≤ radius := by
      simpa [upper, hj] using (hcl hx).2 j
    refine ⟨hc, hcap, lt_of_le_of_ne (hc.2 owner) ?_⟩
    intro hs
    obtain ⟨j, hj, hbad⟩ := hface x hc hs hcap
    have hEq := hr j hj
    rw [hf] at hEq
    have hsmall := (hcap j hj).trans_lt hlt
    rcases hbad with hquit | ⟨hjpos, hwait⟩
    · exact (ne_of_lt (lt_min hsmall
        ((lt_add_of_pos_right _ hquit).trans_le (le_max_right _ _)))) hEq
    · have hstrict : max 0 (x j + quittingDiscountedDisplacement reward 0 x j) < x j :=
        max_lt hjpos (add_lt_of_neg_right _ hwait)
      exact (ne_of_lt ((min_le_right _ _).trans_lt hstrict)) hEq.symm
  have hboundary (t : Icc (0 : ℝ) 1) (x : Fin 4 → ℝ) (hx : x ∈ frontier region) :
      F (t, x) ≠ 0 := by
    intro heq
    obtain ⟨hc, hcap, howner⟩ := hfixedInfo t t.property x (frontier_subset_closure hx) heq
    have hnot : x ∉ region := by
      simpa only [frontier, mem_sdiff, hopen.interior_eq] using hx.2
    have hex : ∃ j ≠ owner, x j = radius := by
      by_contra! haway
      apply hnot
      intro j
      have hj0 : 0 ≤ x j := hc.1 j
      refine ⟨by linarith, ?_⟩
      by_cases hj : j = owner
      · subst j
        simp only [upper, ite_eq_left rfl]
        linarith
      · simpa only [upper, ite_eq_right hj] using lt_of_le_of_ne (hcap j hj) (haway j hj)
    have hquit := hwall x hc hcap hex
    have hlarge : x owner < B x owner := by
      rw [hf]
      exact lt_min howner ((lt_add_of_pos_right _ hquit).trans_le (le_max_right _ _))
    have he : x = H (t, x) := sub_eq_zero.mp heq
    have ho : x owner = (1 - (t : ℝ)) * B x owner + t := by
      simpa only [H, ite_eq_left rfl] using congrFun he owner
    have hb : B x owner ≤ 1 := (hphysical x).2 owner
    nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr hb)]
  have hdeg := ambientDegree_homotopy F region 0 hopen hbounded hF.continuousOn hboundary
  have hempty (x : Fin 4 → ℝ) (hx : x ∈ region) : F (1, x) ≠ 0 := by
    intro heq
    have hlt' := (hfixedInfo 1 (by constructor <;> norm_num) x (subset_closure hx) heq).2.2
    have he : x = H (1, x) := sub_eq_zero.mp heq
    have ho : x owner = 1 := by simpa [H] using congrFun he owner
    linarith
  have hend := ambientDegree_eq_zero_of_forall_ne (fun x => F (1, x)) region 0 hopen hbounded
    ((hF.comp (continuous_const.prodMk continuous_id)).continuousOn)
    (hboundary 1) hempty
  have hstart : (fun x => F (0, x)) = quittingQuotientFixedPointField reward id id := by
    funext x i
    by_cases hi : i = owner <;> simp [F, H, hi, B, quittingQuotientFixedPointField]
  have hcF : Continuous (quittingQuotientFixedPointField reward id id) :=
    continuous_id.sub hB
  have hfF (x : Fin 4 → ℝ) (hx : x ∈ frontier region) :
      quittingQuotientFixedPointField reward id id x ≠ 0 := by
    rw [← hstart]
    exact hboundary 0 x hx
  have hbox (x : Fin 4 → ℝ) (hx : x ∈ closure region) (i : Fin 4) :
      (-2 : ℝ) < x i ∧ x i < 2 := by
    have hl : -1 ≤ x i := (hcl hx).1 i
    have hu := (hcl hx).2 i
    change x i ≤ (if i = owner then 3 / 2 else radius) at hu
    split_ifs at hu <;> constructor <;> linarith
  have hbridge := ambientDegree_eq_of_extension _ region 0 hopen hbounded hcF.continuousOn hfF
    (fun _ => -2) (fun _ => 2) (by intro; norm_num) hbox _ hcF.continuousOn (fun _ _ => rfl)
  let actual := quittingQuotientGlobalProblem reward id id
  have hiso : actual.IsIsolating (quittingQuotientGlobalChart ⁻¹' region) := by
    have hh := isIsolating_ambientExtension _ region 0 hopen hfF
      (fun _ => -2) (fun _ => 2) (by intro; norm_num) hbox _ hcF.continuousOn
      (fun _ _ => rfl)
    simpa only [sub_zero, actual, quittingQuotientGlobalProblem, quittingQuotientGlobalChart]
      using hh
  have hbig : actual.localDegree (quittingQuotientGlobalChart ⁻¹' region) hiso = 0 := by
    have hh := hdeg.trans hend
    have hs {f g : (Fin 4 → ℝ) → Fin 4 → ℝ} (e : f = g) (cf cg bf bg) :
        ambientDegree f region 0 hopen hbounded cf bf =
          ambientDegree g region 0 hopen hbounded cg bg := by subst g; rfl
    have hh := (hs hstart _ hcF.continuousOn _ hfF).symm.trans hh
    simpa only [sub_zero, actual, quittingQuotientGlobalProblem, quittingQuotientGlobalChart]
      using hbridge.symm.trans hh
  have hsame : actual.solutionsIn (quittingQuotientGlobalChart ⁻¹' region) =
      actual.solutionsIn (quittingQuotientGlobalChart ⁻¹' Metric.ball 0 rad) := by
    ext p
    constructor <;> rintro ⟨hsol, _⟩
    all_goals
      have hp := (quittingQuotientGlobalProblem_isSolution_iff_fixedPoint reward id id p).mp hsol
      have hz := honly _ hp
      refine ⟨hsol, ?_⟩
    · change quittingQuotientGlobalChart p ∈ Metric.ball 0 rad
      rw [hz]
      exact Metric.mem_ball_self hrad
    · change quittingQuotientGlobalChart p ∈ region
      rwa [hz]
  have heq := actual.localDegree_eq_of_solutionsIn_eq _ _ hiso hi hsame
  linarith [heq.trans hindex]

/-- A rival with strict raw gains on the four coalitions containing the sure owner
supplies the entire sure face from the original payoff table. -/
theorem exists_uniformEquilibriumPayoff_of_oneOwner_rawJoiningCap
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (owner rival : Fin 4) (hne : owner ≠ rival)
    (radius : ℝ) (hpos : 0 < radius) (hlt : radius < 1)
    (hwall : ∀ x ∈ Icc (0 : Fin 4 → ℝ) 1,
      (∀ j ≠ owner, x j ≤ radius) → (∃ j ≠ owner, x j = radius) →
      0 < quittingDiscountedDisplacement reward 0 x owner)
    (hjoining : ∀ outsider ⊆ quittingCrossedRawOutsiders rival owner,
      weightOfReward reward (insert owner outsider) rival <
        weightOfReward reward (insert rival (insert owner outsider)) rival) :
    ∃ payoff, (quittingGame reward).IsUniformEquilibriumPayoff none payoff := by
  apply exists_uniformEquilibriumPayoff_of_oneOwner_stationaryCylinder
    reward owner radius hpos hlt hwall
  intro x hx hs _
  refine ⟨rival, hne.symm, Or.inl ?_⟩
  rw [quittingCrossed_displacement_partner_one_eq_sum_joining reward x rival owner hne hs]
  let carrier := quittingCrossedRawOutsiders rival owner
  let w := _root_.Math.Finset.bernoulliWeight x carrier
  have hw (s : Finset (Fin 4)) (hs : s ∈ carrier.powerset) : 0 ≤ w s :=
    _root_.Math.Finset.bernoulliWeight_nonneg_of_bounds x carrier s
      (Finset.mem_powerset.mp hs) (fun i _ => ⟨hx.1 i, hx.2 i⟩)
  have hex : ∃ s ∈ carrier.powerset, 0 < w s := by
    by_contra! hn
    have hz := Finset.sum_eq_zero (fun s hs => le_antisymm (hn s hs) (hw s hs))
    have hsum := _root_.Math.Finset.sum_bernoulliWeight x carrier
    change ∑ s ∈ carrier.powerset, w s = 1 at hsum
    linarith
  obtain ⟨s, hs', hws⟩ := hex
  apply Finset.sum_pos'
  · intro t ht
    exact mul_nonneg (hw t ht) (sub_nonneg.mpr (hjoining t (Finset.mem_powerset.mp ht)).le)
  · exact ⟨s, hs', mul_pos hws (sub_pos.mpr (hjoining s (Finset.mem_powerset.mp hs')))⟩

open _root_.Math.Finset

/-- Finite shell test. A singleton reaching the radius supplies a lower bound on its
pure-quit gain over a common upper passive receipt. Each possible loss is charged
at the maximum mass allowed by the radius. -/
theorem quittingDisplacement_pos_of_singletonShellBudget
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (owner hit : Fin 4) (hne : hit ≠ owner) (radius ceiling : ℝ)
    (hpos : 0 < radius) (hlt : radius < 1)
    (hpass : ∀ s ∈ (Finset.univ.erase owner).powerset.erase ∅,
      weightOfReward reward s owner ≤ ceiling)
    (hbudget :
      (∑ s ∈ (Finset.univ.erase owner).powerset,
        radius ^ s.card * max (ceiling - weightOfReward reward (insert owner s) owner) 0) <
      radius * (1 - radius) ^ ((Finset.univ.erase owner) \ {hit}).card *
        max (weightOfReward reward (insert owner {hit}) owner - ceiling) 0)
    (x : Fin 4 → ℝ) (hx : x ∈ Icc 0 1)
    (hcap : ∀ j ≠ owner, x j ≤ radius) (hhit : x hit = radius) :
    0 < quittingDiscountedDisplacement reward 0 x owner := by
  let A := Finset.univ.erase owner
  let w := bernoulliWeight x A
  let v (s : Finset (Fin 4)) := weightOfReward reward (insert owner s) owner - ceiling
  have hmem : hit ∈ A := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  have hs : {hit} ∈ A.powerset := Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hmem)
  have hw (s : Finset (Fin 4)) (hs : s ∈ A.powerset) : 0 ≤ w s :=
    bernoulliWeight_nonneg_of_bounds x A s (Finset.mem_powerset.mp hs)
      (fun i _ => ⟨hx.1 i, hx.2 i⟩)
  have hu (s : Finset (Fin 4)) (hs : s ∈ A.powerset) : w s ≤ radius ^ s.card := by
    have hp : (∏ i ∈ s, x i) ≤ ∏ _i ∈ s, radius :=
      Finset.prod_le_prod₀ (fun i _ => hx.1 i) (fun i hi =>
        hcap i (Finset.ne_of_mem_erase ((Finset.mem_powerset.mp hs) hi)))
    have hc : (∏ i ∈ A \ s, (1 - x i)) ≤ ∏ _i ∈ A \ s, (1 : ℝ) :=
      Finset.prod_le_prod₀ (fun i _ => sub_nonneg.mpr (hx.2 i))
        (fun i _ => sub_le_self _ (hx.1 i))
    exact (mul_le_mul hp hc (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hx.2 i))
      (Finset.prod_nonneg fun _ _ => hpos.le)) |>.trans_eq (by simp)
  have hl : radius * (1 - radius) ^ (A \ {hit}).card ≤ w {hit} := by
    have hp : (∏ _i ∈ A \ {hit}, (1 - radius)) ≤ ∏ i ∈ A \ {hit}, (1 - x i) :=
      Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr hlt.le) (fun i hi =>
        sub_le_sub_left (hcap i (Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hi).1)) _)
    simpa [w, bernoulliWeight, hhit] using mul_le_mul_of_nonneg_left hp hpos.le
  have hm := Finset.single_le_sum
    (f := fun s => w s * max (v s) 0)
    (fun s hs => mul_nonneg (hw s hs) (le_max_right _ _)) hs
  have hgain := (mul_le_mul_of_nonneg_right hl (le_max_right (v {hit}) 0)).trans hm
  have hloss : (∑ s ∈ A.powerset, w s * max (-v s) 0) ≤
      ∑ s ∈ A.powerset, radius ^ s.card * max (-v s) 0 :=
    Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_right (hu s hs) (le_max_right _ _)
  change (∑ s ∈ A.powerset, radius ^ s.card *
    max (ceiling - weightOfReward reward (insert owner s) owner) 0) < _ at hbudget
  have hb : (∑ s ∈ A.powerset, radius ^ s.card * max (-v s) 0) <
      radius * (1 - radius) ^ (A \ {hit}).card * max (v {hit}) 0 := by
    simpa [v, neg_sub] using hbudget
  have hnet := hloss.trans_lt (hb.trans_le hgain)
  have hdiff : 0 < ∑ s ∈ A.powerset, w s * v s := by
    have ht (s : Finset (Fin 4)) :
        w s * v s = w s * max (v s) 0 - w s * max (-v s) 0 := by
      by_cases hh : 0 ≤ v s
      · rw [max_eq_left hh, max_eq_right (neg_nonpos.mpr hh)]; ring
      · rw [max_eq_right (le_of_not_ge hh), max_eq_left (neg_nonneg.mpr (le_of_not_ge hh))]
        ring
    simp_rw [ht, Finset.sum_sub_distrib]
    exact sub_pos.mpr hnet
  have hsig : ceiling < sigmaValue (weightOfReward reward) x owner := by
    change 0 < ∑ s ∈ A.powerset, w s *
      (weightOfReward reward (insert owner s) owner - ceiling) at hdiff
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hdiff
    rw [← Finset.sum_mul] at hdiff
    have hwone : ∑ s ∈ A.powerset, w s = 1 := sum_bernoulliWeight x A
    rw [hwone, one_mul] at hdiff
    exact sub_pos.mp hdiff
  have hmass : 0 < 1 - continueMassExcl x owner := by
    change 0 < 1 - ∏ i ∈ A, (1 - x i)
    rw [← sum_bernoulliWeight_erase_empty x A]
    apply Finset.sum_pos'
    · exact fun s hs => hw s (Finset.mem_of_mem_erase hs)
    · exact ⟨{hit}, Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty _, hs⟩,
        (mul_pos hpos (pow_pos (sub_pos.mpr hlt) _)).trans_le hl⟩
  have hwait : excludedValue (weightOfReward reward) x owner ≤
      (1 - continueMassExcl x owner) * ceiling := by
    change (∑ s ∈ A.powerset.erase ∅, w s * weightOfReward reward s owner) ≤
      (1 - ∏ i ∈ A, (1 - x i)) * ceiling
    rw [← sum_bernoulliWeight_erase_empty, Finset.sum_mul]
    exact Finset.sum_le_sum fun s hs =>
      mul_le_mul_of_nonneg_left (hpass s hs) (hw s (Finset.mem_of_mem_erase hs))
  unfold quittingDiscountedDisplacement
  simp only [sub_zero, one_mul]
  exact sub_pos.mpr (hwait.trans_lt (mul_lt_mul_of_pos_left hsig hmass))

/-- An original signed uniform payoff from three finite shell budgets and four
strict rival joining comparisons. Every comparison uses the original rewards. -/
theorem exists_uniformEquilibriumPayoff_of_oneOwner_finiteShellAndCap
    (reward : {S : Finset (Fin 4) // S.Nonempty} → Payoff (Fin 4))
    (owner rival : Fin 4) (hne : owner ≠ rival) (radius ceiling : ℝ)
    (hpos : 0 < radius) (hlt : radius < 1)
    (hpass : ∀ s ∈ (Finset.univ.erase owner).powerset.erase ∅,
      weightOfReward reward s owner ≤ ceiling)
    (hbudget : ∀ hit ≠ owner,
      (∑ s ∈ (Finset.univ.erase owner).powerset,
        radius ^ s.card * max (ceiling - weightOfReward reward (insert owner s) owner) 0) <
      radius * (1 - radius) ^ ((Finset.univ.erase owner) \ {hit}).card *
        max (weightOfReward reward (insert owner {hit}) owner - ceiling) 0)
    (hjoining : ∀ outsider ⊆ quittingCrossedRawOutsiders rival owner,
      weightOfReward reward (insert owner outsider) rival <
        weightOfReward reward (insert rival (insert owner outsider)) rival) :
    ∃ payoff, (quittingGame reward).IsUniformEquilibriumPayoff none payoff := by
  apply exists_uniformEquilibriumPayoff_of_oneOwner_rawJoiningCap
    reward owner rival hne radius hpos hlt _ hjoining
  rintro x hx hcap ⟨hit, hne', hhit⟩
  exact quittingDisplacement_pos_of_singletonShellBudget reward owner hit hne'
    radius ceiling hpos hlt hpass (hbudget hit hne') x hx hcap hhit

end GameTheory
