import MathUE.Topology.AmbientDegreeHomotopyNormalization
import MathUE.LinearProgramming.R0Degree

/-!
# Intrinsic ambient comparison for the existing R0 integer

The packet uses the literal coordinatewise minimum map
`lcpMinMap matrix offset`. For R0 matrices its homogeneous field has only
the origin as a zero. The existing R0 integer therefore computes the new
intrinsic operation on every open bounded neighborhood of the origin.

The proof uses the actual enclosing scalar chart, source-owned isolation,
same-problem excision, and the existing positive-homogeneous radius comparison.
It does not redefine R0 degree or infer the full Brouwer-degree properties
from this comparison. No finite or regular root hypothesis is imposed.
-/

noncomputable section

namespace Math.LinearProgramming

open Set Math.Topology

variable {n : ℕ}

/-- R0 identifies the literal homogeneous minimum-map zero fiber. -/
theorem lcpMinMap_zero_eq_zero_iff_of_isR0Matrix
    (matrix : Matrix (Fin n) (Fin n) ℝ) (hR0 : IsR0Matrix matrix) (point : Fin n → ℝ) :
    lcpMinMap matrix 0 point = 0 ↔ point = 0 := by
  constructor
  · intro hzero
    exact funext (hR0 point ((lcpMinMap_eq_zero_iff matrix 0 point).mp hzero))
  · rintro rfl
    exact (lcpMinMap_eq_zero_iff matrix 0 0).mpr
      (isStandardLCPSolution_zero matrix (fun _ => le_rfl))

/-- Openness and origin membership derive the source frontier condition. -/
theorem lcpMinMap_zero_ne_zero_on_frontier_of_isR0Matrix
    (matrix : Matrix (Fin n) (Fin n) ℝ) (hR0 : IsR0Matrix matrix)
    (region : Set (Fin n → ℝ)) (hopen : IsOpen region) (horigin : 0 ∈ region) :
    ∀ point ∈ frontier region, lcpMinMap matrix 0 point ≠ 0 := by
  intro point hfrontier hzero
  have hequal := (lcpMinMap_zero_eq_zero_iff_of_isR0Matrix matrix hR0 point).mp hzero
  subst point
  exact hfrontier.2 (by simpa only [hopen.interior_eq] using horigin)

private theorem central_of_scalarChart_zero
    (radius : ℝ) (hradius : 0 < radius) (point : UnitCube (Fin n))
    (hzero : rectangularCubePoint (fun _ => -radius) (fun _ => radius) point = 0) :
    point ∈ diagonalCentralRegion n := by
  intro who
  have hcoordinate := congrFun hzero who
  dsimp [rectangularCubePoint, rectangularPoint] at hcoordinate
  constructor <;> nlinarith

/-- The existing R0 integer equals the intrinsic operation for the same literal
minimum field on any open bounded neighborhood of its unique zero. -/
theorem ambientDegree_lcpMinMap_zero_eq_r0Degree
    (matrix : Matrix (Fin n) (Fin n) ℝ) (hR0 : IsR0Matrix matrix)
    (region : Set (Fin n → ℝ)) (hopen : IsOpen region)
    (hbounded : Bornology.IsBounded region) (horigin : 0 ∈ region) :
    ambientDegree (lcpMinMap matrix 0) region 0 hopen hbounded
        (continuous_lcpMinMap matrix 0).continuousOn
        (lcpMinMap_zero_ne_zero_on_frontier_of_isR0Matrix matrix hR0 region hopen horigin) =
      r0Degree matrix hR0 := by
  obtain ⟨radius, hradius, hball⟩ := hbounded.closure.subset_ball_lt (0 : ℝ) (0 : Fin n → ℝ)
  have hwidth : ∀ _ : Fin n, -radius < radius := by
    intro _
    linarith
  have hclosure : closure region ⊆
      {point : Fin n → ℝ | ∀ who, -radius < point who ∧ point who < radius} := by
    intro point hpoint who
    have hnorm : ‖point‖ < radius := by
      simpa only [Metric.mem_ball, dist_zero_right] using hball hpoint
    have hcoordinate := (norm_le_pi_norm point who).trans_lt hnorm
    rw [Real.norm_eq_abs] at hcoordinate
    exact abs_lt.mp hcoordinate
  let lower := fun _ : Fin n => -radius
  let upper := fun _ : Fin n => radius
  let chart := rectangularCubePoint lower upper
  let problem := BoxComplementarityProblem.ofAmbientMap lower upper hwidth
    (lcpMinMap matrix 0) (continuous_lcpMinMap matrix 0).continuousOn
  let cubeRegion := chart ⁻¹' region
  have hzeroFree := lcpMinMap_zero_ne_zero_on_frontier_of_isR0Matrix
    matrix hR0 region hopen horigin
  have hisolating : problem.IsIsolating cubeRegion :=
    BoxComplementarityProblem.isIsolating_ofAmbientMap_preimage_of_closure_subset
      lower upper hwidth (lcpMinMap matrix 0) (continuous_lcpMinMap matrix 0).continuousOn
      region hopen hclosure hzeroFree
  have hcomputed := ambientDegree_eq_of_extension (lcpMinMap matrix 0) region 0
    hopen hbounded (continuous_lcpMinMap matrix 0).continuousOn hzeroFree
    lower upper hwidth hclosure (lcpMinMap matrix 0)
    (continuous_lcpMinMap matrix 0).continuousOn (fun _ _ => rfl)
  have hactualDegree :
      ambientDegree (lcpMinMap matrix 0) region 0 hopen hbounded
        (continuous_lcpMinMap matrix 0).continuousOn hzeroFree =
      problem.localDegree cubeRegion hisolating := by
    simpa only [sub_zero] using hcomputed
  have hproblem : problem = lcpMinBoxProblem matrix 0 0 radius hradius := by
    apply BoxComplementarityProblem.ext
    funext point who
    simp only [problem, lower, upper, lcpMinBoxProblem,
      BoxComplementarityProblem.ofAmbientMap, Pi.zero_apply, zero_sub, zero_add]
  have hcentral : problem.IsIsolating (diagonalCentralRegion n) := by
    rw [hproblem]
    exact isIsolating_lcpMinBoxProblem_zero_of_isR0Matrix matrix hR0 radius hradius
  have hselected : problem.solutionsIn cubeRegion =
      problem.solutionsIn (diagonalCentralRegion n) := by
    ext point
    change (problem.IsSolution point ∧ chart point ∈ region) ↔
      (problem.IsSolution point ∧ point ∈ diagonalCentralRegion n)
    constructor
    · intro hpoint
      have hzero := (BoxComplementarityProblem.isSolution_ofAmbientMap_iff_of_imageInterior
        lower upper hwidth (lcpMinMap matrix 0) (continuous_lcpMinMap matrix 0).continuousOn
        point (hclosure (subset_closure hpoint.2))).mp hpoint.1
      have hsource := (lcpMinMap_zero_eq_zero_iff_of_isR0Matrix matrix hR0 (chart point)).mp hzero
      exact ⟨hpoint.1, central_of_scalarChart_zero radius hradius point hsource⟩
    · intro hpoint
      have hinterior (who : Fin n) : 0 < (point who : ℝ) ∧ (point who : ℝ) < 1 := by
        have h := hpoint.2 who
        constructor <;> linarith
      have hzero := (BoxComplementarityProblem.isSolution_ofAmbientMap_iff_of_coordinateInterior
        lower upper hwidth (lcpMinMap matrix 0) (continuous_lcpMinMap matrix 0).continuousOn
        point hinterior).mp hpoint.1
      have hsource := (lcpMinMap_zero_eq_zero_iff_of_isR0Matrix matrix hR0 (chart point)).mp hzero
      exact ⟨hpoint.1, hsource.symm ▸ horigin⟩
  have hexcision := problem.localDegree_eq_of_solutionsIn_eq
    cubeRegion (diagonalCentralRegion n) hisolating hcentral hselected
  have hr0 : problem.localDegree (diagonalCentralRegion n) hcentral = r0Degree matrix hR0 := by
    simpa only [hproblem] using
      localDegree_lcpMinBoxProblem_zero_eq_r0Degree matrix hR0 radius hradius
  exact hactualDegree.trans (hexcision.trans hr0)

/-- The old literal normalized signed count computes the intrinsic homogeneous
minimum-map degree on every sufficiently fine grid of the canonical chart. -/
theorem eventually_normalizedLocalSignedCount_eq_ambientDegree_lcpMinMap_zero
    (matrix : Matrix (Fin n) (Fin n) ℝ) (hR0 : IsR0Matrix matrix)
    (region : Set (Fin n → ℝ)) (hopen : IsOpen region)
    (hbounded : Bornology.IsBounded region) (horigin : 0 ∈ region) :
    ∃ threshold, ∀ p, threshold ≤ p → ∀ hp : 0 < p,
      (-1 : ℤ) ^ n *
        boxComplementarityLocalSignedCount (lcpMinBoxProblem matrix 0 0 2 (by norm_num))
          p hp (diagonalCentralRegion n) =
      ambientDegree (lcpMinMap matrix 0) region 0 hopen hbounded
        (continuous_lcpMinMap matrix 0).continuousOn
        (lcpMinMap_zero_ne_zero_on_frontier_of_isR0Matrix matrix hR0 region hopen horigin) := by
  rw [ambientDegree_lcpMinMap_zero_eq_r0Degree matrix hR0 region hopen hbounded horigin]
  let problem := lcpMinBoxProblem matrix 0 0 2 (by norm_num)
  exact problem.eventually_normalizedLocalSignedCount_eq_localDegree (diagonalCentralRegion n)
      (isIsolating_lcpMinBoxProblem_zero_of_isR0Matrix matrix hR0 2 (by norm_num))

/-- Multiply each homogeneous residual by the sum of the other coordinates
before taking its coordinatewise minimum with the point. -/
def otherCoordinateSumMinMap (matrix : Matrix (Fin n) (Fin n) ℝ)
    (point : Fin n → ℝ) (i : Fin n) : ℝ :=
  min (point i) ((∑ j ∈ Finset.univ.erase i, point j) * lcpResidual matrix 0 point i)

private def otherCoordinateSumHomotopy (matrix : Matrix (Fin n) (Fin n) ℝ)
    (data : ℝ × (Fin n → ℝ)) (i : Fin n) : ℝ :=
  min (data.2 i) (((1 - data.1) * (∑ j ∈ Finset.univ.erase i, data.2 j) + data.1) *
    lcpResidual matrix 0 data.2 i)

private theorem continuous_otherCoordinateSumHomotopy (matrix : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (otherCoordinateSumHomotopy matrix) := by
  apply continuous_pi
  intro i
  unfold otherCoordinateSumHomotopy
  exact ((continuous_apply i).comp continuous_snd).min
    (((continuous_const.sub continuous_fst).mul
      (continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_snd)
      |>.add continuous_fst).mul
      (((continuous_apply i).comp (continuous_lcpResidual matrix 0)).comp continuous_snd))

private theorem otherCoordinateSumHomotopy_zero
    (matrix : Matrix (Fin n) (Fin n) ℝ) (hdiag : ∀ i, matrix i i = 0)
    (hR0 : IsR0Matrix matrix) (time : Icc (0 : ℝ) 1) (point : Fin n → ℝ)
    (hzero : otherCoordinateSumHomotopy matrix (time, point) = 0) : point = 0 := by
  have hmin (i : Fin n) := congrFun hzero i
  simp only [otherCoordinateSumHomotopy, Pi.zero_apply] at hmin
  have hnonneg (i : Fin n) : 0 ≤ point i := (le_min_iff.mp (hmin i).ge).1
  apply (lcpMinMap_zero_eq_zero_iff_of_isR0Matrix matrix hR0 point).mp
  funext i
  change min (point i) (lcpResidual matrix 0 point i) = 0
  let total := ∑ j ∈ Finset.univ.erase i, point j
  have htotal : 0 ≤ total := Finset.sum_nonneg (fun j _ => hnonneg j)
  by_cases hvanish : total = 0
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg j)).mp hvanish
    have hres : lcpResidual matrix 0 point i = 0 := by
      simp only [lcpResidual, Pi.zero_apply, zero_add]
      apply Finset.sum_eq_zero
      intro j _
      by_cases heq : j = i
      · simp [heq, hdiag]
      · simp [hz j (Finset.mem_erase.mpr ⟨heq, Finset.mem_univ _⟩)]
    simp [hres, hnonneg i]
  · have hstrict : 0 < total := lt_of_le_of_ne htotal (Ne.symm hvanish)
    have hmul : 0 < (1 - (time : ℝ)) * total + time := by
      by_cases ht : (time : ℝ) = 0
      · simpa [ht] using hstrict
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr time.2.2) htotal)
          (lt_of_le_of_ne time.2.1 (Ne.symm ht))
    have hi : min (point i) (((1 - (time : ℝ)) * total + time) *
        lcpResidual matrix 0 point i) = 0 := hmin i
    have hr := nonneg_of_mul_nonneg_right (le_min_iff.mp hi.ge).2 hmul
    by_cases hp : point i = 0
    · simp [hp, hr]
    · rcases min_choice (point i)
          (((1 - (time : ℝ)) * total + time) * lcpResidual matrix 0 point i) with hl | hr'
      · exact (hp (hl.symm.trans hi)).elim
      · have hv := (mul_eq_zero.mp (hr'.symm.trans hi)).resolve_left hmul.ne'
        simp [hv, hnonneg i]


private theorem otherCoordinateSumHomotopy_at_zero (matrix : Matrix (Fin n) (Fin n) ℝ) :
    (fun point => otherCoordinateSumHomotopy matrix (0, point)) =
      otherCoordinateSumMinMap matrix := by
  funext point i
  simp [otherCoordinateSumHomotopy, otherCoordinateSumMinMap]

private theorem otherCoordinateSumHomotopy_at_one (matrix : Matrix (Fin n) (Fin n) ℝ) :
    (fun point => otherCoordinateSumHomotopy matrix (1, point)) = lcpMinMap matrix 0 := by
  funext point i
  simp [otherCoordinateSumHomotopy, lcpMinMap]

theorem continuous_otherCoordinateSumMinMap (matrix : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (otherCoordinateSumMinMap matrix) := by
  rw [← otherCoordinateSumHomotopy_at_zero]
  exact (continuous_otherCoordinateSumHomotopy matrix).comp
    (continuous_const.prodMk continuous_id)

private theorem otherCoordinateSumHomotopy_frontier
    (matrix : Matrix (Fin n) (Fin n) ℝ) (hdiag : ∀ i, matrix i i = 0)
    (hR0 : IsR0Matrix matrix) (region : Set (Fin n → ℝ)) (hopen : IsOpen region)
    (horigin : 0 ∈ region) (time : Icc (0 : ℝ) 1) (point : Fin n → ℝ)
    (hpoint : point ∈ frontier region) : otherCoordinateSumHomotopy matrix (time, point) ≠ 0 := by
  intro heq
  have hz := otherCoordinateSumHomotopy_zero matrix hdiag hR0 time point heq
  subst point
  exact hpoint.2 (by simpa only [hopen.interior_eq] using horigin)

theorem otherCoordinateSumMinMap_ne_zero_on_frontier_of_isR0Matrix
    (matrix : Matrix (Fin n) (Fin n) ℝ) (hdiag : ∀ i, matrix i i = 0)
    (hR0 : IsR0Matrix matrix) (region : Set (Fin n → ℝ)) (hopen : IsOpen region)
    (horigin : 0 ∈ region) (point : Fin n → ℝ) (hpoint : point ∈ frontier region) :
    otherCoordinateSumMinMap matrix point ≠ 0 := by
  rw [← otherCoordinateSumHomotopy_at_zero]
  exact otherCoordinateSumHomotopy_frontier matrix hdiag hR0 region hopen horigin 0 point hpoint

/-- The extra coordinate-sum factor preserves the ambient degree of a hollow
R0 matrix on every bounded open neighborhood of the origin. -/
theorem ambientDegree_otherCoordinateSumMinMap_eq_r0Degree
    (matrix : Matrix (Fin n) (Fin n) ℝ) (hdiag : ∀ i, matrix i i = 0)
    (hR0 : IsR0Matrix matrix) (region : Set (Fin n → ℝ)) (hopen : IsOpen region)
    (hbounded : Bornology.IsBounded region) (horigin : 0 ∈ region) :
    ambientDegree (otherCoordinateSumMinMap matrix) region 0 hopen hbounded
      (continuous_otherCoordinateSumMinMap matrix).continuousOn
      (otherCoordinateSumMinMap_ne_zero_on_frontier_of_isR0Matrix
        matrix hdiag hR0 region hopen horigin) = r0Degree matrix hR0 := by
  have hdegree := ambientDegree_homotopy (otherCoordinateSumHomotopy matrix) region 0
    hopen hbounded (continuous_otherCoordinateSumHomotopy matrix).continuousOn
    (otherCoordinateSumHomotopy_frontier matrix hdiag hR0 region hopen horigin)
  rw [← ambientDegree_lcpMinMap_zero_eq_r0Degree matrix hR0 region hopen hbounded horigin]
  simpa only [otherCoordinateSumHomotopy_at_zero, otherCoordinateSumHomotopy_at_one] using hdegree

end Math.LinearProgramming
