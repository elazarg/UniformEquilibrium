import MathUE.SublinearCostSchedule

/-! # Infinite words from approximate returns

Select finite blocks whose starting points approach a common limit at a geometric
rate. At each junction retain the last state of the preceding block. Only the first
step of the next block sees a change in its initial state.
-/

open Filter Finset

namespace Math

private theorem sum_to_block_start (n : ℕ → ℕ) (f : ℕ → ℝ) (k : ℕ) :
    ∑ t ∈ range (variableBlockStart n k), f t =
      ∑ j ∈ range k, ∑ i ∈ range (n j), f (variableBlockStart n j + i) := by
  induction k with
  | zero => simp [variableBlockStart]
  | succ k ih => rw [variableBlockStart, sum_range_add, ih, sum_range_succ]

/-- Arbitrarily accurate returns of unit or greater weight give a word of infinite
weight and summable error. Only the initial state of a step needs Lipschitz control. -/
theorem exists_summable_word_of_returns {X Q : Type} [PseudoMetricSpace X] [CompactSpace X]
    (a : Q → ℝ) (d : X → Q → X → ℝ) (ha : ∀ q, 0 ≤ a q)
    (hd : ∀ x q y, 0 ≤ d x q y)
    (hlip : ∀ x z q y, d x q y ≤ dist x z + d z q y)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (u : ℕ → X) (q : ℕ → Q) (n : ℕ),
      dist (u 0) (u n) < ε ∧ 1 ≤ ∑ t ∈ range n, a (q t) ∧
      (∑ t ∈ range n, d (u t) (q t) (u (t + 1))) ≤ ε) :
    ∃ (u : ℕ → X) (q : ℕ → Q), ¬ Summable (fun t => a (q t)) ∧
      Summable (fun t => d (u t) (q t) (u (t + 1))) := by
  let b (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k
  have hb (k : ℕ) : 0 < b k := by unfold b; positivity
  have hsum : Summable b := summable_geometric_of_norm_lt_one (by norm_num)
  -- Use compactness to find returns starting arbitrarily close to the same limit.
  choose v p m hret ha' hd' using fun k => h (b k) (hb k)
  obtain ⟨x, φ, hφ, hx⟩ := CompactSpace.tendsto_subseq (fun k => v k 0)
  have hselect (k : ℕ) : ∃ j, dist (v j 0) x < b k ∧ b j < b k := by
    obtain ⟨i, hi, hi'⟩ := ((Metric.tendsto_nhds.mp hx _ (hb k)).and
      ((hsum.tendsto_atTop_zero.comp hφ.tendsto_atTop).eventually
        (gt_mem_nhds (hb k)))).exists
    exact ⟨φ i, hi, hi'⟩
  choose j hj hj' using hselect
  let n := m ∘ j
  have hn (k : ℕ) : 0 < n k := by
    have hw : 1 ≤ ∑ t ∈ range (n k), a (p (j k) t) := ha' _
    by_contra! hzero
    norm_num [Nat.eq_zero_of_le_zero hzero] at hw
  -- Index by steps. The state at a positive time is the preceding step’s output.
  let s := variableBlockStart n
  let block := variableBlockIndex n hn
  let q (t : ℕ) := p (j (block t)) (t - s (block t))
  let u : ℕ → X := fun t => Nat.casesOn t x fun i =>
    v (j (block i)) (i - s (block i) + 1)
  have hblock (k i : ℕ) (hi : i < n k) : block (s k + i) = k :=
    variableBlockIndex_start_add n hn k i hi
  have hq (k i : ℕ) (hi : i < n k) : q (s k + i) = p (j k) i := by
    simp only [q, hblock k i hi, Nat.add_sub_cancel_left]
  have hu (k i : ℕ) (hi : i < n k) : u (s k + i + 1) = v (j k) (i + 1) := by
    change v (j (block (s k + i))) (s k + i - s (block (s k + i)) + 1) = _
    rw [hblock k i hi, Nat.add_sub_cancel_left]
  -- A previous block ends within twice its own budget of the common limit.
  have hstart (k : ℕ) : dist (u (s k)) x ≤ 4 * b k := by
    cases k with
    | zero => change dist x x ≤ _; rw [dist_self]; positivity
    | succ k =>
      have he : u (s (k + 1)) = v (j k) (m (j k)) := by
        have hlen : n k - 1 + 1 = n k := Nat.sub_add_cancel (hn k)
        have he := hu k (n k - 1) (by have := hn k; omega)
        rw [Nat.add_assoc, hlen] at he
        exact he
      rw [he]
      have hb' : b (k + 1) = b k * (1 / 2) := pow_succ _ _
      have ht := dist_triangle (v (j k) (m (j k))) (v (j k) 0) x
      rw [dist_comm _ (v (j k) 0)] at ht
      linarith [hret (j k), hj k, hj' k]
  refine ⟨u, q, ?_, ?_⟩
  · intro hw
    obtain ⟨k, hk⟩ := exists_nat_gt (∑' t, a (q t))
    have hbound := hw.sum_le_tsum (range (s k)) (fun t _ => ha _)
    apply hk.not_ge
    refine le_trans ?_ hbound
    rw [sum_to_block_start]
    calc
      (k : ℝ) = ∑ _i ∈ range k, (1 : ℝ) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun l _ => (ha' (j l)).trans ?_
        exact le_of_eq (sum_congr rfl fun i hi => congrArg a (hq l i (mem_range.mp hi)).symm)
  -- At most five units of the current budget pay for the first step’s changed input.
  · let cost (t : ℕ) := d (u t) (q t) (u (t + 1))
    have hcost (k : ℕ) : ∑ i ∈ range (n k), cost (s k + i) ≤ 6 * b k := by
      calc
        _ ≤ ∑ i ∈ range (n k), ((if i = 0 then 5 * b k else 0) +
              d (v (j k) i) (p (j k) i) (v (j k) (i + 1))) := by
          refine sum_le_sum fun i hi => ?_
          have hi' := mem_range.mp hi
          unfold cost
          rw [hq k i hi', hu k i hi']
          cases i with
          | zero =>
            simp only [add_zero, ↓reduceIte]
            refine (hlip _ _ _ _).trans (add_le_add_left ?_ _)
            have ht := dist_triangle (u (s k)) x (v (j k) 0)
            rw [dist_comm x] at ht
            linarith [hstart k, hj k]
          | succ i =>
            rw [← Nat.add_assoc, hu k i (by omega)]
            simp
        _ ≤ _ := by
          rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_range.mpr (hn k))]
          exact (add_le_add_right (hd' (j k)) _).trans (by linarith [hj' k])
    have hbudget := hsum.mul_left 6
    refine summable_of_sum_range_le (c := ∑' k, 6 * b k) (fun _ => hd _ _ _) fun t => ?_
    have ht : t ≤ s t := (variableBlockStart_strictMono n hn).id_le t
    refine (sum_le_sum_of_subset_of_nonneg (range_mono ht) (fun _ _ _ => hd _ _ _)).trans ?_
    rw [sum_to_block_start]
    exact (sum_le_sum fun k _ => hcost k).trans
      (hbudget.sum_le_tsum _ fun k _ => mul_nonneg (by norm_num) (hb k).le)

end Math
