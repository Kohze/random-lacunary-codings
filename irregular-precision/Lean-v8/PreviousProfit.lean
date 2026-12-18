import EqualTotals

open Real Filter Finset
noncomputable section
namespace Irregular

def simpleGain (N : ℕ → ℕ) (q : Resets) (τ : ℝ) (k t : ℕ) :=
  4*τ*N t - 4*τ*N (q.s k-1)

def simpleScale (τ : ℝ) (x : ℕ → ℝ) (t : ℕ) :=
  2*τ*t + τ*streamWalk 1 x t

def pastProfit (q : Resets) (N : ℕ → ℕ) (τ : ℝ) (x : ℕ → ℝ) (k : ℕ) :=
  profit (blockWindow q k) (simpleGain N q τ k) (simpleScale τ x) (q.g (lastDate q k+1))

def historyShift (q : Resets) (N : ℕ → ℕ) (τ : ℝ) (x : ℕ → ℝ) (i : ℕ) :=
  (∑ k ∈ longBlocks q i, pastProfit q N τ x k) + τ*q.s i - 4*τ*N (q.s i-1)

/-- The discarded and the selected earlier blocks together cannot
    contribute more than all information observed before the last reset. -/
theorem older_profit (q : Resets) (O : Set ℕ) {τ : ℝ} (hτ : 0 < τ)
    (x : ℕ → ℝ) (j : ℕ) :
    ∑ k ∈ range j, pastProfit q (observationCount O) τ x k ≤ 4*τ*q.s j := by
  let N := observationCount O
  let f := fun k => 4*τ*N (q.s k-1)
  have hf : Monotone f := by
    intro i k h
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((observationCount_mono O)
      (Nat.sub_le_sub_right (q.mono.monotone h) 1))) (by positivity)
  calc
    _ ≤ ∑ k ∈ range j, (f (k+1)-f k) := by
      apply sum_le_sum
      intro k _
      apply profit_le _ _ _ _ _ (sub_nonneg.mpr (hf (Nat.le_succ k)))
      intro t ht
      apply (sub_le_self _ (le_max_right _ _)).trans
      exact sub_le_sub (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (observationCount_mono O (mem_Icc.mp ht).2)) (by positivity)) le_rfl
    _ = f j - f 0 := sum_range_sub f j
    _ ≤ f j := sub_le_self _ (by unfold f; positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((observationCount_le O _).trans (Nat.sub_le _ _))) (by positivity)

theorem history_interval (q : Resets) (O : Set ℕ) {τ : ℝ} (hτ : 0 < τ)
    (hg : ∀ j : ℕ, q.g j = τ*j)
    (x : ℕ → ℝ) (j : ℕ) (hj : j ∈ longBlocks q (j+1)) {R : ℝ} (hr : 1 ≤ R)
    (hs : (q.s j:ℝ) ≤ 16*R)
    (hn : ∀ t : ℕ, t ≤ q.s (j+1) →
      |(observationCount O t:ℝ)-1/2*t| ≤ 129*R)
    (hw : ∀ t : ℕ, t ≤ q.s (j+1) → |streamWalk 1 x t| ≤ R) :
    |historyShift q (observationCount O) τ x (j+1)| ≤ 1100*τ*R := by
  let N := observationCount O
  let n := lastDate q j
  let S : ℝ := q.s (j+1)
  have he : n+1 = q.s (j+1) := Nat.sub_add_cancel (block_bounds q (j+1)).1
  have hnS : (n:ℝ)+1 = S := by unfold S; exact_mod_cast he
  have hn' : n ≤ q.s (j+1) := by omega
  have hS : 0 ≤ S := by unfold S; positivity
  let P := pastProfit q N τ x
  have hG : q.g (lastDate q j+1) = τ*S := by rw [hg,he]
  have hnon : ∀ k, 0 ≤ P k := fun _ => profit_nonneg _ _ _ _
  have hlow : 4*τ*N n - 4*τ*N (q.s j-1) - (τ*S+τ*R) ≤ P j := by
    have hm : n ∈ (blockWindow q j).times := mem_Icc.mpr ⟨(block_bounds q j).2,le_rfl⟩
    apply le_trans _ (net_le_profit _ _ _ _ hm)
    unfold net simpleGain simpleScale
    rw [hG]
    apply sub_le_sub_left
    apply max_le
    · linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (hw n hn')).2 hτ.le,
        congrArg (τ * ·) hnS,hτ]
    exact add_nonneg (mul_nonneg hτ.le hS) (mul_nonneg hτ.le (by linarith))
  have hu : P j ≤ τ*S + 517*τ*R := by
    apply profit_le _ _ _ _ _ (by exact add_nonneg (mul_nonneg hτ.le hS) (mul_nonneg (by positivity) (by linarith)))
    intro t ht
    have ht' := (mem_Icc.mp ht).2.trans hn'
    rw [net_eq_min,hG]
    apply min_le_of_right_le
    unfold simpleGain simpleScale
    have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp (hn t ht')).2 hτ.le
    have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp (hw t ht')).1 hτ.le
    have h₃ : 0 ≤ τ*N (q.s j-1) := by positivity
    change 4*τ*N t - 4*τ*N (q.s j-1) - (2*τ*t + τ*streamWalk 1 x t) + τ*S ≤ _
    unfold N at *
    linarith only [h₁,h₂,h₃]
  have htotal : ∑ k ∈ longBlocks q (j+1), P k ≤ 4*τ*q.s j + (τ*S + 517*τ*R) := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ => hnon k)).trans ?_
    rw [sum_range_succ]
    exact add_le_add (older_profit q O hτ x j) hu
  have hbase := Finset.single_le_sum (f := P) (fun k _ => hnon k) hj
  have hcnt : (N (q.s j-1):ℝ) ≤ q.s j :=
    Nat.cast_le.mpr ((observationCount_le O _).trans (Nat.sub_le _ _))
  have hlast : -(129*R) ≤ (N n:ℝ) - 1/2*n := (abs_le.mp (hn n hn')).1
  change |(∑ k ∈ longBlocks q (j+1), P k) + τ*S - 4*τ*N n| ≤ _
  rw [abs_le]
  have ha := mul_le_mul_of_nonneg_left hs hτ.le
  have hb := mul_le_mul_of_nonneg_left hr hτ.le
  constructor
  · linarith only [hlow,hbase,ha,hb,hτ,mul_le_mul_of_nonneg_left hcnt hτ.le]
  linarith only [htotal,ha,hb,hτ,congrArg (τ * ·) hnS,mul_le_mul_of_nonneg_left hlast hτ.le]

end Irregular
