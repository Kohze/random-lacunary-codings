import ResetBlocks
import ResetSeries

open Finset
noncomputable section
namespace Irregular

theorem observationCount_mono (O : Set ℕ) : Monotone (observationCount O) := by
  classical
  intro s t h
  apply card_le_card
  intro j hj
  obtain ⟨hi,ho⟩ := mem_filter.mp hj
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu.trans h⟩,ho⟩

/-- Inserting all omitted blocks can only increase the count. The full
    sequence telescopes at the dates immediately preceding resets. -/
theorem longBlocks_drift (q : Resets) (N : ℕ → ℕ) (hN : Monotone N) (u : Eligible q) :
    (∑ k ∈ longBlocks q u.val.2, ((N (lastDate q k) : ℝ) - N (q.s k - 1))) ≤
      (N (q.s u.val.2 - 1) : ℝ) := by
  let f := fun k => (N (q.s k - 1) : ℝ)
  have hf : Monotone f := by
    intro i k h
    exact Nat.cast_le.mpr (hN (Nat.sub_le_sub_right (q.mono.monotone h) _))
  calc
    _ ≤ ∑ k ∈ range u.val.2, (f (k+1) - f k) := by
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun k _ _ => sub_nonneg.mpr (hf (Nat.le_succ k)))
    _ = f u.val.2 - f 0 := sum_range_sub f u.val.2
    _ ≤ f u.val.2 := sub_le_self _ (by unfold f; positivity)

theorem longBlocks_terminal_drift (q : Resets) (N : ℕ → ℕ) (hN : Monotone N)
    (u : Eligible q) (t : ℕ) :
    (∑ k ∈ longBlocks q u.val.2, ((N (lastDate q k) : ℝ) - N (q.s k - 1))) +
      ((N t : ℝ) - N (q.s u.val.2 - 1)) ≤ (N t : ℝ) := by
  linarith only [longBlocks_drift q N hN u]

/-- Each long block accounts for at least δ times its endpoint in
    physical dates. The same telescoping estimate with the identity
    clock bounds their total, without rounding the geometric ratio. -/
theorem longBlocks_date_sum (q : Resets) (u : Eligible q) {t : ℕ}
    (ht : t ∈ eligibleTimes q u.val) :
    (∑ k ∈ longBlocks q u.val.2, (lastDate q k : ℝ)) ≤ (t:ℝ) / q.δ := by
  have hu : q.s u.val.2 ≤ t := (mem_Icc.mp (mem_filter.mp ht).1).1
  rw [le_div_iff₀ q.pos, sum_mul]
  calc
    _ ≤ ∑ k ∈ longBlocks q u.val.2, ((lastDate q k : ℝ) - ((q.s k - 1 : ℕ) : ℝ)) := by
      apply sum_le_sum
      intro k hk
      have h := (mem_filter.mp hk).2
      rw [Nat.cast_sub (block_bounds q k).1, Nat.cast_one, mul_comm]
      linarith only [h]
    _ ≤ ((q.s u.val.2 - 1 : ℕ) : ℝ) := longBlocks_drift q id monotone_id u
    _ ≤ (t:ℝ) := Nat.cast_le.mpr ((Nat.sub_le _ _).trans hu)

end Irregular
