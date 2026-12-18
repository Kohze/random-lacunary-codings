import ResetBlocks

open Filter Real
open scoped Topology
noncomputable section
namespace Irregular

/-- Relate the start of each block to its endpoint
    through the prescribed recurrence. The floor and the subtraction of
    one in lastDate together cost less than two physical dates. -/
theorem reset_size (q : Resets)
    (hrec : ∀ᶠ i : ℕ in atTop, q.s (i+1) = ⌊(q.s i:ℝ)^2 / (64*log (i:ℝ))⌋₊) :
    ∀ᶠ i : ℕ in atTop, 8*√(log (i:ℝ))*√(lastDate q i:ℝ) ≤ (q.s i:ℝ) ∧
      (q.s i:ℝ) ≤ 16*√(log (i:ℝ))*√(lastDate q i:ℝ) ∧
      10000*(√(log (i:ℝ)))^3 ≤ √(lastDate q i:ℝ) := by
  have ht : Tendsto (fun i : ℕ => log (i:ℝ)^2 / (i:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,one_mul,add_zero] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hrec, eventually_gt_atTop 1,
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/160000))] with i hr hi hl
  have hi' : 1 < (i:ℝ) := by exact_mod_cast hi
  have hp := log_pos hi'
  have hn : 1 ≤ (lastDate q i:ℝ) := by exact_mod_cast (block_bounds q i).1.trans_le (block_bounds q i).2
  have he : (lastDate q i:ℝ) + 1 = (q.s (i+1):ℝ) := by
    rw [lastDate, Nat.cast_sub (block_bounds q (i+1)).1, Nat.cast_one, sub_add_cancel]
  have hd : 0 < 64 * log (i:ℝ) := by positivity
  have hlo : (lastDate q i:ℝ) ≤ (q.s i:ℝ)^2 / (64 * log (i:ℝ)) := by
    refine (le_add_of_nonneg_right zero_le_one).trans ?_
    rw [he, hr]
    exact Nat.floor_le (by positivity)
  have hhi : (q.s i:ℝ)^2 / (64 * log (i:ℝ)) ≤ 4*(lastDate q i:ℝ) := by
    have hh := Nat.lt_floor_add_one ((q.s i:ℝ)^2 / (64 * log (i:ℝ)))
    rw [← hr, ← he] at hh
    linarith
  have hu : (q.s i:ℝ) ≤ 16*√(log (i:ℝ))*√(lastDate q i:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, sq_sqrt hp.le, sq_sqrt (by positivity)]
    linarith only [(div_le_iff₀ hd).mp hhi]
  refine ⟨?_,hu,?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, sq_sqrt hp.le, sq_sqrt (by positivity)]
    linarith only [(le_div_iff₀ hd).mp hlo]
  · apply le_of_mul_le_mul_left _ (show 0 < 16*√(log (i:ℝ)) by positivity)
    have hs : (i:ℝ) ≤ q.s i := by exact_mod_cast q.mono.id_le i
    have hh := (div_lt_iff₀ (zero_lt_one.trans hi')).mp hl
    calc
      _ = 160000 * ((√(log (i:ℝ)))^2)^2 := by ring
      _ ≤ (i:ℝ) := by rw [sq_sqrt hp.le]; linarith
      _ ≤ _ := hs.trans hu

end Irregular
