import LateWindows
import ResetSeries

open Filter Real Finset
noncomputable section
namespace Irregular

private theorem absorb_quadratic {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ l : ℕ in atTop, C * ((l:ℝ)+1)^2 ≤ ((2:ℝ)^l)^a := by
  have hr : (1:ℝ) < 2^a := Real.one_lt_rpow (by norm_num) ha
  have ht := fun k : ℕ => tendsto_pow_const_div_const_pow_of_one_lt k hr
  have hlim : Tendsto (fun l : ℕ => C*((l:ℝ)+1)^2 / ((2:ℝ)^a)^l) atTop (nhds 0) := by
    have he := (((ht 2).add ((ht 1).const_mul 2)).add (ht 0)).const_mul C
    simp only [mul_zero, zero_add] at he
    refine he.congr' (Eventually.of_forall fun l => ?_)
    simp only [pow_zero, pow_one]
    ring
  filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with l hl
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm (l:ℝ),
    Real.rpow_mul_natCast (by norm_num)]
  change C*((l:ℝ)+1)^2 / ((2:ℝ)^a)^l < 1 at hl
  simpa only [one_mul] using ((div_lt_iff₀ (by positivity)).mp hl).le

/-- Uniformly over eligible windows, the terminal and earlier block trims
    together fit in the dyadic buffer. -/
theorem trim_budget (q : Resets) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ u : Eligible q in cofinite,
      C*((2:ℝ)^u.val.1)^(3/10:ℝ) +
        (∑ k ∈ longBlocks q u.val.2, C*(lastDate q k:ℝ)^(3/10:ℝ)) ≤ resetBuffer q u := by
  let K := 2/(1-√(1-q.δ)) * √2 + 1
  have hr : √(1-q.δ) < 1 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [q.pos])
  have hK : 0 ≤ K := by
    have hd := sub_pos.mpr hr
    unfold K
    positivity
  let A := C*(2:ℝ)^(3/10:ℝ)
  have hA : 0 ≤ A := by unfold A; positivity
  filter_upwards [(eligible_epoch_tendsto q).eventually
    (absorb_quadratic (by norm_num : (0:ℝ) < 3/20) (K*A))] with u hu
  let l := u.val.1
  let B := ((2:ℝ)^l)^(3/10:ℝ)
  have hB : 0 ≤ B := by unfold B; positivity
  have hcard : ((longBlocks q u.val.2).card:ℝ)+1 ≤ K * ((l:ℝ)+1) := by
    refine (reset_profile q u).card_bound (Real.sqrt_nonneg _) hr ?_
    intro k _
    exact_mod_cast (block_bounds q k).1.trans_le (block_bounds q k).2
  have ht : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * (2:ℝ)^l → C*x^(3/10:ℝ) ≤ A*B := by
    intro x hx h
    calc
      _ ≤ C * (2 * (2:ℝ)^l)^(3/10:ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx h (by norm_num)) hC
      _ = A*B := by rw [Real.mul_rpow (by norm_num) (by positivity), ← mul_assoc]
  calc
    _ ≤ A*B + ∑ _k ∈ longBlocks q u.val.2, A*B := by
      apply add_le_add
      · exact ht _ (by positivity) (by change (2:ℝ)^l ≤ _; linarith [show 0 ≤ (2:ℝ)^l by positivity])
      · exact sum_le_sum fun k hk => ht _ (by positivity) ((reset_profile q u).upper k hk)
    _ = (((longBlocks q u.val.2).card:ℝ)+1) * (A*B) := by
      rw [sum_const, nsmul_eq_mul]
      ring
    _ ≤ K * ((l:ℝ)+1)^2 * (A*B) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact hcard.trans (mul_le_mul_of_nonneg_left
        (by nlinarith [Nat.cast_nonneg (α := ℝ) l]) hK)
    _ = K*A * ((l:ℝ)+1)^2 * B := by ring
    _ ≤ ((2:ℝ)^l)^(3/20:ℝ) * B := mul_le_mul_of_nonneg_right hu hB
    _ = resetBuffer q u := by
      unfold B resetBuffer
      rw [← Real.rpow_add (by positivity), show (3/20 : ℝ)+3/10 = 9/20 by norm_num,
        ← Real.rpow_natCast_mul (by norm_num)]

/-- A quadratic exponential count is summable after paying half the buffer. -/
theorem trim_summable (c : ℝ) :
    Summable (fun l : ℕ => exp (c*((l:ℝ)+1)^2 - ((2:ℝ)^l)^(9/20:ℝ)/2)) := by
  apply summable_exp_neg_nat.of_norm_bounded_eventually_nat
  filter_upwards [absorb_quadratic (by norm_num : (0:ℝ) < 9/20) (2*(|c|+1))] with l hl
  rw [Real.norm_of_nonneg (exp_pos _).le]
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg ((l:ℝ)+1)),
    sq_nonneg (l:ℝ), Nat.cast_nonneg (α := ℝ) l]

end Irregular
