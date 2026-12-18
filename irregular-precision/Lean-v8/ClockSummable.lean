import ClockTest

open Filter Real Finset
noncomputable section
namespace Irregular

/-- A single tolerance for all dates in the dyadic calendar. -/
def clockTolerance (V : ℕ → ℝ) (l : ℕ) : ℝ := ((l:ℝ) + 1) * √(V l)

theorem clockTolerance_pos {V : ℕ → ℝ} (hV : ∀ l, 0 < V l) (l : ℕ) :
    0 < clockTolerance V l :=
  mul_pos (by positivity) (sqrt_pos.2 (hV l))

theorem clock_card_le (P : Calendar) (l : ℕ) (h : dates P ⊆ range (2^(l+1)+1)) :
    ((dates P).card : ℝ) ≤ 3 * (2:ℝ)^l := by
  have ht := card_le_card h
  rw [card_range, pow_succ] at ht
  have hu : 0 < (2:ℕ)^l := by positivity
  have : (dates P).card ≤ 3 * 2^l := by omega
  exact_mod_cast this

/-- The full union bound is dominated by a constant times exp(-l),
    irrespective of the scale of the variance envelope. -/
theorem clock_summable {V : ℕ → ℝ} (hV : ∀ l, 0 < V l)
    {C : ℝ} (hC : 0 ≤ C) :
    Summable fun l : ℕ => (C * (2:ℝ)^l) * 2 *
      exp (-((clockTolerance V l)^2)/(2*V l)) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    (summable_exp_neg_nat.mul_left (C * 2))
  intro l
  have hv := hV l
  have hb : -(clockTolerance V l)^2 / (2 * V l) ≤ -2 * (l:ℝ) := by
    rw [clockTolerance, mul_pow, sq_sqrt hv.le]
    field_simp
    nlinarith [sq_nonneg ((l:ℝ) - 1)]
  have hp : (2:ℝ)^l ≤ exp (l:ℝ) := by
    have h : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
    simpa only [← exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num) h l
  calc
    _ ≤ C * exp (l:ℝ) * 2 * exp (-2 * (l:ℝ)) := by
      gcongr
    _ = C * 2 * exp (-(l:ℝ)) := by
      rw [show -(l:ℝ) = (l:ℝ) + -2 * (l:ℝ) by ring, exp_add]
      ring


private theorem clock_power_domination {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    ∀ᶠ l : ℕ in atTop, ((l:ℝ) + 1)^5 * K ≤ C^2 * √((2:ℝ)^l) := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 5 one_lt_sqrt_two
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < C^2 / (2^5 * K) by positivity)),
    eventually_ge_atTop 1] with l hl hn
  have hn' : 1 ≤ (l:ℝ) := by exact_mod_cast hn
  have hp : (√2)^l = √((2:ℝ)^l) := by
    conv_lhs => rw [← sqrt_sq (show 0 ≤ (√2)^l by positivity),
      ← pow_mul, Nat.mul_comm, pow_mul, sq_sqrt (by norm_num)]
  have hd := (div_lt_div_iff₀ (show 0 < (√2)^l by positivity)
    (show 0 < (2:ℝ)^5 * K by positivity)).mp hl
  calc
    _ ≤ (2 * (l:ℝ))^5 * K := by gcongr; linarith
    _ = (l:ℝ)^5 * (2^5 * K) := by ring
    _ ≤ C^2 * (√2)^l := hd.le
    _ = _ := by rw [hp]

/-- At most linearly many calendar blocks cost an arbitrarily small
    multiple of the critical scale when V grows at most like sqrt(2^l). -/
theorem clock_tolerance_cost {V : ℕ → ℝ} {K C : ℝ} (hK : 0 < K) (hC : 0 < C)
    (hv : ∀ᶠ l in atTop, V l ≤ K * √((2:ℝ)^l)) :
    ∀ᶠ l : ℕ in atTop, ((l:ℝ)+1) * clockTolerance V l ≤ C / √(log (l:ℝ)) * √((2:ℝ)^l) := by
  filter_upwards [clock_power_domination hK hC, hv, eventually_gt_atTop 1] with l hd h hl
  have hn : 1 < (l:ℝ) := by exact_mod_cast hl
  have he : 0 < log (l:ℝ) := log_pos hn
  have hlog : log (l:ℝ) ≤ (l:ℝ) + 1 := by
    linarith [log_le_sub_one_of_pos (zero_lt_one.trans hn)]
  rw [div_mul_eq_mul_div, le_div_iff₀ (sqrt_pos.2 he), clockTolerance]
  calc
    _ ≤ ((l:ℝ)+1) * (((l:ℝ)+1) * √(K * √((2:ℝ)^l))) * √((l:ℝ)+1) := by gcongr
    _ ≤ C * √((2:ℝ)^l) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity), mul_pow]
      calc
        _ = (((l:ℝ)+1)^5 * K) * √((2:ℝ)^l) := by ring
        _ ≤ (C^2 * √((2:ℝ)^l)) * √((2:ℝ)^l) :=
          mul_le_mul_of_nonneg_right hd (sqrt_nonneg _)
        _ = _ := by ring

end Irregular
