import Mathlib.Analysis.PSeries

open Filter Real
open scoped Topology
noncomputable section
namespace Irregular

/-- The iterated logarithm is eventually positive, and its fifth power
    is bounded even by replacing it with the ordinary logarithm. -/
theorem rough_rate_eventually :
    ∀ᶠ t : ℕ in atTop, let r := √(log (log (log (t:ℝ)))); 1 ≤ r ∧ r^5 ≤ √(t:ℝ) := by
  have h₁ : Tendsto (fun t : ℕ => log (t:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun t : ℕ => log (log (t:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp h₁
  have h₃ : Tendsto (fun t : ℕ => log (log (log (t:ℝ)))) atTop atTop :=
    tendsto_log_atTop.comp h₂
  have h₅ : Tendsto (fun t : ℕ => log (t:ℝ)^5 / (t:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,one_mul,add_zero] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 5 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0, h₁.eventually (eventually_gt_atTop 0),
    h₂.eventually (eventually_gt_atTop 0), h₃.eventually (eventually_ge_atTop 1),
    h₅.eventually (gt_mem_nhds zero_lt_one)] with t ht h1 h2 h3 h5
  have hu : log (log (log (t:ℝ))) ≤ log (t:ℝ) := by
    linarith only [log_le_sub_one_of_pos h1, log_le_sub_one_of_pos h2]
  refine ⟨one_le_sqrt.mpr h3, le_of_sq_le_sq ?_ (sqrt_nonneg _)⟩
  rw [← pow_mul, Nat.mul_comm, pow_mul, sq_sqrt (zero_le_one.trans h3),
    sq_sqrt (by positivity)]
  have hh := (div_lt_iff₀ (show 0 < (t:ℝ) by positivity)).mp h5
  rw [one_mul] at hh
  exact (pow_le_pow_left₀ (zero_le_one.trans h3) hu 5).trans hh.le

/-- Cubing avoids all divisions by the prefix size or the rate. -/
theorem rough_power_bound {s t C r : ℝ} (hC : 1 ≤ C) (hr : 1 ≤ r)
    (hr5 : r^5 ≤ √t) (hs : 0 ≤ s) (hub : s ≤ C * √t * r) :
    s^(2/3:ℝ)*r ≤ C*√t := by
  have hc := zero_le_one.trans hC
  have hr' := zero_le_one.trans hr
  have hu := hr5.trans (le_mul_of_one_le_left (sqrt_nonneg _) hC)
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast hs,
    show (2/3:ℝ) * ((3:ℕ):ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  calc
    _ ≤ (C * √t * r)^2 * r^3 := by gcongr
    _ = (C * √t)^2 * r^5 := by ring
    _ ≤ (C * √t)^2 * (C * √t) := mul_le_mul_of_nonneg_left hu (sq_nonneg _)
    _ = _ := by ring

end Irregular
