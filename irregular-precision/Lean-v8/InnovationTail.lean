import FilterLimit
import Mathlib.Analysis.PSeries

open Filter Real Finset
open scoped Topology
noncomputable section
namespace Irregular

def innovationCost (C : ℝ) (t : ℕ) :=
  C * exp (-(t:ℝ)^(1/3:ℝ)/2 + C*(log (2+(t:ℝ)))^2)

/-- The logarithmic overhead still leaves an inverse-square majorant. -/
theorem innovation_summable {C : ℝ} (hc : 0 ≤ C) : Summable (innovationCost C) := by
  have hs : Summable fun t : ℕ => 1 / (t:ℝ)^2 :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  apply (hs.mul_left C).of_norm_bounded_eventually_nat
  have hl := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/12)).bound
    (by norm_num : (0:ℝ)<1)
  have hT : Tendsto (fun t : ℕ => (t:ℝ)^(1/6:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/6)).comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hl,
    hT.eventually (eventually_ge_atTop (8*C+4)),eventually_ge_atTop 2] with t hh hu ht
  have ht₂ : 2 ≤ (t:ℝ) := by exact_mod_cast ht
  have ht₀ : 0 < (t:ℝ) := by linarith
  have ht₁ : 1 ≤ (t:ℝ) := by linarith
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg ht₁),
    abs_of_nonneg (Real.rpow_nonneg ht₀.le _),one_mul] at hh
  have hf : log (t:ℝ) ≤ (t:ℝ)^(1/6:ℝ) :=
    hh.trans (Real.rpow_le_rpow_of_exponent_le ht₁ (by norm_num : (1/12:ℝ) ≤ 1/6))
  have hb : log (2+(t:ℝ)) ≤ 2*(t:ℝ)^(1/12:ℝ) := by
    have h : 2+(t:ℝ) ≤ (t:ℝ)^2 := by nlinarith
    have he := Real.log_le_log (by positivity) h
    rw [Real.log_pow,Nat.cast_ofNat] at he
    linarith
  have he : (log (2+(t:ℝ)))^2 ≤ 4*(t:ℝ)^(1/6:ℝ) := by
    have hp := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hb 2
    rw [mul_pow,← Real.rpow_mul_natCast ht₀.le,show (1/12:ℝ)*((2:ℕ):ℝ) = 1/6 by norm_num] at hp
    norm_num at hp
    exact hp
  have heq : (t:ℝ)^(1/3:ℝ) = (t:ℝ)^(1/6:ℝ) * (t:ℝ)^(1/6:ℝ) := by
    rw [← Real.rpow_add ht₀]
    norm_num
  unfold innovationCost
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ hc
  have hpow : 1/(t:ℝ)^2 = exp (-(2*log (t:ℝ))) := by
    rw [one_div, exp_neg, two_mul, exp_add, exp_log ht₀, sq]
  rw [hpow, exp_le_exp, heq]
  linarith only [hf, mul_le_mul_of_nonneg_left he hc,
    mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg ht₀.le (1/6:ℝ))]

theorem innovation_tail {C : ℝ} (hc : 0 ≤ C) :
    Tendsto (fun k : ℕ => ∑' i : ℕ, innovationCost C (k+i)) atTop (𝓝 0) := by
  have _hs := innovation_summable hc
  simpa only [add_comm] using tendsto_sum_nat_add (innovationCost C)

theorem innovation_partial {C : ℝ} (hc : 0 ≤ C) (k n : ℕ) :
    (∑ i ∈ range n, innovationCost C (k+i)) ≤ ∑' i : ℕ, innovationCost C (k+i) := by
  have hs : Summable fun i : ℕ => innovationCost C (k+i) := by
    simpa only [add_comm] using (summable_nat_add_iff k).mpr (innovation_summable hc)
  exact hs.sum_le_tsum _ fun i _ => mul_nonneg hc (exp_pos _).le

end Irregular
