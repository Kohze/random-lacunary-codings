import ResetGrowth
import ResetSize
import SpikeGeometry
import RoughTest

open Finset Real Filter
noncomputable section
namespace Irregular

theorem lateBand_tendsto (q : Resets) {K : ℝ} (hK : 1 ≤ K) (T : ℕ) :
    ∀ᶠ i in atTop, ∀ t ∈ lateBand K (lastDate q i), T ≤ t := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (K*T))] with i hi t ht
  have hu : (i:ℝ) ≤ lastDate q i :=
    Nat.cast_le.mpr ((q.mono.id_le i).trans (block_bounds q i).2)
  exact Nat.cast_le.mp (le_of_mul_le_mul_left
    (hi.trans (hu.trans (mem_filter.mp ht).2)) (zero_lt_one.trans_le hK))

/-- A fixed multiplicative late band eventually lies wholly in the
current reset block. The size estimate absorbs even arbitrarily large
fixed K once the logarithm of the block index exceeds K. -/
theorem reset_late_size (q : Resets)
    (hrec : ∀ᶠ i : ℕ in atTop, q.s (i+1) = ⌊(q.s i:ℝ)^2 / (64*log (i:ℝ))⌋₊)
    {K : ℝ} (hK : 1 ≤ K) :
    ∀ᶠ i : ℕ in atTop, K * (q.s i:ℝ) ≤ lastDate q i := by
  have hlog : Tendsto (fun i : ℕ => log (i:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [reset_size q hrec,hlog.eventually (eventually_ge_atTop K)] with i hs hl
  have hK₀ := zero_le_one.trans hK
  have hu : K * (16 * √(log (i:ℝ))) ≤ √(lastDate q i:ℝ) := by
    apply le_trans _ hs.2.2
    have hh : 16 * K ≤ 10000 * (√(log (i:ℝ)))^2 := by
      rw [Real.sq_sqrt (hK₀.trans hl)]
      linarith
    linarith only [mul_le_mul_of_nonneg_right hh (sqrt_nonneg (log (i:ℝ)))]
  calc
    _ ≤ K * (16 * √(log (i:ℝ)) * √(lastDate q i:ℝ)) := mul_le_mul_of_nonneg_left hs.2.1 hK₀
    _ ≤ √(lastDate q i:ℝ) * √(lastDate q i:ℝ) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hu (sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt (by positivity)

theorem spike_rates (q : Resets)
    (hrec : ∀ᶠ i : ℕ in atTop, q.s (i+1) = ⌊(q.s i:ℝ)^2 / (64*log (i:ℝ))⌋₊)
    {K : ℝ} (hK : 1 ≤ K) :
    ∀ᶠ i : ℕ in atTop, ∀ t ∈ lateBand K (lastDate q i),
      q.s i ≤ t ∧ t ≤ lastDate q i ∧ 2^(i-1) ≤ t ∧
      1 ≤ roughRate t ∧ roughRate t ≤ 2*√(log (i:ℝ)) ∧ roughRate t ≤ √(t:ℝ) ∧
      (q.s i:ℝ) ≤ (32*K)*√(t:ℝ)*roughRate t := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp rough_rate_eventually
  filter_upwards [reset_growth q hrec,reset_size q hrec,reset_late_size q hrec hK,
    lateBand_tendsto q hK T,eventually_gt_atTop 1] with i hg hs hu he hi t ht
  have hKp := zero_lt_one.trans_le hK
  have hnt := (mem_filter.mp ht).2
  have ht₁ : q.s i ≤ t := Nat.cast_le.mp (le_of_mul_le_mul_left (hu.trans hnt) hKp)
  have ht₂ := (mem_Icc.mp (mem_filter.mp ht).1).2
  have hr : 1 ≤ roughRate t ∧ roughRate t ^ 5 ≤ √(t:ℝ) := hT t (he t ht)
  refine ⟨ht₁,ht₂,(Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le i 1)).trans
    (hg.1.trans ht₁),hr.1,?_,?_,?_⟩
  · have hp : 0 < log (i:ℝ) := Real.log_pos (by exact_mod_cast hi)
    unfold roughRate
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt hp.le]
    exact ⟨by positivity,by linarith [(hg.2 t ht₁ ht₂).2]⟩
  · exact (pow_one (roughRate t)).symm.le.trans
      ((pow_le_pow_right₀ hr.1 (by decide : 1 ≤ 5)).trans hr.2)
  · have h₁ : √(log (i:ℝ)) ≤ 2 * roughRate t := by
      apply Real.sqrt_le_iff.mpr
      unfold roughRate at *
      have hp : 0 ≤ log (i:ℝ) := Real.log_nonneg (by exact_mod_cast hi.le)
      rw [mul_pow,Real.sq_sqrt (show 0 ≤ log (log (log (t:ℝ))) by
        linarith [(hg.2 t ht₁ ht₂).1])]
      exact ⟨by positivity,by linarith [(hg.2 t ht₁ ht₂).1]⟩
    have h₂ : √(lastDate q i:ℝ) ≤ K * √(t:ℝ) := by
      rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity)]
      have hh : K ≤ K^2 := by nlinarith
      exact ⟨by positivity,hnt.trans (mul_le_mul_of_nonneg_right hh (by positivity))⟩
    refine hs.2.1.trans ?_
    calc
      _ ≤ 16*(2*roughRate t)*(K*√(t:ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂
          (by positivity) (by have := hr.1; positivity)
      _ = _ := by ring

end Irregular
