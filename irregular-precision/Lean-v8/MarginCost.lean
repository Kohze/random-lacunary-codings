import WindowCharge

open Filter Real Finset
noncomputable section
namespace Irregular

/-- A quadratic logarithmic overhead and the desired prefix deficit
    fit inside the negative margin on every sufficiently late window. -/
theorem prefix_cost {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D) :
    ∀ᶠ t : ℕ in atTop, C*(log (2+(t:ℝ)))^2 + D*log (2+(t:ℝ)) + (t:ℝ)^(1/3:ℝ)
       ≤ (t:ℝ)^(9/20:ℝ) := by
  have hl := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/6)).bound
    (by norm_num : (0:ℝ)<1)
  have hT : Tendsto (fun t : ℕ => (t:ℝ)^(7/60:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<7/60)).comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hl,
    hT.eventually (eventually_ge_atTop (4*C+2*D+1)),eventually_ge_atTop 2] with t hh hu ht
  have ht₂ : 2 ≤ (t:ℝ) := by exact_mod_cast ht
  have ht₀ : 0 < (t:ℝ) := by linarith
  have ht₁ : 1 ≤ (t:ℝ) := by linarith
  have ha : 0 ≤ log (2+(t:ℝ)) := Real.log_nonneg (by linarith)
  have hb : log (2+(t:ℝ)) ≤ 2*(t:ℝ)^(1/6:ℝ) := by
    have h : 2+(t:ℝ) ≤ (t:ℝ)^2 := by nlinarith
    have he := Real.log_le_log (by positivity) h
    rw [Real.log_pow,Nat.cast_ofNat] at he
    simp only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg ht₁),
      abs_of_nonneg (Real.rpow_nonneg ht₀.le _),one_mul] at hh
    linarith
  have hf : log (2+(t:ℝ)) ≤ 2*(t:ℝ)^(1/3:ℝ) :=
    hb.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht₁ (by norm_num : (1/6:ℝ) ≤ 1/3)) zero_le_two)
  have he : (log (2+(t:ℝ)))^2 ≤ 4*(t:ℝ)^(1/3:ℝ) := by
    have hs := pow_le_pow_left₀ ha hb 2
    rw [mul_pow,← Real.rpow_mul_natCast ht₀.le,show (1/6:ℝ)*((2:ℕ):ℝ) = 1/3 by norm_num] at hs
    norm_num at hs
    exact hs
  have heq : (t:ℝ)^(9/20:ℝ) = (t:ℝ)^(7/60:ℝ) * (t:ℝ)^(1/3:ℝ) := by
    rw [← Real.rpow_add ht₀]
    norm_num
  rw [heq]
  linarith only [mul_le_mul_of_nonneg_left he hc,mul_le_mul_of_nonneg_left hf hd,
    mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg ht₀.le (1/3:ℝ))]

theorem physical_buffer (q : Resets) (u : Eligible q) {t : ℕ} (ht : t ∈ eligibleTimes q u.val) :
    (t:ℝ)^(9/20:ℝ) ≤ 2*resetBuffer q u := by
  have hb : (t:ℝ) ≤ (2:ℝ)^(u.val.1+1) := by exact_mod_cast (mem_filter.mp ht).2.2.1.le
  apply (Real.rpow_le_rpow (Nat.cast_nonneg _) hb (by norm_num : (0:ℝ) ≤ 9/20)).trans
  unfold resetBuffer
  rw [pow_succ,Real.mul_rpow (by positivity) (by norm_num),← Real.rpow_natCast_mul (by norm_num),
    mul_comm]
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (9/20:ℝ) ≤ 1)
  rw [Real.rpow_one] at h
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- Past the last exceptional block every eligible prefix belongs to a
    window where the cofinite assertion holds, regardless of its epoch. -/
theorem good_blocks (q : Resets) {P : Eligible q → Prop} (h : ∀ᶠ u in cofinite, P u) :
    ∀ᶠ k in atTop, ∀ u : Eligible q, u.val.2 = k → P u := by
  have hfin := (eventually_cofinite.mp h).image (fun u => u.val.2)
  obtain ⟨b,hb⟩ := hfin.bddAbove
  filter_upwards [eventually_gt_atTop b] with k hk u hu
  exact by_contra fun hh => hk.not_ge (hb ⟨u,hh,hu⟩)

end Irregular
