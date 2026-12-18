import LossData
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Real Filter
noncomputable section
namespace Lacunary

private theorem logPower_decay (M : ℝ) :
    Tendsto (fun T : ℝ => (log T)^M / T) atTop (nhds 0) := by
  simpa only [rpow_one] using
    (isLittleO_log_rpow_rpow_atTop M (s := 1) zero_lt_one).tendsto_div_nhds_zero

private theorem tail_decay {R : ℝ} (hR : 0 < R) (M : ℝ) :
    Tendsto (fun T : ℝ => tailCost R (√(log T)) * (log T)^M) atTop (nhds 0) := by
  have hp : 0 < 1/(4*R^2) := by positivity
  refine (isLittleO_log_rpow_rpow_atTop M hp).tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  have h := zero_lt_one.trans hT
  unfold tailCost
  rw [sq_sqrt (log_pos hT).le,exp_neg,rpow_def_of_pos h, div_eq_mul_inv,
    mul_one_div,mul_comm]

/-- The total variation of the killing coefficient costs a factor
(log T)². Even after charging the full variation, the surviving potential
term decays faster than any fixed power of log T in the denominator. -/
theorem potential_cost_limit {R : ℝ} (hR : 0 < R) (M : ℝ) :
    Tendsto (fun T : ℝ => (12 + 6*√(log T)*exp ((√(log T))^2/2) +
      (2*T)*tailCost R (√(log T))) * ((log T)^M / T)) atTop (nhds 0) := by
  have h₁ := (logPower_decay M).const_mul 12
  have h₂ := ((isLittleO_log_rpow_rpow_atTop (M+1/2)
    (s := 1/2) (by norm_num)).tendsto_div_nhds_zero).const_mul 6
  have h₃ := (tail_decay hR M).const_mul 2
  have h := (h₁.add h₂).add h₃
  simp only [mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  have ht := zero_lt_one.trans hT
  have hl := log_pos hT
  have hs := sqrt_pos_of_pos ht
  have eq : exp (log T/2) = √T := by
    rw [sqrt_eq_rpow,rpow_def_of_pos ht,mul_one_div]
  rw [sq_sqrt hl.le,eq,rpow_add hl M (1/2),← sqrt_eq_rpow,← sqrt_eq_rpow]
  field_simp
  linear_combination -6 * √(log T) * (sq_sqrt ht.le)

private lemma loss_rescale {T L : ℝ} (ht : 0 < T) (hl : 0 < L) (E B M D F : ℝ) :
    E * L^F +
      ((4*M)*(log L/L)*(1/L) + (4*D+4*M^2*(log L/L)^2))*(B*(L^(F+2)/T)) +
      (2*M)*(log L/L)*(L^(F+1)/T) =
    discreteLoss E (M*log L/T) B (2*D*L^2/T^2) (1/T) T * exp (F*log L) := by
  rw [rpow_add hl F 2,rpow_add hl F 1,rpow_one,Real.rpow_two,mul_comm F (log L),
    ← rpow_def_of_pos hl F]
  unfold discreteLoss
  field_simp
  ring

/-- All additive errors vanish after multiplication by the inverse
survival scale, even with the full variation correction. -/
theorem discreteLoss_limit {R : ℝ} (hR : 0 < R) (M D F : ℝ) :
    Tendsto (fun T : ℝ =>
      discreteLoss (tailCost R (√(log T))) (M*log (log T)/T)
       (12 + 6*√(log T)*exp ((√(log T))^2/2) + (2*T)*tailCost R (√(log T)))
       (2*D*(log T)^2/T^2) (1/T) T * exp (F*log (log T))) atTop (nhds 0) := by
  have h₀ := tail_decay hR F
  have hi : Tendsto (fun T : ℝ => 1/log T) atTop (nhds 0) := by
    simp only [one_div]
    exact tendsto_log_atTop.inv_tendsto_atTop
  have hg : Tendsto (fun T : ℝ => log (log T)/log T) atTop (nhds 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop
  have h₁ := (((hg.const_mul (4*M)).mul hi).add
    (((hg.pow 2).const_mul (4*M^2)).const_add (4*D))).mul (potential_cost_limit hR (F+2))
  have h₂ := (hg.const_mul (2*M)).mul (logPower_decay (F+1))
  have h := (h₀.add h₁).add h₂
  simp only [mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  exact loss_rescale (zero_lt_one.trans hT) (log_pos hT) _ _ M D F


private lemma log_scaled_A (M : ℝ) :
    Tendsto (fun T : ℝ => log T * lossA M T) atTop (nhds 0) := by
  have hg : Tendsto (fun T : ℝ => log (log T)/log T) atTop (nhds 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop
  have h := (hg.const_mul M).mul (logPower_decay 2)
  simp only [mul_zero, Real.rpow_two] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  have ht := zero_lt_one.trans hT
  have hl := log_pos hT
  unfold lossA
  field_simp

private lemma lossA_limit (M : ℝ) :
    Tendsto (lossA M) atTop (nhds 0) := by
  have hi : Tendsto (fun T : ℝ => (log T)⁻¹) atTop (nhds 0) :=
    tendsto_log_atTop.inv_tendsto_atTop
  have h := hi.mul (log_scaled_A M)
  simp only [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  exact inv_mul_cancel_left₀ (log_pos hT).ne' _

private lemma lossQ_limit (M D : ℝ) :
    Tendsto (lossQ M D) atTop (nhds 0) := by
  have hi : Tendsto (fun T : ℝ => T⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have h := (((lossA_limit M).const_mul 3).mul hi).add
    ((((logPower_decay 2).const_mul D).mul hi).add (lossA_limit M))
  simp only [mul_zero, add_zero, Real.rpow_two] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  unfold lossQ
  field_simp

private lemma loss_exponent_limit (M D k : ℝ) :
    Tendsto (fun T => 2*lossQ M D T + 6*lossR k T*lossY M T) atTop (nhds 0) := by
  have h₀ : Tendsto (fun T : ℝ => log (log T)/√(log T)) atTop (nhds 0) := by
    simp only [sqrt_eq_rpow]
    have h := (isLittleO_log_rpow_rpow_atTop 1 (s := 1/2)
      (by norm_num)).tendsto_div_nhds_zero
    simp only [rpow_one] at h
    exact h.comp tendsto_log_atTop
  have h := ((lossQ_limit M D).const_mul 2).add (h₀.const_mul (120*k*(M+1)))
  simp only [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards with T
  unfold lossR lossY
  ring


theorem loss_upper_limit {R : ℝ} (hR : 0 < R) (M D k : ℝ) :
    Tendsto (fun T => exp (2*lossQ M D T + 6*lossR k T*lossY M T) +
      lossValue R M D T*exp (lossY M T)) atTop (nhds 1) := by
  have h := (loss_exponent_limit M D k).rexp.add (discreteLoss_limit hR M D (M+1))
  simp only [exp_zero,add_zero] at h
  exact h

theorem loss_lower_limit {R : ℝ} (hR : 0 < R) (M D k : ℝ) :
    Tendsto (fun T => exp (-(2*lossQ M D T + 6*lossR k T*lossY M T) -
      8*lossA M T*(lossY M T + lossQ M D T)) -
      lossValue R M D T*exp (lossY M T)) atTop (nhds 1) := by
  have h₀ : Tendsto (fun T : ℝ => 8*lossA M T*(lossY M T + lossQ M D T)) atTop
      (nhds 0) := by
    have hg : Tendsto (fun T : ℝ => log (log T)/log T) atTop (nhds 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop
    have h := ((((log_scaled_A M).mul hg).const_mul (M+1)).add
      ((lossA_limit M).mul (lossQ_limit M D))).const_mul 8
    simp only [mul_zero,add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    have hl := log_pos hT
    unfold lossY
    field_simp
  have h := ((loss_exponent_limit M D k).neg.sub h₀).rexp.sub
    (discreteLoss_limit hR M D (M+1))
  simp only [neg_zero, sub_zero, exp_zero] at h
  exact h

theorem loss_eventually (M D : ℝ) {k : ℝ} (hk : 0 < k) :
    ∀ᶠ T : ℝ in atTop, 0 ≤ lossR k T ∧ lossR k T ≤ 1/6 ∧ 2*lossA M T ≤ 1/2 ∧
      6*(3*√(log T))*lossA M T ≤ lossR k T ∧ lossQ M D T ≤ log (log T) := by
  have hr : Tendsto (lossR k) atTop (nhds 0) := by
    have hs : Tendsto (fun T : ℝ => √(log T)) atTop atTop :=
      tendsto_sqrt_atTop.comp tendsto_log_atTop
    have h := hs.inv_tendsto_atTop.const_mul (20*k)
    simp only [mul_zero] at h
    refine h.congr' ?_
    filter_upwards with T
    exact (div_eq_mul_inv (20*k) (√(log T))).symm
  have hl : Tendsto (fun T : ℝ => log (log T)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  have ha := (lossA_limit M).const_mul 2
  have hb := (log_scaled_A M).const_mul 18
  filter_upwards [eventually_gt_atTop (1:ℝ),hr.eventually (gt_mem_nhds (show (0:ℝ) < 1/6 by norm_num)),
    ha.eventually (gt_mem_nhds (show (2:ℝ)*0 < 1/2 by norm_num)),
    hb.eventually (gt_mem_nhds (show (18:ℝ)*0 < 20*k by linarith)),
    (lossQ_limit M D).eventually (gt_mem_nhds zero_lt_one),hl.eventually (eventually_ge_atTop 1)]
    with T hT h₁ h₂ h₃ h₄ h₅
  refine ⟨by unfold lossR; positivity, h₁.le, h₂.le, ?_, h₄.le.trans h₅⟩
  have hlT := log_pos hT
  apply (le_div_iff₀ (sqrt_pos_of_pos hlT)).mpr
  calc
    _ = 18 * (log T * lossA M T) := by
      linear_combination 18 * lossA M T * (sq_sqrt hlT.le)
    _ ≤ _ := h₃.le

end Lacunary
