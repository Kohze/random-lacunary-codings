import DensityTail

/-! One-dimensional anchor inequality for Gaussian thresholds, including
arbitrary Lipschitz paths with no differentiability requirement. -/
open MeasureTheory ProbabilityTheory Real Set Filter
noncomputable section
namespace Irregular

/-- Integrated supporting-line inequality for the square function. -/
private lemma sq_int_path {x : ℝ} (hx : 0 ≤ x) {p q : ℝ → ℝ}
    (hp : IntegrableOn p (Icc 0 x)) (hq : IntegrableOn q (Icc 0 x))
    (hpq : ∀ t ∈ Icc 0 x, (p t)^2 ≤ q t) :
    (∫ t in Icc 0 x, p t)^2 ≤ x * (∫ t in Icc 0 x, q t) := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simp
  let A := ∫ t in Icc 0 x, p t
  have hu : ∀ᵐ t ∂volume.restrict (Icc 0 x),
      2*x*A * p t ≤ x^2 * q t + A^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    nlinarith [sq_nonneg (x * p t - A), mul_le_mul_of_nonneg_left (hpq t ht) (sq_nonneg x)]
  have hm := integral_mono_ae (hp.integrable.const_mul (2*x*A))
    ((hq.integrable.const_mul (x^2)).add (integrable_const (A^2))) hu
  rw [integral_const_mul, integral_add' (hq.integrable.const_mul _) (integrable_const _),
      integral_const_mul, setIntegral_const, volume_real_Icc_of_le hx, sub_zero, smul_eq_mul] at hm
  apply le_of_mul_le_mul_left _ h
  dsimp [A] at hm
  nlinarith only [hm]

/-- Compare to the affine majorant immediately from the endpoint 0. -/
private lemma path_rising
    {f : ℝ → ℝ} {D : ℝ} (hd : 0 ≤ D) (hf : ∀ x y, |f x - f y| ≤ D * |x-y|)
    {x : ℝ} (hx : 0 ≤ x) (hr : f 0 ≤ f x) :
    (normalTail (f 0) - normalTail (f x))^2 ≤
      D^2 * x * (∫ t in Icc 0 x, normalTail (f t)) := by
  let p : ℝ → ℝ := fun t => gaussianPDFReal 0 1 (f 0 + D*t)
  have hp : IntegrableOn p (Icc 0 x) := by
    apply Continuous.integrableOn_Icc
    unfold p gaussianPDFReal
    fun_prop
  have hf' : LipschitzWith ⟨D,hd⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [dist_eq, dist_eq]
    exact hf a b
  have hq : IntegrableOn (fun t => normalTail (f t)) (Icc 0 x) := by
    refine Integrable.of_bound
      (normalTail_antitone.measurable.comp hf'.continuous.measurable).aestronglyMeasurable 1 ?_
    filter_upwards with t
    rw [norm_of_nonneg (normalTail_nonneg _)]
    exact normalTail_le_one _
  have hu (t : ℝ) (ht : 0 ≤ t) : f t ≤ f 0 + D*t := by
    have h := (abs_le.mp (hf t 0)).2
    rw [sub_zero, abs_of_nonneg ht] at h
    linarith
  have hpq := sq_int_path hx hp hq
    (fun t ht => (density_sq_le_tail (f 0 + D*t)).trans (normalTail_antitone (hu t ht.1)))
  have hshift : normalTail (f 0) - normalTail (f 0 + D*x) = D * ∫ t in Icc 0 x, p t := by
    have he := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := x)
      (gaussianPDFReal 0 1) D (f 0)
    have hle : f 0 ≤ f 0 + D*x := le_add_of_nonneg_right (mul_nonneg hd hx)
    rw [smul_eq_mul, mul_zero, add_zero, intervalIntegral.integral_of_le hx,
      intervalIntegral.integral_of_le hle] at he
    unfold normalTail
    rw [← measureReal_sdiff (Ioi_subset_Ioi hle) measurableSet_Ioi, Ioi_sdiff_Ioi,
      Measure.real, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal,
      integral_Icc_eq_integral_Ioc]
    · exact he.symm
    · exact integral_nonneg (gaussianPDFReal_nonneg _ _)
  have hb := normalTail_antitone (hu x hx)
  calc
    _ ≤ (normalTail (f 0) - normalTail (f 0 + D*x))^2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr (normalTail_antitone hr))
        (sub_le_sub_left hb _) _
    _ = D^2 * (∫ t in Icc 0 x, p t)^2 := by rw [hshift, mul_pow]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpq (sq_nonneg _)

/-- Use the endpoint with smaller threshold as origin, reflecting if needed. -/
theorem path_bound
    {f : ℝ → ℝ} {D : ℝ} (hd : 0 ≤ D) (hf : ∀ x y, |f x - f y| ≤ D * |x-y|)
    {x : ℝ} (hx : 0 ≤ x) :
    (normalTail (f x) - normalTail (f 0))^2 ≤ D^2 * x * (∫ t in Icc 0 x, normalTail (f t)) := by
  rcases le_total (f 0) (f x) with h|h
  · rw [sub_sq_comm]
    exact path_rising hd hf hx h
  let g := fun t => f (x-t)
  have hg (a b : ℝ) : |g a - g b| ≤ D * |a-b| := by
    simpa only [sub_sub_sub_cancel_left, abs_sub_comm b a] using hf (x-a) (x-b)
  have h0 : g 0 = f x := by simp [g]
  have hx' : g x = f 0 := by simp [g]
  have he : (∫ t in Icc 0 x, normalTail (g t)) = ∫ t in Icc 0 x, normalTail (f t) := by
    have h' := intervalIntegral.integral_comp_sub_left (a := 0) (b := x)
      (fun t => normalTail (f t)) x
    rw [sub_self, sub_zero, intervalIntegral.integral_of_le hx,
      intervalIntegral.integral_of_le hx] at h'
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
    exact h'
  have H := path_rising hd hg hx (by rwa [h0,hx'])
  rwa [h0,hx',he] at H

end Irregular
