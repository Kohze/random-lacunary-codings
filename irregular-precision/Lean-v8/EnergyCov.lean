import Tensor
open MeasureTheory ProbabilityTheory Set Real
noncomputable section
namespace Irregular

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem centered_restriction_sq {q : X → ℝ} (h : UnitField q) (A : Set X) :
    ((∫ x in A, q x ∂μ) - μ.real A * (∫ x, q x ∂μ))^2 ≤ μ.real A * energy μ q := by
  let m := ∫ x, q x ∂μ
  let f := fun x => q x - m
  let p := μ.real A
  let u := ∫ x in A, f x ∂μ
  have hi : Integrable f μ := (h.intg μ).sub (integrable_const _)
  have hi2 : Integrable (fun x => f x ^ 2) μ := h.sq_intg μ m
  have he : u = (∫ x in A, q x ∂μ) - p * m := by
    unfold u f
    rw [integral_sub (h.intg μ).integrableOn (integrable_const _), setIntegral_const,
      smul_eq_mul]
  change ((∫ x in A, q x ∂μ) - p * m)^2 ≤ p * energy μ q
  rw [← he]
  have hp : 0 ≤ p := measureReal_nonneg
  rcases hp.eq_or_lt with hz|hpos
  · have ha : μ A = 0 := by rw [← measureReal_eq_zero_iff]; exact hz.symm
    have hu : u = 0 := by unfold u; rw [Measure.restrict_eq_zero.mpr ha,integral_zero_measure]
    simp [hu,← hz]
  have hu := integral_mono (μ := μ.restrict A) (hi.integrableOn.const_mul (2*p*u))
    ((integrable_const (u^2)).add (hi2.integrableOn.const_mul (p^2)))
    (show (fun x => 2*p*u*f x) ≤ (fun _ => u^2) + (fun x => p^2 * f x^2) by
      intro x
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (u-p*f x)])
  rw [integral_add' (integrable_const _) (hi2.integrableOn.const_mul _),
    setIntegral_const, smul_eq_mul, integral_const_mul, integral_const_mul] at hu
  change 2*p*u*u ≤ p*u^2+p^2*(∫ x in A, f x^2 ∂μ) at hu
  have hh : (∫ x in A, f x^2 ∂μ) ≤ energy μ q :=
    setIntegral_le_integral hi2 (ae_of_all _ fun x => sq_nonneg _)
  apply le_of_mul_le_mul_left _ hpos
  nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg p)]

theorem covariance_of_energy {q : X → ℝ} (h : UnitField q) (A : Set X)
    {D : ℝ} (hd : 0 ≤ D) (he : energy μ q ≤ D^2 * (∫ x, q x ∂μ)) :
    |(∫ x in A, q x ∂μ) - μ.real A * (∫ x, q x ∂μ)| ≤
      D * √(μ.real A * (∫ x, q x ∂μ)) := by
  have hp : 0 ≤ ∫ x, q x ∂μ := integral_nonneg (fun x => h.lo x)
  have hr := (centered_restriction_sq μ h A).trans (mul_le_mul_of_nonneg_left he measureReal_nonneg)
  have hb := Real.sqrt_nonneg (μ.real A * (∫ x, q x ∂μ))
  apply le_of_sq_le_sq _ (mul_nonneg hd hb)
  rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg measureReal_nonneg hp)]
  exact hr.trans_eq (by ring)

end Irregular
