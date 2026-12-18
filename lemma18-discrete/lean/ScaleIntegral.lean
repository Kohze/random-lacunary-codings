import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Real Set MeasureTheory
noncomputable section
namespace Lacunary

/-- Scale function for the diffusion with generator (D² - xD)/2. -/
def ouScale (u : ℝ) : ℝ := ∫ x in (0:ℝ)..u, exp (x^2/2)

theorem ouScale_derivative (u : ℝ) : HasDerivAt ouScale (exp (u^2/2)) u := by
  have hc : Continuous (fun x : ℝ => exp (x^2/2)) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem ouScale_pos {u : ℝ} (hu : 0 < u) : 0 < ouScale u := by
  have hc : Continuous (fun x : ℝ => exp (x^2/2)) := by fun_prop
  exact intervalIntegral.integral_pos hu hc.continuousOn (fun _ _ => (exp_pos _).le)
    ⟨u, right_mem_Icc.mpr hu.le, exp_pos _⟩

private lemma scale_remainder (u : ℝ) :
    (∫ x in (0:ℝ)..u, (u-x)*exp (x^2/2)) = u * ouScale u - (exp (u^2/2) - 1) := by
  have hu : Continuous (fun x : ℝ => u*exp (x^2/2)) := by fun_prop
  have hx : Continuous (fun x : ℝ => x*exp (x^2/2)) := by fun_prop
  have he : (∫ x in (0:ℝ)..u, x*exp (x^2/2)) = exp (u^2/2) - 1 := by
    have hd (x : ℝ) : HasDerivAt (fun y : ℝ => exp (y^2/2)) (x*exp (x^2/2)) x := by
      convert (((hasDerivAt_id' x).pow 2).div_const 2).exp using 1
      simp
      ring
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => exp (y^2/2)) (fun x _ => hd x) (hx.intervalIntegrable 0 u)
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (hu.intervalIntegrable _ _) (hx.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, he]
  rfl

/-- A linear majorant for the exponent gives an elementary antiderivative
for the upper envelope of the exact remainder. -/
private lemma scale_envelope {u : ℝ} (hu : 0 < u) :
    (∫ x in (0:ℝ)..u, (u-x)*exp (u*x/2)) ≤ 4 / u^2 * exp (u^2/2) := by
  let G (x : ℝ) := (2*(u-x)/u + 4/u^2)*exp (u*x/2)
  have hc : Continuous (fun x : ℝ => (u-x)*exp (u*x/2)) := by fun_prop
  have hd (x : ℝ) : HasDerivAt G ((u-x)*exp (u*x/2)) x := by
    have h₁ := ((((hasDerivAt_id' x).const_sub u).const_mul 2).div_const u).add_const (4/u^2)
    have h₂ := (((hasDerivAt_id' x).const_mul u).div_const 2).exp
    convert h₁.mul h₂ using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G) (fun x _ => hd x)
    (hc.intervalIntegrable _ _)]
  have he : G u = 4/u^2 * exp (u^2/2) := by simp [G, pow_two]
  rw [he]
  apply sub_le_self
  simp only [G, sub_zero]
  positivity

private lemma scale_twosided {u : ℝ} (hu : 0 < u) :
    exp (u^2/2) - 1 ≤ u*ouScale u ∧
    u*ouScale u - exp (u^2/2) ≤ 4/u^2 * exp (u^2/2) := by
  have h₀ : 0 ≤ ∫ x in (0:ℝ)..u, (u-x)*exp (x^2/2) :=
    intervalIntegral.integral_nonneg hu.le fun x hx =>
      mul_nonneg (sub_nonneg.mpr hx.2) (exp_pos _).le
  have h₁ : (∫ x in (0:ℝ)..u, (u-x)*exp (x^2/2)) ≤
      ∫ x in (0:ℝ)..u, (u-x)*exp (u*x/2) := by
    apply intervalIntegral.integral_mono_on hu.le
      ((by fun_prop : Continuous (fun x : ℝ => (u-x)*exp (x^2/2))).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun x : ℝ => (u-x)*exp (u*x/2))).intervalIntegrable _ _)
    intro x hx
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hx.2)
    exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hx.2 hx.1])
  rw [scale_remainder] at h₀ h₁
  exact ⟨sub_nonneg.mp h₀, by linarith [h₁.trans (scale_envelope hu)]⟩

/-- Explicit relative error for the scale function on the full positive ray. -/
theorem ouScale_bound {u : ℝ} (hu : 0 < u) :
    |u * ouScale u / exp (u^2/2) - 1| ≤ 4 / u^2 := by
  obtain ⟨hl,hr⟩ := scale_twosided hu
  rw [div_sub_one (exp_pos _).ne', abs_div, abs_of_pos (exp_pos _),
    div_le_iff₀ (exp_pos _), abs_le]
  have h : 1 ≤ 4/u^2 * exp (u^2/2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < u^2)]
    nlinarith [add_one_le_exp (u^2/2)]
  exact ⟨by linarith, hr⟩

/-- Explicit relative error for the reciprocal scale in the cycle tail. -/
theorem ouScale_reciprocal {u : ℝ} (hu : 2 ≤ u) :
    |exp (u^2/2) / (u * ouScale u) - 1| ≤ 4 / u^2 := by
  have hpos : 0 < u := by linarith
  have hp := mul_pos hpos (ouScale_pos hpos)
  obtain ⟨hl,hr⟩ := scale_twosided hpos
  rw [div_sub_one hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
  constructor
  · rcases le_total (u * ouScale u) (exp (u^2/2)) with h|h
    · have hnn : 0 ≤ 4/u^2 * (u * ouScale u) := mul_nonneg (by positivity) hp.le
      linarith
    · linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4/u^2)]
  · have h : 1 ≤ 4/u^2 * (u * ouScale u) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < u^2)]
      nlinarith [add_one_le_exp (u^2/2)]
    linarith

end Lacunary
