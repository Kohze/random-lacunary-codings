import ScalePassage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open MeasureTheory Real Set Filter
noncomputable section
namespace Lacunary

def ouPotential (x : ℝ) : ℝ := -ouPassage 0 x
private lemma mass_derivative (x : ℝ) :
    HasDerivAt ouGaussianMass (exp (-(1/2 : ℝ) * x^2)) x := by
  let f (z : ℝ) := exp (-(1/2 : ℝ) * z^2)
  have hc : Continuous f := by unfold f; fun_prop
  have hi : Integrable f := integrable_exp_neg_mul_sq (by norm_num)
  have he : ouGaussianMass = fun b => (∫ v in (0:ℝ)..b, f v) + ouGaussianMass 0 := by
    funext b
    rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
    exact (sub_add_cancel _ _).symm
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const _

private lemma passage_continuous : Continuous (fun v => exp (v^2/2) * ouGaussianMass v) := by
  have hc : Continuous ouGaussianMass := continuous_iff_continuousAt.mpr fun x =>
    (mass_derivative x).continuousAt
  fun_prop


private lemma passage_derivative (y x : ℝ) :
    HasDerivAt (ouPassage y) (2 * -(exp (x^2/2) * ouGaussianMass x)) x := by
  have hc := passage_continuous
  exact (intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable x y)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul _


theorem potential_mass_reflection (x : ℝ) :
    ouGaussianMass x + ouGaussianMass (-x) = √(2 * π) := by
  let f (z : ℝ) := exp (-(1/2 : ℝ) * z^2)
  have hi : Integrable f := integrable_exp_neg_mul_sq (by norm_num)
  have hm : ouGaussianMass (-x) = ∫ z in Ioi x, f z := by
    simpa [f, ouGaussianMass] using integral_comp_neg_Iic (-x) f
  rw [hm]
  change (∫ z in Iic x, f z) + _ = _
  rw [intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn]
  simpa only [show π / (1/2 : ℝ) = 2 * π by ring] using integral_gaussian (1/2)


theorem ouPotential_deriv (x : ℝ) :
    HasDerivAt ouPotential (2 * (exp (x^2/2) * ouGaussianMass x)) x := by
  convert (passage_derivative 0 x).neg using 1
  · rfl
  ring

theorem ouPotential_equation (x : ℝ) :
    HasDerivAt (deriv ouPotential) (x * deriv ouPotential x + 2) x := by
  have he : deriv ouPotential = fun v => -(deriv (ouPassage 0) v) := by
    funext v
    exact (passage_derivative 0 v).neg.deriv.trans
      (congrArg Neg.neg (passage_derivative 0 v).deriv.symm)
  rw [he]
  convert (ouPassage_equation 0 x).2.neg using 1
  ring

theorem ouPotential_third (x : ℝ) :
    HasDerivAt (deriv (deriv ouPotential))
      (deriv ouPotential x + x * deriv (deriv ouPotential) x) x := by
  have he : deriv (deriv ouPotential) = fun v => v * deriv ouPotential v + 2 := by
    funext v
    exact (ouPotential_equation v).deriv
  rw [he]
  convert ((hasDerivAt_id' x).mul (ouPotential_equation x)).add_const 2 using 1
  ring

private lemma mass_nonneg (x : ℝ) : 0 ≤ ouGaussianMass x :=
  integral_nonneg fun _ => (exp_pos _).le

theorem ouPotential_mono : Monotone ouPotential := by
  refine monotone_of_deriv_nonneg (fun x => (ouPotential_deriv x).differentiableAt) ?_
  intro x
  rw [(ouPotential_deriv x).deriv]
  have h := mass_nonneg x
  positivity

theorem ouPotential_d1 (x : ℝ) : |deriv ouPotential x| ≤ 6 * exp (x^2/2) := by
  rw [abs_of_nonneg (ouPotential_mono.deriv_nonneg (x := x)), (ouPotential_deriv x).deriv]
  have hm : ouGaussianMass x ≤ 3 := by
    have h : √(2*π) ≤ 3 := (sqrt_le_left (by norm_num)).mpr (by linarith [Real.arctan_le_self (x := 1) zero_le_one, arctan_one])
    linarith [potential_mass_reflection x,mass_nonneg (-x)]
  nlinarith [mul_le_mul_of_nonneg_left hm (exp_pos (x^2/2)).le]

theorem ouPotential_d2 (x : ℝ) :
    |deriv (deriv ouPotential) x| ≤ 8 * (1+|x|) * exp (x^2/2) := by
  rw [(ouPotential_equation x).deriv]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := one_le_exp_iff.mpr (show (0:ℝ) ≤ x^2/2 by positivity)
  nlinarith [mul_le_mul_of_nonneg_left (ouPotential_d1 x) (abs_nonneg x),
    mul_nonneg (abs_nonneg x) (exp_pos (x^2/2)).le]

theorem ouPotential_d3 (x : ℝ) :
    |deriv (deriv (deriv ouPotential)) x| ≤ 14 * (1+|x|)^2 * exp (x^2/2) := by
  rw [(ouPotential_third x).deriv]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h := mul_le_mul_of_nonneg_left (ouPotential_d2 x) (abs_nonneg x)
  nlinarith only [h,ouPotential_d1 x, mul_nonneg (abs_nonneg x) (exp_pos (x^2/2)).le,
    mul_nonneg (sq_nonneg |x|) (exp_pos (x^2/2)).le,exp_pos (x^2/2)]

end Lacunary
