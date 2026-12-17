import ScaleTail
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open MeasureTheory Real Set
noncomputable section
namespace Lacunary

/-- Left Gaussian integral without the density normalizer. -/
def ouGaussianMass (x : ℝ) : ℝ := ∫ z in Iic x, exp (-(1/2 : ℝ) * z^2)

/-- Candidate upward passage time as a deterministic function of the
starting point x and the upper endpoint y. -/
def ouPassage (y x : ℝ) : ℝ :=
  2 * ∫ v in x..y, exp (v^2/2) * ouGaussianMass v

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

private lemma scale_density_derivative (x : ℝ) :
    HasDerivAt (fun v : ℝ => exp (v^2/2)) (x * exp (x^2/2)) x := by
  convert (((hasDerivAt_id' x).pow 2).div_const 2).exp using 1
  simp
  ring

/-- The scale function is harmonic for the generator (D² - xD)/2. -/
theorem ouScale_equation (x : ℝ) :
    HasDerivAt (deriv ouScale) (x * deriv ouScale x) x := by
  rw [show deriv ouScale = fun v => exp (v^2/2) from
    funext (fun v => (ouScale_derivative v).deriv)]
  exact scale_density_derivative x

private lemma passage_derivative (y x : ℝ) :
    HasDerivAt (ouPassage y) (2 * -(exp (x^2/2) * ouGaussianMass x)) x := by
  have hc := passage_continuous
  exact (intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable x y)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul _

/-- The candidate vanishes at the endpoint and solves Lm = -1.
This verifies the differential equation without applying a stopping theorem. -/
theorem ouPassage_equation (y x : ℝ) :
    ouPassage y y = 0 ∧
    HasDerivAt (deriv (ouPassage y)) (x * deriv (ouPassage y) x - 2) x := by
  refine ⟨by simp [ouPassage], ?_⟩
  rw [show deriv (ouPassage y) = fun v => 2 * -(exp (v^2/2) * ouGaussianMass v) from
    funext (fun v => (passage_derivative y v).deriv)]
  convert ((scale_density_derivative x).mul (mass_derivative x)).neg.const_mul 2 using 1
  rw [← exp_add, show x^2/2 + -(1/2 : ℝ) * x^2 = 0 by ring, exp_zero]
  ring

private lemma mass_reflection (x : ℝ) :
    ouGaussianMass x + ouGaussianMass (-x) = √(2 * π) := by
  let f (z : ℝ) := exp (-(1/2 : ℝ) * z^2)
  have hi : Integrable f := integrable_exp_neg_mul_sq (by norm_num)
  have hm : ouGaussianMass (-x) = ∫ z in Ioi x, f z := by
    simpa [f, ouGaussianMass] using integral_comp_neg_Iic (-x) f
  rw [hm]
  change (∫ z in Iic x, f z) + _ = _
  rw [intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn]
  simpa only [show π / (1/2 : ℝ) = 2 * π by ring] using integral_gaussian (1/2)

/-- The upward passage integral and its reflected return sum exactly
to the cycle normalizer used in the tail bound. -/
theorem ouPassage_sum : ouPassage 1 0 + ouPassage 0 (-1) = ouMean := by
  let F (v : ℝ) := exp (v^2/2) * ouGaussianMass v
  have hc : Continuous F := passage_continuous
  have hr : Continuous (fun x => F (-x)) := by fun_prop
  have ht : (∫ v in (-1:ℝ)..0, F v) = ∫ v in (0:ℝ)..1, F (-v) := by
    rw [intervalIntegral.integral_comp_neg, neg_zero]
  change 2 * (∫ v in (0:ℝ)..1, F v) + 2 * (∫ v in (-1:ℝ)..0, F v) = _
  rw [ht, ← mul_add, ← intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    (hr.intervalIntegrable _ _), ouMean, ouScale, mul_assoc,
    ← intervalIntegral.integral_const_mul (√(2*π))]
  congr 1
  apply intervalIntegral.integral_congr
  intro v _
  simp only [F, neg_sq, ← mul_add, mass_reflection]
  ring

end Lacunary
