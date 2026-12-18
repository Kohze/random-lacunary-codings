import ScalePassage
open MeasureTheory Real Set Filter
noncomputable section
namespace Lacunary

def shiftDensity (x z : ℝ) : ℝ := exp (x*z - z^2/2)

private lemma shift_density_eq (x z : ℝ) :
    shiftDensity x z = exp (x^2/2) * exp (-(1/2:ℝ) * (x-z)^2) := by
  rw [shiftDensity, ← exp_add]
  congr 1
  ring

theorem shiftDensity_integrable (x : ℝ) : Integrable (shiftDensity x) := by
  have hi : Integrable (fun z : ℝ => exp (-(1/2:ℝ)*z^2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  rw [show shiftDensity x = fun z => exp (x^2/2) * exp (-(1/2:ℝ) * (x-z)^2) from
    funext (shift_density_eq x)]
  exact (hi.comp_sub_left x).const_mul _

theorem shiftDensity_integral (x : ℝ) :
    (∫ z in Ici (0:ℝ), shiftDensity x z) = exp (x^2/2) * ouGaussianMass x := by
  rw [show shiftDensity x = fun z => exp (x^2/2) * exp (-(1/2:ℝ) * (x-z)^2) from
    funext (shift_density_eq x), integral_const_mul,ouGaussianMass,
    ← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
    ← integral_sub_left_eq_self ((Iic x).indicator (fun z : ℝ => exp (-(1/2:ℝ)*z^2))) volume x]
  congr 2
  funext z
  by_cases h : 0 ≤ z
  · rw [indicator_of_mem (show z ∈ Ici (0:ℝ) from h),
        indicator_of_mem (show x-z ∈ Iic x from sub_le_self _ h)]
  rw [indicator_of_notMem (show z ∉ Ici (0:ℝ) from h),
      indicator_of_notMem (show x-z ∉ Iic x by simp [h])]

theorem shiftDensity_mono {x y z : ℝ} (hxy : x ≤ y) (hz : 0 ≤ z) :
    shiftDensity x z ≤ shiftDensity y z := by
  exact exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_right hxy hz) le_rfl)

theorem shiftDensity_diff_mono {x y z h : ℝ} (hxy : x ≤ y) (hz : 0 ≤ z) (hh : 0 ≤ h) :
    shiftDensity (x+h) z - shiftDensity x z ≤ shiftDensity (y+h) z - shiftDensity y z := by
  have he (v : ℝ) : shiftDensity (v+h) z - shiftDensity v z =
      shiftDensity v z * (exp (h*z)-1) := by
    unfold shiftDensity
    rw [mul_sub,mul_one,← exp_add]
    congr 2
    ring
  rw [he,he]
  exact mul_le_mul_of_nonneg_right (shiftDensity_mono hxy hz)
    (sub_nonneg.mpr (one_le_exp_iff.mpr (mul_nonneg hh hz)))

end Lacunary
