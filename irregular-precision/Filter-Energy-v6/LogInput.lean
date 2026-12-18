import WaveResponse
import Mathlib.MeasureTheory.Function.JacobianOneDim

open MeasureTheory Real Set
noncomputable section
namespace Irregular

def logInput (F : ℝ → ℂ) (y : ℝ) : ℂ := F (log y) / (y:ℂ)

theorem log_response (F h : ℝ → ℂ) (L s x : ℝ) :
    response (exp L) (logInput F) h s x =
      ∫ u in Iic L, h (exp (s+u)*x) * F u := by
  rw [response,intervalIntegral.integral_of_le (exp_pos _).le,← image_exp_Iic,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Iic
      (fun u _ => (hasDerivAt_exp u).hasDerivWithinAt) exp_injective.injOn]
  apply setIntegral_congr_fun measurableSet_Iic
  intro u _
  simp only [logInput,log_exp,abs_of_pos (exp_pos u),Complex.real_smul,exp_add]
  rw [show exp s*exp u*x = exp s*x*exp u by ring]
  have he : (exp u:ℂ) ≠ 0 := by exact_mod_cast (exp_pos u).ne'
  field_simp

theorem log_input_energy {F : ℝ → ℂ} (L : ℝ) (hf : Measurable F)
    (hi : Integrable (fun u => ‖F u‖^2))
    (hz : ∀ u, u < -L → F u = 0) :
    MemLp (logInput F) 2 (volume.restrict (Ioc 0 (exp L))) ∧
    (∫ y in (0:ℝ)..exp L, ‖logInput F y‖^2) =
      (∫ u in Iic L, exp (-u) * ‖F u‖^2) ∧
    (∫ u in Iic L, exp (-u) * ‖F u‖^2) ≤ exp L * ∫ u, ‖F u‖^2 := by
  have he : (fun u => |exp u| • ‖logInput F (exp u)‖^2) =
      fun u => exp (-u) * ‖F u‖^2 := by
    ext u
    simp only [smul_eq_mul,logInput,log_exp,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (exp_pos u),exp_neg]
    field_simp
  have hme : Measurable (logInput F) := by
    unfold logInput
    exact (hf.comp Real.measurable_log).div (by fun_prop)
  have hd (u : ℝ) : exp (-u) * ‖F u‖^2 ≤ exp L * ‖F u‖^2 := by
    by_cases h : u < -L
    · simp [hz u h]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (sq_nonneg _)
  have hu : Integrable (fun u => exp (-u) * ‖F u‖^2) := by
    refine (hi.const_mul (exp L)).mono' (by fun_prop) (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _))]
    exact hd u
  refine ⟨(memLp_two_iff_integrable_sq_norm hme.aestronglyMeasurable).mpr ?_,?_,?_⟩
  · change IntegrableOn (fun y => ‖logInput F y‖ ^ 2) (Ioc 0 (exp L))
    rw [← image_exp_Iic, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Iic
      (fun u _ => (hasDerivAt_exp u).hasDerivWithinAt) exp_injective.injOn,he]
    exact hu.integrableOn
  · rw [intervalIntegral.integral_of_le (exp_pos _).le,← image_exp_Iic,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Iic
        (fun u _ => (hasDerivAt_exp u).hasDerivWithinAt) exp_injective.injOn,he]
  apply (setIntegral_le_integral hu
    (ae_of_all _ fun u => mul_nonneg (exp_pos _).le (sq_nonneg _))).trans
  rw [← integral_const_mul]
  exact integral_mono hu (hi.const_mul (exp L)) hd

end Irregular
