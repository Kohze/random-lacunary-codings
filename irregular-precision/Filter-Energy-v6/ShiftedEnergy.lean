import ChannelOscillation
import Mathlib.MeasureTheory.Group.Integral

open MeasureTheory Real Filter
noncomputable section
namespace Irregular

def shiftedInput (F : ℝ → ℂ) (K : ℝ → ℝ) (z u : ℝ) : ℂ := F u * (K (z-u):ℂ)

theorem shifted_square (F : ℝ → ℂ) (K : ℝ → ℝ) (z u : ℝ) :
    ‖shiftedInput F K z u‖^2 = ‖F u‖^2 * K (z-u)^2 := by
  rw [shiftedInput,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem shifted_energy {F : ℝ → ℂ} {K : ℝ → ℝ}
    (hf : Measurable F) (hk : Measurable K)
    (hi : Integrable (fun u => ‖F u‖^2)) (hj : Integrable (fun y => K y ^ 2)) :
    (∀ᵐ z, Integrable (fun u => ‖shiftedInput F K z u‖^2)) ∧
    Integrable (fun z => ∫ u, ‖shiftedInput F K z u‖^2) ∧
    (∫ z, ∫ u, ‖shiftedInput F K z u‖^2) = (∫ u, ‖F u‖^2) * ∫ y, K y^2 := by
  let W := fun w : ℝ × ℝ => ‖shiftedInput F K w.2 w.1‖^2
  have hw : Measurable W := by unfold W shiftedInput; fun_prop
  have he (u : ℝ) : (∫ z, W (u,z)) = ‖F u‖^2 * ∫ y, K y^2 := by
    simp only [W,shifted_square]
    rw [integral_const_mul]
    exact congrArg _ (integral_sub_right_eq_self (fun y => K y^2) u)
  have ht : Integrable W (volume.prod volume) := by
    apply (integrable_prod_iff hw.aestronglyMeasurable).mpr
    constructor
    · apply ae_of_all
      intro u
      simp only [W,shifted_square,sub_eq_add_neg]
      exact ((measurePreserving_add_right volume (-u)).integrable_comp_of_integrable hj).const_mul _
    have h₀ (w) : ‖W w‖ = W w := by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change Integrable (fun u => ∫ z, ‖W (u,z)‖)
    simp only [h₀,he]
    exact hi.mul_const _
  refine ⟨ht.prod_left_ae,ht.integral_prod_right,?_⟩
  rw [← integral_integral_swap (f:=fun u z => ‖shiftedInput F K z u‖^2) ht]
  change (∫ u, ∫ z, W (u,z)) = _
  simp only [he,integral_mul_const]

end Irregular
