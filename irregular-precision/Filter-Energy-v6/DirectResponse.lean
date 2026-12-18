import KernelEnergy
import Mathlib.MeasureTheory.Measure.Haar.Unique

open MeasureTheory Real Filter
noncomputable section
namespace Irregular

theorem kernel_majorant {F : ℝ → ℂ} {K : ℝ → ℝ}
    (hf : Measurable F) (hk : Measurable K) (hp : ∀ y, 0 ≤ K y)
    (hi : Integrable (fun u => ‖F u‖^2)) (hj : Integrable K) :
    (∀ᵐ z : ℝ, Integrable (fun u => ‖F u‖^2 * K (z-u))) ∧
    Integrable (fun z => ∫ u, ‖F u‖^2 * K (z-u)) ∧
    (∫ z, ∫ u, ‖F u‖^2 * K (z-u)) = (∫ u, ‖F u‖^2) * ∫ y, K y := by
  let W := fun w : ℝ × ℝ => ‖F w.1‖^2 * K (w.2-w.1)
  have hw : Measurable W := by unfold W; fun_prop
  have he (u : ℝ) : (∫ z, W (u,z)) = ‖F u‖^2 * ∫ y, K y := by
    simp only [W]
    rw [integral_const_mul]
    exact congrArg _ (integral_sub_right_eq_self K u)
  have ht : Integrable W (volume.prod volume) := by
    apply (integrable_prod_iff hw.aestronglyMeasurable).mpr
    constructor
    · apply ae_of_all
      intro u
      simp only [W,sub_eq_add_neg]
      exact ((measurePreserving_add_right volume (-u)).integrable_comp_of_integrable hj).const_mul _
    have h₀ (w) : ‖W w‖ = W w := by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ W w from mul_nonneg (sq_nonneg _) (hp _))]
    change Integrable (fun u => ∫ z, ‖W (u,z)‖)
    simp only [h₀,he]
    exact hi.mul_const _
  refine ⟨ht.prod_left_ae,ht.integral_prod_right,?_⟩
  rw [← integral_integral_swap (f:=fun u z => ‖F u‖^2 * K (z-u)) ht]
  change (∫ u, ∫ z, W (u,z)) = _
  simp only [he,integral_mul_const]

/-- The total mass of the kernel can be strictly less than one. -/
theorem direct_response {F h : ℝ → ℂ} {K : ℝ → ℝ} (s z x : ℝ)
    (hp : ∀ y, 0 ≤ K y) (hj : Integrable K) (hm : (∫ y, K y) ≤ 1)
    {H : ℝ} (hh : ∀ y, ‖h y‖ ≤ H)
    (ht : Integrable (fun u => ‖F u‖^2 * K (z-u)))
    (hu : Integrable (logSignal (shiftedInput F K z) h s x)) :
    ‖∫ u, logSignal (shiftedInput F K z) h s x u‖^2 ≤
      H^2 * ∫ u, ‖F u‖^2 * K (z-u) := by
  let g := logSignal (shiftedInput F K z) h s x
  let r := ‖∫ u, g u‖
  have h₀ : 0 ≤ r := norm_nonneg _
  have hk : Integrable (fun u => K (z-u)) :=
    (volume.measurePreserving_sub_left z).integrable_comp_of_integrable hj
  have ha : (∫ u, 2*r*‖g u‖) ≤
      ∫ u, H^2 * (‖F u‖^2 * K (z-u)) + r^2 * K (z-u) := by
    apply integral_mono (hu.norm.const_mul _) ((ht.const_mul _).add (hk.const_mul _))
    intro u
    change 2*r*‖g u‖ ≤ _
    have hd : ‖g u‖ ≤ H * (‖F u‖ * K (z-u)) := by
      unfold g logSignal shiftedInput
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp _)]
      exact mul_le_mul_of_nonneg_right (hh _) (mul_nonneg (norm_nonneg _) (hp _))
    apply (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2*r)).trans
    simp only [Pi.add_apply]
    linarith only [mul_nonneg (sq_nonneg (H*‖F u‖-r)) (hp (z-u))]
  rw [integral_const_mul,integral_add (ht.const_mul _) (hk.const_mul _),integral_const_mul,
    integral_const_mul,integral_sub_left_eq_self] at ha
  have hb : r ≤ ∫ u, ‖g u‖ := norm_integral_le_integral_norm _
  change r^2 ≤ _
  linarith only [ha,mul_le_mul_of_nonneg_left hb h₀,mul_le_mul_of_nonneg_left hm (sq_nonneg r)]

end Irregular
