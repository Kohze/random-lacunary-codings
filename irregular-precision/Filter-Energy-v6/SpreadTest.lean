import BoundResponse
open MeasureTheory Real
noncomputable section
namespace Irregular

/-- Transfer a bounded test through the true convolution. -/
theorem spread_test {K f H : ℝ → ℝ} (hk : Measurable K) (hi : Integrable K)
    (hf : Measurable f) (hj : Integrable f) (hh : Measurable H)
    {B : ℝ} (hb : ∀ x, |H x| ≤ B) :
    (∫ z, spread K f z * H z) = ∫ v, (∫ u, f u * H (u+v)) * K v := by
  let J := fun z : ℝ × ℝ => K (z.2-z.1) * f z.1
  have hm : Measurable J := (hk.comp (measurable_snd.sub measurable_fst)).mul
    (hf.comp measurable_fst)
  have hji : Integrable J (volume.prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with u
      simp only [J,sub_eq_add_neg]
      exact ((measurePreserving_add_right volume (-u)).integrable_comp_of_integrable hi).mul_const _
    have he (u : ℝ) : (∫ z, ‖J (u,z)‖) = (∫ z, ‖K z‖) * ‖f u‖ := by
      simp only [J,norm_mul,integral_mul_const]
      rw [integral_sub_right_eq_self (fun z => ‖K z‖) u]
    simp_rw [he]
    exact hj.norm.const_mul _
  have h₁ : Integrable (fun z => J z * H z.2) (volume.prod volume) := by
    refine (hji.norm.mul_const B).mono' (hm.mul (hh.comp measurable_snd)).aestronglyMeasurable ?_
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  have h₂ : Integrable (fun z : ℝ × ℝ => f z.1 * H (z.1+z.2) * K z.2)
      (volume.prod volume) := by
    have h₃ := hj.mul_prod hi
    refine (h₃.norm.mul_const B).mono' (by fun_prop) ?_
    filter_upwards with z
    simp only [norm_mul]
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left (hb _) (by positivity)
  simp_rw [spread,← integral_mul_const]
  refine Eq.trans (integral_integral_swap (f:=fun u z => J (u,z) * H z) h₁).symm ?_
  refine Eq.trans ?_ (integral_integral_swap (f:=fun u v => f u * H (u+v) * K v) h₂)
  apply integral_congr_ae
  filter_upwards with u
  rw [← integral_sub_right_eq_self (fun v => f u * H (u+v) * K v) u]
  apply integral_congr_ae
  filter_upwards with z
  simp only [J,add_sub_cancel]
  ring

end Irregular
