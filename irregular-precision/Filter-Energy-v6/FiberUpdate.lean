import ResetIdentity
open MeasureTheory Real
noncomputable section
namespace Irregular

/-- Integrate an actual unobserved multiplier over one report fiber.
    Both sides are unnormalized. This includes null fibers without
    deleting an exceptional event or selecting posterior versions. -/
theorem fiber_update {m : Measure ℝ} {a b : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ}
    (hp : Measurable ψ) (hi : Integrable ψ) (hn : ∀ x, 0 ≤ ψ x)
    (hs : ∀ x, x ∉ Set.Icc a b → ψ x = 0)
    (hm : m = volume.withDensity (fun x => ENNReal.ofReal (ψ x)))
    {E : Set ℝ} (he : MeasurableSet E)
    {f H : ℝ → ℝ} (hf : Measurable f) (hj : Integrable f)
    (hh : Measurable H) {B : ℝ} (hb : ∀ x, |H x| ≤ B) :
    let K := binDensity volume (logDensity ψ) (exp ⁻¹' E)
    (∫ x in E, (∫ u, f u * H (u+log x)) ∂m) = m.real E * ∫ z, spread K f z * H z := by
  intro K
  let φ := fun v => ∫ u, f u * H (u+v)
  have hφ : Measurable φ := by
    have h : Measurable fun z : ℝ × ℝ => f z.2 * H (z.2+z.1) := by fun_prop
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hc (v) : |φ v| ≤ (∫ u, ‖f u‖) * B := by
    rw [← Real.norm_eq_abs,← integral_mul_const]
    refine norm_integral_le_of_norm_le (hj.norm.mul_const B) ?_
    filter_upwards with u
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  have hq : m.real E = ∫ v in E, ψ v := by
    simpa only [setIntegral_const,smul_eq_mul,mul_one,one_mul] using
      report_integral hp hn hm he (fun _ => 1)
  have hk := bin_density_mass volume (logDensity_measurable hp) (logDensity_integrable hi)
    (fun u => mul_nonneg (exp_pos _).le (hn _)) (he.preimage Real.measurable_exp)
  rw [report_integral hp hn hm he _,hq,spread_test (K:=K) hk.1 hk.2.2.1 hf hj hh hb]
  exact (posterior_bin ha hp hi hn hs he hφ hc).2.2

end Irregular
