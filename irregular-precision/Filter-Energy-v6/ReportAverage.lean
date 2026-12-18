import BoundResponse
open MeasureTheory Real
noncomputable section
namespace Irregular

theorem report_integral {m : Measure ℝ} {ψ : ℝ → ℝ}
    (hp : Measurable ψ) (hn : ∀ x, 0 ≤ ψ x)
    (hm : m = volume.withDensity (fun x => ENNReal.ofReal (ψ x)))
    {E : Set ℝ} (he : MeasurableSet E) (R : ℝ → ℝ) :
    (∫ x in E, R x ∂m) = ∫ x in E, R x * ψ x := by
  rw [hm,setIntegral_withDensity_eq_setIntegral_toReal_smul hp.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ he]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (hn x),smul_eq_mul,mul_comm]

/-- A conditional response on a true report fiber equals its log-density
    integral pointwise in the report, even if the fiber has zero mass. -/
theorem report_average {κ : Type*} {m : Measure ℝ} [IsProbabilityMeasure m]
    (d : Reading m κ) {a b : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ}
    (hp : Measurable ψ) (hi : Integrable ψ) (hn : ∀ x, 0 ≤ ψ x)
    (hs : ∀ x, x ∉ Set.Icc a b → ψ x = 0)
    (hm : m = volume.withDensity (fun x => ENNReal.ofReal (ψ x)))
    {R : ℝ → ℝ} (hr : Measurable R) {B : ℝ} (hb : ∀ x, |R x| ≤ B) (x : ℝ) :
    readResponse (some d) R x =
      ∫ u, R (exp u) * logBin ψ (fun i => {v | d.g v = i}) (d.g x) u := by
  let E := {v | d.g v = d.g x}
  have he : MeasurableSet E := d.ht _ (d.hg x)
  have hq : m.real E = ∫ v in E, ψ v := by
    simpa only [setIntegral_const,smul_eq_mul,mul_one,one_mul] using
      report_integral hp hn hm he (fun _ => 1)
  let K := binDensity volume (logDensity ψ) (exp ⁻¹' E)
  change (∫ v in E, R v ∂m) / m.real E = ∫ u, R (exp u) * K u
  rw [report_integral hp hn hm he R,hq]
  by_cases h : (∫ v in E, ψ v) = 0
  · have hz (u) : K u = 0 := by simp [K,binDensity,log_bin_mass ha hs he,h]
    simp [h,hz]
  have ht := (posterior_bin ha hp hi hn hs he (hr.comp measurable_exp)
    (fun u => hb (exp u))).2.2
  apply (div_eq_iff h).mpr
  rw [mul_comm]
  refine Eq.trans ?_ ht
  apply integral_congr_ae
  filter_upwards with v
  by_cases hv : v ∈ Set.Icc a b
  · simp [Real.exp_log (ha.trans_le hv.1)]
  simp [hs v hv]

end Irregular
