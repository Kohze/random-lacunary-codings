import FilterData
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem integrate_square (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {Z : X × Y → ℝ} {H : X → ℝ} (hz : Measurable Z) (hi : Integrable H μ)
    (hb : ∀ᵐ x ∂μ, Integrable (fun y => Z (x,y)^2) ν ∧
      (∫ y, Z (x,y)^2 ∂ν) ≤ H x) :
    Integrable (fun w => Z w^2) (μ.prod ν) ∧
    (∫ w, Z w^2 ∂μ.prod ν) ≤ ∫ x, H x ∂μ := by
  have hm := (hz.pow_const 2).stronglyMeasurable
  have hx : Integrable (fun x => ∫ y, Z (x,y)^2 ∂ν) μ := by
    refine hi.mono' hm.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [hb] with x h
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact h.2
  have h : Integrable (fun w => Z w ^ 2) (μ.prod ν) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨hb.mono fun _ h => h.1,?_⟩
    have he (a : ℝ) : ‖a^2‖ = a^2 := abs_of_nonneg (sq_nonneg _)
    simpa only [he] using hx
  refine ⟨h,?_⟩
  rw [integral_prod _ h]
  exact integral_mono_ae hx hi (hb.mono fun _ h => h.2)

theorem refresh_square (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {f : X × Y → X} (hp : MeasurePreserving f (μ.prod ν) μ)
    {Z : X → ℝ} {H : X → ℝ} (hz : Measurable Z) (hi : Integrable H μ)
    (hb : ∀ᵐ x ∂μ, Integrable (fun y => Z (f (x,y))^2) ν ∧
      (∫ y, Z (f (x,y))^2 ∂ν) ≤ H x) :
    Integrable (fun w => Z w^2) μ ∧ (∫ w, Z w^2 ∂μ) ≤ ∫ x, H x ∂μ := by
  obtain ⟨hj,he⟩ := integrate_square μ ν (hz.comp hp.measurable) hi hb
  have hm := (hz.pow_const 2).aestronglyMeasurable (μ:=Measure.map f (μ.prod ν))
  have ht := (integrable_map_measure hm hp.measurable.aemeasurable).mpr hj
  have hu := integral_map hp.measurable.aemeasurable hm
  rw [hp.map_eq] at ht hu
  exact ⟨ht,hu.trans_le he⟩

end Irregular
