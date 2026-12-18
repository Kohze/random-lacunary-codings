import BlockApplication

open MeasureTheory
noncomputable section
namespace Irregular

variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]

/-- Reassemble independent reference prefixes and suffixes in a product
    with the non-letter variables. The sectionwise integrability premise
    is essential when the latter carry an infinite measure. -/
theorem history_transfer (μ : Measure Ω) [SFinite μ]
    (q : ℕ → Measure A) [∀ i, IsProbabilityMeasure (q i)] (s : ℕ)
    (F G : Ω × (ℕ → A) → ℝ) {C : ℝ} (hf : Measurable F)
    (hg : Integrable (fun z => G z ^ 2) (μ.prod (Measure.infinitePi q)))
    (h : ∀ᵐ w ∂Measure.infinitePi q,
      Integrable (fun z : Ω × (ℕ → A) => F (z.1, spliceWord s (w,z.2)) ^ 2)
        (μ.prod (Measure.infinitePi q)) ∧
      (∫ z, F (z.1, spliceWord s (w,z.2)) ^ 2 ∂μ.prod (Measure.infinitePi q)) ≤
        C * ∫ v, G (v,w) ^ 2 ∂μ) :
    Integrable (fun z => F z ^ 2) (μ.prod (Measure.infinitePi q)) ∧
    (∫ z, F z ^ 2 ∂μ.prod (Measure.infinitePi q)) ≤
      C * ∫ z, G z ^ 2 ∂μ.prod (Measure.infinitePi q) := by
  let Q := Measure.infinitePi q
  let P := μ.prod Q
  let H := fun z : (ℕ → A) × Ω × (ℕ → A) => (z.2.1, spliceWord s (z.1,z.2.2))
  have hp : MeasurePreserving H (Q.prod P) P := by
    have hw : MeasurePreserving Prod.swap (Q.prod μ) (μ.prod Q) :=
      Measure.measurePreserving_swap
    exact ((MeasurePreserving.id μ).prod (splice_preserves q s)).comp
      ((measurePreserving_prodAssoc μ Q Q).comp
        ((hw.prod (MeasurePreserving.id Q)).comp ((measurePreserving_prodAssoc Q μ Q).symm _)))
  let Y := fun z => F z ^ 2
  let W := Y ∘ H
  have hy : Measurable Y := hf.pow_const 2
  have hm : Measurable W := hy.comp hp.measurable
  have hm₁ := hg.integral_prod_right.const_mul C
  have h₁ : Integrable (fun w => ∫ z, W (w,z) ∂P) Q := by
    refine hm₁.mono' (hm.stronglyMeasurable.integral_prod_right' (ν:=P)).aestronglyMeasurable ?_
    filter_upwards [h] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun z =>
      show 0 ≤ W (w,z) from sq_nonneg _)]
    exact hw.2
  have h₂ : Integrable W (Q.prod P) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨h.mono fun _ hw => hw.1,?_⟩
    have he (z) : ‖W z‖ = W z := abs_of_nonneg (sq_nonneg _)
    change Integrable (fun w => ∫ z, ‖W (w,z)‖ ∂P) Q
    simp only [he]
    exact h₁
  have hi : Integrable Y (Measure.map H (Q.prod P)) :=
    (integrable_map_measure hy.aestronglyMeasurable hp.measurable.aemeasurable).mpr h₂
  rw [hp.map_eq] at hi
  have he : (∫ z, Y z ∂P) = ∫ z, W z ∂Q.prod P :=
    (congrArg (fun ν => ∫ z, Y z ∂ν) hp.map_eq.symm).trans
      (integral_map hp.measurable.aemeasurable hy.aestronglyMeasurable)
  refine ⟨hi,?_⟩
  change (∫ z, Y z ∂P) ≤ C * ∫ z, G z ^ 2 ∂P
  rw [he,integral_prod _ h₂,integral_prod_symm _ hg,← integral_const_mul]
  exact integral_mono_ae h₁ hm₁ (h.mono fun _ hw => hw.2)

end Irregular
