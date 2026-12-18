import FilterData

open MeasureTheory
noncomputable section
namespace Irregular

/-- Swap the last two coordinates while retaining the first. -/
theorem swap_second {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) (ν : Measure Y) (ξ : Measure Z)
    [SFinite μ] [SFinite ν] [SFinite ξ] :
    MeasurePreserving (fun z : (X × Y) × Z => ((z.1.1,z.2),z.1.2))
      ((μ.prod ν).prod ξ) ((μ.prod ξ).prod ν) := by
  have h : MeasurePreserving Prod.swap (ν.prod ξ) (ξ.prod ν) := Measure.measurePreserving_swap
  exact (MeasurePreserving.symm _ (measurePreserving_prodAssoc μ ξ ν)).comp
    (((MeasurePreserving.id μ).prod h).comp (measurePreserving_prodAssoc μ ν ξ))

/-- Refresh both streams at one common date with the independent product
    of their marginal laws. This includes the initial coordinate j = 0. -/
theorem pair_refresh {A : Type*} [MeasurableSpace A]
    (p : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (p i)]
    (q : ℕ → Measure A) [∀ i, IsProbabilityMeasure (q i)] (j : ℕ) :
    let ν := (Measure.infinitePi p).prod (Measure.infinitePi q)
    MeasurePreserving (fun z : (Scales × Letters A) × (ℝ × A) =>
      (Function.update z.1.1 j z.2.1,Function.update z.1.2 j z.2.2))
      (ν.prod ((p j).prod (q j))) ν := by
  intro ν
  let P := Measure.infinitePi p
  let Q := Measure.infinitePi q
  have h₁ := MeasurePreserving.symm _ (measurePreserving_prodAssoc ν (p j) (q j))
  have h₂ := (swap_second P Q (p j)).prod (MeasurePreserving.id (q j))
  have h₃ := measurePreserving_prodAssoc (P.prod (p j)) Q (q j)
  exact ((resample_letter p j).prod (resample_letter q j)).comp
    (h₃.comp (h₂.comp h₁))

end Irregular
