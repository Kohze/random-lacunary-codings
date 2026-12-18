import Tensor

open MeasureTheory ProbabilityTheory Real Set Filter
noncomputable section
namespace Irregular
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The conditional success probability given the early coordinates x.
The auxiliary variables y and the fresh standard normal are integrated out. -/
def averagedTail (ν : Measure Y) (f : X × Y → ℝ) (x : X) : ℝ :=
  ∫ y, normalTail (f (x,y)) ∂ν

theorem averagedTail_field (ν : Measure Y) [IsProbabilityMeasure ν]
    {f : X × Y → ℝ} (hf : Measurable f) :
    UnitField (averagedTail ν f) :=
  (field_normal hf).integrate ν

/-- The first event uses only the old coordinates x. The second compares a
measurable barrier depending on (x,y) with the independent Gaussian coordinate.
The joint probability is a restricted integral of the averaged tail. -/
theorem mixed_crossing (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    {A : Set X} (hA : MeasurableSet A) {f : X × Y → ℝ} (hf : Measurable f) :
    let ρ := (μ.prod ν).prod (gaussianReal 0 1)
    let E := {p : (X × Y) × ℝ | p.1.1 ∈ A}
    let F := {p : (X × Y) × ℝ | f p.1 < p.2}
    ρ.real E = μ.real A ∧ ρ.real F = (∫ x, averagedTail ν f x ∂μ) ∧
      ρ.real (E ∩ F) = (∫ x in A, averagedTail ν f x ∂μ) := by
  intro ρ E F
  let U : Set (X × Y) := Prod.fst ⁻¹' A
  have hu : MeasurableSet U := hA.preimage measurable_fst
  have he : MeasurableSet E := hu.preimage measurable_fst
  have hg : MeasurableSet F := measurableSet_lt (hf.comp measurable_fst) measurable_snd
  have hi := (field_normal hf).intg (μ.prod ν)
  refine ⟨?_, ?_, ?_⟩
  · have eq : E = (A ×ˢ (univ : Set Y)) ×ˢ (univ : Set ℝ) := by
      ext p
      simp [E]
    unfold ρ
    rw [eq, measureReal_prod_prod, measureReal_prod_prod, probReal_univ, probReal_univ,
      mul_one, mul_one]
  · change freshCrossing (μ.prod ν) f = _
    rw [freshCrossing_as_integral _ hf, integral_prod _ hi]
    rfl
  · have hi' : Integrable ((E ∩ F).indicator (1 : (X × Y) × ℝ → ℝ)) ρ :=
      (integrable_const (1 : ℝ)).indicator (he.inter hg)
    rw [← integral_indicator_one (he.inter hg), integral_prod _ hi']
    let H : X × Y → ℝ := fun p => normalTail (f p)
    have ha (p : X × Y) :
        (∫ z, (E ∩ F).indicator (1 : (X × Y) × ℝ → ℝ) (p,z) ∂gaussianReal 0 1) =
          U.indicator H p := by
      by_cases hp : p.1 ∈ A
      · rw [indicator_of_mem (show p ∈ U from hp)]
        rw [show (fun z => (E ∩ F).indicator (1 : (X × Y) × ℝ → ℝ) (p,z)) =
              (Ioi (f p)).indicator (1 : ℝ → ℝ) by
          funext z
          simp [Set.indicator, E,F,hp]]
        exact integral_indicator_one measurableSet_Ioi
      · simp [U, E,F,Set.indicator,hp]
    refine (integral_congr_ae (ae_of_all (μ.prod ν) ha)).trans ?_
    rw [integral_prod _ (hi.indicator hu), ← integral_indicator hA]
    apply integral_congr_ae
    refine ae_of_all μ fun x => ?_
    by_cases hx : x ∈ A
    · simp [U, Set.indicator,hx,averagedTail]
    · simp [U, Set.indicator,hx]

end Irregular
