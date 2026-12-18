import RecordBound
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
variable {ι : Type*} (d : FilterChain p q κ)

variable {C : ℝ} [Countable A] [MeasurableSingletonClass A]

/-- Only the retained probability of the observable event has to be
    represented on the reference space. No adapted version of the
    individual innovations on that smaller space is needed. -/
theorem observable_comparison {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (b : Budget d ι C) (hi : Integrable d.opening (recordLaw p q))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → X) (R : Scales × Letters A → X)
    (E : Set X) (live bad : Set Ω) (n : ℕ) (hdead : liveᶜ ⊆ bad)
    (hlaw : μ.real (W ⁻¹' E ∩ live) =
      ∫ w in R ⁻¹' E, d.H b n w ∂recordLaw p q) :
    μ.real (W ⁻¹' E) ≤ (recordLaw p q).real (R ⁻¹' E) +
      (μ.real bad + (∫ w, |d.opening w| ∂recordLaw p q) +
        ∑' j, innovationCost C (d.s 0+j)) := by
  have hs : W ⁻¹' E ⊆ (W ⁻¹' E ∩ live) ∪ bad := by
    intro x hx
    by_cases h : x ∈ live
    · exact Or.inl ⟨hx,h⟩
    exact Or.inr (hdead h)
  refine (measureReal_mono (μ:=μ) hs).trans ((measureReal_union_le _ _).trans ?_)
  rw [hlaw]
  have h := (d.record_bound b hi n (R ⁻¹' E)).2
  have hu := (d.budget_series b).2
  linarith only [h,hu]

end FilterChain
end Irregular
