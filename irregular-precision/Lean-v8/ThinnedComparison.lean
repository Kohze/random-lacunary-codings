import RevealedScale

open Filter MeasureTheory ProbabilityTheory Real Finset
open scoped Topology
noncomputable section
namespace Irregular

/-- The finite-experiment filter estimates and a coupled score law suffice.
    The conclusion concerns conditional laws for almost every report. -/
theorem thinned_conditional_comparison {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X μ)
    (hl : ∀ k, HasLaw (X k) (gaussianReal 0 1) μ)
    (q : Resets) (O : Set ℕ) (I v χ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (L L' A A' : ℕ → Ω → ℝ) (E : ℕ → Set Ω)
    (hs : Summable fun j => μ.real (E j))
    (hL : ∀ j : ℕ, 1 ≤ j → ∀ ω ∉ E j, L j ω = L' j ω)
    (hA : ∀ j : ℕ, 1 ≤ j → ∀ ω ∉ E j, |A j ω - A' j ω| ≤ 1/(j:ℝ)^2)
    (hf : EndpointCoupling μ X L' O 0 I (√v))
    (hg : EndpointCoupling μ X A' Set.univ 1 χ τ)
    {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (hd : 4*q.δ*(1+χ+M) < χ-γ) (hx : γ < χ) (hq : ∀ j : ℕ, q.g j ≤ γ*j)
    (hp : ∀ᵐ ω ∂μ, ∀ j : ℕ, 1 ≤ j → j ∈ O → L j ω ≤ M)
    (hLm : ∀ j, Measurable (L j)) (hAm : ∀ j, Measurable (A j))
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ᵐ ω ∂μ, ∀ j : ℕ, 1 ≤ j → |A j ω| ≤ K)
    {Y B : Type*} [MeasurableSpace B] [MeasurableSpace Y]
    [Countable Y] [MeasurableSingletonClass Y]
    (ν : Measure B) [IsProbabilityMeasure ν]
    (p : ℕ → Measure Y) [∀ i, IsProbabilityMeasure (p i)]
    (Z : Ω → B × (ℕ → Y)) (hz : Measurable Z)
    (hlegal : ∀ᵐ z ∂μ.map Z, z.2 ∈ legal p)
    {D : Type*} [MeasurableSpace D] (f : B → D) (hproj : Measurable f)
    (Q : Kernel D (ℕ → Y)) [IsMarkovKernel Q]
    (he : (μ.map Z).map (Prod.map f id) = ν.map f ⊗ₘ Q)
    {C : ℝ} (hc : 0 ≤ C) (first : ℕ → ℝ)
    (h₀ : ∀ m, 0 ≤ first m) (h₁ : Tendsto first atTop (𝓝 0))
    (hfilter : ∀ᶠ m in atTop, pathFilter μ (sparseResets q) (maskedSum L O)
      (maskedSum A (hiddenDates q)ᶜ) m
      ((ν.prod (Measure.infinitePi p)).map (sideDrop ((sparseResets q).s m))) (sideDrop ((sparseResets q).s m) ∘ Z)
      (stepCost C (first m) ((sparseResets q).s m)))
    (hsum : Summable (maskedMass q O I v χ τ)) :
    ∀ᵐ b ∂ν.map f, conditionalConclusion p (Q b) := by
  refine copied_projected_comparison hm hi hl (sparseResets q) O I v χ hτ L L' A A' E
    hs hL hA hf hg hγ hM hd hx hq hp hLm (maskedSum A (hiddenDates q)ᶜ) ?_ ?_
    ν p Z hz hlegal f hproj Q he hc first h₀ h₁ hfilter ((thinning_iff q O I v χ τ).mpr hsum)
  · intro t
    exact Finset.measurable_fun_sum _ (fun j _ => hAm j)
  filter_upwards [hbound] with ω h
  exact ⟨_,mul_nonneg hK (sparse_rate_pos q).le,revealed_error q A ω hK h⟩

end Irregular
