import ReportGrid

open Filter Real Finset MeasureTheory ProbabilityTheory
noncomputable section
namespace Irregular

/-- Both laws retain the report. Only the test events are disintegrated.
    The score and coupling hypotheses refer to the original common space. -/
theorem copied_report_separation {Ω : Type*} [MeasurableSpace Ω]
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
    {M : ℝ} (hM : 0 ≤ M)
    (hp : ∀ᵐ ω ∂μ, ∀ j : ℕ, 1 ≤ j → j ∈ O → L j ω ≤ M)
    {κ B : Type*} [MeasurableSpace B] [Countable B] [MeasurableSingletonClass B]
    {D : Type*} [MeasurableSpace D] {G : D → EpochGrid κ} {p : ℕ → Measure B} [∀ i, IsProbabilityMeasure (p i)]
    (ν : Measure D) [IsProbabilityMeasure ν] (Q : Kernel D (ℕ → B)) [IsMarkovKernel Q]
    (Z : Ω → D × (ℕ → B)) (hz : Measurable Z) (hlaw : μ.map Z = ν ⊗ₘ Q)
    (R : ∀ b, LetterGrid (G b) p)
    (he : ∀ n, MeasurableSet {z : D × (ℕ → B) | wins (R z.1) n z.2})
    (m a : ℕ) (V : Ω → ℕ → ℝ)
    (hd : ∀ᵐ b ∂ν, ∀ᶠ n in atTop, ∀ j ∈ candidates (G b) n,
      ∀ t ∈ (R b).dates n j, m ≤ t)
    (hv : ∀ᵐ ω ∂μ, ∃ D : ℝ, 0 ≤ D ∧ ∀ t, V ω t ≤ maskedSum A Set.univ ω t+D)
    (hcover : ∀ᵐ ω ∂μ, ∀ᶠ u : Eligible q in cofinite,
      trimmedTicket q O (maskedSum L O ω) (V ω) (q.s a) u →
        wins (R (Z ω).1) u.val.1 (Z ω).2)
    (hc : ¬ Summable (maskedMass q O I v χ τ)) :
    ∀ᵐ b ∂ν, (Measure.infinitePi p).map (dropLetters m) ⟂ₘ (Q b).map (dropLetters m) := by
  refine conditional_grid_test ν Q Z hz hlaw R he m hd ?_
  have hs' := masked_copy_alternative hm hi hl q O I v χ hτ L L' A A' E hs hL hA hf hg
  filter_upwards [hp,hv,hs',hcover] with ω h₁ h₂ h₃ h₄
  obtain ⟨D,hD,hv'⟩ := h₂
  have h := trimmed_frequent q O _ _ _ hM hD (masked_letter_upper _ _ _ h₁) hv' (h₃.2 hc) a
  exact fun hh => h ((h₄.and ((eligible_epoch_tendsto q).eventually hh)).mono
    fun _ h' ht => h'.2 (h'.1 ht))

end Irregular
