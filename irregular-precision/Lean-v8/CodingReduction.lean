import LetterGrid
import LetterBound

open Filter Real Finset MeasureTheory ProbabilityTheory
noncomputable section
namespace Irregular

/-- The strong law for the visible scale is derived from the bounded
    copies. No strong law is assumed for the original scale. -/
theorem copied_filter_and_tickets {Ω : Type*} [MeasurableSpace Ω]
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
    (hp : ∀ᵐ ω ∂μ, ∀ j : ℕ, 1 ≤ j → j ∈ O → L j ω ≤ M) :
    ∀ᵐ ω ∂μ,
      (Summable (maskedMass q O I v χ τ) → ∀ V : ℕ → ℝ,
        (∃ D : ℝ, 0 ≤ D ∧ ∀ t, |V t-maskedSum A Set.univ ω t| ≤ D*log (2+(t:ℝ))) →
        safePrefixes q (maskedSum L O ω) V) ∧
      (¬ Summable (maskedMass q O I v χ τ) → ∀ V : ℕ → ℝ,
        (∃ D : ℝ, 0 ≤ D ∧ ∀ t, V t ≤ maskedSum A Set.univ ω t+D) →
        ∀ m : ℕ, ∃ᶠ u in cofinite, trimmedTicket q O (maskedSum L O ω) V (q.s m) u) := by
  have h := copied_prefix_alternative hm hi hl q O I v χ hτ L L' A A' E hs hL hA hf hg
    hγ hM hd hx hq (hp.mono fun ω h => masked_letter_upper _ _ _ h)
  filter_upwards [h, visible_copy_scale A A' E hs hA hg] with ω hω hw
  refine ⟨?_,hω.2⟩
  rintro hc V ⟨D,hD,hV⟩
  exact hω.1 hc V (visible_scale hw hD hV) ⟨D,hD,hV⟩

/-- Conditional suffix singularity. The net must be observable and
    cover the retained scores on the true path. These are substantive
    geometric hypotheses in addition to the probabilistic coupling. -/
theorem copied_suffix_test {Ω : Type*} [MeasurableSpace Ω]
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
    {G : EpochGrid κ} {p : ℕ → Measure B} [∀ i, IsProbabilityMeasure (p i)]
    (R : LetterGrid G p) (Y : Ω → ℕ → B) (hy : Measurable Y)
    (m a : ℕ) (V : Ω → ℕ → ℝ)
    (hd : ∀ᶠ n in atTop, ∀ j ∈ candidates G n, ∀ t ∈ R.dates n j, m ≤ t)
    (hv : ∀ᵐ ω ∂μ, ∃ D : ℝ, 0 ≤ D ∧ ∀ t, V ω t ≤ maskedSum A Set.univ ω t+D)
    (hcover : ∀ᵐ ω ∂μ, ∀ᶠ u : Eligible q in cofinite,
      trimmedTicket q O (maskedSum L O ω) (V ω) (q.s a) u → wins R u.val.1 (Y ω))
    (hc : ¬ Summable (maskedMass q O I v χ τ)) :
    (Measure.infinitePi p).map (dropLetters m) ⟂ₘ (μ.map Y).map (dropLetters m) := by
  refine ticket_separation R μ Y hy q O (maskedSum L O) (maskedSum A Set.univ) V m a hM hd
    (hp.mono fun ω h => masked_letter_upper _ _ _ h) hv ?_ hcover
  exact (masked_copy_alternative hm hi hl q O I v χ hτ L L' A A' E hs hL hA hf hg).mono
    fun _ h => h.2 hc

end Irregular
