import BoundedPaths

open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular

/-- A reduction for the iid branch. The hypotheses refer only to a
    joint construction with local mean errors and rare copying failures.
    Both cumulative errors and both path fluctuation bounds are derived. -/
theorem masked_copy_alternative {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X μ)
    (hl : ∀ k, HasLaw (X k) (gaussianReal 0 1) μ)
    (q : Resets) (O : Set ℕ) (I v χ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (L L' A A' : ℕ → Ω → ℝ) (E : ℕ → Set Ω)
    (hs : Summable fun j => μ.real (E j))
    (hL : ∀ j : ℕ, 1 ≤ j → ∀ ω ∉ E j, L j ω = L' j ω)
    (hA : ∀ j : ℕ, 1 ≤ j → ∀ ω ∉ E j, |A j ω - A' j ω| ≤ 1/(j:ℝ)^2)
    (hf : EndpointCoupling μ X L' O 0 I (√v))
    (hg : EndpointCoupling μ X A' Set.univ 1 χ τ) :
    ∀ᵐ ω ∂μ,
      (Summable (maskedMass q O I v χ τ) →
        ∀ᶠ u in cofinite, Negative (exactCalendar q u).test
          (cumulativeTrace (exactCalendar q u) (maskedSum L O ω) (maskedSum A Set.univ ω))
          (2 * resetBuffer q u)) ∧
      (¬ Summable (maskedMass q O I v χ τ) →
        ∃ᶠ u in cofinite, Selected (exactCalendar q u).test
          (cumulativeTrace (exactCalendar q u) (maskedSum L O ω) (maskedSum A Set.univ ω))
          (2 * resetBuffer q u)) := by
  refine masked_coupled_alternative hm hi hl q O I v χ hτ (maskedSum L O)
    (maskedSum A Set.univ) ?_
  filter_upwards [copy_error μ E L L' A A' hs hL hA,endpoint_path_error hm hi hl hf,
    endpoint_path_error hm hi hl hg] with ω hc hx hy
  obtain ⟨B,hB,hc⟩ := hc
  obtain ⟨C,hC,hx⟩ := hx
  obtain ⟨D,hD,hy⟩ := hy
  have hu := restore_bounded_error (maskedSum L O ω) (maskedSum L' O ω) _
    hB (fun t => (hc O t).1) hx
  have hw := restore_bounded_error (maskedSum A Set.univ ω) (maskedSum A' Set.univ ω) _
    hB (fun t => by simpa only [maskedSum_univ] using (hc O t).2) hy
  refine ⟨B+C+D, by positivity, ?_⟩
  filter_upwards [hu,hw] with l h₁ h₂
  intro t ht
  refine ⟨(h₁ t ht).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hD) (by positivity)), ?_⟩
  have h := h₂ t ht
  simp only [observed,observationCount_univ] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith : B+D ≤ B+C+D) (by positivity))

end Irregular
