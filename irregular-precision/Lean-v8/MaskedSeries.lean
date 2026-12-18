import ResetSeries
import CanonicalWalk

open MeasureTheory ProbabilityTheory Filter Real
noncomputable section
namespace Irregular

/-- Summands of the manuscript's series D. Only integer-time Gaussian
    coordinates enter. Even and odd increments give the two clocks. -/
def maskedMass (q : Resets) (O : Set ℕ) (I v χ τ : ℝ) (u : Eligible q) :=
  canonicalHitProb (exactCalendar q u) (observationCount O) I (√v) τ (fun t => χ * t)

/-- The stability direction for the Gaussian series in Theorem 11.
    No density, regularity or spacing assumption on either mask. -/
theorem masked_mass_stability (q : Resets) (O U : Set ℕ) {I τ K : ℝ} (v χ : ℝ)
    (hI : 0 ≤ I) (hτ : 0 < τ) (hK : 0 ≤ K)
    (h : ∀ᶠ t : ℕ in atTop,
      |(observationCount O t : ℝ) - observationCount U t| ≤
        K * √(t:ℝ) / √(log (log (t:ℝ)))) :
    Summable (maskedMass q O I v χ τ) ↔ Summable (maskedMass q U I v χ τ) :=
  reset_series_stability canonical_measurable canonical_independent canonical_law
    q _ _ hI (sqrt_nonneg v) hτ (fun t => χ * t) hK h

/-- Integer-time Gaussian score alternative over all nonempty eligible pairs.
    The convergence and divergence cases include finite and empty families. -/
theorem masked_gaussian_alternative (q : Resets) (O : Set ℕ)
    (I v χ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᵐ x ∂canonicalWalk,
      (Summable (maskedMass q O I v χ τ) →
        ∀ᶠ u in cofinite, Negative (exactCalendar q u).test
          (walkTrace (exactCalendar q u) (observationCount O) I (√v) τ (fun t => χ*t) x)
          (2 * resetBuffer q u)) ∧
      (¬ Summable (maskedMass q O I v χ τ) →
        ∃ᶠ u in cofinite, Selected (exactCalendar q u).test
          (walkTrace (exactCalendar q u) (observationCount O) I (√v) τ (fun t => χ*t) x)
          (2 * resetBuffer q u)) := by
  refine reset_alternative canonical_measurable canonical_independent canonical_law q
    (observationCount O) (observationCount_le O) I (√v) hτ (fun t => χ*t)
    (fun x => observed (observationCount O) I (√v) (streamWalk 0 x))
    (fun x t => χ*t + τ * streamWalk 1 x t) ?_
  refine ae_of_all _ fun x => ⟨0, le_rfl, Eventually.of_forall fun l t _ => ?_⟩
  simp [canonicalAxis]

/-- Transfer to the original cumulative information and scale paths,
    conditional on the simultaneous strong approximation. -/
theorem masked_coupled_alternative {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X μ)
    (hl : ∀ k, HasLaw (X k) (gaussianReal 0 1) μ)
    (q : Resets) (O : Set ℕ) (I v χ : ℝ) {τ : ℝ} (hτ : 0 < τ) (F S : Ω → ℕ → ℝ)
    (hc : ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ l : ℕ in atTop,
      ∀ t : ℕ, t ≤ 2^(l+1) →
        |F ω t - observed (observationCount O) I (√v) (streamWalk 0 (fun k => X k ω)) t| ≤
          C * (2:ℝ)^((l:ℝ)*(11/25)) ∧
        |S ω t - (χ * t + τ * streamWalk 1 (fun k => X k ω) t)| ≤
          C * (2:ℝ)^((l:ℝ)*(11/25))) :
    ∀ᵐ ω ∂μ,
      (Summable (maskedMass q O I v χ τ) →
        ∀ᶠ u in cofinite, Negative (exactCalendar q u).test
          (cumulativeTrace (exactCalendar q u) (F ω) (S ω)) (2 * resetBuffer q u)) ∧
      (¬ Summable (maskedMass q O I v χ τ) →
        ∃ᶠ u in cofinite, Selected (exactCalendar q u).test
          (cumulativeTrace (exactCalendar q u) (F ω) (S ω)) (2 * resetBuffer q u)) := by
  have heq : resetProbability μ X q (observationCount O) I (√v) τ (fun t => χ*t) =
      maskedMass q O I v χ τ :=
    funext fun u => walk_hit_canonical hm hi hl (exactCalendar q u) _ _ _ _ _
  rw [← heq]
  exact reset_alternative hm hi hl q _ (observationCount_le O) I (√v) hτ _ F S hc

end Irregular
