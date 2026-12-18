import PieceApprox
import PieceWalk
import MaskedSeries

open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace Irregular

/-- Finite changes of bounded letter scores can leave a bounded cumulative
    offset. Absorb it without altering the approximation exponent. -/
theorem restore_bounded_error (f g d : ℕ → ℝ) {C A : ℝ}
    (ha : 0 ≤ A) (hh : ∀ t, |f t - g t| ≤ A)
    (hb : ∀ᶠ l : ℕ in atTop, ∀ t : ℕ, t ≤ 2^(l+1) →
      |g t - d t| ≤ C * (2:ℝ)^((l:ℝ)*(11/25))) :
    ∀ᶠ l : ℕ in atTop, ∀ t : ℕ, t ≤ 2^(l+1) →
      |f t - d t| ≤ (A+C) * (2:ℝ)^((l:ℝ)*(11/25)) := by
  filter_upwards [hb] with l hl
  intro t ht
  rw [add_mul]
  exact (abs_sub_le _ (g t) _).trans (add_le_add
    ((hh _).trans (le_mul_of_one_le_right ha (Real.one_le_rpow (by norm_num) (by positivity))))
    (hl t ht))

/-- Only local mean bounds on coupled endpoint increments and subgaussian
    tails of the centered real streams enter. The construction of a joint
    probability space realizing the endpoint estimates is separate. -/
theorem masked_local_alternative {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X μ)
    (hl : ∀ k, HasLaw (X k) (gaussianReal 0 1) μ)
    (q : Resets) (O : Set ℕ) (I v χ : ℝ) {τ : ℝ} (hτ : 0 < τ) (F S : Ω → ℕ → ℝ)
    (F' : Ω → ℕ → ℝ)
    (hcopy : ∀ᵐ ω ∂μ, ∃ A : ℝ, 0 ≤ A ∧ ∀ t, |F ω t - F' ω t| ≤ A)
    (hf : LocalApprox μ (fun ω t => F' ω t - I * observationCount O t)
      (fun ω t => √v * streamWalk 0 (fun i => X i ω) (observationCount O t)))
    (hs : LocalApprox μ (fun ω t => S ω t - χ*t)
      (fun ω t => τ * streamWalk 1 (fun i => X i ω) t)) :
    ∀ᵐ ω ∂μ,
      (Summable (maskedMass q O I v χ τ) →
        ∀ᶠ u in cofinite, Negative (exactCalendar q u).test
          (cumulativeTrace (exactCalendar q u) (F ω) (S ω)) (2 * resetBuffer q u)) ∧
      (¬ Summable (maskedMass q O I v χ τ) →
        ∃ᶠ u in cofinite, Selected (exactCalendar q u).test
          (cumulativeTrace (exactCalendar q u) (F ω) (S ω)) (2 * resetBuffer q u)) := by
  have h₁ := piece_approximation (a := √v)
    (g := fun ω t => streamWalk 0 (fun i => X i ω) (observationCount O t)) hf
    (piece_walk_fluctuation hm hi hl 0 _ (observationCount_gap O))
  have h₂ := piece_approximation (a := τ)
    (g := fun ω t => streamWalk 1 (fun i => X i ω) t) hs
    (piece_walk_fluctuation hm hi hl 1 (fun k => k) (fun _ _ h => ⟨h,le_rfl⟩))
  refine masked_coupled_alternative hm hi hl q O I v χ hτ F S ?_
  filter_upwards [hcopy,h₁,h₂] with ω hc hx hy
  obtain ⟨A,hA,hc⟩ := hc
  obtain ⟨C,hC,hx⟩ := hx
  obtain ⟨D,hD,hy⟩ := hy
  have hu := restore_bounded_error (F ω) (F' ω)
    (observed (observationCount O) I (√v) (streamWalk 0 (fun i => X i ω))) (C := C)
    hA hc (by simpa only [observed, sub_add_eq_sub_sub] using hx)
  refine ⟨A+C+D, by positivity, ?_⟩
  filter_upwards [hu,hy] with l hl₁ hl₂
  intro t ht
  refine ⟨(hl₁ t ht).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hD) (by positivity)), ?_⟩
  rw [sub_add_eq_sub_sub]
  exact (hl₂ t ht).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity)) (by positivity))

end Irregular
