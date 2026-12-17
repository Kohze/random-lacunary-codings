import StoppedLikelihood
import CylinderLimit

open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Lacunary

/-- Finite reference-word densities at one suffix start. Each cylinder
must be tested at a long enough finite horizon. No infinite-record density
is required. The cumulative defect budget is specified independently. -/
structure PrefixEstimates {A : Type*} [MeasurableSpace A]
    (Q P : Measure (ℕ → A)) (ε δ : ℝ) where
  σ : Measure ℝ
  prob : IsProbabilityMeasure σ
  joint : ℕ → Measure ((ℕ → A) × ℝ)
  L : ℕ → ((ℕ → A) × ℝ) → ℝ
  failed : ℕ → Set ((ℕ → A) × ℝ)
  likelihood : ∀ k, Integrable (L k) (P.prod σ)
  positive : ∀ k, ∀ᵐ z ∂P.prod σ, 0 ≤ L k z
  density : ∀ k s, MeasurableSet s → (joint k).real s = ∫ z in s, L k z ∂P.prod σ
  failMeas : ∀ k, MeasurableSet (failed k)
  failMass : ∀ k, (joint k).real (failed k) ≤ ε
  full : ℕ → (ℕ → A) → ℝ
  kept : ℕ → (ℕ → A) → ℝ
  defect : ℕ → (ℕ → A) → ℝ
  fullEq : ∀ k, full k = fun y => ∫ x, L k (y,x) ∂σ
  keptEq : ∀ k, kept k = fun y => ∫ x, (failed k)ᶜ.indicator (L k) (y,x) ∂σ
  cover : ∀ t ∈ measurableCylinders (fun _ : ℕ => A),
    ∀ᶠ k in atTop, Q.real t = ∫ y in t, full k y ∂P
  hF : ∀ j, Integrable (full j) P
  hK : ∀ j, Integrable (kept j) P
  hd : ∀ j, Integrable (defect j) P
  zero : kept 0 ≤ᵐ[P] fun _ => 1
  step : ∀ j, kept (j+1) ≤ᵐ[P] fun y => kept j y + defect j y
  nonneg : ∀ j, 0 ≤ᵐ[P] defect j
  cost : ∀ k, (∑ j ∈ Finset.range k, ∫ y, defect j y ∂P) ≤ δ

/-- A fixed inverse-linear budget may be used here since the manuscript's
pre-discard defects have summably small expectations even with a polynomial
weight. The failure probability is evaluated under the sampled law. -/
theorem finite_likelihood_variation {A Ξ : Type*} [MeasurableSpace A] [MeasurableSpace Ξ]
    (Q P : Measure (ℕ → A)) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (D : Set Ξ) (n : ℕ)
    (H : PrefixEstimates Q P (ν.real D) (1/((n:ℝ)+1))) :
    eventVariation Q P ≤ ν D + ENNReal.ofReal (1/((n:ℝ)+1)) := by
  apply cylinder_variation
  intro t ht
  let := H.prob
  obtain ⟨k,hk⟩ := (H.cover t ht).exists
  have hle : H.kept k ≤ᵐ[P] H.full k := by
    rw [H.keptEq, H.fullEq]
    exact stopped_likelihood_le P H.σ _ (H.likelihood k) (H.positive k) (H.failMeas k)
  have hr : (∫ y, H.full k y - H.kept k y ∂P) ≤ ν.real D := by
    rw [H.fullEq, H.keptEq]
    exact (stopped_likelihood_restoration P H.σ (H.joint k) _ (H.likelihood k)
      (H.density k) (H.failMeas k)).le.trans (H.failMass k)
  have he := stopped_likelihood_bound P H.full H.kept H.defect k
    (H.hF k) (fun j _ => H.hK j) (fun j _ => H.hd j)
    H.zero (fun j _ => H.step j) (fun j _ => H.nonneg j) hle
    hr (H.cost k) t
  rw [← hk] at he
  have hh := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_add (add_nonneg measureReal_nonneg measureReal_nonneg) (by positivity),
    ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg] at hh
  simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _), add_assoc] using hh

theorem inverse_budget_limit :
    Tendsto (fun n : ℕ => ENNReal.ofReal (1/((n:ℝ)+1))) atTop (𝓝 0) := by
  simpa using (ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat))

end Lacunary
