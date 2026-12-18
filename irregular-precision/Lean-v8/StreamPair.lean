import StreamSlope
import PairLaw

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]

/-- Decomposition in law at a pair of times. The coordinates may be
    different for each pair. There is no covariance hypothesis. -/
structure StreamPair (μ : Measure Ω) (W : Type*) [MeasurableSpace W]
    (E : Set Ω) (G : Ω → ℝ) (P : Calendar) (N : ℕ → ℕ)
    (I a τ σ : ℝ) (R : ℕ) where
  ν : Measure W
  prob : IsProbabilityMeasure ν
  u : Ω → ((Fin (2*R) → ℝ) × W) × ℝ
  law : HasLaw u (((gaussianAxes (2*R)).prod ν).prod (gaussianReal 0 1)) μ
  A : Set (Fin (2*R) → ℝ)
  measurable : MeasurableSet A
  early : ∀ᵐ ω ∂μ, ω ∈ E ↔ (u ω).1.1 ∈ A
  B : W → ℕ → ℝ
  S : W → ℕ → ℝ
  measB : ∀ t, Measurable fun w => B w t
  measS : ∀ t, Measurable fun w => S w t
  late : ∀ᵐ ω ∂μ, G ω = value P.test (streamTrace P N I a τ
    (B (u ω).1.2) (S (u ω).1.2) (u ω).1.1) + σ * (u ω).2

def lagCoeff (a τ r c : ℝ) := (2*|a|+|τ|)*√2 * (2/(1-r)+1)/c

end Irregular
