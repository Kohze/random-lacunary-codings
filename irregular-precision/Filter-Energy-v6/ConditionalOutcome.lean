import TailLaw
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous

open Filter MeasureTheory ProbabilityTheory
noncomputable section
namespace Irregular

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [Countable A] [MeasurableSingletonClass A]

/-- Disintegration of a joint comparison with the reference, including
    inhomogeneous references with zero-probability letters. -/
theorem conditional_tail (ν : Measure B) [IsProbabilityMeasure ν]
    (p : ℕ → Measure A) [∀ i, IsProbabilityMeasure (p i)]
    (Q : Kernel B (ℕ → A)) [IsMarkovKernel Q]
    (h : ν ⊗ₘ Q ≪ ν.prod (Measure.infinitePi p)) :
    ∀ᵐ b ∂ν, Q b ≪ Measure.infinitePi p ∧
      ∀ E, InCompletedTail (Q b) E → Q b E = 0 ∨ Q b Eᶜ = 0 := by
  have h' : ν ⊗ₘ Q ≪ ν ⊗ₘ Kernel.const B (Measure.infinitePi p) := by
    rwa [Measure.compProd_const]
  filter_upwards [h'.kernel_of_compProd] with b hb
  have ha : Q b ≪ Measure.infinitePi p := by simpa using hb
  exact ⟨ha,tail_trivial_of_ac p (Q b) ha⟩

theorem conditional_singular (ν : Measure B) [IsProbabilityMeasure ν]
    (P : Measure (ℕ → A)) [IsProbabilityMeasure P]
    (Q : Kernel B (ℕ → A)) [IsMarkovKernel Q]
    (h : ν.prod P ⟂ₘ ν ⊗ₘ Q) :
    ∀ᵐ b ∂ν, P ⟂ₘ Q b := by
  have h' : ν ⊗ₘ Kernel.const B P ⟂ₘ ν ⊗ₘ Q := by rwa [Measure.compProd_const]
  simpa using Measure.mutuallySingular_compProd_right_iff.mp h'

end Irregular
