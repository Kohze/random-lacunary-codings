import ProjectedFilter
open MeasureTheory Filter ProbabilityTheory Set
noncomputable section
namespace Irregular
variable {A B Ω : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSpace Ω]
    (q : ℕ → Measure A) [∀ i, IsProbabilityMeasure (q i)]
    (ν : Measure B) [IsProbabilityMeasure ν]

/-- Restore arbitrary legal letters on a path-dependent finite set.
No deterministic cutoff, stopping time or independent edits are required. -/
theorem restore_legal {μ : Measure Ω} (F : Ω → B) (X Y : Ω → (ℕ → A))
    (hf : Measurable F) (hx : Measurable X) (hy : Measurable Y)
    (hs : ∀ᵐ ω ∂μ, X ω =ᶠ[atTop] Y ω) (hl : ∀ᵐ ω ∂μ, Y ω ∈ legal q)
    (ha : μ.map (fun ω => (F ω,X ω)) ≪ ν.prod (Measure.infinitePi q)) :
    μ.map (fun ω => (F ω,Y ω)) ≪ ν.prod (Measure.infinitePi q) := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hS hz
  let u := s ∩ {z : B × (ℕ → A) | z.2 ∈ legal q}
  have hu : MeasurableSet u := hS.inter ((measurable_legal q).preimage measurable_snd)
  have h0 := ha (jointSat_null ν q inter_subset_right hu (measure_mono_null inter_subset_left hz))
  rw [Measure.map_apply (hf.prodMk hx) (measurable_jointSat hu)] at h0
  rw [Measure.map_apply (hf.prodMk hy) hS]
  refine measure_mono_null_ae ?_ h0
  filter_upwards [hs,hl] with ω h h' hw
  exact ⟨Y ω,⟨hw,h'⟩,h⟩

theorem restore_conditional {μ : Measure Ω} (F : Ω → B) (X Y : Ω → (ℕ → A))
    (hf : Measurable F) (hx : Measurable X) (hy : Measurable Y)
    (hs : ∀ᵐ ω ∂μ, X ω =ᶠ[atTop] Y ω) (hl : ∀ᵐ ω ∂μ, Y ω ∈ legal q)
    (ha : μ.map (fun ω => (F ω,X ω)) ≪ ν.prod (Measure.infinitePi q))
    {D : Type*} [MeasurableSpace D] (f : B → D) (hp : Measurable f)
    (Q : Kernel D (ℕ → A)) [IsMarkovKernel Q]
    (he : (μ.map (fun ω => (F ω,Y ω))).map (Prod.map f id) = ν.map f ⊗ₘ Q) :
    ∀ᵐ v ∂ν.map f, conditionalConclusion q (Q v) :=
  project_joint_ac ν q _ (restore_legal q ν F X Y hf hx hy hs hl ha) f hp Q he

end Irregular

#print axioms Irregular.restore_legal
#print axioms Irregular.restore_conditional
