import JointCylinder
import JointSaturation
import ConditionalOutcome
import FilterLimit

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ENNReal
noncomputable section
namespace Irregular

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [Countable A] [MeasurableSingletonClass A]

/-- Arbitrary start dates are allowed. It suffices to approximate each
    finite suffix experiment, keeping all side information in the test. -/
theorem joint_suffix_ac (ν : Measure B) [IsProbabilityMeasure ν]
    (p : ℕ → Measure A) [∀ i, IsProbabilityMeasure (p i)]
    (Q : Measure (B × (ℕ → A))) [IsProbabilityMeasure Q]
    (hq : ∀ᵐ z ∂Q, z.2 ∈ legal p)
    (a : ℕ → ℕ) (δ : ℕ → ℝ≥0∞) (hd : Tendsto δ atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, ∀ E, finiteSideEvent E →
      (Q.map (sideDrop (a n))) E ≤
        ((ν.prod (Measure.infinitePi p)).map (sideDrop (a n))) E + δ n) :
    Q ≪ ν.prod (Measure.infinitePi p) := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  let u := s ∩ {z : B × (ℕ → A) | z.2 ∈ legal p}
  have hu : MeasurableSet u := hs.inter ((measurable_legal p).preimage measurable_snd)
  have h0 := jointSat_null ν p inter_subset_right hu (measure_mono_null inter_subset_left hz)
  have he : s ≤ᵐ[Q] jointSat u := by
    filter_upwards [hq] with z h h'
    exact ⟨z.2,⟨h',h⟩,EventuallyEq.rfl⟩
  apply le_zero_iff.mp
  apply (measure_mono_ae he).trans
  apply ge_of_tendsto hd
  filter_upwards [hb] with n hn
  have hm := measurable_sideDrop (A:=A) (B:=B) (a n)
  obtain ⟨t,ht,heq⟩ := jointSat_suffix hu (a n)
  have h := joint_cylinder_variation _ _ _ hn t ht
  rw [Measure.map_apply hm ht,Measure.map_apply hm ht,heq,h0,zero_add] at h
  exact h

/-- From a joint finite-filter estimate directly to almost-everywhere
    conditional absolute continuity and triviality of the completed tail. -/
theorem joint_filter_limit (ν : Measure B) [IsProbabilityMeasure ν]
    (p : ℕ → Measure A) [∀ i, IsProbabilityMeasure (p i)]
    (Q : Kernel B (ℕ → A)) [IsMarkovKernel Q]
    (hq : ∀ᵐ z ∂(ν ⊗ₘ Q), z.2 ∈ legal p)
    (a : ℕ → ℕ) (δ : ℕ → ℝ) (hd : Tendsto δ atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, ∀ E, finiteSideEvent E →
      TruncationBound ((ν.prod (Measure.infinitePi p)).map (sideDrop (a n)))
        ((ν ⊗ₘ Q).map (sideDrop (a n))) E (δ n)) :
    ∀ᵐ b ∂ν, Q b ≪ Measure.infinitePi p ∧
      ∀ E, InCompletedTail (Q b) E → Q b E = 0 ∨ Q b Eᶜ = 0 := by
  have ht : Tendsto (fun n => ENNReal.ofReal (δ n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hd
  apply conditional_tail ν p Q
  apply joint_suffix_ac ν p _ hq a _ ht
  filter_upwards [hb] with n hn E hE
  have hm := measurable_sideDrop (A:=A) (B:=B) (a n)
  let hp' : IsProbabilityMeasure ((ν.prod (Measure.infinitePi p)).map (sideDrop (a n))) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let hq' : IsProbabilityMeasure ((ν ⊗ₘ Q).map (sideDrop (a n))) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  exact truncation_inequality _ _ _ _ (hn E hE)

end Irregular
