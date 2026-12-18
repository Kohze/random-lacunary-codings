import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Finset
noncomputable section
namespace Irregular

variable {A : Type*} [MeasurableSpace A]
    (p : ℕ → Measure A) [∀ i, IsProbabilityMeasure (p i)]

/-- Refreshing a single letter from an independent copy of its marginal
    leaves the whole reference product law unchanged. -/
theorem resample_letter (k : ℕ) :
    MeasurePreserving (fun z : (ℕ → A) × A => Function.update z.1 k z.2)
      ((Measure.infinitePi p).prod (p k)) (Measure.infinitePi p) := by
  let F := fun z : (ℕ → A) × A => Function.update z.1 k z.2
  have hm : Measurable F := measurable_update'
  refine ⟨hm,Measure.eq_infinitePi p ?_⟩
  intro s t ht
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet (fun i _ => ht i))]
  by_cases hk : k ∈ s
  · have he : F ⁻¹' Set.pi (↑s) t = (Set.pi (↑(s.erase k)) t) ×ˢ (t k) := by
      ext z
      change (∀ i ∈ s, F z i ∈ t i) ↔ (∀ i ∈ s.erase k, z.1 i ∈ t i) ∧ z.2 ∈ t k
      constructor
      · intro h
        refine ⟨?_,by simpa [F] using h k hk⟩
        intro i hi
        obtain ⟨hne,his⟩ := mem_erase.mp hi
        simpa [F,hne] using h i his
      rintro ⟨h,h'⟩ i hi
      by_cases he : i = k
      · subst i
        simpa [F] using h'
      simpa [F,he] using h i (mem_erase.mpr ⟨he,hi⟩)
    rw [he,Measure.prod_prod,Measure.infinitePi_pi p (fun i _ => ht i)]
    exact prod_erase_mul _ _ hk
  have he : F ⁻¹' Set.pi (↑s) t = (Set.pi (↑s) t) ×ˢ (Set.univ : Set A) := by
    ext z
    change (∀ i ∈ s, F z i ∈ t i) ↔ (∀ i ∈ s, z.1 i ∈ t i) ∧ z.2 ∈ Set.univ
    simp only [Set.mem_univ,and_true]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    have hne : i ≠ k := fun he => hk (he ▸ hi)
    simp [F,hne]
  rw [he,Measure.prod_prod,measure_univ,mul_one,Measure.infinitePi_pi p (fun i _ => ht i)]

theorem resample_integral (k : ℕ) {f : (ℕ → A) → ℝ}
    (hf : Integrable f (Measure.infinitePi p)) :
    (∀ᵐ x ∂Measure.infinitePi p, Integrable (fun y => f (Function.update x k y)) (p k)) ∧
    (∫ x, f x ∂Measure.infinitePi p) =
      ∫ x, ∫ y, f (Function.update x k y) ∂p k ∂Measure.infinitePi p := by
  have hp := resample_letter p k
  have hi := hp.integrable_comp_of_integrable hf
  refine ⟨hi.prod_right_ae,?_⟩
  refine Eq.trans ?_ (integral_prod _ hi)
  exact (congrArg (fun ν => ∫ x, f x ∂ν) hp.map_eq.symm).trans
    (integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hf.1))

/-- A coordinate-wise cancellation test under the reference product law.
    The integrand may depend on the other coordinates arbitrarily. -/
theorem prefix_cancel (k : ℕ) {f : (ℕ → A) → ℝ}
    (hf : Integrable f (Measure.infinitePi p))
    (h : ∀ x, (∫ y, f (Function.update x k y) ∂p k) ≤ 0) :
    (∫ x, f x ∂Measure.infinitePi p) ≤ 0 := by
  rw [(resample_integral p k hf).2]
  exact integral_nonpos h

end Irregular
