import BinEnergy

open MeasureTheory Finset
noncomputable section
namespace Irregular

variable {U ι : Type*} [MeasurableSpace U]

/-- The bin kernel is a probability density when its bin has positive
    mass. In a bin of mass zero it is identically zero. -/
theorem bin_density_mass (μ : Measure U) {g : U → ℝ} (hg : Measurable g)
    (hi : Integrable g μ) (hn : ∀ u, 0 ≤ g u) {B : Set U} (hB : MeasurableSet B) :
    Measurable (binDensity μ g B) ∧ (∀ u, 0 ≤ binDensity μ g B u) ∧
    Integrable (binDensity μ g B) μ ∧ (∫ u, binDensity μ g B u ∂μ) ≤ 1 := by
  have hp : 0 ≤ ∫ u in B, g u ∂μ := integral_nonneg hn
  unfold binDensity
  refine ⟨(hg.indicator hB).div_const _,fun u => div_nonneg ?_ hp,
    (hi.indicator hB).div_const _,?_⟩
  · by_cases h : u ∈ B
    · rw [Set.indicator_of_mem h]
      exact hn u
    simp [h]
  rw [integral_div,integral_indicator hB]
  rcases hp.eq_or_lt with h|h
  · simp [← h]
  rw [div_self h.ne']

/-- A finite disjoint subfamily suffices, so no positive-mass or
    exhaustiveness requirement is imposed on the list of bins. -/
theorem total_bin_mass (μ : Measure U) {g : U → ℝ} (hi : Integrable g μ)
    (hn : ∀ u, 0 ≤ g u) (hm : (∫ u, g u ∂μ) ≤ 1)
    (S : Finset ι) (B : ι → Set U) (hB : ∀ i ∈ S, MeasurableSet (B i))
    (hd : Set.PairwiseDisjoint (↑S) B) :
    (∑ i ∈ S, ∫ u in B i, g u ∂μ) ≤ 1 := by
  rw [← integral_biUnion_finset S hB hd (fun _ _ => hi.integrableOn)]
  exact (setIntegral_le_integral hi (ae_of_all _ hn)).trans hm

end Irregular
