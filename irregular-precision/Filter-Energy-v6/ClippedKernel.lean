import DirectKernel
open MeasureTheory Real Filter Finset
noncomputable section
namespace Irregular

/-- The scale penalty is clipped at zero by switching between the
    oscillatory and direct estimates before averaging the input. -/
theorem clipped_kernel {F : ℝ → ℂ} {g ρ : ℝ → ℝ} {h : ℝ → ℂ}
    {a b C L : ℝ} (s : ℝ) (ha : 0 < a)
    (hf : Measurable F) (hr : Measurable ρ) (hh : Measurable h)
    (hr₀ : ∀ᵐ x ∂volume.restrict (Set.Ioc a b), 0 ≤ ρ x)
    (hi : Integrable (fun u => ‖F u‖^2))
    (hs : ∀ u, u ∉ Set.Icc (-L) L → F u = 0)
    (ho : OscillationBound a b ρ h C)
    {M : ℝ} (hM : 0 ≤ M) (hg : Measurable g) (hg' : Integrable g)
    (hb : ∀ᵐ u, 0 ≤ g u ∧ g u ≤ M)
    (hr' : IntegrableOn ρ (Set.Ioc a b)) (hr₁ : (∫ x in Set.Ioc a b, ρ x) ≤ 1)
    (hg₀ : ∀ u, 0 ≤ g u) (hg₁ : (∫ u, g u) ≤ 1)
    {H : ℝ} (hH : ∀ y, ‖h y‖ ≤ H)
    {ι : Type*} (S : Finset ι) (B : ι → Set ℝ) (hB : ∀ i ∈ S, MeasurableSet (B i))
    (hd : Set.PairwiseDisjoint (↑S) B)
    {c G : ℝ} (hcard : (S.card:ℝ) ≤ c * exp G) :
    ∑ i ∈ S, (∫ u in B i, g u) * binResponse F g ρ h s a b (B i) ≤
      max (C*c*M*exp L) (H^2) * exp (-max (s-G) 0) * ∫ u, ‖F u‖^2 := by
  have he : 0 ≤ ∫ u, ‖F u‖^2 := integral_nonneg fun _ => sq_nonneg _
  rcases le_total G s with hgs|hsg
  · rw [max_eq_left (sub_nonneg.mpr hgs),neg_sub]
    exact (averaged_kernel s hf hr hh hr₀ hi hs ho hM hg hg' hb S B hB hcard).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (exp_pos _).le) he)
  rw [max_eq_right (sub_nonpos.mpr hsg),neg_zero,exp_zero,mul_one]
  let U := H^2 * ∫ u, ‖F u‖^2
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ (H^2)) he)
  apply le_trans _ (mul_le_of_le_one_left (show 0 ≤ U from mul_nonneg (sq_nonneg _) he)
    (total_bin_mass volume hg' hg₀ hg₁ S B hB hd))
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro i hi'
  obtain ⟨hk,hp,hk',hk₁⟩ := bin_density_mass volume hg hg' hg₀ (hB i hi')
  have hj := (single_bin_energy volume hg' hM hb (hB i hi')).1
  exact mul_le_mul_of_nonneg_left
    (direct_kernel s ha hf hk hr hh hr₀ hi hj hs ho hr' hr₁ hp hk' hk₁ hH)
    (integral_nonneg hg₀)

end Irregular
