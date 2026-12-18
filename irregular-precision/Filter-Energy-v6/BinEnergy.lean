import ProductLikelihood

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {U ι : Type*} [MeasurableSpace U]

/-- Conditional density in one bin. Null bins are assigned zero. -/
def binDensity (μ : Measure U) (f : U → ℝ) (B : Set U) (u : U) :=
  B.indicator f u / ∫ z in B, f z ∂μ

/-- Probability-weighted energy is bounded even for arbitrarily small bins. -/
theorem single_bin_energy (μ : Measure U) {f : U → ℝ} {M : ℝ}
    (hf : Integrable f μ) (hm : 0 ≤ M) (hb : ∀ᵐ u ∂μ, 0 ≤ f u ∧ f u ≤ M)
    {B : Set U} (hB : MeasurableSet B) :
    Integrable (fun u => (binDensity μ f B u)^2) μ ∧
    (∫ u in B, f u ∂μ) * (∫ u, (binDensity μ f B u)^2 ∂μ) ≤ M ∧
    (0 < (∫ u in B, f u ∂μ) → (∫ u, binDensity μ f B u ∂μ) = 1) := by
  let g := B.indicator f
  have hi : Integrable g μ := hf.indicator hB
  have hsq : (fun u => g u ^ 2) ≤ᵐ[μ] (fun u => M * g u) := by
    filter_upwards [hb] with u hu
    by_cases h : u ∈ B
    · simp only [g,Set.indicator_of_mem h,sq]
      exact mul_le_mul_of_nonneg_right hu.2 hu.1
    simp [g,h]
  have h₂ : Integrable (fun u => g u ^ 2) μ := by
    refine (hi.const_mul M).mono' (hi.1.pow 2) ?_
    filter_upwards [hsq] with u hu
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (g u))]
  have hle := integral_mono_ae h₂ (hi.const_mul M) hsq
  rw [integral_const_mul,show (∫ u, g u ∂μ) = ∫ u in B, f u ∂μ from integral_indicator hB] at hle
  let p := ∫ u in B, f u ∂μ
  have he : (fun u => (binDensity μ f B u)^2) = (fun u => g u ^ 2 / p^2) :=
    funext fun _ => div_pow _ _ _
  rw [he]
  refine ⟨h₂.div_const _,?_,?_⟩
  · rw [integral_div]
    have hp : 0 ≤ p := integral_nonneg_of_ae (ae_restrict_of_ae (hb.mono fun _ h => h.1))
    rcases hp.eq_or_lt with h|h
    · simp [← h,hm]
    change p * _ ≤ M
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    change (∫ u, g u ^ 2 ∂μ) ≤ M*p at hle
    nlinarith only [mul_le_mul_of_nonneg_left hle h.le]
  intro hp
  unfold binDensity
  rw [integral_div,integral_indicator hB,div_self hp.ne']

theorem total_bin_energy (μ : Measure U) {f : U → ℝ} {M : ℝ}
    (hf : Integrable f μ) (hm : 0 ≤ M) (hb : ∀ᵐ u ∂μ, 0 ≤ f u ∧ f u ≤ M)
    (S : Finset ι) (B : ι → Set U) (hB : ∀ i ∈ S, MeasurableSet (B i))
    {c g : ℝ} (hcard : (S.card:ℝ) ≤ c * exp g) :
    ∑ i ∈ S, (∫ u in B i, f u ∂μ) * (∫ u, (binDensity μ f (B i) u)^2 ∂μ) ≤
      c*M*exp g := by
  refine (sum_le_sum fun i hi => (single_bin_energy μ hf hm hb (hB i hi)).2.1).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_right_comm c]
  exact mul_le_mul_of_nonneg_right hcard hm

end Irregular
