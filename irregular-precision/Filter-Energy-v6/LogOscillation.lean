import DecayEstimate
import LogInput

open MeasureTheory Real Filter Finset
open scoped Topology
noncomputable section
namespace Irregular

/-- Oscillation in the original log variable for a bounded approximating
    sequence with no constant mode and a uniform coefficient bound. -/
theorem log_oscillation {L : ℝ} {F : ℝ → ℂ} (hF : Measurable F)
    (hi : Integrable (fun u => ‖F u‖^2)) (hz : ∀ u, u < -L → F u = 0)
    {a b : ℝ} (hab : a ≤ b)
    {ρ : ℝ → ℝ} {M : ℝ} (hm : 0 ≤ M) (hr : Measurable ρ)
    (hb : ∀ᵐ x ∂volume.restrict (Set.Ioc a b), 0 ≤ ρ x ∧ ρ x ≤ M)
    (S : ℕ → Finset ℤ) (hS : ∀ n, ∀ i ∈ S n, i ≠ 0)
    (d : ℕ → ℤ → ℂ) {D B : ℝ} (hD : 0 ≤ D)
    (hd : ∀ n, ∀ i ∈ S n, ‖d n i‖ ≤ D / |(i:ℝ)|)
    (hu : ∀ n u, ‖wave (S n) (d n) u‖ ≤ B)
    (s : ℝ) (h : ℝ → ℂ)
    (hl : ∀ᵐ x ∂volume.restrict (Set.Ioc a b), ∀ᵐ y ∂volume.restrict (Set.Ioc 0 (exp L)),
      Tendsto (fun n => wave (S n) (d n) (exp s*x*y)) atTop (𝓝 (h (exp s*x*y)))) :
    (∫ x in Set.Ioc a b, ρ x * ‖∫ u in Set.Iic L, h (exp (s+u)*x) * F u‖^2) ≤
      (∑' i : ℤ, decayWeight D i)^2 * (M * exp (-s)) * (exp L * ∫ u, ‖F u‖^2) := by
  obtain ⟨hf,he,hb'⟩ := log_input_energy L hF hi hz
  have h' := decay_estimate (exp_pos L) hf hab hm hr hb S hS d hD hd hu s h hl
  simp only [log_response,he] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left hb'
    (mul_nonneg (sq_nonneg _) (mul_nonneg hm (exp_pos _).le)))

end Irregular
