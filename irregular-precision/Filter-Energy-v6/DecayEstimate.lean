import WaveLimit
import DecayWeight
open MeasureTheory Real Filter Finset
open scoped Topology
noncomputable section
namespace Irregular

/-- The transformed oscillatory estimate under a bounded approximating
    sequence with first-order coefficient decay. -/
theorem decay_estimate {R : ℝ} (hR : 0 < R) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 R))) {a b : ℝ} (hab : a ≤ b)
    {ρ : ℝ → ℝ} {M : ℝ} (hm : 0 ≤ M) (hr : Measurable ρ)
    (hb : ∀ᵐ x ∂volume.restrict (Set.Ioc a b), 0 ≤ ρ x ∧ ρ x ≤ M)
    (S : ℕ → Finset ℤ) (hS : ∀ n, ∀ i ∈ S n, i ≠ 0)
    (d : ℕ → ℤ → ℂ) {D B : ℝ} (hD : 0 ≤ D)
    (hd : ∀ n, ∀ i ∈ S n, ‖d n i‖ ≤ D / |(i:ℝ)|)
    (hu : ∀ n u, ‖wave (S n) (d n) u‖ ≤ B)
    (s : ℝ) (h : ℝ → ℂ)
    (hl : ∀ᵐ x ∂volume.restrict (Set.Ioc a b), ∀ᵐ y ∂volume.restrict (Set.Ioc 0 R),
      Tendsto (fun n => wave (S n) (d n) (exp s*x*y)) atTop (𝓝 (h (exp s*x*y)))) :
    (∫ x in Set.Ioc a b, ρ x * ‖response R f h s x‖^2) ≤
      (∑' i : ℤ, decayWeight D i)^2 * (M * exp (-s)) * ∫ y in (0:ℝ)..R, ‖f y‖^2 := by
  obtain ⟨hw,hs⟩ := weight_bounds hD
  refine oscillatory_energy hR hf hab hm hr hb S hS d (decayWeight D) hw ?_
    (fun n => hs.sum_le_tsum (S n) (fun i _ => hw i)) hu s h hl
  intro n i hi
  rw [← weight_square D (hS n i hi)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hd n i hi) 2

end Irregular
