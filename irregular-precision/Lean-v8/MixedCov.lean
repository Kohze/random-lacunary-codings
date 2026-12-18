import Cube
import EnergyCov
import MixedCrossing

open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace Irregular
variable {Y : Type*} [MeasurableSpace Y] {n : ℕ}
    (ν : Measure Y) [IsProbabilityMeasure ν]

theorem gaussian_mixture_energy {f : (Fin n → ℝ) × Y → ℝ} (hf : Measurable f)
    (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hl : ∀ y, AxisLip (fun x => f (x,y)) d) :
    energy (gaussianAxes n) (averagedTail ν f) ≤
      (∑ i, d i ^ 2) * ∫ x, averagedTail ν f x ∂gaussianAxes n := by
  refine energy_average (gaussianAxes n) ν (field_normal hf) ?_
  intro y
  exact gaussian_axes_energy (fun x => f (x,y)) d
    (hf.comp (measurable_id.prodMk measurable_const)) hd (hl y)

/-- Dependence between an arbitrary early event and a later crossing.
    The later threshold may use additional independent randomness. -/
theorem mixed_gaussian_cov {A : Set (Fin n → ℝ)} (hA : MeasurableSet A)
    {f : (Fin n → ℝ) × Y → ℝ} (hf : Measurable f)
    (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hl : ∀ y, AxisLip (fun x => f (x,y)) d)
    {D : ℝ} (hD : √(∑ i, d i ^ 2) ≤ D) :
    let ρ := ((gaussianAxes n).prod ν).prod (gaussianReal 0 1)
    let E := {p : ((Fin n → ℝ) × Y) × ℝ | p.1.1 ∈ A}
    let F := {p : ((Fin n → ℝ) × Y) × ℝ | f p.1 < p.2}
    |ρ.real (E ∩ F) - ρ.real E * ρ.real F| ≤ D * √(ρ.real E * ρ.real F) := by
  obtain ⟨h₁,h₂,h₃⟩ := mixed_crossing (gaussianAxes n) ν hA hf
  dsimp only
  rw [h₃,h₁,h₂]
  have h := averagedTail_field ν hf
  refine covariance_of_energy _ h A ((sqrt_nonneg _).trans hD) ?_
  refine (gaussian_mixture_energy ν hf d hd hl).trans ?_
  exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff.mp hD).2)
    (integral_nonneg h.lo)

end Irregular
