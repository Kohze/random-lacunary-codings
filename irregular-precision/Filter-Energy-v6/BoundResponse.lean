import MassChange
open MeasureTheory Real
noncomputable section
namespace Irregular

theorem read_bound {κ : Type*} {m : Measure ℝ} [IsProbabilityMeasure m]
    (b : Option (Reading m κ)) {R : ℝ → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (hr : ∀ x, |R x| ≤ B) (x : ℝ) : |readResponse b R x| ≤ B := by
  cases b with
  | none => exact hr x
  | some d =>
    let E := {z | d.g z = d.g x}
    change |(∫ z in E, R z ∂m) / m.real E| ≤ B
    have hp : 0 ≤ m.real E := measureReal_nonneg
    rw [abs_div,abs_of_nonneg hp]
    rcases hp.eq_or_lt with h|h
    · simpa [← h]
    apply (div_le_iff₀ h).mpr
    rw [← Real.norm_eq_abs]
    apply norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
    intro z _
    exact hr z

theorem scalar_response_bound {f W : ℝ → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ u, 0 ≤ f u) (hi : Integrable f) (hm : (∫ u, f u) ≤ 1)
    (hw : ∀ v, |W v - 1| ≤ B) (s x : ℝ) : |scalarResponse f W s x| ≤ B := by
  unfold scalarResponse
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.mul_const B) ?_).trans ?_
  · filter_upwards with u
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf u)]
    exact mul_le_mul_of_nonneg_left (hw _) (hf u)
  rw [integral_mul_const]
  exact mul_le_of_le_one_left hb hm

end Irregular
