import SpreadTest
import ReportAverage
open MeasureTheory Real
noncomputable section
namespace Irregular

/-- The innovation at a reset equals testing the convolved profile against
    the centered likelihood evaluated after translation. -/
theorem reset_identity {κ : Type*} {m : Measure ℝ} [IsProbabilityMeasure m]
    (d : Reading m κ) {a b : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ}
    (hp : Measurable ψ) (hi : Integrable ψ) (hn : ∀ x, 0 ≤ ψ x)
    (hs : ∀ x, x ∉ Set.Icc a b → ψ x = 0)
    (hm : m = volume.withDensity (fun x => ENNReal.ofReal (ψ x)))
    {f W : ℝ → ℝ} (hf : Measurable f) (hj : Integrable f)
    (hw : Measurable W) {B : ℝ} (hb : ∀ x, |W x - 1| ≤ B) (s x : ℝ) :
    let K := logBin ψ (fun i => {v | d.g v = i}) (d.g x)
    readResponse (some d) (scalarResponse f W s) x =
      ∫ z, spread K f z * (W (exp (s+z)) - 1) := by
  intro K
  have hr : Measurable (scalarResponse f W s) := by
    have h : Measurable fun z : ℝ × ℝ => f z.2 * (W (exp (s+z.2)*z.1)-1) := by fun_prop
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hR (v) : |scalarResponse f W s v| ≤ (∫ u, ‖f u‖) * B := by
    unfold scalarResponse
    rw [← Real.norm_eq_abs,← integral_mul_const]
    refine norm_integral_le_of_norm_le (hj.norm.mul_const B) ?_
    filter_upwards with u
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  have hk := bin_density_mass volume (logDensity_measurable hp) (logDensity_integrable hi)
    (fun u => mul_nonneg (exp_pos _).le (hn _))
    ((d.ht _ (d.hg x)).preimage Real.measurable_exp)
  have he := spread_test (K:=K) hk.1 hk.2.2.1 hf hj
    (H:=fun z => W (exp (s+z))-1) (by fun_prop) (fun _ => hb _)
  rw [report_average d ha hp hi hn hs hm hr hR x,he]
  apply integral_congr_ae
  filter_upwards with v
  congr 1
  unfold scalarResponse
  simp only [← add_assoc,Real.exp_add,mul_assoc]

end Irregular
