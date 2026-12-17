import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Real Finset Filter
noncomputable section
namespace Lacunary

/-- Only the part of the ball on K must lie in the sampled cell.
This includes points on the support boundary. -/
theorem posterior_ball_bound (μ : Measure ℝ) (K : Set ℝ)
    (hK : ∀ᵐ y ∂μ, y ∈ K) {x r a b : ℝ} (ha : a ≤ x-r) (hb : x+r ≤ b) :
    μ (Metric.ball x r) ≤ μ (K ∩ Ico a b) := by
  apply measure_mono_ae
  filter_upwards [hK] with y hy
  intro h
  have hh : |y-x| < r := by simpa [Metric.mem_ball, Real.dist_eq] using h
  obtain ⟨hl,hu⟩ := abs_lt.mp hh
  exact ⟨hy, by constructor <;> linarith⟩

/-- Expectation of the square-root ratio under the true row. A zero
entry contributes zero by the explicit support convention. -/
theorem assigned_affinity {α : Type*} (s : Finset α) (p q : α → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i) :
    ∑ i ∈ s, p i * (if p i = 0 then 0 else √(q i / p i)) =
    ∑ i ∈ s, √(p i * q i) := by
  refine sum_congr rfl fun i hi => ?_
  by_cases h : p i = 0
  · simp [h]
  rw [show (if p i = 0 then (0:ℝ) else √(q i / p i)) = √(q i / p i) by simp [h], Real.sqrt_div (hq i hi), Real.sqrt_mul (hp i hi)]
  have he : 0 < √(p i) := Real.sqrt_pos.2 (lt_of_le_of_ne (hp i hi) (Ne.symm h))
  field_simp
  rw [Real.sq_sqrt (hp i hi), mul_comm]

/-- Bound after averaging over a fresh multiplier. D and C are the
row-mismatch and cut-neighborhood events. The estimate permits overlap. -/
theorem enlarged_contraction {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D C : Set Ω)
    (hD : MeasurableSet D) (hC : MeasurableSet C)
    (g : Ω → ℝ) (hg : Integrable g μ) {η lam M : ℝ}
    (hη : 0 < η) (hlam : lam < 1)
    (hprob : η ≤ μ.real D) (hcost : M * μ.real C ≤ η*(1-lam)/2)
    (hpoint : ∀ᵐ x ∂μ, g x ≤ 1 - D.indicator (fun _ => 1-lam) x +
      C.indicator (fun _ => M) x) :
    (∫ x, g x ∂μ) ≤ 1 - η*(1-lam)/2 ∧ 1 - η*(1-lam)/2 < 1 := by
  have hd := (integrable_const (μ := μ) (1-lam)).indicator hD
  have hc := (integrable_const (μ := μ) M).indicator hC
  have h := integral_mono_ae hg (((integrable_const (1:ℝ)).sub hd).add hc) hpoint
  simp only [Pi.add_apply, Pi.sub_apply] at h
  have hsub : Integrable (fun x => 1 - D.indicator (fun _ => 1-lam) x) μ :=
    (integrable_const (1:ℝ)).sub hd
  rw [integral_add hsub hc,
    integral_sub (integrable_const (1:ℝ)) hd, integral_indicator hD, integral_indicator hC,
    setIntegral_const, setIntegral_const, integral_const] at h
  simp only [probReal_univ, smul_eq_mul, one_mul] at h
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hprob (sub_nonneg.mpr hlam.le)]

end Lacunary
