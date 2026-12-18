import GaussShift

open MeasureTheory ProbabilityTheory Real Set Filter

noncomputable section
namespace Irregular

/-- Anti-concentration for a single Gaussian interval, with a deliberately
coarse density bound of 1. -/
theorem gaussian_interval_bound {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 1).real (Icc a b) ≤ b-a := by
  have hb (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
    have hpi : 2 < Real.pi := by
      by_contra! hp
      exact (ne_of_gt (Real.sin_pos_of_pos_of_le_two Real.pi_pos hp)) Real.sin_pi
    have hconst : (√(2 * Real.pi))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith))
    refine (mul_le_of_le_one_left (exp_pos _).le hconst).trans ?_
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
  unfold Measure.real
  rw [gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  have hi : Integrable (gaussianPDFReal 0 1) (volume.restrict (Icc a b)) :=
    (integrable_gaussianPDFReal _ _).restrict
  refine (integral_mono hi (integrable_const (1:ℝ)) hb).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le hab]

theorem gaussian_affine_strip (x : ℝ) {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    (gaussianReal 0 1).real {y | |x + c * y| ≤ r} ≤ 2 * (r / c) := by
  have hs : {y | |x + c * y| ≤ r} ⊆ Icc ((-r-x)/c) ((r-x)/c) := by
    intro y hy
    change |x + c*y| ≤ r at hy
    constructor
    · rw [div_le_iff₀ hc]
      linarith [(abs_le.mp hy).1]
    · rw [le_div_iff₀ hc]
      linarith [(abs_le.mp hy).2]
  have hab := div_le_div_of_nonneg_right (show -r-x ≤ r-x by linarith) hc.le
  refine (measureReal_mono hs).trans ((gaussian_interval_bound hab).trans_eq ?_)
  ring

/-- A fresh standard normal gives a uniform anti-concentration estimate,
even for an arbitrary measurable location depending on the old history. -/
theorem fresh_strip_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    (μ.prod (gaussianReal 0 1)).real {p : Ω × ℝ | |f p.1 + c * p.2| ≤ r} ≤
      2 * (r / c) := by
  let E := {p : Ω × ℝ | |f p.1 + c * p.2| ≤ r}
  have hE : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
  have hi : Integrable (E.indicator (1 : Ω × ℝ → ℝ)) (μ.prod (gaussianReal 0 1)) :=
    (integrable_const (1:ℝ)).indicator hE
  rw [← integral_indicator_one hE, integral_prod _ hi]
  refine le_trans (integral_mono hi.integral_prod_left (integrable_const (2 * (r / c))) ?_) ?_
  · intro x
    change (∫ y, E.indicator (1 : Ω × ℝ → ℝ) (x,y) ∂gaussianReal 0 1) ≤ 2 * (r / c)
    let S := {y | |f x + c * y| ≤ r}
    have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
    rw [show (fun y => E.indicator (1 : Ω × ℝ → ℝ) (x,y)) = S.indicator (1 : ℝ → ℝ) by
      funext y
      by_cases h : |f x + c * y| ≤ r <;> simp [E, S, Set.indicator, h]]
    rw [integral_indicator_one hS]
    exact gaussian_affine_strip (f x) hc hr
  · rw [integral_const, probReal_univ, one_smul]

end Irregular
