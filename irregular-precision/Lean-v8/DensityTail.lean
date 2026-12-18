import GaussShift
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal

noncomputable section
namespace Irregular

/-- First moment of the standard Gaussian above a threshold. -/
theorem normal_partial_moment (x : ℝ) :
    (∫ y in Ioi x, y ∂gaussianReal 0 1) = gaussianPDFReal 0 1 x := by
  let a := (√(2 * π))⁻¹
  have he (y : ℝ) : gaussianPDFReal 0 1 y = a * exp (-(1/2) * y^2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, a]
    congr 2
    ring
  let f := fun y : ℝ => -(a * exp (-(1/2) * y^2))
  let g := fun y : ℝ => a * (y * exp (-(1/2) * y^2))
  have hi : Integrable g := (integrable_mul_exp_neg_mul_sq
    (by norm_num : (0:ℝ) < 1/2)).const_mul a
  have hd (y : ℝ) : HasDerivAt f (g y) y := by
    have h := (((((hasDerivAt_id' y).pow 2).const_mul (-(1/2) : ℝ)).exp).const_mul a).neg
    convert h using 1
    simp only [g, Pi.pow_apply]
    ring
  have ht : Tendsto f atTop (𝓝 0) := by
    have h : Tendsto (fun y : ℝ => -(1/2) * y^2) atTop atBot :=
      tendsto_const_nhds.neg_mul_atTop (by norm_num) (tendsto_pow_atTop (by decide : 2 ≠ 0))
    simpa [f,Function.comp_def] using ((tendsto_exp_atBot.comp h).const_mul a).neg
  rw [← integral_indicator measurableSet_Ioi, integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hg : (fun t : ℝ => gaussianPDFReal 0 1 t • (Ioi x).indicator (fun y => y) t) =
      (Ioi x).indicator g := by
    funext t
    by_cases h : t ∈ Ioi x
    · simp [h, he, g]; ring
    · simp [h]
  rw [hg, integral_indicator measurableSet_Ioi,
      integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => hd y) hi.integrableOn ht,he]
  simp [f]

/-- Pointwise inequality used for the one-coordinate variation bound. -/
theorem density_sq_le_tail (x : ℝ) : (gaussianPDFReal 0 1 x)^2 ≤ normalTail x := by
  let d := gaussianPDFReal 0 1 x
  have hm : MemLp (fun y : ℝ => y) 2 (gaussianReal 0 1) :=
    memLp_id_gaussianReal' 2 (by simp)
  have h1 : Integrable (fun y : ℝ => y) (gaussianReal 0 1) :=
    hm.integrable (by norm_num)
  have h2 : Integrable (fun y : ℝ => y^2) (gaussianReal 0 1) := hm.integrable_sq
  have hs : (∫ y in Ioi x, y^2 ∂gaussianReal 0 1) ≤ 1 := by
    refine (setIntegral_le_integral h2 (ae_of_all _ fun y => sq_nonneg y)).trans_eq ?_
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
    simpa using h
  have h := integral_mono (μ := (gaussianReal 0 1).restrict (Ioi x))
    (h1.integrableOn.const_mul (2*d)) ((integrable_const (1:ℝ)).add (h2.integrableOn.const_mul (d^2)))
    (show (fun y : ℝ => 2*d*y) ≤ (fun _ => (1:ℝ)) + (fun y => d^2*y^2) from by
      intro y
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (1-d*y)])
  rw [integral_add' (integrable_const _) (h2.integrableOn.const_mul _), integral_const_mul,
    integral_const_mul, setIntegral_const, smul_eq_mul, mul_one, normal_partial_moment] at h
  change 2*d*d ≤ normalTail x + d^2 * _ at h
  change d^2 ≤ normalTail x
  nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg d)]

end Irregular
