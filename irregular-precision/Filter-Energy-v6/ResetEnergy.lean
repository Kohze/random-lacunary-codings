import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory Real
noncomputable section
namespace Irregular

/-- Convolution with any probability measure, even a singular one. -/
def resetAverage (K : Measure ℝ) (f : ℝ → ℝ) (z : ℝ) := ∫ u, f (z-u) ∂K

theorem reset_contraction (K : Measure ℝ) [IsProbabilityMeasure K] {f : ℝ → ℝ}
    (hf : Measurable f) (hi : Integrable (fun z => f z ^ 2)) :
    Integrable (fun z => resetAverage K f z ^ 2) ∧
    (∫ z, resetAverage K f z ^ 2) ≤ ∫ z, f z ^ 2 := by
  let H := fun w : ℝ × ℝ => f (w.2-w.1)
  have hm : StronglyMeasurable H :=
    (hf.comp (measurable_snd.sub measurable_fst)).stronglyMeasurable
  have htr (u : ℝ) : (∫ z, H (u,z) ^ 2) = ∫ z, f z ^ 2 :=
    integral_sub_right_eq_self (fun z => f z ^ 2) u
  have hj : Integrable (fun w => H w ^ 2) (K.prod volume) := by
    apply (integrable_prod_iff (hm.pow 2).aestronglyMeasurable).mpr
    constructor
    · apply ae_of_all
      intro u
      simp only [H,sub_eq_add_neg]
      exact (measurePreserving_add_right volume (-u)).integrable_comp_of_integrable hi
    have he (w) : ‖H w ^ 2‖ = H w ^ 2 := by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (H w))]
    change Integrable (fun u => ∫ z, ‖H (u,z) ^ 2‖) K
    simp only [he,htr]
    exact integrable_const _
  have hdom : (fun z => resetAverage K f z ^ 2) ≤ᵐ[volume] (fun z => ∫ u, H (u,z)^2 ∂K) := by
    filter_upwards [hj.prod_left_ae] with z hz
    have h2 : MemLp (fun u => H (u,z)) 2 K :=
      (memLp_two_iff_integrable_sq (hm.comp_measurable measurable_prodMk_right).aestronglyMeasurable).mpr hz
    exact sub_nonneg.mp ((variance_eq_sub h2) ▸ variance_nonneg _ _)
  have hme : StronglyMeasurable (resetAverage K f) := hm.integral_prod_left'
  have hr : Integrable (fun z => resetAverage K f z ^ 2) := by
    refine hj.integral_prod_right.mono' (hme.pow 2).aestronglyMeasurable ?_
    filter_upwards [hdom] with z hz
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (resetAverage K f z))]
  refine ⟨hr,(integral_mono_ae hr hj.integral_prod_right hdom).trans_eq ?_⟩
  rw [← integral_integral_swap (f:=fun u z => H (u,z)^2) hj]
  simp only [htr,integral_const,probReal_univ,one_smul]

end Irregular
