import DensityTail

open MeasureTheory ProbabilityTheory Real Set Filter
noncomputable section
namespace Irregular

private lemma exchange_core
    (moment : ∀ t : ℝ, (∫ x in Ioi t, x ∂gaussianReal 0 1) = gaussianPDFReal 0 1 t)
    (q : ℝ → ℝ) (hm : Measurable q) (hq : ∀ t, 0 ≤ q t) (hu : ∀ t, q t ≤ 1) :
    IntegrableOn (fun x => x * (∫ t in Icc 0 x, q t)) (Ici 0) (gaussianReal 0 1) ∧
    (∫ x in Ici (0:ℝ), x * (∫ t in Icc 0 x, q t) ∂(gaussianReal 0 1)) =
      ∫ t in Ici (0:ℝ), q t ∂(gaussianReal 0 1) := by
  let ν := (gaussianReal 0 1).restrict (Ici 0)
  let μ := (volume : Measure ℝ).restrict (Ici 0)
  let F := fun (t x : ℝ) => if t < x then x * q t else 0
  have hf : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (measurable_snd.mul (hm.comp measurable_fst)) measurable_const
  have line (t : ℝ) : F t = (Ioi t).indicator (fun x => x * q t) := by
    funext x
    simp [F, Set.indicator]
  have inner (t : ℝ) (ht : 0 ≤ t) :
      (∫ x, F t x ∂ν) = gaussianPDFReal 0 1 t * q t := by
    unfold ν
    rw [line, setIntegral_indicator measurableSet_Ioi,
      inter_eq_self_of_subset_right (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht)),
      integral_mul_const, moment]
  have outer (x : ℝ) : (∫ t, F t x ∂μ) = x * (∫ t in Icc 0 x, q t) := by
    have eq : (fun t => F t x) = (Iio x).indicator (fun t => x * q t) := by
      funext t
      simp [F, Set.indicator]
    unfold μ
    rw [eq, setIntegral_indicator measurableSet_Iio, Ici_inter_Iio, integral_const_mul,
      integral_Icc_eq_integral_Ico]
  have hprod : Integrable (Function.uncurry F) (μ.prod ν) := by
    rw [integrable_prod_iff hf.aestronglyMeasurable]
    constructor
    · refine ae_of_all μ fun t => ?_
      change Integrable (F t) ν
      rw [line]
      have hi : Integrable id (gaussianReal 0 1) :=
        (memLp_id_gaussianReal 1).integrable (by simp)
      exact (hi.restrict.mul_const (q t)).indicator measurableSet_Ioi
    · have hi : Integrable (fun t => gaussianPDFReal 0 1 t * q t) μ := by
        apply (integrable_gaussianPDFReal 0 1).restrict.mul_bdd hm.aestronglyMeasurable (c := 1)
        exact ae_of_all _ fun t => by rw [Real.norm_of_nonneg (hq t)]; exact hu t
      apply hi.congr
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with t ht
      rw [← inner t ht]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := gaussianReal 0 1) measurableSet_Ici] with x hx
      change F t x = ‖F t x‖
      exact (Real.norm_of_nonneg (by unfold F; split; exact mul_nonneg hx (hq t); exact le_rfl)).symm
  constructor
  · exact hprod.integral_prod_right.congr (ae_of_all _ outer)
  · change (∫ x, x * (∫ t in Icc 0 x, q t) ∂ν) = _
    rw [← funext outer, ← integral_integral_swap hprod]
    rw [← integral_indicator (f := q) measurableSet_Ici, integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [smul_eq_mul]
    have eq : (fun t => gaussianPDFReal 0 1 t * (Ici 0).indicator q t) =
        (Ici 0).indicator (fun t => gaussianPDFReal 0 1 t * q t) := by
      funext t
      by_cases h : t ∈ Ici (0:ℝ) <;> simp [h]
    rw [eq, integral_indicator measurableSet_Ici]
    exact integral_congr_ae ((ae_restrict_mem measurableSet_Ici).mono fun t ht => inner t ht)

/-- The left side of the Gaussian half-line identity is integrable. -/
theorem halfline_integrable (q : ℝ → ℝ) (hm : Measurable q)
    (hq : ∀ t, 0 ≤ q t) (hu : ∀ t, q t ≤ 1) :
    IntegrableOn (fun x => x * (∫ t in Icc 0 x, q t)) (Ici 0) (gaussianReal 0 1) :=
  (exchange_core normal_partial_moment q hm hq hu).1

/-- Exact weighted half-line exchange for measurable functions into [0,1]. -/
theorem halfline_exchange (q : ℝ → ℝ) (hm : Measurable q)
    (hq : ∀ t, 0 ≤ q t) (hu : ∀ t, q t ≤ 1) :
    (∫ x in Ici (0:ℝ), x * (∫ t in Icc 0 x, q t) ∂(gaussianReal 0 1)) =
      ∫ t in Ici (0:ℝ), q t ∂(gaussianReal 0 1) :=
  (exchange_core normal_partial_moment q hm hq hu).2

end Irregular
