import HalfLine
import PathBound

/-! One-coordinate Gaussian anchor estimate for arbitrary Lipschitz thresholds. -/
open MeasureTheory ProbabilityTheory Real Set Filter
noncomputable section
namespace Irregular

private lemma scalar_measurable (f : ℝ → ℝ) {D : ℝ} (hd : 0 ≤ D)
    (hf : ∀ x y, |f x - f y| ≤ D * |x-y|) :
    Measurable fun x => normalTail (f x) := by
  have hl : LipschitzWith ⟨D,hd⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [Real.dist_eq, Real.dist_eq]
    exact hf a b
  exact normalTail_antitone.measurable.comp hl.continuous.measurable

private lemma anchor_integrable (q : ℝ → ℝ) (hm : Measurable q)
    (h0 : ∀ t, 0 ≤ q t) (h1 : ∀ t, q t ≤ 1) :
    Integrable (fun x => (q x - q 0)^2) (gaussianReal 0 1) := by
  refine Integrable.of_bound ((hm.sub measurable_const).pow_const (2:ℕ)).aestronglyMeasurable 1 ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  apply pow_le_one₀ (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith [h0 x,h1 x,h0 0,h1 0]

private lemma positive_energy (f : ℝ → ℝ) {D : ℝ} (hd : 0 ≤ D)
    (hf : ∀ x y, |f x - f y| ≤ D * |x-y|) :
    (∫ x in Ici (0:ℝ), (normalTail (f x) - normalTail (f 0))^2 ∂gaussianReal 0 1) ≤
      D^2 * ∫ x in Ici (0:ℝ), normalTail (f x) ∂gaussianReal 0 1 := by
  let q := fun t => normalTail (f t)
  have hm := scalar_measurable f hd hf
  have h0 (t) : 0 ≤ q t := normalTail_nonneg _
  have h1 (t) : q t ≤ 1 := normalTail_le_one _
  have hi := halfline_integrable q hm h0 h1
  rw [← halfline_exchange q hm h0 h1, ← integral_const_mul]
  apply integral_mono_ae (anchor_integrable q hm h0 h1).restrict (hi.integrable.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  rw [← mul_assoc]
  exact path_bound hd hf hx

private lemma gaussian_split (q : ℝ → ℝ) (hq : Integrable q (gaussianReal 0 1)) :
    (∫ x, q x ∂gaussianReal 0 1) =
      (∫ x in Ici (0:ℝ), q x ∂gaussianReal 0 1) +
      (∫ x in Ici (0:ℝ), q (-x) ∂gaussianReal 0 1) := by
  let hnull : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have hm : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg,neg_zero]
  have hm' : AEStronglyMeasurable q ((gaussianReal 0 1).map (fun x => -x)) := by
    rw [hm]
    exact hq.aestronglyMeasurable
  have hpre : (fun x : ℝ => -x) ⁻¹' Iic 0 = Ici 0 := by
    ext x
    simp
  have h := setIntegral_map (measurableSet_Iic (a := (0:ℝ))) hm' measurable_neg.aemeasurable
  rw [hm, hpre, integral_Iic_eq_integral_Iio] at h
  rw [← integral_add_compl measurableSet_Ici hq, compl_Ici, h]

/-- The anchored L² difference is bounded by the squared Lipschitz constant
    times the mean Gaussian upper-tail probability. -/
theorem scalar_energy (f : ℝ → ℝ) {D : ℝ} (hd : 0 ≤ D)
    (hf : ∀ x y, |f x - f y| ≤ D * |x-y|) :
    (∫ x, (normalTail (f x) - normalTail (f 0))^2 ∂gaussianReal 0 1) ≤
       D^2 * ∫ x, normalTail (f x) ∂gaussianReal 0 1 := by
  have hm := scalar_measurable f hd hf
  have hi : Integrable (fun x => normalTail (f x)) (gaussianReal 0 1) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (normalTail_nonneg _)]
    exact normalTail_le_one _
  have hg (x y : ℝ) : |f (-x) - f (-y)| ≤ D * |x-y| := by
    simpa only [neg_sub_neg, abs_sub_comm y x] using hf (-x) (-y)
  have hneg := positive_energy (fun t => f (-t)) hd hg
  rw [neg_zero] at hneg
  rw [gaussian_split _ (anchor_integrable _ hm
        (fun _ => normalTail_nonneg _) (fun _ => normalTail_le_one _)), gaussian_split _ hi, mul_add]
  exact add_le_add (positive_energy f hd hf) hneg

end Irregular
