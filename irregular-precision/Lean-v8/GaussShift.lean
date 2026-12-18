import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.PSeries

open MeasureTheory ProbabilityTheory Real Set Filter

noncomputable section
namespace Irregular

/-- Probability of exceeding the threshold under the standard normal on ℝ. -/
def normalTail (z : ℝ) : ℝ := (gaussianReal 0 1).real (Ioi z)

theorem normalTail_nonneg (z : ℝ) : 0 ≤ normalTail z := measureReal_nonneg

theorem normalTail_antitone : Antitone normalTail := by
  intro x y h
  exact measureReal_mono (Ioi_subset_Ioi h)

/-- Compare the exponents before integrating. -/
private lemma density_aux {x a b R : ℝ}
    (h : -(x-a)^2/2 ≤ R + -(x-b)^2/2) :
    gaussianPDFReal a 1 x ≤ exp R * gaussianPDFReal b 1 x := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
  rw [mul_left_comm (exp R), ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) (by positivity)

/-- The second comparison density pays for the entire far tail, regardless
of the threshold. Both comparison densities have total mass one. -/
theorem normal_density_split {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (x : ℝ) :
    gaussianPDFReal d 1 x ≤
    exp (d^2/2 + 2*r*d) * gaussianPDFReal 0 1 x +
    exp (-(2*r^2)) * gaussianPDFReal (d+2*r) 1 x := by
  by_cases h : x ≤ d + 2*r
  · refine le_add_of_le_of_nonneg (density_aux ?_) ?_
    · nlinarith [mul_le_mul_of_nonneg_right h hd]
    · exact mul_nonneg (exp_pos _).le (gaussianPDFReal_nonneg _ _ _)
  · refine le_add_of_nonneg_of_le ?_ (density_aux ?_)
    · exact mul_nonneg (exp_pos _).le (gaussianPDFReal_nonneg _ _ _)
    · nlinarith [mul_le_mul_of_nonneg_right (le_of_not_ge h) hr]

private lemma tail_shift_identity (z d : ℝ) :
    normalTail (z-d) = ∫ x in Ioi z, gaussianPDFReal d 1 x := by
  have hm := gaussianReal_map_add_const (μ := 0) (v := 1) d
  rw [zero_add] at hm
  have hs : Ioi (z-d) = (fun x => x + d) ⁻¹' Ioi z := by
    ext x
    change z-d < x ↔ z < x+d
    exact sub_lt_iff_lt_add
  unfold normalTail Measure.real
  rw [hs, ← Measure.map_apply (measurable_id'.add_const d) measurableSet_Ioi, hm,
    gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal]
  exact integral_nonneg (gaussianPDFReal_nonneg _ _)

/-- Uniform normal tail comparison on an arbitrary nonnegative scale r. -/
theorem normalTail_displacement (z : ℝ) {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) :
    normalTail (z-d) ≤ exp (d^2/2 + 2*r*d) * normalTail z + exp (-(2*r^2)) := by
  have hi (a : ℝ) : Integrable (gaussianPDFReal a 1) (volume.restrict (Ioi z)) :=
    (integrable_gaussianPDFReal _ _).restrict
  have h := integral_mono (hi d)
    (((hi 0).const_mul (exp (d^2/2 + 2*r*d))).add
    ((hi (d+2*r)).const_mul (exp (-(2*r^2))))) (normal_density_split hd hr)
  rw [integral_add' ((hi 0).const_mul _) ((hi (d+2*r)).const_mul _), integral_const_mul,
    integral_const_mul, ← tail_shift_identity, ← tail_shift_identity,
    ← tail_shift_identity, sub_zero] at h
  have hm : normalTail (z-(d+2*r)) ≤ 1 := by
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  exact h.trans (add_le_add le_rfl (mul_le_of_le_one_right (exp_pos _).le hm))

/-- Uniform in both thresholds. There is no lower bound on the original
probability and the additive term is independent of the threshold. -/
theorem normalTail_log_shift {l C z w : ℝ} (hl : 1 ≤ log l) (hpos : 0 < l)
    (hC : 0 ≤ C) (h : z - w ≤ C / √(log l)) :
    normalTail w ≤ exp (C^2/2 + 2*C) * normalTail z + 1/l^2 := by
  let r := √(log l)
  have hr : 1 ≤ r := Real.one_le_sqrt.mpr hl
  have hr' : 0 < r := by linarith
  have hr2 : r^2 = log l := Real.sq_sqrt (by linarith)
  have h₁ : 0 ≤ C/r := div_nonneg hC hr'.le
  have h₂ : C/r ≤ C := div_le_self hC hr
  refine (normalTail_antitone (show z-C/r ≤ w by change z-w ≤ C/r at h; linarith)).trans ?_
  refine (normalTail_displacement z h₁ hr'.le).trans (add_le_add ?_ ?_)
  · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (normalTail_nonneg _)
    rw [mul_assoc 2 r, mul_div_cancel₀ C hr'.ne']
    nlinarith
  · rw [hr2, Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hpos, one_div, sq]

theorem summable_normalTail_transfer {C : ℝ} (hC : 0 ≤ C) {z w : ℕ → ℝ}
    (h : ∀ᶠ l in atTop, z l - w l ≤ C / √(log (l:ℝ)))
    (hs : Summable fun l => normalTail (z l)) :
    Summable fun l => normalTail (w l) := by
  have he : Summable fun l : ℕ => 1/(l:ℝ)^2 :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  refine Summable.of_norm_bounded_eventually
    ((hs.mul_left (exp (C^2/2 + 2*C))).add he) ?_
  rw [Nat.cofinite_eq_atTop]
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h, hl.eventually (eventually_ge_atTop 1), eventually_gt_atTop 0] with l hw hl hp
  rw [Real.norm_of_nonneg (normalTail_nonneg _)]
  exact normalTail_log_shift hl (by exact_mod_cast hp) hC hw

/-- Summability is invariant under all threshold perturbations of the
indicated size, with arbitrary finitely many exceptions. -/
theorem summable_normalTail_iff {C : ℝ} (hC : 0 ≤ C) {z w : ℕ → ℝ}
    (h : ∀ᶠ l in atTop, |z l - w l| ≤ C / √(log (l:ℝ))) :
    (Summable fun l => normalTail (z l)) ↔ Summable fun l => normalTail (w l) :=
  ⟨summable_normalTail_transfer hC (h.mono fun _ hl => (abs_sub_le_iff.mp hl).1),
   summable_normalTail_transfer hC (h.mono fun _ hl => (abs_sub_le_iff.mp hl).2)⟩


variable {Ω : Type*} [MeasurableSpace Ω]

/-- Joint crossing probability for a fresh Gaussian coordinate. -/
def freshCrossing (μ : Measure Ω) (u : Ω → ℝ) : ℝ :=
  (μ.prod (gaussianReal 0 1)).real {p : Ω × ℝ | u p.1 < p.2}

theorem freshCrossing_as_integral (μ : Measure Ω) [IsProbabilityMeasure μ]
    {u : Ω → ℝ} (hu : Measurable u) :
    freshCrossing μ u = ∫ x, normalTail (u x) ∂μ := by
  let E := {p : Ω × ℝ | u p.1 < p.2}
  have hE : MeasurableSet E := measurableSet_lt (hu.comp measurable_fst) measurable_snd
  have hI : Integrable (E.indicator (1 : Ω × ℝ → ℝ)) (μ.prod (gaussianReal 0 1)) :=
    (integrable_const (1:ℝ)).indicator hE
  unfold freshCrossing
  rw [← integral_indicator_one hE, integral_prod _ hI]
  refine integral_congr_ae (ae_of_all μ fun x => ?_)
  change (∫ y, E.indicator (1 : Ω × ℝ → ℝ) (x,y) ∂gaussianReal 0 1) = _
  rw [show (fun y => E.indicator (1 : Ω × ℝ → ℝ) (x,y)) =
        (Ioi (u x)).indicator (1 : ℝ → ℝ) by
    funext y
    by_cases h : u x < y <;> simp [E, Set.indicator, h]]
  exact integral_indicator_one measurableSet_Ioi

theorem normalTail_le_one (x : ℝ) : normalTail x ≤ 1 :=
  (measureReal_mono (subset_univ _)).trans_eq probReal_univ

/-- Integrate the shift estimate over the entire old history, allowing an
exceptional set of histories. The old coordinates need not be independent. -/
theorem freshCrossing_log_shift (μ : Measure Ω) [IsProbabilityMeasure μ]
    {l C : ℝ} (hl : 1 ≤ log l) (hpos : 0 < l) (hC : 0 ≤ C)
    {z w : Ω → ℝ} (hz : Measurable z) (hw : Measurable w)
    {E : Set Ω} (hE : MeasurableSet E)
    (h : ∀ x ∉ E, z x - w x ≤ C / √(log l)) :
    freshCrossing μ w ≤ exp (C^2/2 + 2*C) * freshCrossing μ z + 1/l^2 + μ.real E := by
  let a := exp (C^2/2 + 2*C)
  let b := 1/l^2
  have hi (u : Ω → ℝ) (hu : Measurable u) :
      Integrable (fun x => normalTail (u x)) μ := by
    refine Integrable.of_bound (normalTail_antitone.measurable.comp hu).aestronglyMeasurable
      1 (ae_of_all μ fun x => ?_)
    rw [Real.norm_of_nonneg (normalTail_nonneg _)]
    exact normalTail_le_one _
  have hi₁ := (hi z hz).const_mul a
  have hi₂ := (integrable_const (μ := μ) b)
  have hi₃ : Integrable (E.indicator (1 : Ω → ℝ)) μ := (integrable_const (1:ℝ)).indicator hE
  have hx : ∀ x, normalTail (w x) ≤ a * normalTail (z x) + b + E.indicator 1 x := by
    intro x
    by_cases h' : x ∈ E
    · rw [indicator_of_mem h' _, Pi.one_apply]
      exact (normalTail_le_one _).trans (le_add_of_nonneg_left
        (add_nonneg (mul_nonneg (exp_pos _).le (normalTail_nonneg _)) (by unfold b; positivity)))
    · rw [indicator_of_notMem h' _, add_zero]
      exact normalTail_log_shift hl hpos hC (h x h')
  have hm := integral_mono (hi w hw) ((hi₁.add hi₂).add hi₃) hx
  rw [integral_add' (hi₁.add hi₂) hi₃, integral_add' hi₁ hi₂, integral_const_mul,
    integral_const, probReal_univ, one_smul, integral_indicator_one hE] at hm
  rwa [freshCrossing_as_integral μ hz, freshCrossing_as_integral μ hw]

/-- Theorem 11, Gaussian comparison step with a random threshold.
The input is a summable exceptional probability, plus eventual control of
the normalized shifts on the complementary histories. -/
theorem summable_freshCrossing_iff (μ : ℕ → Measure Ω) [∀ l, IsProbabilityMeasure (μ l)]
    {C : ℝ} (hC : 0 ≤ C) {z w : ℕ → Ω → ℝ}
    (hz : ∀ l, Measurable (z l)) (hw : ∀ l, Measurable (w l))
    {E : ℕ → Set Ω} (hE : ∀ l, MeasurableSet (E l))
    (he : Summable fun l => (μ l).real (E l))
    (h : ∀ᶠ l in atTop, ∀ x ∉ E l, |z l x - w l x| ≤ C / √(log (l:ℝ))) :
    (Summable fun l => freshCrossing (μ l) (z l)) ↔
      Summable fun l => freshCrossing (μ l) (w l) := by
  have hi : Summable fun l : ℕ => 1/(l:ℝ)^2 :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  constructor
  · intro hs
    refine Summable.of_norm_bounded_eventually
      (((hs.mul_left (exp (C^2/2 + 2*C))).add hi).add he) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [h, ht.eventually (eventually_ge_atTop 1), eventually_gt_atTop 0] with l H hl hp
    rw [Real.norm_of_nonneg (show 0 ≤ freshCrossing (μ l) (w l) from measureReal_nonneg)]
    exact freshCrossing_log_shift (μ l) hl (by exact_mod_cast hp) hC (hz l) (hw l) (hE l)
      fun x hx => (abs_sub_le_iff.mp (H x hx)).1
  · intro hs
    refine Summable.of_norm_bounded_eventually
      (((hs.mul_left (exp (C^2/2 + 2*C))).add hi).add he) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [h, ht.eventually (eventually_ge_atTop 1), eventually_gt_atTop 0] with l H hl hp
    rw [Real.norm_of_nonneg (show 0 ≤ freshCrossing (μ l) (z l) from measureReal_nonneg)]
    exact freshCrossing_log_shift (μ l) hl (by exact_mod_cast hp) hC (hw l) (hz l) (hE l)
      fun x hx => (abs_sub_le_iff.mp (H x hx)).2

end Irregular
