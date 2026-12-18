import GaussShift
open MeasureTheory ProbabilityTheory Set Real Filter
noncomputable section
namespace Irregular

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A measurable probability-valued function, with explicit bounds. -/
structure UnitField (q : X → ℝ) : Prop where
  meas : Measurable q
  lo : ∀ x, 0 ≤ q x
  hi : ∀ x, q x ≤ 1

/-- The squared centered integral, kept in real arithmetic. -/
def energy (μ : Measure X) (q : X → ℝ) : ℝ :=
  ∫ x, (q x - ∫ t, q t ∂μ)^2 ∂μ

theorem UnitField.comp {q : X → ℝ} (h : UnitField q)
    {f : Y → X} (hf : Measurable f) : UnitField (fun y => q (f y)) :=
  ⟨h.meas.comp hf, fun _ => h.lo _, fun _ => h.hi _⟩

theorem field_normal {f : X → ℝ} (hf : Measurable f) :
    UnitField (fun x => normalTail (f x)) :=
  ⟨normalTail_antitone.measurable.comp hf, fun _ => normalTail_nonneg _,
    fun _ => normalTail_le_one _⟩

variable (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν]

theorem UnitField.intg {q : X → ℝ} (h : UnitField q) : Integrable q μ := by
  apply Integrable.of_bound h.meas.aestronglyMeasurable 1
  filter_upwards with x
  rw [Real.norm_of_nonneg (h.lo x)]
  exact h.hi x

theorem UnitField.integrate {q : X × Y → ℝ} (h : UnitField q) :
    UnitField (fun x => ∫ y, q (x,y) ∂ν) := by
  refine ⟨h.meas.stronglyMeasurable.integral_prod_right'.measurable, fun x => integral_nonneg (fun y => h.lo _), ?_⟩
  intro x
  have hx : UnitField (fun y => q (x,y)) := h.comp (measurable_const.prodMk measurable_id)
  simpa using integral_mono (hx.intg ν) (integrable_const (1:ℝ)) hx.hi

theorem UnitField.sq_intg {q : X → ℝ} (h : UnitField q) (a : ℝ) :
    Integrable (fun x => (q x - a)^2) μ := by
  refine Integrable.of_bound ((h.meas.sub measurable_const).pow_const (2:ℕ)).aestronglyMeasurable
    ((1+|a|)^2) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rw [← sq_abs (q x - a)]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
    (add_le_add (by rw [abs_of_nonneg (h.lo _)]; exact h.hi _) le_rfl)) 2

theorem field_mean_shift {q : X → ℝ} (h : UnitField q) (a : ℝ) :
    (∫ x, (q x - a)^2 ∂μ) = energy μ q + ((∫ x, q x ∂μ)-a)^2 := by
  let m := ∫ x, q x ∂μ
  have eq : (fun x => (q x - a)^2) =
      fun x => (q x - m)^2 + (2*(m-a)) * (q x - m) + (m-a)^2 := by
    ext x
    ring
  rw [eq]
  have hi : Integrable (fun x => 2*(m-a)*(q x-m)) μ := ((h.intg μ).sub (integrable_const m)).const_mul (2*(m-a))
  have hj : Integrable (fun x => (q x - m)^2 + (2*(m-a))*(q x-m)) μ := (h.sq_intg μ m).add hi
  rw [integral_add hj (integrable_const _),
    integral_add (h.sq_intg μ m) hi, integral_const_mul,
    integral_sub (h.intg μ) (integrable_const _), integral_const, integral_const,
    probReal_univ, one_smul, one_smul, show (∫ x, q x ∂μ) - m = 0 from sub_self m,
    mul_zero, add_zero]
  rfl

theorem square_of_mean {q : X → ℝ} (hi : Integrable q μ)
    (hi2 : Integrable (fun x => q x ^ 2) μ) :
    (∫ x, q x ∂μ)^2 ≤ ∫ x, q x ^ 2 ∂μ := by
  let m := ∫ x, q x ∂μ
  have hs := integral_mono (hi.const_mul (2*m)) (hi2.add (integrable_const (m^2)))
    (show (fun x => 2*m*q x) ≤ (fun x => q x ^ 2) + (fun _ => m^2) by
      intro x
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (q x - m)])
  rw [integral_const_mul, integral_add' hi2 (integrable_const _), integral_const,
      probReal_univ, one_smul] at hs
  unfold m at hs
  linarith


theorem UnitField.sq_diff {p q : X → ℝ} (hp : UnitField p) (hq : UnitField q) :
    Integrable (fun x => (p x - q x)^2) μ := by
  apply Integrable.of_bound ((hp.meas.sub hq.meas).pow_const (2:ℕ)).aestronglyMeasurable 1
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rw [Pi.sub_apply, ← sq_abs (p x - q x)]
  exact pow_le_one₀ (abs_nonneg (p x - q x)) (abs_le.mpr ⟨by linarith [hp.lo x,hq.hi x],
    by linarith [hq.lo x,hp.hi x]⟩)

/-- Averaging a probability over independent nuisance coordinates preserves
    a bound on the variance in the remaining coordinates. -/
theorem energy_average {q : X × Y → ℝ} (h : UnitField q) {C : ℝ}
    (hb : ∀ y, energy μ (fun x => q (x,y)) ≤ C * ∫ x, q (x,y) ∂μ) :
    energy μ (fun x => ∫ y, q (x,y) ∂ν) ≤ C * ∫ x, (∫ y, q (x,y) ∂ν) ∂μ := by
  let m := fun y => ∫ x, q (x,y) ∂μ
  have hm : UnitField m := (h.comp measurable_swap).integrate μ
  have hi : Integrable (fun p : X × Y => (q p - m p.2)^2) (μ.prod ν) :=
    h.sq_diff _ (hm.comp measurable_snd)
  have hi' := h.intg (μ.prod ν)
  have h0 : (∫ x, ∫ y, q (x,y) ∂ν ∂μ) = ∫ y, m y ∂ν :=
    (integral_prod _ hi').symm.trans (integral_prod_symm _ hi')
  let b := ∫ y, m y ∂ν
  unfold energy
  rw [h0]
  calc
    _ ≤ ∫ x, ∫ y, (q (x,y) - m y)^2 ∂ν ∂μ := by
      refine integral_mono ((h.integrate ν).sq_intg μ b) hi.integral_prod_left ?_
      intro x
      have hx : UnitField (fun y => q (x,y)) := h.comp (measurable_const.prodMk measurable_id)
      have hz := square_of_mean ν ((hx.intg ν).sub (hm.intg ν)) (hx.sq_diff ν hm)
      rw [integral_sub' (hx.intg ν) (hm.intg ν)] at hz
      exact hz
    _ = ∫ y, ∫ x, (q (x,y) - m y)^2 ∂μ ∂ν :=
      (integral_prod _ hi).symm.trans (integral_prod_symm _ hi)
    _ ≤ C * ∫ y, m y ∂ν := by
      rw [← integral_const_mul]
      exact integral_mono hi.integral_prod_right ((hm.intg ν).const_mul C) hb

/-- Add the budgets of two independent groups of coordinates. -/
theorem energy_tensor {q : X × Y → ℝ} (h : UnitField q) {A B : ℝ}
    (hx : ∀ y, energy μ (fun x => q (x,y)) ≤ A * ∫ x, q (x,y) ∂μ)
    (hy : ∀ x, energy ν (fun y => q (x,y)) ≤ B * ∫ y, q (x,y) ∂ν) :
    energy (μ.prod ν) q ≤ (A+B) * ∫ p, q p ∂μ.prod ν := by
  let r := fun x => ∫ y, q (x,y) ∂ν
  let m := ∫ x, r x ∂μ
  have hr : UnitField r := h.integrate ν
  have hi := h.sq_intg (μ.prod ν) m
  have he := energy_average μ ν h hx
  unfold energy
  rw [integral_prod _ (h.intg _), integral_prod _ hi]
  have hb : Integrable (fun x => B * r x) μ := (hr.intg μ).const_mul B
  calc
    _ ≤ ∫ x, B * r x + (r x-m)^2 ∂μ := by
      refine integral_mono hi.integral_prod_left (hb.add (hr.sq_intg μ m)) ?_
      intro x
      have hx' : UnitField (fun y => q (x,y)) := h.comp (measurable_const.prodMk measurable_id)
      exact (field_mean_shift ν hx' m).le.trans (add_le_add (hy x) le_rfl)
    _ ≤ _ := by
      rw [integral_add hb (hr.sq_intg μ m), integral_const_mul]
      change B*m + energy μ r ≤ (A+B)*m
      change energy μ r ≤ A*m at he
      linarith

end Irregular
