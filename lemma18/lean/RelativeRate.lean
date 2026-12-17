import UniformWalk

open MeasureTheory Real Filter
noncomputable section
namespace Lacunary

/-- Scalar budgets at one horizon. For the manuscript take y of order
log L and v of order (log L)/√L, with sufficiently large constants. -/
structure WalkRate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w : ℝ → ℝ} (T : WalkTest P w) (y v : ℝ) : Prop where
  height : 1 ≤ y
  small : v ≤ 1/6
  positive : 0 ≤ v
  hazard : T.Q ≤ y
  quad : T.S.quad ≤ v
  relative : T.S.rel * y ≤ v
  one : T.S.bound * y ≤ v
  loss : T.loss ≤ v * exp (-y)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w : ℝ → ℝ} {T : WalkTest P w} {y v : ℝ}

private lemma exp_small_upper {z v : ℝ} (hz : z ≤ 3*v) (hv : v ≤ 1/6) (hp : 0 ≤ v) :
    exp z ≤ 1+6*v := by
  have he : 1-3*v ≤ exp (-z) := by linarith [add_one_le_exp (-z)]
  apply le_of_mul_le_mul_right _ (exp_pos (-z))
  rw [← exp_add, add_neg_cancel, exp_zero]
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ 1+6*v by linarith)
  nlinarith [mul_nonneg hp (show 0 ≤ 1-6*v by linarith)]

/-- Explicit relative error, including both cutoffs and all exceptional
events. The result holds simultaneously for all deterministic shifts. -/
theorem moving_boundary_rate [IsProbabilityMeasure P] (H : WalkRate T y v)
    (e : ℕ → ℝ) (he : ∀ j, T.G.sample j → |e j| ≤ T.G.κ) :
    |P.real (T.event e) / exp (-T.Q) - 1| ≤ 8*v := by
  have h₀ := H.height
  have hv := H.small
  have hp := H.positive
  have hB := T.S.bound_nonneg
  have hb : T.S.bound ≤ 1/2 := by nlinarith [H.one]
  have hE : T.S.error ≤ 3*v := by
    have hu : movingHazard T.G w + T.S.quad ≤ 2*y := by
      change T.Q + T.S.quad ≤ 2*y
      linarith [H.hazard,H.quad]
    have hm := mul_le_mul_of_nonneg_left hu T.S.rel_nonneg
    unfold WindowSchedule.error hazardError
    linarith only [hm,H.relative,H.quad]
  have hsq : T.quadratic ≤ 2*v := by
    have hu : T.Q + T.S.error ≤ 2*y := by linarith [H.hazard]
    unfold WalkTest.quadratic
    linarith only [mul_le_mul_of_nonneg_left hu hB,H.one]
  have hcost : T.loss * exp T.Q ≤ v := by
    refine le_trans (mul_le_mul_of_nonneg_right H.loss (exp_pos T.Q).le) ?_
    rw [mul_assoc, ← exp_add]
    exact mul_le_of_le_one_right hp (exp_le_one_iff.mpr (by linarith [H.hazard]))
  have hlow := add_one_le_exp (-T.S.error - 2*T.quadratic)
  have hhigh := exp_small_upper hE hv hp
  obtain ⟨hl,hu⟩ := T.comparison hb e he
  rw [exp_neg,div_inv_eq_mul,abs_le]
  constructor <;> linarith only [hE,hsq,hcost,hlow,hhigh,hl,hu,hp]

/-- Endpoints may vary with the index in any filter. No limit of the
endpoint pair and no convergence of the perturbations is required. -/
theorem uniform_moving_rate [IsProbabilityMeasure P] {ι : Type*} {l : Filter ι}
    (tests : ι → WalkTest P w) (height rate : ι → ℝ)
    (h : ∀ᶠ i in l, WalkRate (tests i) (height i) (rate i))
    (hr : Tendsto rate l (nhds 0)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ∀ e : ℕ → ℝ,
      (∀ j, (tests i).G.sample j → |e j| ≤ (tests i).G.κ) →
      |P.real ((tests i).event e) / exp (-(tests i).Q) - 1| < δ := by
  intro δ hδ
  filter_upwards [h,hr.eventually (Iio_mem_nhds (show (0:ℝ) < δ/8 by linarith))]
    with i hi hsmall
  intro e he
  change rate i < δ/8 at hsmall
  exact lt_of_le_of_lt (moving_boundary_rate hi e he) (by linarith only [hsmall])

end Lacunary
