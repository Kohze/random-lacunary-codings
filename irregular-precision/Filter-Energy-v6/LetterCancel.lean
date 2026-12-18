import SpreadUpdate

open MeasureTheory
noncomputable section
namespace Irregular

variable {A : Type*} [MeasurableSpace A] (p : Measure A) [IsProbabilityMeasure p]
  {K f : ℝ → ℝ} {z : ℝ}

/-- The input profile is fixed while the letter is integrated. The exact
    identity also covers signed integrable input and non-normalized factors. -/
theorem letter_average (hi : Integrable (fun u => K (z-u)*f u))
    (L : ℝ → A → ℝ) (hl : Measurable (Function.uncurry L)) {D : ℝ}
    (hb : ∀ u y, 0 ≤ L u y ∧ L u y ≤ D) :
    Integrable (fun y => spreadChange K f (fun u => L u y) z) p ∧
    (∫ y, spreadChange K f (fun u => L u y) z ∂p) =
      ∫ u, (K (z-u)*f u) * ((∫ y, L u y ∂p) - 1) := by
  let H := fun u y => (K (z-u)*f u) * (L u y-1)
  have hH : Integrable (Function.uncurry H) (volume.prod p) := by
    have hw := hi.comp_fst p
    apply (hw.norm.mul_const (D+1)).mono'
      (hw.1.mul (hl.sub measurable_const).aestronglyMeasurable)
    filter_upwards with v
    change ‖K (z-v.1)*f v.1 * (L v.1 v.2-1)‖ ≤ ‖K (z-v.1)*f v.1‖ * (D+1)
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [(hb v.1 v.2).1,(hb v.1 v.2).2]
  refine ⟨hH.integral_prod_right,?_⟩
  change (∫ y, ∫ u, H u y ∂volume ∂p) = _
  rw [← integral_integral_swap (f:=H) hH]
  apply integral_congr_ae
  filter_upwards with u
  have hu : Integrable (L u) p := by
    apply (integrable_const D).mono' (hl.comp measurable_prodMk_left).aestronglyMeasurable
    filter_upwards with y
    exact (Real.norm_eq_abs _).trans_le ((abs_of_nonneg (hb u y).1).trans_le (hb u y).2)
  unfold H
  rw [integral_const_mul,integral_sub hu (integrable_const _)]
  simp

theorem letter_cancel (hi : Integrable (fun u => K (z-u)*f u))
    (hp : ∀ u, 0 ≤ K (z-u)*f u) (L : ℝ → A → ℝ)
    (hl : Measurable (Function.uncurry L)) {D : ℝ}
    (hb : ∀ u y, 0 ≤ L u y ∧ L u y ≤ D) (hm : ∀ u, (∫ y, L u y ∂p) ≤ 1) :
    Integrable (fun y => spreadChange K f (fun u => L u y) z) p ∧
    (∫ y, spreadChange K f (fun u => L u y) z ∂p) ≤ 0 := by
  obtain ⟨h₁,h₂⟩ := letter_average p hi L hl hb
  exact ⟨h₁, h₂.trans_le (integral_nonpos fun u =>
    mul_nonpos_of_nonneg_of_nonpos (hp u) (sub_nonpos.mpr (hm u)))⟩

theorem letter_cancel_eq (hi : Integrable (fun u => K (z-u)*f u))
    (L : ℝ → A → ℝ) (hl : Measurable (Function.uncurry L)) {D : ℝ}
    (hb : ∀ u y, 0 ≤ L u y ∧ L u y ≤ D) (hm : ∀ u, (∫ y, L u y ∂p) = 1) :
    Integrable (fun y => spreadChange K f (fun u => L u y) z) p ∧
    (∫ y, spreadChange K f (fun u => L u y) z ∂p) = 0 := by
  obtain ⟨h₁,h₂⟩ := letter_average p hi L hl hb
  exact ⟨h₁,by simpa [hm] using h₂⟩

end Irregular
