import StartBound
open MeasureTheory Real Finset
noncomputable section
namespace Irregular
variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    {s n : ℕ} {hsn : s ≤ n} {r : ℤ}

theorem random_spread (μ : Measure Ω) [SFinite μ] (P : Ω → ClassPath A hsn r)
    (hk : ∀ ω, Integrable (P ω).K) (hm : ∀ ω, (∫ u, (P ω).K u) ≤ 1)
    (ha : Measurable fun v : Ω × ℝ => spread (P v.1).K (P v.1).f v.2)
    (hf : Integrable (fun ω => ∫ u, (P ω).f u ^ 2) μ) :
    let H := fun v : Ω × ℝ => spread (P v.1).K (P v.1).f v.2 ^ 2
    Integrable H (μ.prod volume) ∧
    (∫ v, H v ∂μ.prod volume) ≤ ∫ ω, ∫ u, (P ω).f u ^ 2 ∂volume ∂μ := by
  intro H
  have hb (ω : Ω) := spread_square_bound (P ω).hk (P ω).hkm (P ω).hk₂
    (hk ω) (hm ω) (P ω).hfm (P ω).hf₂
  have ha' := (ha.pow_const 2).stronglyMeasurable
  have h₁ : Integrable (fun ω => ∫ z, H (ω,z)) μ := by
    refine hf.mono' ha'.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun z =>
      show 0 ≤ H (ω,z) from sq_nonneg _))]
    exact (hb ω).2
  have hi : Integrable H (μ.prod volume) := by
    apply (integrable_prod_iff ha'.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun ω => (hb ω).1,?_⟩
    have he (v) : ‖H v‖ = H v := abs_of_nonneg (sq_nonneg _)
    change Integrable (fun ω => ∫ z, ‖H (ω,z)‖) μ
    simp only [he]
    exact h₁
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  exact integral_mono h₁ hf fun ω => (hb ω).2

end Irregular
