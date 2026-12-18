import SpreadUpdate
import CutUpdate

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A : Type*} [MeasurableSpace A]

theorem cut_spread_int {f K : ℝ → ℝ} {L : ℝ → ℕ → A → ℝ} {s j : ℕ}
    (hsj : s ≤ j) (hf : ∀ u, 0 ≤ f u) (hfm : Measurable f)
    (hl : ∀ i, Measurable fun z : ℝ × A => L z.1 i z.2)
    (hn : ∀ u, ∀ i ∈ Icc s j, ∀ a, 0 ≤ L u i a)
    (hk : ∀ u, 0 ≤ K u) (hkm : Measurable K)
    (b : ℕ → ℝ) (x : ℕ → A) (z : ℝ)
    (hi : Integrable (fun u => K (z-u)*f u)) :
    Integrable (fun u => K (z-u)*cutDensity f L s j b (u,x)) := by
  have hm : Measurable (fun u => cutDensity f L s j b (u,x)) :=
    (cut_measurable hfm hl s j b).comp measurable_prodMk_right
  refine (hi.mul_const (exp (b j))).mono'
    (((hkm.comp (measurable_const.sub measurable_id)).mul hm).aestronglyMeasurable) ?_
  filter_upwards with u
  change ‖K (z-u)*cutDensity f L s j b (u,x)‖ ≤ K (z-u)*f u*exp (b j)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hk _) (cut_nonneg _ _ _ hf hn _)),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hk _)
  unfold cutDensity
  by_cases h : (u,x) ∈ survived L s j b
  · rw [Set.indicator_of_mem h]
    exact mul_le_mul_of_nonneg_left (h j (mem_Icc.mpr ⟨hsj,le_rfl⟩)) (hf u)
  rw [Set.indicator_of_notMem h]
  exact mul_nonneg (hf _) (exp_pos _).le

end Irregular
