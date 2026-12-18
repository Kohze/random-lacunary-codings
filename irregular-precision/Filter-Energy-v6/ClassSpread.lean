import CutSpread
import BlockSquare
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A : Type*} [MeasurableSpace A]

def classOutput (f : ℝ → ℝ) (L : ℝ → ℕ → A → ℝ) (s n : ℕ) (V : ℕ → ℝ)
    (B : ℝ) (E : Set (ℝ × (ℕ → A))) (x : ℕ → A) (u : ℝ) :=
  E.indicator (cutDensity f L s n (budgetCap V B)) (u,x)

/-- The terminal class is selected after the block. The convolved
    increments on the right are computed using only fixed online caps. -/
theorem class_spread {f K : ℝ → ℝ} {L : ℝ → ℕ → A → ℝ} {s n : ℕ}
    (hsn : s ≤ n) (V : ℕ → ℝ) (G B : ℝ) (r : ℤ)
    (hf : ∀ u, 0 ≤ f u) (hfm : Measurable f)
    (hf₂ : Integrable (fun u => f u^2))
    (hl : ∀ i, Measurable fun z : ℝ × A => L z.1 i z.2)
    {D : ℝ} (hn : ∀ u, ∀ i ∈ Icc s n, ∀ y, 0 ≤ L u i y ∧ L u i y ≤ D)
    (hk : ∀ u, 0 ≤ K u) (hkm : Measurable K) (hk₂ : Integrable (fun u => K u^2))
    {E : Set (ℝ × (ℕ → A))} (hE : E ⊆ finalClass L hsn V G r)
    (hme : MeasurableSet E) (x : ℕ → A) (z : ℝ) :
    let Y := classOutput f L s n V B E x
    let H := fun j u => cutDensity f L s j (prefixCap V G B r) (u,x)
    let R := fun i u => L u i (x i)
    0 ≤ spread K Y z ∧ spread K Y z ≤ spread K (H s) z +
      ∑ j ∈ Ico s n, |spreadChange K (H j) (R (j+1)) z| := by
  intro Y H R
  have hp {k : ℕ} (hkn : k ≤ n) (u : ℝ) (i : ℕ) (hi : i ∈ Icc s k) (y : A) :
      0 ≤ L u i y := (hn u i (Icc_subset_Icc le_rfl hkn hi) y).1
  have hh (j : ℕ) (hj : j ∈ Icc s n) : Integrable (fun u => K (z-u)*H j u) :=
    cut_spread_int (mem_Icc.mp hj).1 hf hfm hl (hp (mem_Icc.mp hj).2) hk hkm _ _ _
      (spread_int z hkm hk₂ hfm hf₂)
  have hY (u : ℝ) : 0 ≤ Y u ∧ Y u ≤ H n u := by
    refine ⟨?_,cut_final_class hsn V G B r hf (hp le_rfl) hE (u,x)⟩
    exact Set.indicator_nonneg (fun w _ => cut_nonneg s n _ hf (hp le_rfl) w) _
  have hy : Measurable Y :=
    ((cut_measurable hfm hl s n (budgetCap V B)).indicator hme).comp measurable_prodMk_right
  apply spread_telescoping hsn K H R Y z hk hh _ _ hY
  · intro j hj u
    exact cut_update (mem_Ico.mp hj).1 _ hf (hp (mem_Ico.mp hj).2) (u,x)
  · intro j hj
    obtain ⟨hsj,hjn⟩ := mem_Ico.mp hj
    exact spread_change_int (D:=D) (hh j (mem_Icc.mpr ⟨hsj,hjn.le⟩))
      ((hl _).comp measurable_prodMk_right) (fun u => hn u _ (mem_Icc.mpr ⟨by omega,hjn⟩) _)
  refine (hh n (mem_Icc.mpr ⟨hsn,le_rfl⟩)).mono'
    ((hkm.comp (measurable_const.sub measurable_id)).mul hy).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hk _) (hY u).1)]
  exact mul_le_mul_of_nonneg_left (hY u).2 (hk _)

end Irregular
