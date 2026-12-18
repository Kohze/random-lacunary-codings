import HistoryEnergy

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {κ A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    {a b R G U : ℝ} {ρ ψ : ℝ → ℝ} {T : Finset κ} {D : κ → Set ℝ} {h : ℝ → ℂ}

/-- Closing the estimate for one innovation. Integrating the clipped
    multiplier bound against the filtered prefix cancels the scale penalty. -/
theorem capped_innovation (hc : FreshBound a b ρ ψ T D h R G U)
    (p : ℕ → Measure A) [∀ j, IsProbabilityMeasure (p j)]
    {s t : ℕ} (hst : s ≤ t) (V : ℕ → ℝ) (B r : ℝ) (L : ℝ → ℕ → A → ℝ)
    (hl : ∀ j, Measurable fun z : ℝ × A => L z.1 j z.2)
    (hn : ∀ u, ∀ j ∈ Icc s t, ∀ y, 0 ≤ L u j y)
    (hi : ∀ u, ∀ j ∈ Icc s t, Integrable (L u j) (p j))
    (hm : ∀ u, ∀ j ∈ Icc s t, (∫ y, L u j y ∂p j) ≤ 1)
    {f : ℝ → ℝ} (hf : ∀ u, 0 ≤ f u) (hfm : Measurable f)
    (hf₂ : Integrable (fun u => f u ^ 2))
    (hz : ∀ u, u ∉ Set.Icc (-R) R → f u = 0) :
    let F := fun (x : ℕ → A) (u : ℝ) => (cutDensity f L s t (prefixCap V G B r) (u,x) : ℂ)
    let Z := fun x => freshCost a b ρ ψ T D h (F x) (V t)
    Integrable Z (Measure.infinitePi p) ∧
    (∫ x, Z x ∂Measure.infinitePi p) ≤ U * exp r * ∫ u, f u ^ 2 := by
  intro F Z
  let P := Measure.infinitePi p
  let H := cutDensity f L s t (prefixCap V G B r)
  obtain ⟨hi',he,_⟩ := capped_class_bounds volume p hst V G B r L hl hn hi hm hf hfm hf₂
  have h₁ : Measurable (Function.uncurry F) :=
    Complex.measurable_ofReal.comp ((cut_measurable hfm hl s t (prefixCap V G B r)).comp measurable_swap)
  have heq (x u) : ‖F x u‖^2 = H (u,x)^2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have h₂ : ∀ᵐ x ∂P, Integrable (fun u => ‖F x u‖^2) := by
    simp only [heq]
    exact hi'.prod_left_ae
  have h₃ : ∀ᵐ x ∂P, ∀ u, u ∉ Set.Icc (-R) R → F x u = 0 := by
    filter_upwards with x u hu
    unfold F cutDensity
    by_cases hj : (u,x) ∈ survived L s t (prefixCap V G B r) <;> simp [hj,hz u hu]
  have h₄ : Integrable (fun x => exp (-max (V t-G) 0) * ∫ u, ‖F x u‖^2) P := by
    simp only [heq]
    exact hi'.integral_prod_right.const_mul _
  have hbound := history_energy hc P (s:=fun _ => V t) h₁ measurable_const h₂ h₃ h₄
  refine ⟨hbound.1,hbound.2.trans ?_⟩
  simp only [heq,integral_const_mul]
  rw [mul_assoc U (exp r)]
  exact mul_le_mul_of_nonneg_left he hc.2.2.2.2.2.2.1

end Irregular
