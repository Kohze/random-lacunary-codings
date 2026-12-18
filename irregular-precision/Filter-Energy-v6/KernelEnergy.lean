import ShiftedEnergy
import BinEnergy

open MeasureTheory Real Filter Finset
noncomputable section
namespace Irregular

def squareResponse (F : ℝ → ℂ) (K : ℝ → ℝ) (ρ : ℝ → ℝ) (h : ℝ → ℂ)
    (s z x : ℝ) := ρ x * ‖∫ u, logSignal (shiftedInput F K z) h s x u‖^2

theorem square_measurable {F : ℝ → ℂ} {K ρ : ℝ → ℝ} {h : ℝ → ℂ} (s : ℝ)
    (hf : Measurable F) (hk : Measurable K) (hr : Measurable ρ) (hh : Measurable h) :
    Measurable fun w : ℝ × ℝ => squareResponse F K ρ h s w.1 w.2 := by
  have he : StronglyMeasurable fun v : (ℝ × ℝ) × ℝ =>
      logSignal (shiftedInput F K v.1.1) h s v.1.2 v.2 := by
    apply Measurable.stronglyMeasurable
    unfold logSignal shiftedInput
    fun_prop
  exact (hr.comp measurable_snd).mul (he.integral_prod_right'.measurable.norm.pow_const 2)

theorem kernel_energy {F : ℝ → ℂ} {K ρ : ℝ → ℝ} {h : ℝ → ℂ}
    {a b C L : ℝ} (s : ℝ)
    (hf : Measurable F) (hk : Measurable K) (hr : Measurable ρ) (hh : Measurable h)
    (hr₀ : ∀ᵐ x ∂volume.restrict (Set.Ioc a b), 0 ≤ ρ x)
    (hi : Integrable (fun u => ‖F u‖^2)) (hj : Integrable (fun y => K y^2))
    (hs : ∀ u, u ∉ Set.Icc (-L) L → F u = 0)
    (ho : OscillationBound a b ρ h C) :
    (∀ᵐ z, ∀ x : ℝ, 0 < x → Integrable (logSignal (shiftedInput F K z) h s x)) ∧
    Integrable (fun w : ℝ × ℝ => squareResponse F K ρ h s w.1 w.2)
      (volume.prod (volume.restrict (Set.Ioc a b))) ∧
    (∫ x in Set.Ioc a b, ∫ z, squareResponse F K ρ h s z x) ≤
      C * exp L * exp (-s) * ((∫ u, ‖F u‖^2) * ∫ y, K y^2) := by
  let ν := volume.restrict (Set.Ioc a b)
  let W := fun w : ℝ × ℝ => squareResponse F K ρ h s w.1 w.2
  let E := fun z => ∫ u, ‖shiftedInput F K z u‖^2
  let A := C * exp L * exp (-s)
  have hm : Measurable W := square_measurable s hf hk hr hh
  obtain ⟨hz,he,heq⟩ := shifted_energy hf hk hi hj
  have ht : ∀ᵐ z, (∀ x : ℝ, 0 < x → Integrable (logSignal (shiftedInput F K z) h s x)) ∧
      Integrable (fun x => W (z,x)) ν ∧ (∫ x, W (z,x) ∂ν) ≤ A * E z := by
    filter_upwards [hz] with z hzi
    apply ho.2 L s _ _ hzi
    · intro u hu
      simp [shiftedInput,hs u hu]
    · unfold shiftedInput
      fun_prop
  have he' (z : ℝ) : (∫ x, ‖W (z,x)‖ ∂ν) = ∫ x, W (z,x) ∂ν := by
    apply integral_congr_ae
    filter_upwards [hr₀] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ W (z,x) from mul_nonneg hx (sq_nonneg _))]
  have ht' : Integrable W (volume.prod ν) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨ht.mono fun _ h' => h'.2.1,?_⟩
    refine (he.const_mul A).mono' hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [ht] with z hh'
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _),he']
    exact hh'.2.2
  refine ⟨ht.mono fun _ h' => h'.1,ht',?_⟩
  change (∫ x, ∫ z, W (z,x) ∂volume ∂ν) ≤ _
  rw [← integral_integral_swap (f:=fun z x => W (z,x)) ht',← heq,← integral_const_mul]
  exact integral_mono_ae ht'.integral_prod_left (he.const_mul A) (ht.mono fun _ h' => h'.2.2)

end Irregular
