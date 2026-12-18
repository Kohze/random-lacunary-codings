import AveragedKernel
import DirectResponse
import BinMass

open MeasureTheory Real Filter Finset
noncomputable section
namespace Irregular

theorem direct_kernel {F : ℝ → ℂ} {K ρ : ℝ → ℝ} {h : ℝ → ℂ}
    {a b C L : ℝ} (s : ℝ) (ha : 0 < a)
    (hf : Measurable F) (hk : Measurable K) (hr : Measurable ρ) (hh : Measurable h)
    (hr₀ : ∀ᵐ x ∂volume.restrict (Set.Ioc a b), 0 ≤ ρ x)
    (hi : Integrable (fun u => ‖F u‖^2)) (hj : Integrable (fun y => K y^2))
    (hs : ∀ u, u ∉ Set.Icc (-L) L → F u = 0)
    (ho : OscillationBound a b ρ h C)
    (hr' : IntegrableOn ρ (Set.Ioc a b)) (hr₁ : (∫ x in Set.Ioc a b, ρ x) ≤ 1)
    (hp : ∀ y, 0 ≤ K y) (hk' : Integrable K) (hk₁ : (∫ y, K y) ≤ 1)
    {H : ℝ} (hH : ∀ y, ‖h y‖ ≤ H) :
    (∫ x in Set.Ioc a b, ∫ z, squareResponse F K ρ h s z x) ≤ H^2 * ∫ u, ‖F u‖^2 := by
  let ν := volume.restrict (Set.Ioc a b)
  let W := fun w : ℝ × ℝ => squareResponse F K ρ h s w.1 w.2
  obtain ⟨h₁,h₂,_⟩ := kernel_energy s hf hk hr hh hr₀ hi hj hs ho
  obtain ⟨h₃,h₄,h₅⟩ := kernel_majorant hf hk hp hi hk'
  let E := fun z => ∫ u, ‖F u‖^2 * K (z-u)
  change (∫ x, ∫ z, W (z,x) ∂volume ∂ν) ≤ _
  rw [← integral_integral_swap (f:=fun z x => W (z,x)) h₂]
  have hd : (fun z => ∫ x, W (z,x) ∂ν) ≤ᵐ[volume] fun z => H^2 * E z := by
    filter_upwards [h₁,h₃,h₂.prod_right_ae] with z hzi hzk hzx
    have hE : 0 ≤ E z := integral_nonneg fun u => mul_nonneg (sq_nonneg _) (hp _)
    apply (integral_mono_ae hzx (hr'.mul_const (H^2 * E z)) ?_).trans
    · rw [integral_mul_const]
      exact mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) hE) hr₁
    filter_upwards [hr₀,ae_restrict_mem measurableSet_Ioc] with x hx hx'
    exact mul_le_mul_of_nonneg_left (direct_response s z x hp hk' hk₁ hH hzk
      (hzi x (ha.trans hx'.1))) hx
  apply (integral_mono_ae h₂.integral_prod_left (h₄.const_mul (H^2)) hd).trans
  rw [integral_const_mul,h₅]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (integral_nonneg fun _ => sq_nonneg _) hk₁) (sq_nonneg _)

end Irregular
