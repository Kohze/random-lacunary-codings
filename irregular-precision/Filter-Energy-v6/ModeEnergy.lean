import BandEnergy

open MeasureTheory Real
noncomputable section
namespace Irregular

theorem scaled_band {R : ℝ} (hR : 0 < R) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 R))) {a b : ℝ} (hab : a ≤ b)
    {c : ℝ} (hc : c ≠ 0) :
    (∫ w in a..b, ‖bandTransform R f (c*w)‖^2) ≤
      |c|⁻¹ * ∫ x in (0:ℝ)..R, ‖f x‖^2 := by
  rw [intervalIntegral.integral_comp_mul_left (fun w => ‖bandTransform R f w‖^2) hc,smul_eq_mul]
  rcases lt_or_gt_of_ne hc with h|h
  · rw [abs_of_neg h,inv_neg,intervalIntegral.integral_symm, mul_neg, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonpos_left
      (band_plancherel hR hf (mul_le_mul_of_nonpos_left hab h.le)) (inv_nonpos.mpr h.le))
  rw [abs_of_pos h]
  exact mul_le_mul_of_nonneg_left (band_plancherel hR hf
    (mul_le_mul_of_nonneg_left hab h.le)) (inv_nonneg.mpr h.le)

/-- For one nonzero Fourier mode the multiplier density contributes
    only its essential supremum and inverse frequency. -/
theorem mode_energy {R : ℝ} (hR : 0 < R) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 R))) {a b : ℝ} (hab : a ≤ b)
    {ρ : ℝ → ℝ} {M : ℝ} (hm : 0 ≤ M) (hr : Measurable ρ)
    (hb : ∀ᵐ w ∂volume.restrict (Set.Ioc a b), 0 ≤ ρ w ∧ ρ w ≤ M)
    {k : ℤ} (hk : k ≠ 0) (s : ℝ) :
    IntegrableOn (fun w => ρ w * ‖bandTransform R f ((k:ℝ)*exp s*w)‖^2) (Set.Ioc a b) ∧
    (∫ w in Set.Ioc a b, ρ w * ‖bandTransform R f ((k:ℝ)*exp s*w)‖^2) ≤
      M * (exp (-s) / |(k:ℝ)|) * ∫ x in (0:ℝ)..R, ‖f x‖^2 := by
  let g := fun w => ‖bandTransform R f ((k:ℝ)*exp s*w)‖^2
  have hct : Continuous g :=
    ((continuous_band hR hf).comp (continuous_const.mul continuous_id)).norm.pow 2
  have hi : IntegrableOn g (Set.Ioc a b) := hct.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hu : (fun w => ρ w*g w) ≤ᵐ[volume.restrict (Set.Ioc a b)] fun w => M*g w :=
    hb.mono fun _ h => mul_le_mul_of_nonneg_right h.2 (sq_nonneg _)
  have hj : IntegrableOn (fun w => ρ w*g w) (Set.Ioc a b) := by
    refine (hi.const_mul M).mono' (hr.mul hct.measurable).aestronglyMeasurable ?_
    filter_upwards [hu,hb] with w hw h
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h.1 (show 0 ≤ g w from sq_nonneg _))]
    exact hw
  refine ⟨hj,?_⟩
  apply (integral_mono_ae hj (hi.const_mul M) hu).trans
  rw [integral_const_mul,← intervalIntegral.integral_of_le hab,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hm
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have h := scaled_band hR hf hab (mul_ne_zero hk' (exp_pos s).ne')
  rw [abs_mul,abs_of_pos (exp_pos s),mul_inv, mul_comm |(k:ℝ)|⁻¹,← exp_neg,← div_eq_mul_inv] at h
  exact h

end Irregular
