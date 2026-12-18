import SampledEnergy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

private theorem step_integral {k : ℤ} (hk : k ≠ 0) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) (c : ℂ) :
    ‖∫ x in Set.Ioc (0:ℝ) 1, (Set.Ioc a b).indicator
      (fun y => Complex.exp (2 * (π:ℂ) * Complex.I * ((-k:ℤ):ℂ) * y) * c) x‖ ≤
      (‖c‖ / π) / |(k:ℝ)| := by
  let z := 2 * (π:ℂ) * Complex.I * ((-k:ℤ):ℂ)
  have hn : ‖z‖ = 2 * π * |(k:ℝ)| := by
    simp [z,abs_of_pos Real.pi_pos]
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have hz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; positivity)
  have heu (x : ℝ) : ‖Complex.exp (z * x)‖ = 1 := by
    simpa only [phase,Complex.ofReal_intCast] using phase_norm ((-k:ℤ):ℝ) x
  rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict_of_subset
    (Set.Ioc_subset_Ioc ha hb),integral_mul_const,← intervalIntegral.integral_of_le hab,
    integral_exp_mul_complex hz,norm_mul,norm_div,hn]
  have hd : ‖Complex.exp (z * b) - Complex.exp (z * a)‖ ≤ 2 := by
    exact (norm_sub_le _ _).trans (by rw [heu,heu]; norm_num)
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd (by positivity))
    (norm_nonneg c)).trans_eq ?_
  field_simp

variable {ι : Type*} {h : ℝ → ℂ} (s : Finset ι) (a b : ι → ℝ) (c : ι → ℂ)

theorem step_memLp (he : h =ᵐ[volume.restrict (Set.Ioc 0 1)]
    fun x => ∑ i ∈ s, (Set.Ioc (a i) (b i)).indicator (fun _ => c i) x) :
    MemLp h 2 (volume.restrict (Set.Ioc 0 1)) := by
  apply (memLp_congr_ae he).mpr
  exact memLp_finsetSum s fun i _ => (memLp_const (c i)).indicator measurableSet_Ioc

/-- Endpoint choices are immaterial. Overlapping intervals and repeated
    breakpoints are allowed. -/
theorem step_fourier_estimate (hab : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1)
    (he : h =ᵐ[volume.restrict (Set.Ioc 0 1)]
      fun x => ∑ i ∈ s, (Set.Ioc (a i) (b i)).indicator (fun _ => c i) x)
    (k : ℤ) (hk : k ≠ 0) :
    ‖fourierCoeffOn (show (0:ℝ)<1 by norm_num) h k‖ ≤
      (∑ i ∈ s, ‖c i‖ / π) / |(k:ℝ)| := by
  have h01 : (0:ℝ) < 1 := zero_lt_one
  let e := fun x : ℝ => Complex.exp (2 * (π:ℂ) * Complex.I * ((-k:ℤ):ℂ) * x)
  let g := fun i => (Set.Ioc (a i) (b i)).indicator (fun x => e x * c i)
  have hg (i : ι) (_hi : i ∈ s) : Integrable (g i) (volume.restrict (Set.Ioc 0 1)) := by
    have hc : Continuous fun x => e x * c i := by unfold e; fun_prop
    exact (show Integrable (fun x => e x * c i) (volume.restrict (Set.Ioc 0 1))
      from hc.integrableOn_Ioc).indicator measurableSet_Ioc
  have hfun (x : ℝ) : e x * (∑ i ∈ s, (Set.Ioc (a i) (b i)).indicator (fun _ => c i) x) =
      ∑ i ∈ s, g i x := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i _ => by
      by_cases hx : x ∈ Set.Ioc (a i) (b i) <;> simp [g,hx]
  rw [fourierCoeffOn_congr_ae h01 he, fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul,
    intervalIntegral.integral_of_le h01.le]
  simp only [smul_eq_mul, fourier_coe_apply, Complex.ofReal_one, div_one]
  change ‖∫ x in Set.Ioc (0:ℝ) 1, e x * _‖ ≤ _
  simp_rw [hfun]
  rw [integral_finsetSum s hg, Finset.sum_div]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  exact step_integral hk (hab i hi).1 (hab i hi).2.1 (hab i hi).2.2 (c i)

theorem step_fourier_bound (hab : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1)
    (he : h =ᵐ[volume.restrict (Set.Ioc 0 1)]
      fun x => ∑ i ∈ s, (Set.Ioc (a i) (b i)).indicator (fun _ => c i) x) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℤ, k ≠ 0 →
      ‖fourierCoeffOn (show (0:ℝ)<1 by norm_num) h k‖ ≤ D / |(k:ℝ)| :=
  ⟨_, sum_nonneg (fun _ _ => div_nonneg (norm_nonneg _) Real.pi_pos.le),
    step_fourier_estimate s a b c hab he⟩

theorem step_fourier_zero (hzero : (∫ x in (0:ℝ)..1, h x) = 0) :
    fourierCoeffOn (show (0:ℝ)<1 by norm_num) h 0 = 0 := by
  simp [fourierCoeffOn_eq_integral, hzero]

end Irregular
