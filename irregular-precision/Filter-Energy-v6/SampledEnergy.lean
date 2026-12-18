import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.FourierTransform

open MeasureTheory Real Finset Set
noncomputable section
namespace Irregular

def phase (w x : ℝ) : ℂ := Complex.exp (2 * (π:ℂ) * Complex.I * (w:ℂ) * (x:ℂ))

theorem phase_norm (w x : ℝ) : ‖phase w x‖ = 1 := by
  simp [phase,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

def bandTransform (R : ℝ) (f : ℝ → ℂ) (w : ℝ) :=
  ∫ x in (0:ℝ)..R, phase w x * f x

theorem phase_coeff {R : ℝ} (hR : 0 < R) (f : ℝ → ℂ) (w : ℝ) (n : ℕ) :
    fourierCoeffOn hR (fun x => phase w x * f x) (-(n:ℤ)) =
      (1/R) • bandTransform R f (w+n/R) := by
  rw [fourierCoeffOn_eq_integral,sub_zero,neg_neg]
  unfold bandTransform
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  have : Fact (0 < R) := ⟨hR⟩
  dsimp only
  rw [fourier_coe_apply,smul_eq_mul,← mul_assoc]
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem modulated_L2 {R : ℝ} {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 R))) (w : ℝ) :
    MemLp (fun x => phase w x * f x) 2 (volume.restrict (Set.Ioc 0 R)) := by
  have hm : Measurable (phase w) := by unfold phase; fun_prop
  refine hf.of_le (hm.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards with x
  simp [phase_norm]

theorem sampled_energy {R : ℝ} (hR : 0 < R) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 R))) (w : ℝ) (N : ℕ) :
    ∑ n ∈ range N, ‖bandTransform R f (w+n/R)‖^2 ≤
      R * ∫ x in (0:ℝ)..R, ‖f x‖^2 := by
  have hp := hasSum_sq_fourierCoeffOn hR (modulated_L2 hf w)
  let g := fun n : ℕ => -(n:ℤ)
  have hg : Function.Injective g := by intro i j h; simp [g] at h; exact h
  have he := hp.summable.sum_le_tsum ((range N).image g) (fun i _ => sq_nonneg _)
  rw [hp.tsum_eq,sum_image hg.injOn,sub_zero,smul_eq_mul] at he
  simp only [g,phase_coeff hR,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),
    mul_pow,← Finset.mul_sum,norm_mul,phase_norm,one_mul,one_div] at he
  rw [inv_pow,inv_mul_le_iff₀ (by positivity)] at he
  apply he.trans_eq
  field_simp

end Irregular
