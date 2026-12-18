import Mathlib.Analysis.PSeries
open Real Finset
noncomputable section
namespace Irregular

def decayWeight (D : ℝ) (i : ℤ) := D * |(i:ℝ)| ^ (-(3/2:ℝ))

theorem weight_bounds {D : ℝ} (hd : 0 ≤ D) :
    (∀ i, 0 ≤ decayWeight D i) ∧ Summable (decayWeight D) := by
  refine ⟨fun i => mul_nonneg hd (rpow_nonneg (abs_nonneg _) _),?_⟩
  exact (Real.summable_abs_int_rpow (show (1:ℝ)<3/2 by norm_num)).mul_left D

theorem weight_square (D : ℝ) {i : ℤ} (hi : i ≠ 0) :
    (D / |(i:ℝ)|)^2 = |(i:ℝ)| * decayWeight D i ^ 2 := by
  have hp : 0 < |(i:ℝ)| := abs_pos.mpr (by exact_mod_cast hi)
  unfold decayWeight
  rw [mul_pow,← Real.rpow_mul_natCast hp.le,
    show -(3/2:ℝ)*((2:ℕ):ℝ) = -((3:ℕ):ℝ) by norm_num,
    Real.rpow_neg hp.le,Real.rpow_natCast]
  field_simp

end Irregular
