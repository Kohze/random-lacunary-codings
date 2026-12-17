import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Real Finset
noncomputable section
namespace Lacunary

/-- Uniform loss for the weighted Gaussian sum. Application uses
w j = (j+1)^(δ-1), t = a d², N = floor U, m = floor (min U (1/d²)).
For d = 0 take m = N. Covers the logarithmic endpoint δ = 0. -/
theorem rotation_cutoff (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (hd : Antitone w)
    (m N : ℕ) (hm : m ≤ N) (t a : ℝ) (ht : 0 ≤ t) (ha : 0 < a)
    (hu : t*m ≤ a) (hl : m = N ∨ a/2 ≤ t*m) :
    exp (-a) * (∑ j ∈ range m, w j) ≤
      ∑ j ∈ range N, w j * exp (-t * (j+1 : ℝ)) ∧
    (∑ j ∈ range N, w j * exp (-t * (j+1 : ℝ))) ≤
      (∑ j ∈ range m, w j) / (1 - exp (-(a/2))) := by
  let f (j : ℕ) := w j * exp (-t * (j+1 : ℝ))
  have hf (j : ℕ) : 0 ≤ f j := mul_nonneg (hw j) (exp_pos _).le
  have he : exp (-(a/2)) < 1 := exp_lt_one_iff.mpr (by linarith)
  constructor
  · change _ ≤ ∑ j ∈ range N, f j
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun j _ _ => hf j))
    rw [mul_sum]
    refine sum_le_sum (fun j hj => ?_)
    have hj' : (j:ℝ) + 1 ≤ m := by exact_mod_cast (mem_range.mp hj : j < m)
    unfold f
    rw [mul_comm (exp (-a))]
    apply mul_le_mul_of_nonneg_left _ (hw j)
    exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hj' ht])
  · change (∑ j ∈ range N, f j) ≤ _
    have head : ∑ j ∈ range m, f j ≤ ∑ j ∈ range m, w j := by
      refine sum_le_sum (fun j _ => ?_)
      exact mul_le_of_le_one_right (hw j) (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
    rw [le_div_iff₀ (sub_pos.mpr he)]
    have tail : ∑ j ∈ range (N-m), f (m+j) ≤ exp (-(a/2)) * (∑ j ∈ range N, f j) := by
      rcases hl with h|h
      · rw [h, Nat.sub_self, range_zero, sum_empty]
        exact mul_nonneg (exp_pos _).le (sum_nonneg (fun j _ => hf j))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le N m))
          (fun j _ _ => hf j)) (exp_pos (-(a/2))).le)
      rw [mul_sum]
      refine sum_le_sum (fun j _ => ?_)
      unfold f
      rw [mul_left_comm (exp _), ← exp_add, Nat.cast_add]
      exact mul_le_mul (hd (Nat.le_add_left j m))
        (exp_le_exp.mpr (by linarith)) (exp_pos _).le (hw j)
    have hsplit := sum_range_add f m (N-m)
    rw [Nat.add_sub_of_le hm] at hsplit
    linarith

end Lacunary
