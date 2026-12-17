import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Real Finset
noncomputable section
namespace Lacunary

private lemma log_bounds {p : ℝ} (h' : p ≤ 1/2) :
    -p - 2 * p ^ 2 ≤ log (1-p) ∧ log (1-p) ≤ -p := by
  have hp : 0 < 1-p := by linarith
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hl
  have hj : (1-p)⁻¹ ≤ 1 + p + 2 * p^2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith [mul_nonneg (sq_nonneg p) (show 0 ≤ 1 - 2*p by linarith)]
  constructor <;> linarith [log_le_sub_one_of_pos hp]

/-- Deterministic bound for the avoidance product in Lemma 18.
The inputs are the individual cycle exceedance probabilities and their
summed errors, with no assertion of independence within a cycle. -/
theorem cycle_product_bounds (s : Finset ℕ) (p : ℕ → ℝ) (Q E : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1/2)
    (hQ : |(∑ i ∈ s, p i) - Q| ≤ E) :
    exp (-Q - E - 2 * ∑ i ∈ s, (p i)^2) ≤ ∏ i ∈ s, (1 - p i) ∧
    ∏ i ∈ s, (1 - p i) ≤ exp (-Q + E) := by
  have hl := sum_le_sum (s := s) (f := fun i => -(p i) - 2 * (p i)^2)
    (g := fun i => log (1 - p i)) (fun i hi => (log_bounds (hp i hi).2).1)
  have hu := sum_le_sum (s := s) (f := fun i => log (1 - p i))
    (g := fun i => -(p i)) (fun i hi => (log_bounds (hp i hi).2).2)
  rw [sum_sub_distrib, sum_neg_distrib, ← mul_sum] at hl
  rw [sum_neg_distrib] at hu
  have hid : (∏ i ∈ s, (1-p i)) = exp (∑ i ∈ s, log (1-p i)) := by
    rw [Real.exp_sum]
    exact prod_congr rfl fun i hi => (exp_log (by linarith [(hp i hi).2])).symm
  rw [hid, exp_le_exp, exp_le_exp]
  obtain ⟨hl',hu'⟩ := abs_le.mp hQ
  constructor <;> linarith

/-- Timing and embedding errors enter additively, and must be
multiplied by exp Q before they can be neglected. -/
theorem avoidance_relative_error (s t : Finset ℕ) (p q : ℕ → ℝ) (Q E ε P : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1/2)
    (hq : ∀ i ∈ t, 0 ≤ q i ∧ q i ≤ 1/2)
    (h₁ : |(∑ i ∈ s, p i) - Q| ≤ E) (h₂ : |(∑ i ∈ t, q i) - Q| ≤ E)
    (hl : (∏ i ∈ s, (1 - p i)) - ε ≤ P)
    (hu : P ≤ (∏ i ∈ t, (1 - q i)) + ε) :
    exp (-E - 2 * ∑ i ∈ s, (p i)^2) - ε * exp Q ≤ P * exp Q ∧
    P * exp Q ≤ exp E + ε * exp Q := by
  have hb := mul_le_mul_of_nonneg_right
    ((sub_le_sub (cycle_product_bounds s p Q E hp h₁).1 (le_refl ε)).trans hl) (exp_pos Q).le
  have hc := mul_le_mul_of_nonneg_right
    (hu.trans (add_le_add (cycle_product_bounds t q Q E hq h₂).2 (le_refl ε))) (exp_pos Q).le
  rw [sub_mul, ← exp_add, show -Q - E - 2 * (∑ i ∈ s, p i ^ 2) + Q =
    -E - 2 * (∑ i ∈ s, p i ^ 2) by ring] at hb
  rw [add_mul, ← exp_add, show -Q + E + Q = E by ring] at hc
  exact ⟨hb,hc⟩

end Lacunary
