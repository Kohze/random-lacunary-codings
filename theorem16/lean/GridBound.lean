import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Real Finset

noncomputable section
namespace Lacunary

/-- Distance in a circle of circumference q from the origin to grid site j.
The signed offset x is reduced to [-1/2,1/2], and 0 ≤ j < q. -/
def gridDistance (q : ℕ) (x : ℝ) (j : ℕ) : ℝ :=
  min |x + j| |x + j - q|

private lemma geometric_bound (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ j ∈ range n, exp (-t) ^ j ≤ 1 + 1 / t := by
  have he : exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [geom_sum_eq he.ne, div_le_iff_of_neg (sub_neg.mpr he)]
  have he' : (t + 1) * exp (-t) ≤ 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos t), one_mul]
    exact add_one_le_exp t
  have hu : (1 + 1 / t) * (exp (-t) - 1) ≤ -1 := by
    apply le_of_mul_le_mul_right _ ht
    field_simp
    linarith
  exact hu.trans (by linarith [pow_nonneg (exp_pos (-t)).le n])

private lemma ray_bound (j : ℕ) {t x : ℝ} (hx : -(1/2) ≤ x) :
    exp (-(t ^ 2) * (x + (j + 1 : ℝ)) ^ 2) ≤
      exp (-(t ^ 2) * x ^ 2) * exp 1 * exp (-t) ^ j := by
  have hj : 0 ≤ (j : ℝ) := by positivity
  have h : x ^ 2 + (j : ℝ) ^ 2 ≤ (x + (j + 1 : ℝ)) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2*x+1) (by linarith : 0 ≤ (j:ℝ)+1)]
  rw [← Real.exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg t), sq_nonneg (t*j - 1/2)]

private lemma grid_center {n : ℕ} {x : ℝ} (hx : x ≤ 1/2) :
    gridDistance (n+1) x 0 = |x| := by
  simp only [gridDistance, Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
  rw [min_eq_left]
  have hn : 0 ≤ (n : ℝ) := by positivity
  exact le_trans (abs_le.mpr ⟨by linarith, by linarith⟩ :
    |x| ≤ -(x - (n+1))) (neg_le_abs _)

private lemma grid_other {n j : ℕ} (hj : j < n) {x t : ℝ} (hx : |x| ≤ 1/2) :
    exp (-(t ^ 2) * gridDistance (n+1) x (j+1) ^ 2) ≤
    exp (-(t ^ 2) * x ^ 2) * exp 1 *
       (exp (-t) ^ j + exp (-t) ^ (n - 1 - j)) := by
  rw [mul_add]
  unfold gridDistance
  rcases min_choice |x + ↑(j+1)| |x + ↑(j+1) - ↑(n+1)| with h | h
  · rw [h, sq_abs, Nat.cast_add, Nat.cast_one]
    exact (ray_bound j (abs_le.mp hx).1).trans (le_add_of_nonneg_right (by positivity))
  · rw [h, sq_abs]
    have h' := ray_bound (t := t) (n - 1 - j) (x := -x)
      (by linarith [(abs_le.mp hx).2])
    rw [neg_sq x] at h'
    have hR : x + ↑(j+1) - ↑(n+1) = -(-x + (↑(n - 1 - j) + 1 : ℝ)) := by
      rw [Nat.cast_sub (by omega : j ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast
      ring
    rw [hR, neg_sq]
    exact h'.trans (le_add_of_nonneg_left (by positivity))

/-- A translated Gaussian on the q-grid, with signed displacement x in mesh
units and inverse width t in the same units. The lower estimate is the
nearest term and the upper estimate is uniform in q, x and t. -/
theorem grid_gaussian_bounds {q : ℕ} (hq : 0 < q) {x t : ℝ} (hx : |x| ≤ 1/2)
    (ht : 0 < t) :
    exp (-(t ^ 2) * x ^ 2) ≤ ∑ j ∈ range q, exp (-(t ^ 2) * gridDistance q x j ^ 2) ∧
    ∑ j ∈ range q, exp (-(t ^ 2) * gridDistance q x j ^ 2) ≤
      (1 + 2 * exp 1 * (1 + 1 / t)) * exp (-(t ^ 2) * x ^ 2) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [sum_range_succ', grid_center (abs_le.mp hx).2, sq_abs]
  refine ⟨le_add_of_nonneg_left (sum_nonneg (fun _ _ => (exp_pos _).le)), ?_⟩
  have h := sum_le_sum (s := range n)
    (fun j hj => grid_other (t := t) (mem_range.mp hj) hx)
  rw [← mul_sum, sum_add_distrib, sum_range_reflect (fun j => exp (-t) ^ j)] at h
  apply le_trans (add_le_add_left h _)
  have he := mul_le_mul_of_nonneg_left
    (add_le_add (geometric_bound n ht) (geometric_bound n ht))
    (by positivity : 0 ≤ exp (-(t ^ 2) * x ^ 2) * exp 1)
  linarith

/-- Stability when each distance is changed by at most H mesh units. -/
theorem perturbed_grid_gaussian_bounds {q : ℕ} (hq : 0 < q) {x t H : ℝ} (hx : |x| ≤ 1/2)
    (ht : 0 < t) (d : ℕ → ℝ) (hd : ∀ j < q, |d j - gridDistance q x j| ≤ H) :
    exp (-(2 * t ^ 2) * (x ^ 2 + H ^ 2)) ≤ ∑ j ∈ range q, exp (-(t ^ 2) * d j ^ 2) ∧
    ∑ j ∈ range q, exp (-(t ^ 2) * d j ^ 2) ≤
      exp (t ^ 2 * H ^ 2) * ((1 + 2 * exp 1 * (1 + √2 / t)) * exp (-(t ^ 2 / 2) * x ^ 2)) := by
  constructor
  · have h0 := hd 0 hq
    have hc : gridDistance q x 0 = |x| := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
      exact grid_center (abs_le.mp hx).2
    rw [hc] at h0
    have h1 : (d 0 - |x|) ^ 2 ≤ H ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h0 2
    have h2 : d 0 ^ 2 ≤ 2 * (x ^ 2 + H ^ 2) := by
      nlinarith [sq_nonneg (d 0 - 2 * |x|), sq_abs x]
    refine le_trans ?_ (single_le_sum (f := fun j => exp (-(t ^ 2) * d j ^ 2))
      (fun _ _ => (exp_pos _).le) (mem_range.mpr hq))
    exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg t)])
  · have hg := (grid_gaussian_bounds hq hx (t := t / √2) (by positivity)).2
    rw [show 1 / (t / √2) = √2 / t by field_simp, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hg
    apply le_trans _ (mul_le_mul_of_nonneg_left hg (exp_pos (t ^ 2 * H ^ 2)).le)
    rw [mul_sum]
    refine sum_le_sum (fun j hj => ?_)
    rw [← exp_add, exp_le_exp]
    have h1 : (d j - gridDistance q x j) ^ 2 ≤ H ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hd j (mem_range.mp hj)) 2
    have h2 : gridDistance q x j ^ 2 ≤ 2 * (d j ^ 2 + H ^ 2) := by
      nlinarith [sq_nonneg (2 * d j - gridDistance q x j)]
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg t)]

end Lacunary
