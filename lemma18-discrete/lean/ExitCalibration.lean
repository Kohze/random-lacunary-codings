import ScaleBarrier
open Real
noncomputable section
namespace Lacunary

def intensity (w : ℝ → ℝ) (s : ℝ) := (w (log s) / s) / log 2

/-- Conversion from the reciprocal scale to the height of a potential,
with explicit room for the linear Gaussian remainder. -/
theorem height_normalize {x p F a r : ℝ} (hx : 0 < x) (hp : 0 < p) (ha : 0 ≤ a)
    (hr : 0 ≤ r) (hs : r ≤ 1/2)
    (h : |x/p - x*a| ≤ r*(x*a)) (hf : |F-p| *a ≤ r) :
    |a*F-1| ≤ 3*r := by
  have he : |1-a*p| ≤ r*(a*p) := by
    apply le_of_mul_le_mul_left _ hx
    apply le_of_mul_le_mul_right _ (inv_pos.mpr hp)
    rw [show x*|1-a*p| *p⁻¹ = |x/p-x*a| by
      have eq : x/p-x*a = x*(1-a*p)*p⁻¹ := by field_simp
      rw [eq,abs_mul,abs_mul,abs_of_pos hx,abs_of_pos (inv_pos.mpr hp)]]
    exact h.trans_eq (by field_simp)
  have hl := abs_le.mp he
  have hle : a*p ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_right hs (mul_nonneg ha hp.le)]
  have hh := he.trans (mul_le_mul_of_nonneg_left hle hr)
  have hh' : |a*F-a*p| ≤ r := by
    rw [← mul_sub,abs_mul,abs_of_nonneg ha,mul_comm]
    exact hf
  rw [abs_le] at hh hh' ⊢
  constructor <;> linarith

/-- An overshoot anywhere between the shifted levels gives one
common reciprocal-height comparison for all perturbation sequences. -/
theorem calibrate_height {F w : ℝ → ℝ}
    (hrem : ∀ u : ℝ, 0 ≤ u → |F u - 2*√(2*Real.pi)*ouScale u| ≤ 6*u)
    {s A u r : ℝ} (hs : 0 < s) (hL : (2*A)^2 ≤ log s) (hA : 4 ≤ A)
    (hc : |ouConstant| ≤ √(log s)) (hw : 1 ≤ w (log s)) (hw' : w (log s) ≤ log s)
    (hd : |u-ouBarrier w s| ≤ A / (4 * log s))
    (hr : 10*(A/√(log s)) ≤ r) (hsmall : r ≤ 1/2)
    (hsize : 6*u*intensity w s ≤ r) :
    |intensity w s * F u - 1| ≤ 3*r := by
  have hlo := ouBarrier_lower hL hA hc hw hw' hd
  have ht := ouBarrier_bound hs hL hA hc hw hw' hd
  rw [add_sub_cancel] at hlo ht
  have ha : 0 ≤ intensity w s := div_nonneg (div_nonneg (by linarith) hs.le)
    (log_pos (by norm_num : (1:ℝ) < 2)).le
  have hA' : 0 ≤ A := by linarith
  have hpos : 0 < u := by linarith
  have hscale := ouScale_pos hpos
  refine height_normalize (x := ouMean) (p := 2*√(2*Real.pi)*ouScale u)
    ouMean_pos (by positivity) ha (le_trans (by positivity) hr) hsmall ?_
    ((mul_le_mul_of_nonneg_right (hrem u hpos.le) ha).trans hsize)
  rw [show ouMean / (2*√(2*Real.pi)*ouScale u) = ouScale 1 / ouScale u by
    unfold ouMean
    field_simp, show ouMean*intensity w s = (ouMean / log 2)*(w (log s)/s) by
    unfold intensity
    ring]
  have hw0 : 0 < w (log s) := by linarith
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have hmu := ouMean_pos
  exact ht.trans (mul_le_mul_of_nonneg_right hr (by positivity))

end Lacunary
