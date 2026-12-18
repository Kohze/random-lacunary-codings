import ScaleIntegral

open Real
noncomputable section
namespace Lacunary

/-- Predicted mean duration of a complete zero-to-one-to-zero cycle. -/
def ouMean : ℝ := 2 * √(2 * Real.pi) * ouScale 1

/-- Additive correction inside the square root of the moving barrier. -/
def ouConstant : ℝ := 2 * log (log 2 / (2 * √Real.pi))

theorem ouMean_pos : 0 < ouMean := by
  have hp := ouScale_pos (show (0:ℝ) < 1 by norm_num)
  unfold ouMean
  positivity

private lemma level_factor {u v δ : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : |u^2-v^2| ≤ δ * v^2) : |u/v - 1| ≤ δ := by
  rw [div_sub_one hv.ne', abs_div, abs_of_pos hv, div_le_iff₀ hv]
  apply le_of_mul_le_mul_right _ hv
  calc
    |u-v| * v ≤ |u-v| * (u+v) := by gcongr; linarith
    _ = |u^2 - v^2| := by
      rw [← abs_of_pos (add_pos hu hv), ← abs_mul]
      congr 1
      ring
    _ ≤ δ * v^2 := h
    _ = δ * v * v := by ring

private lemma exp_factor {x δ : ℝ} (hd : 0 ≤ δ) (hδ : δ ≤ 1/2)
    (hx : |x| ≤ δ) : |exp x - 1| ≤ 2*δ := by
  have ht : δ < 1 := by linarith
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  refine abs_le.mpr ⟨by linarith [add_one_le_exp x], ?_⟩
  have h : 1/(1-δ) ≤ 1 + 2*δ := by
    rw [div_le_iff₀ (sub_pos.mpr ht)]
    nlinarith
  linarith [(exp_le_exp.mpr hu).trans ((exp_bound_div_one_sub_of_interval hd ht).trans h)]

private lemma three_factors {a b c δ : ℝ} (hd : 0 ≤ δ) (hδ : δ ≤ 1/2)
    (ha : |a-1| ≤ δ) (hb : |b-1| ≤ δ) (hc : |c-1| ≤ 2*δ) :
    |a*b*c-1| ≤ 10*δ := by
  have h₁ : |c| ≤ 2 := abs_le.mpr (by constructor <;> linarith [(abs_le.mp hc).1,(abs_le.mp hc).2])
  have h₂ : |b| ≤ 2 := abs_le.mpr (by constructor <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2])
  have h₃ : |a*b*c-b*c| ≤ δ*2*2 := by
    rw [show a*b*c-b*c = (a-1)*b*c by ring, abs_mul, abs_mul]
    gcongr
  have h₄ : |b*c-c| ≤ δ*2 := by
    rw [show b*c-c = (b-1)*c by ring, abs_mul]
    gcongr
  linarith [abs_sub_le (a*b*c) (b*c) 1, abs_sub_le (b*c) c 1]

private lemma tail_identity {s w u : ℝ} (hs : 0 < log s) (hsp : 0 < s) (hw : 0 < w)
    (hu : 0 < u) :
    ouScale 1 / ouScale u =
      exp (u^2/2) / (u * ouScale u) * (u/√(2*log s)) *
      exp (((2*log s + log (log s) - 2*log w + ouConstant) - u^2)/2) *
      ((ouMean / log 2)*(w/s)) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hc : 0 < log 2 / (2 * √Real.pi) := by positivity
  have ha : ((2*log s + log (log s) - 2*log w + ouConstant) - u^2)/2 =
      (log s + log (log s)/2 - log w + log (log 2 / (2 * √Real.pi))) - u^2/2 := by
    unfold ouConstant
    ring
  rw [ha, exp_sub, exp_add, exp_sub, exp_add, exp_log hsp, exp_half (log (log s)),
    exp_log hs, exp_log hw, exp_log hc, ouMean,
    sqrt_mul (show (0:ℝ) ≤ 2 by norm_num), sqrt_mul (show (0:ℝ) ≤ 2 by norm_num)]
  have hp := ouScale_pos hu
  field_simp

/-- Pointwise relative error for the cycle tail at a perturbed level u.
Here w is the schedule value at log s. The exact cycle law is a separate
probabilistic obligation. -/
theorem ouTail_bound {u s w δ : ℝ} (hu : 2 ≤ u) (hs : 2 ≤ log s) (hsp : 0 < s)
    (hw : 0 < w) (hδ : δ ≤ 1/2) (hr : 4/u^2 ≤ δ)
    (hg : |log (log s) - 2*log w + ouConstant| ≤ δ * log s)
    (hb : |u^2 - (2*log s + log (log s) - 2*log w + ouConstant)| ≤ 2*δ) :
    |ouScale 1 / ouScale u - (ouMean / log 2)*(w/s)| ≤ 10*δ*((ouMean / log 2)*(w/s)) := by
  have hp : 0 < u := by linarith
  have hl : 0 < log s := by linarith
  have hd : 0 ≤ δ := (by positivity : 0 ≤ 4/u^2).trans hr
  have h₁ := (ouScale_reciprocal hu).trans hr
  have h₂ : |u/√(2*log s) - 1| ≤ δ := by
    refine level_factor hp (by positivity) ?_
    rw [sq_sqrt (by positivity : 0 ≤ 2 * log s)]
    obtain ⟨a,b⟩ := abs_le.mp hg
    obtain ⟨c,d⟩ := abs_le.mp hb
    exact abs_le.mpr (by constructor <;> nlinarith [mul_le_mul_of_nonneg_left hs hd])
  have h₃ : |exp (((2*log s + log (log s) - 2*log w + ouConstant) - u^2)/2) - 1| ≤ 2*δ := by
    apply exp_factor hd hδ
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_sub_comm]
    linarith
  have h₄ := three_factors hd hδ h₁ h₂ h₃
  have ht : 0 < (ouMean / log 2)*(w/s) :=
    mul_pos (div_pos ouMean_pos (log_pos (by norm_num))) (div_pos hw hsp)
  rw [tail_identity hl hsp hw hp]
  convert mul_le_mul_of_nonneg_right h₄ ht.le using 1
  rw [← abs_of_pos ht, ← abs_mul, sub_mul, one_mul, abs_of_pos ht]

end Lacunary
