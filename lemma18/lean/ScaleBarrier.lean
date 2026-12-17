import ScaleTail

open Real
noncomputable section
namespace Lacunary

/-- Moving level in logarithmic time, evaluated at the actual schedule. -/
def ouBarrier (w : ℝ → ℝ) (s : ℝ) : ℝ :=
  √(2*log s + log (log s) - 2*log (w (log s)) + ouConstant)

private lemma barrier_residual {x A y : ℝ} (hA : 4 ≤ A)
    (hc : |ouConstant| ≤ √x) (hw : 1 ≤ y) (hw' : y ≤ x) :
    |log x - 2*log y + ouConstant| ≤ A/√x * x := by
  have hx : 0 < x := by linarith
  have hp := sqrt_pos_of_pos hx
  have hz : log x ≤ √x := by
    have h := log_le_sub_one_of_pos (show 0 < √x / 2 by positivity)
    rw [log_div hp.ne' (by norm_num), log_sqrt hx.le] at h
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have he : A/√x * x = A * √x := by
    rw [div_mul_eq_mul_div, div_eq_iff hp.ne']
    rw [mul_assoc, ← sq, sq_sqrt hx.le]
  rw [he]
  have hy := log_le_log (by linarith : 0 < y) hw'
  have hn := log_nonneg hw
  obtain ⟨hl,hr⟩ := abs_le.mp hc
  exact abs_le.mpr (by constructor <;> nlinarith [mul_le_mul_of_nonneg_right hA hp.le])

private lemma perturbed_level {x A B d : ℝ} (hL : (2*A)^2 ≤ x) (hA : 4 ≤ A)
    (hg : |B - 2*x| ≤ A/√x * x) (hd : |d| ≤ A / (4*x)) :
    2 ≤ √B + d ∧ 4/(√B + d)^2 ≤ A/√x ∧ |(√B + d)^2 - B| ≤ 2*(A/√x) := by
  have hx : 64 ≤ x := by nlinarith
  have hx' : 0 < x := by linarith
  have hb : 2*A ≤ √x := (le_sqrt (by linarith) hx'.le).mpr hL
  have hb' : 8 ≤ √x := by linarith
  have hp : 0 < √x := by linarith
  have hs := sq_sqrt hx'.le
  have hδ : A/√x ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
  have he := mul_le_mul_of_nonneg_right hδ hx'.le
  obtain ⟨hl,hr⟩ := abs_le.mp hg
  have hB : 0 < B := by linarith
  have h₁ : √x + 1 ≤ √B := by
    rw [le_sqrt (by positivity) hB.le]
    nlinarith
  have h₂ : √B ≤ 2 * √x := by
    rw [sqrt_le_left (by positivity)]
    nlinarith
  have h₃ : |d| ≤ 1 := hd.trans ((div_le_iff₀ (by positivity : 0 < 4*x)).mpr (by nlinarith))
  have h₄ : √x ≤ √B + d := by linarith [(abs_le.mp h₃).1]
  refine ⟨by linarith, ?_, ?_⟩
  · have hs' : x ≤ (√B + d)^2 := by nlinarith
    rw [div_le_div_iff₀ (by linarith : 0 < (√B + d)^2) hp]
    nlinarith [mul_le_mul_of_nonneg_left hs' (by linarith : 0 ≤ A)]
  · have ha : |2*√B+d| ≤ 8*√x := by
      exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp h₃).1,(abs_le.mp h₃).2])
    rw [show (√B+d)^2-B = d*(2*√B+d) by nlinarith [sq_sqrt hB.le], abs_mul]
    refine (mul_le_mul hd ha (abs_nonneg _) (by positivity)).trans ?_
    apply le_of_eq
    field_simp
    nlinarith [congrArg (fun z => A*z) hs]

private lemma barrier_data {s A d : ℝ} {w : ℝ → ℝ}
    (hL : (2*A)^2 ≤ log s) (hA : 4 ≤ A) (hc : |ouConstant| ≤ √(log s))
    (hw : 1 ≤ w (log s)) (hw' : w (log s) ≤ log s) (hd : |d| ≤ A / (4 * log s)) :
    2 ≤ ouBarrier w s + d ∧
    4/(ouBarrier w s + d)^2 ≤ A/√(log s) ∧
    |(ouBarrier w s + d)^2 - (2*log s + log (log s) - 2*log (w (log s)) + ouConstant)| ≤
      2*(A/√(log s)) := by
  refine perturbed_level hL hA ?_ hd
  rw [show 2*log s + log (log s) - 2*log (w (log s)) + ouConstant - 2*log s =
    log (log s) - 2*log (w (log s)) + ouConstant by ring]
  exact barrier_residual hA hc hw hw'

/-- The levels in both deterministic products exceed the start of the return leg. -/
theorem ouBarrier_lower {s A d : ℝ} {w : ℝ → ℝ}
    (hL : (2*A)^2 ≤ log s) (hA : 4 ≤ A) (hc : |ouConstant| ≤ √(log s))
    (hw : 1 ≤ w (log s)) (hw' : w (log s) ≤ log s) (hd : |d| ≤ A / (4 * log s)) :
    2 ≤ ouBarrier w s + d :=
  (barrier_data hL hA hc hw hw' hd).1

/-- Quantitative comparison at either shifted level. The hypotheses on w
are pointwise and hold eventually for schedules of order log x at x = log s. -/
theorem ouBarrier_bound {s A d : ℝ} {w : ℝ → ℝ}
    (hs : 0 < s) (hL : (2*A)^2 ≤ log s) (hA : 4 ≤ A) (hc : |ouConstant| ≤ √(log s))
    (hw : 1 ≤ w (log s)) (hw' : w (log s) ≤ log s) (hd : |d| ≤ A / (4 * log s)) :
    |ouScale 1 / ouScale (ouBarrier w s + d) - (ouMean / log 2)*(w (log s)/s)| ≤
      10*(A/√(log s))*((ouMean / log 2)*(w (log s)/s)) := by
  obtain ⟨hl,hr,hb⟩ := barrier_data hL hA hc hw hw' hd
  have hx : 2 ≤ log s := by nlinarith
  have hp : 0 < log s := by linarith
  have hv : 2*A ≤ √(log s) := (le_sqrt (by linarith) hp.le).mpr hL
  have hδ : A/√(log s) ≤ 1/2 := (div_le_iff₀ (sqrt_pos_of_pos hp)).mpr (by linarith)
  exact ouTail_bound hl hx hs (by linarith) hδ hr (barrier_residual hA hc hw hw') hb

end Lacunary
