import WalkDrift
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Real Filter
noncomputable section
namespace Lacunary

private theorem exp_lower {c A : ℝ} (hc : 0 < c) (hA : 0 < A) (k : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∀ l : ℕ, exp (c*T) ≤ (l:ℝ) → A*T^k ≤ √(l:ℝ) := by
  have hc' : 0 < c / 2 := by positivity
  filter_upwards [(isLittleO_pow_exp_pos_mul_atTop k hc').def (one_div_pos.mpr hA),
    eventually_gt_atTop (0:ℝ)] with T h hT
  intro l hl
  simp only [Real.norm_eq_abs,abs_of_pos (pow_pos hT k),abs_of_pos (exp_pos _)] at h
  have h₁ : A*T^k ≤ exp (c/2*T) := by
    rw [one_div,← div_eq_inv_mul,le_div_iff₀ hA,mul_comm] at h
    exact h
  refine h₁.trans ((le_sqrt (exp_pos _).le (Nat.cast_nonneg l)).mpr ?_)
  rw [sq,← exp_add,show c/2*T+c/2*T = c*T by ring]
  exact hl

private theorem drift_polynomial (T : ℝ) (hT : 1 < T) :
    24*(3*√(log T))^3 * slopeBound (3*√(log T)) * T ≤ 450000*T^24 := by
  have hp := log_pos hT
  have ht : 0 < T := by linarith
  have hr : √(log T) ≤ T := (sqrt_le_left ht.le).mpr
    (by nlinarith [log_le_sub_one_of_pos ht])
  have he : exp ((2*(3*√(log T)))^2/2) = T^18 := by
    rw [show (2*(3*√(log T)))^2/2 = (18:ℕ)*log T by
      push_cast
      nlinarith [sq_sqrt hp.le],exp_nat_mul,exp_log ht]
  unfold slopeBound
  rw [he]
  calc
    _ ≤ 24*(3*T)^3 * (14*(7*T)^2*T^18)*T := by
      have : 1+2*(3*√(log T)) ≤ 7*T := by linarith
      gcongr
    _ = 444528*T^24 := by ring
    _ ≤ _ := by gcongr; norm_num

/-- Exponential growth of the first integer sample controls both the
generator remainder and the first-jump displacement throughout a window. -/
theorem eventual_small_jump {c R : ℝ} (hc : 0 < c) (hr : 0 < R) :
    ∀ᶠ T : ℝ in atTop, ∀ l : ℕ, exp (c*T) ≤ (l:ℝ) →
      driftBound (3*√(log T)) l ≤ 1/T ∧
      1 / (l:ℝ) + 2*R * (1 / √(l:ℝ)) ≤ 1 / log T ∧ T ≤ (l:ℝ) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),exp_lower hc (by norm_num : (0:ℝ) < 450000) 24,
    exp_lower hc (show 0 < 1+2*R by positivity) 1] with T hT h₁ h₂
  intro l hl
  have ht : 0 < T := by linarith
  have hx := log_pos hT
  have hp := (exp_pos _).trans_le hl
  have hs := sqrt_pos_of_pos hp
  have h := h₂ l hl
  rw [pow_one] at h
  have h3 : T ≤ √(l:ℝ) := by nlinarith
  have h4 : √(l:ℝ) ≤ (l:ℝ) := by nlinarith [sq_sqrt hp.le]
  refine ⟨?_,?_,h3.trans h4⟩
  · have hu := (drift_polynomial T hT).trans (h₁ l hl)
    unfold driftBound
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ hs ht,one_mul]
    exact hu
  · calc
      _ ≤ 1 / √(l:ℝ) + 2*R*(1/√(l:ℝ)) :=
        add_le_add (one_div_le_one_div_of_le hs h4) le_rfl
      _ = (1+2*R)/√(l:ℝ) := by ring
      _ ≤ 1/T := (div_le_div_iff₀ hs ht).mpr (by simpa only [one_mul] using h)
      _ ≤ _ := one_div_le_one_div_of_le hx (by linarith [log_le_sub_one_of_pos ht])

end Lacunary
