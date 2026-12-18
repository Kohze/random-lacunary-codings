import BlockTargets
import TailGroups

open Real Filter
noncomputable section
namespace Irregular

/-- Truncation at zero cannot enlarge the unilateral error when
the larger floor vanishes. This also covers negative targets. -/
private lemma floors_gap (x y : ℝ) :
    |(⌊x⌋₊:ℝ) - ⌊y⌋₊| ≤ |x-y| + 1 := by
  have h (a b : ℝ) : (⌊a⌋₊:ℝ) - ⌊b⌋₊ ≤ |a-b| + 1 := by
    by_cases ha : 0 ≤ a
    · linarith [Nat.floor_le ha,Nat.lt_floor_add_one b,le_abs_self (a-b)]
    · rw [Nat.floor_eq_zero.mpr (by linarith : a < 1),Nat.cast_zero]
      linarith [Nat.cast_nonneg (α := ℝ) ⌊b⌋₊,abs_nonneg (a-b)]
  have h' := h y x
  rw [abs_sub_comm y x] at h'
  exact abs_le.mpr ⟨by linarith,h x y⟩

variable {A : ℕ → ℝ} (q : HarmonicGroups A) {I τ : ℝ}

/-- Outside the sparse groups the counts agree exactly. Inside a group
the geometric scale dominates the rounding error at every index. -/
theorem target_gap_all (hI : 0 < I) (hτ : 0 < τ) (k : ℕ) :
    |(targetCount I τ (lowHeight q) k : ℝ) - targetCount I τ (highHeight q) k| ≤
      (τ/I+1) * (q.level (k+1):ℝ) * √((2:ℝ)^(k+1)) / √(log ((k:ℝ)+1)) := by
  by_cases h : q.level (k+1) = 0
  · simp [targetCount,targetReal,lowHeight,highHeight,h]
  have hg := (le_max_left _ _).trans (q.level_logsize h)
  rw [Nat.cast_succ] at hg
  have hp : 0 < √(log ((k:ℝ)+1)) := Real.sqrt_pos.mpr (by linarith)
  have hL : (1:ℝ) ≤ q.level (k+1) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have hroot : √(log ((k:ℝ)+1)) ≤ √((2:ℝ)^(k+1)) := by
    apply Real.sqrt_le_sqrt
    have hk : (k:ℝ)+1 ≤ (2:ℝ)^(k+1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := k+1)).le
    linarith [Real.log_le_sub_one_of_pos (show 0 < (k:ℝ)+1 by positivity)]
  have hu : 1 ≤ (q.level (k+1):ℝ) * √((2:ℝ)^(k+1)) / √(log ((k:ℝ)+1)) := by
    rw [le_div_iff₀ hp,one_mul]
    exact hroot.trans (le_mul_of_one_le_left (by positivity) hL)
  have hd := height_gap q (k+1)
  rw [Nat.cast_succ] at hd
  refine (floors_gap (targetReal I τ (lowHeight q) k) (targetReal I τ (highHeight q) k)).trans ?_
  unfold targetReal
  rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ τ / I * √((2:ℝ)^(k+1)))]
  refine (add_le_add (mul_le_mul_of_nonneg_left hd (by positivity)) hu).trans_eq ?_
  ring

theorem target_gap (hI : 0 < I) (hτ : 0 < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      |(targetCount I τ (lowHeight q) k : ℝ) - targetCount I τ (highHeight q) k| ≤
      C * (q.level (k+1):ℝ) * √((2:ℝ)^(k+1)) / √(log ((k:ℝ)+1)) :=
  ⟨τ/I+1,by positivity,Eventually.of_forall (target_gap_all q hI hτ)⟩

end Irregular
