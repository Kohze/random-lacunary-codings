import WalkSmall
import ResetBlocks

open MeasureTheory ProbabilityTheory Filter Real Finset
open scoped Topology
noncomputable section
namespace Irregular

private theorem history_exponent :
    ∀ᶠ s : ℕ in atTop,
      exp (-(((s:ℝ)^(3/5:ℝ))^2)/(2*(s:ℝ))) ≤ 1/(s:ℝ)^3 := by
  have ht : Tendsto (fun s : ℕ => log (s:ℝ)^5 / (s:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,one_mul,add_zero] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 5 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0,
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/6^5))] with s hs h
  have hp : 0 < (s:ℝ) := by positivity
  have he : 6 * log (s:ℝ) ≤ (s:ℝ)^(1/5:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity)
    rw [mul_pow, ← Real.rpow_mul_natCast hp.le,
      show (1/5:ℝ)*((5:ℕ):ℝ) = 1 by norm_num, Real.rpow_one]
    linarith only [(div_lt_iff₀ hp).mp h]
  have hid : ((s:ℝ)^(3/5:ℝ))^2 = (s:ℝ)^(1/5:ℝ) * s := by
    rw [← Real.rpow_mul_natCast hp.le, show (3/5:ℝ)*((2:ℕ):ℝ) = 1/5+1 by norm_num,
      Real.rpow_add hp, Real.rpow_one]
  calc
    _ = exp (-((s:ℝ)^(1/5:ℝ))/2) := by rw [hid]; congr 1; field_simp
    _ ≤ exp (-log ((s:ℝ)^3)) := by
      apply exp_le_exp.mpr
      rw [Real.log_pow]
      push_cast
      linarith
    _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]

/-- The union bound at each horizon s is summable even when every horizon
    is tested. The zero time is allowed among the prefix dates. -/
theorem walk_history_noise (z : ℕ) :
    Summable fun s : ℕ => canonicalWalk.real {x | ∃ t : ℕ, t ≤ s ∧
      (s:ℝ)^(3/5:ℝ) < |streamWalk z x t|} := by
  have hu : Summable fun s : ℕ => 1/(s:ℝ)^2 :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  apply (hu.mul_left 4).of_norm_bounded_eventually_nat
  filter_upwards [history_exponent, eventually_gt_atTop 0] with s he hs
  have hp : 0 < (s:ℝ) := by positivity
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  rw [Real.norm_of_nonneg measureReal_nonneg]
  have h := gaussian_max_increment canonicalWalk (range (s+1))
    (fun t x => streamWalk z x t) (fun t => (t:NNReal))
    (show 0 < (s:ℝ)^(3/5:ℝ) by positivity) hp
    (fun t ht => by rw [NNReal.coe_natCast]; exact_mod_cast Nat.le_of_lt_succ (mem_range.mp ht))
    (fun t _ => canonical_walk_law z t)
  simp only [mem_range, Nat.lt_succ_iff, card_range, Nat.cast_add, Nat.cast_one] at h
  refine h.trans ?_
  calc
    _ ≤ (2*(s:ℝ)) * 2 * (1/(s:ℝ)^3) := by gcongr; linarith
    _ = 4 * (1/(s:ℝ)^2) := by field_simp; ring

/-- Restriction to an arbitrary strictly increasing sequence of resets. -/
theorem history_noise (q : Resets) :
    Summable fun i => canonicalWalk.real {x | ∃ t : ℕ, t ≤ q.s i ∧
      (q.s i:ℝ)^(3/5:ℝ) < |streamWalk 1 x t|} :=
  (walk_history_noise 1).comp_injective q.mono.injective

end Irregular
