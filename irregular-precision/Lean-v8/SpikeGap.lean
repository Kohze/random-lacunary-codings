import SpikeBarrier
import TailGroups
import RoughTest

open Real
noncomputable section
namespace Irregular

/-- Cancellation of the common baseline gives a gap independent of the
    reset start. The absolute value allows either ordering of the widths. -/
theorem spike_width_gap {τ : ℝ} (hτ : 0 < τ) (s p : ℕ) (z z' : ℝ) :
    |spikeWidth (4*τ) τ τ s p z - spikeWidth (4*τ) τ τ s p z'| =
      (√(p:ℝ)/4) * |z' - z| := by
  have he : spikeWidth (4*τ) τ τ s p z - spikeWidth (4*τ) τ τ s p z' =
      (√(p:ℝ)/4) * (z' - z) := by
    unfold spikeWidth
    field_simp
    ring
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √(p:ℝ)/4)]

theorem spike_gap {A : ℕ → ℝ} (g : HarmonicGroups A) {τ : ℝ} (hτ : 0 < τ)
    (i p s t : ℕ) (ht : 0 < t) (hi : 2^(i-1) ≤ t) (hp : p ≤ 4*t)
    (hr : 1 ≤ roughRate t) (hlog : roughRate t ≤ 2*√(log (i:ℝ)))
    (ht' : roughRate t ≤ √(t:ℝ)) (hA : 1 ≤ A t) :
    |(spikeCount p (spikeWidth (4*τ) τ τ s p (lowHeight g i)) t : ℝ) -
      spikeCount p (spikeWidth (4*τ) τ τ s p (highHeight g i)) t| ≤
      2*A t*√(t:ℝ)/roughRate t := by
  have hr0 : 0 < roughRate t := by linarith
  have hl0 : 0 < √(log (i:ℝ)) := by linarith
  have ht0 : 0 < √(t:ℝ) := by positivity
  have ha0 : 0 ≤ A t := by linarith
  have hmass : (g.level i:ℝ) ≤ A t := by
    by_cases he : g.level i = 0
    · rwa [he, Nat.cast_zero]
    · exact g.level_budget he hi
  have hheight : |highHeight g i - lowHeight g i| ≤ 2*A t/roughRate t := by
    apply (height_gap g i).trans
    rw [div_le_div_iff₀ hl0 hr0]
    exact (mul_le_mul hmass hlog hr0.le ha0).trans_eq (by ring)
  have hroot : √(p:ℝ) ≤ 2*√(t:ℝ) := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
    exact ⟨by positivity, by norm_num; exact_mod_cast hp⟩
  have hone : 1 ≤ A t*√(t:ℝ)/roughRate t := by
    rw [le_div_iff₀ hr0,one_mul]
    exact ht'.trans (le_mul_of_one_le_left ht0.le hA)
  apply (spike_count_gap _ _ _ _).trans
  rw [spike_width_gap hτ]
  refine (add_le_add (mul_le_mul (div_le_div_of_nonneg_right hroot (by norm_num))
    hheight (abs_nonneg _) (by positivity)) hone).trans_eq ?_
  ring

theorem spike_envelope {τ : ℝ} (hτ : 0 < τ) (p s t : ℕ) {C z : ℝ}
    (ht : 0 < t) (hr : 1 ≤ roughRate t) (hC : 1 ≤ C) (hz : 0 ≤ z)
    (hs : (s:ℝ) ≤ C*√(t:ℝ)*roughRate t) :
    |(spikeCount p (spikeWidth (4*τ) τ τ s p z) t:ℝ) - 1/2*(t:ℝ)| ≤
      (C+1)*√(t:ℝ)*roughRate t := by
  let w := spikeWidth (4*τ) τ τ s p z
  have hw : w ≤ (s:ℝ) := by
    unfold w spikeWidth
    rw [div_le_iff₀ (by positivity)]
    linarith only [show 0 ≤ τ*z*√(p:ℝ) by positivity, show 0 ≤ τ*(s:ℝ) by positivity]
  have hroot : 1 ≤ √(t:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast ht)
  have hunit := one_le_mul_of_one_le_of_one_le hroot hr
  have hlow := Nat.lt_floor_add_one ((t:ℝ)/2)
  have hbase : (⌊(t:ℝ)/2⌋₊:ℝ) ≤ spikeCount p w t :=
    Nat.cast_le.mpr (spikeCount_base p w t)
  have hhigh : (spikeCount p w t:ℝ) ≤ (t:ℝ)/2 + (s:ℝ) := by
    unfold spikeCount
    refine (Nat.floor_le (add_nonneg (by positivity) (le_max_left _ _))).trans ?_
    exact add_le_add le_rfl (max_le (by positivity)
      ((sub_le_self _ (by positivity)).trans hw))
  have hC0 : 0 ≤ C*√(t:ℝ)*roughRate t :=
    mul_nonneg (mul_nonneg (zero_le_one.trans hC) (Real.sqrt_nonneg _)) (zero_le_one.trans hr)
  change |(spikeCount p w t:ℝ) - 1/2*(t:ℝ)| ≤ _
  rw [abs_le]
  constructor <;> linarith only [hbase, hlow, hhigh, hC0, hs, hunit]

end Irregular
