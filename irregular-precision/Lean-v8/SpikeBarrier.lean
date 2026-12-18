import GaussianCells
import SpikeMask

open Real
noncomputable section
namespace Irregular

/-- Width chosen so the real, unrounded count gives height z at date p. -/
def spikeWidth (I τ d : ℝ) (s p : ℕ) (z : ℝ) :=
  (d*s - τ*z*√(p:ℝ))/I

variable {I τ d z w : ℝ} {s p t : ℕ}

theorem spike_count_gap (p : ℕ) (w w' : ℝ) (t : ℕ) :
    |(spikeCount p w t:ℝ) - spikeCount p w' t| ≤ |w-w'|+1 := by
  let f := fun b : ℝ => (t:ℝ)/2 + max 0 (b - |(t:ℝ)-p|/2)
  have hf (b : ℝ) : 0 ≤ f b := add_nonneg (by positivity) (le_max_left _ _)
  have hu : |f w - f w'| ≤ |w-w'| := by
    unfold f
    rw [add_sub_add_left_eq_sub, max_comm 0, max_comm 0]
    exact (abs_max_sub_max_le_abs _ _ _).trans_eq (by rw [sub_sub_sub_cancel_right])
  change |(⌊f w⌋₊:ℝ) - ⌊f w'⌋₊| ≤ |w-w'|+1
  rw [abs_le] at hu ⊢
  constructor <;> linarith [Nat.floor_le (hf w), Nat.floor_le (hf w'),
    Nat.lt_floor_add_one (f w), Nat.lt_floor_add_one (f w')]

theorem spike_barrier_inside (hI : 0 < I) (hτ : 0 < τ) (hp : 0 < p) (ht : 0 < t)
    (hz : 0 ≤ z) (hsize : 2*τ*z ≤ I*√(p:ℝ)) (hw : w = spikeWidth I τ d s p z)
    (hin : |(t:ℝ)-p| ≤ 2*w) :
    z ≤ clockBarrier I τ (1/2) (d*s) t (spikeCount p w t) := by
  have hp' : 0 < √(p:ℝ) := by positivity
  have hdiff : √(t:ℝ) - √(p:ℝ) ≤ |(t:ℝ)-p| / √(p:ℝ) := by
    apply (le_div_iff₀ hp').mpr
    nlinarith only [sq_nonneg (√(t:ℝ) - √(p:ℝ)), Real.sq_sqrt (Nat.cast_nonneg t),
      Real.sq_sqrt (Nat.cast_nonneg p), le_abs_self ((t:ℝ)-p), abs_nonneg ((t:ℝ)-p)]
  have hchange : τ*z*(√(t:ℝ) - √(p:ℝ)) ≤ I * |(t:ℝ)-p| / 2 := by
    apply (mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ τ*z)).trans
    rw [← mul_div_assoc, div_le_iff₀ hp']
    linarith only [mul_le_mul_of_nonneg_right hsize (abs_nonneg ((t:ℝ)-p))]
  have hcount : (spikeCount p w t:ℝ) ≤ (t:ℝ)/2 + (w - |(t:ℝ)-p|/2) := by
    change (⌊(t:ℝ)/2 + max 0 (w - |(t:ℝ)-p|/2)⌋₊:ℝ) ≤ _
    rw [max_eq_right (by linarith : 0 ≤ w - |(t:ℝ)-p|/2)]
    exact Nat.floor_le (add_nonneg (by positivity) (by linarith))
  have hw' : w * I = d*s - τ*z*√(p:ℝ) := (eq_div_iff hI.ne').mp hw
  unfold clockBarrier
  rw [le_div_iff₀ (by positivity)]
  linarith only [hchange, hw', mul_le_mul_of_nonneg_left hcount hI.le]

theorem spike_barrier_center (hI : 0 < I) (hτ : 0 < τ) (hp : 0 < p)
    (hw0 : 0 ≤ w) (hw : w = spikeWidth I τ d s p z) :
    clockBarrier I τ (1/2) (d*s) p (spikeCount p w p) ≤ z + I/(τ*√(p:ℝ)) := by
  have hw' : w * I = d*s - τ*z*√(p:ℝ) := (eq_div_iff hI.ne').mp hw
  have hcount : (p:ℝ)/2 + w < (spikeCount p w p:ℝ) + 1 := by
    change (p:ℝ)/2 + w < (⌊(p:ℝ)/2 + max 0 (w - |(p:ℝ)-p|/2)⌋₊:ℝ) + 1
    rw [sub_self, abs_zero, zero_div, sub_zero, max_eq_right hw0]
    exact Nat.lt_floor_add_one _
  unfold clockBarrier
  rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
  linarith only [hw', mul_lt_mul_of_pos_left hcount hI]

theorem spike_barrier_outside (hI : 0 < I) (hτ : 0 < τ) (ht : 0 < t)
    (hout : 2*w ≤ |(t:ℝ)-p|) :
    d*s/(τ*√(t:ℝ)) ≤ clockBarrier I τ (1/2) (d*s) t (spikeCount p w t) := by
  have hcount : (spikeCount p w t:ℝ) ≤ (t:ℝ)/2 := by
    rw [spikeCount_outside p w t hout]
    exact Nat.floor_le (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hcount hI.le]

end Irregular
