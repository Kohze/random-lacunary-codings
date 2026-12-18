import BalancedMask
import SparseGroups

open Filter Finset Real
noncomputable section
namespace Irregular

/-- Floors of proportional counts in a common prefix differ by at most
    the absolute difference of the two full block counts. -/
theorem proportional_gap (m n : ℕ → ℕ) (k r : ℕ) (hr : r ≤ 2^k) :
    |(proportional m k r : ℝ) - proportional n k r| ≤ |(m k : ℝ) - n k| := by
  have hu (f g : ℕ → ℕ) : (proportional f k r : ℝ) - proportional g k r ≤
      |(f k : ℝ) - g k| := by
    let d := f k - g k
    have h : f k ≤ g k + d := by unfold d; omega
    have hb : proportional f k r ≤ proportional g k r + d := by
      unfold proportional
      have hh := Nat.mul_le_mul_left r h
      rw [Nat.mul_add] at hh
      refine (Nat.div_le_div_right (hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_right d hr)
        (r * g k)))).trans_eq ?_
      exact Nat.add_mul_div_left _ _ (by positivity)
    have hd : (d:ℝ) ≤ |(f k : ℝ) - g k| := by
      unfold d
      rcases le_total (g k) (f k) with h'|h'
      · rw [Nat.cast_sub h']
        exact le_abs_self _
      · rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero]
        exact abs_nonneg _
    have hb' : (proportional f k r : ℝ) ≤ (proportional g k r : ℝ) + d := by
      exact_mod_cast hb
    linarith
  have h := hu n m
  rw [abs_sub_comm (n k : ℝ)] at h
  exact abs_le.mpr ⟨by linarith, hu m n⟩

def balancedGap (m n : ℕ → ℕ) (t : ℕ) :=
  |(observationCount (balancedMask m) t : ℝ) - observationCount (balancedMask n) t|

theorem balanced_gap_step (m n : ℕ → ℕ) {k t : ℕ} (hm : m k ≤ 2^k) (hn : n k ≤ 2^k)
    (ht : 2^k ≤ t) (ht' : t ≤ 2^(k+1)) :
    balancedGap m n t ≤ balancedGap m n (2^k) + |(m k : ℝ) - n k| := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [pow_succ] at ht'
  have hr : r ≤ 2^k := by omega
  unfold balancedGap
  rw [balanced_prefix m k hm r hr, balanced_prefix n k hn r hr,
    Nat.cast_add, Nat.cast_add, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (proportional_gap m n k r hr))

def gapScale (k : ℕ) := √((2:ℝ)^(k+1)) / √(log ((k:ℝ)+1))

theorem gap_scale_growth (k : ℕ) (hk : 2 ≤ log ((k:ℝ)+1)) :
    (11/10) * gapScale k ≤ gapScale (k+1) := by
  have hpos : 0 < log ((k:ℝ)+1) := by linarith
  have hpos' : 0 < log ((k:ℝ)+1+1) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hh := Real.log_le_log (by positivity : 0 < (k:ℝ)+1+1)
    (show (k:ℝ)+1+1 ≤ ((k:ℝ)+1)*2 by linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [Real.log_mul (by positivity) (by norm_num)] at hh
  have hlog : (11/10:ℝ)^2 * log ((k:ℝ)+1+1) ≤ 2 * log ((k:ℝ)+1) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold gapScale
  rw [Nat.cast_succ, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hpos'.le,
    Real.sq_sqrt (by positivity), Real.sq_sqrt hpos.le, pow_succ _ (k+1)]
  linarith only [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (2:ℝ)^(k+1))]

theorem gap_scale_date {k t : ℕ} (ht : 2^k ≤ t) (ht' : t ≤ 2^(k+1))
    (hp : 0 < log (log (t:ℝ))) (ht1 : 1 < t) :
    gapScale k ≤ 2 * √(t:ℝ) / √(log (log (t:ℝ))) := by
  have hlog : log (log (t:ℝ)) ≤ log ((k:ℝ)+1) := by
    apply Real.log_le_log (Real.log_pos (by exact_mod_cast ht1))
    have h := Real.log_le_log (by positivity : 0 < (t:ℝ))
      (show (t:ℝ) ≤ (2:ℝ)^(k+1) by exact_mod_cast ht')
    rw [Real.log_pow, Nat.cast_succ] at h
    exact h.trans (mul_le_of_le_one_right (by positivity)
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))
  have hs : √((2:ℝ)^(k+1)) ≤ 2 * √(t:ℝ) := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity), pow_succ]
    exact ⟨by positivity, by linarith [show (2:ℝ)^k ≤ t by exact_mod_cast ht]⟩
  exact div_le_div₀ (by positivity) hs (by positivity) (Real.sqrt_le_sqrt hlog)

/-- Sum all earlier block discrepancies geometrically under one common
    allowance B. A fixed initial discrepancy is absorbed in K. -/
theorem balanced_gap_prefix (m n : ℕ → ℕ) (hm : ∀ k, m k ≤ 2^k) (hn : ∀ k, n k ≤ 2^k)
    {C K B : ℝ} {j k : ℕ} (hK : 0 ≤ K) (hK' : 10*C ≤ K) (hB : 1 ≤ B)
    (hbase : balancedGap m n (2^j) ≤ K * gapScale j)
    (hs : ∀ i ≥ j, 2 ≤ log ((i:ℝ)+1))
    (hj : j ≤ k)
    (hd : ∀ i, j ≤ i → i < k → |(m i:ℝ)-n i| ≤ C * B * gapScale i) :
    balancedGap m n (2^k) ≤ K * B * gapScale k := by
  have hB0 : 0 ≤ B := by linarith
  induction k, hj using Nat.le_induction with
  | base =>
    exact hbase.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK hB)
      (by unfold gapScale; positivity))
  | succ k hj ih =>
    have hprev := ih (fun i hi hi' => hd i hi (Nat.lt_succ_of_lt hi'))
    apply (balanced_gap_step m n (hm k) (hn k)
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)) le_rfl).trans
    apply (add_le_add hprev (hd k hj (Nat.lt_succ_self _))).trans
    have hcoef : K + C ≤ K * (11/10) := by linarith
    calc
      _ = (K+C) * (B * gapScale k) := by ring
      _ ≤ (K * (11/10)) * (B * gapScale k) :=
        mul_le_mul_of_nonneg_right hcoef (by unfold gapScale; positivity)
      _ = K * B * (11/10 * gapScale k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (gap_scale_growth k (hs k hj)) (by positivity)

theorem group_gap {A : ℕ → ℝ} (q : HarmonicGroups A) (hA : Tendsto A atTop atTop)
    (m n : ℕ → ℕ) (hm : ∀ k, m k ≤ 2^k) (hn : ∀ k, n k ≤ 2^k)
    {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ᶠ k : ℕ in atTop,
      |(m k:ℝ) - n k| ≤ C * (q.level (k+1):ℝ) * √((2:ℝ)^(k+1)) / √(log ((k:ℝ)+1))) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℕ in atTop,
      |(observationCount (balancedMask m) t:ℝ) - observationCount (balancedMask n) t| ≤
        K * A t * √(t:ℝ) / √(log (log (t:ℝ))) := by
  have hlog : Tendsto (fun t : ℕ => log (t:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs : ∀ᶠ k : ℕ in atTop, 2 ≤ log ((k:ℝ)+1) := by
    filter_upwards [hlog.eventually (eventually_ge_atTop 2), eventually_gt_atTop 0] with k hk hk'
    exact hk.trans (Real.log_le_log (by positivity) (by linarith))
  obtain ⟨j, hj⟩ := eventually_atTop.mp (hs.and hd)
  have hpos : 0 < gapScale j := by
    have hp : 0 < log ((j:ℝ)+1) := by linarith [(hj j le_rfl).1]
    unfold gapScale
    positivity
  let K := 10*C + 1 + balancedGap m n (2^j) / gapScale j
  have hb : 0 ≤ balancedGap m n (2^j) / gapScale j :=
    div_nonneg (abs_nonneg _) hpos.le
  have hK : 0 < K := by unfold K; linarith
  have hK' : 10*C ≤ K := by unfold K; linarith
  have hbase : balancedGap m n (2^j) ≤ K * gapScale j :=
    (div_le_iff₀ hpos).mp (by unfold K; linarith)
  refine ⟨2*(K+C), by positivity, ?_⟩
  filter_upwards [hA.eventually (eventually_ge_atTop 1), eventually_ge_atTop (2^j),
    (Real.tendsto_log_atTop.comp hlog).eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 1] with t ht htj hp ht1
  let k := Nat.log 2 t
  have hjk : j ≤ k := by
    have h := Nat.log_mono_right (b := 2) htj
    rwa [Nat.log_pow (by decide)] at h
  have htk : 2^k ≤ t := Nat.pow_log_le_self 2 (by omega)
  have htk' : t ≤ 2^(k+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).le
  have ht0 : 0 ≤ A t := by linarith
  have aux (i : ℕ) (hi : j ≤ i) (hi' : i ≤ k) :
      |(m i:ℝ) - n i| ≤ C * A t * gapScale i := by
    have hlevel : (q.level (i+1):ℝ) ≤ A t := by
      by_cases hz : q.level (i+1) = 0
      · rwa [hz,Nat.cast_zero]
      · apply q.level_budget hz
        rw [Nat.add_sub_cancel]
        exact (Nat.pow_le_pow_right (by decide) hi').trans htk
    apply (hj i hi).2.trans
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlevel hC)
      (by positivity)
  have hprev := balanced_gap_prefix m n hm hn hK.le hK' ht hbase
    (fun i hi => (hj i hi).1) hjk (fun i hi hi' => aux i hi hi'.le)
  apply (balanced_gap_step m n (hm k) (hn k) htk htk').trans
  apply (add_le_add hprev (aux k hjk le_rfl)).trans
  calc
    _ = (K+C) * A t * gapScale k := by ring
    _ ≤ (K+C) * A t * (2 * √(t:ℝ) / √(log (log (t:ℝ)))) :=
      mul_le_mul_of_nonneg_left (gap_scale_date htk htk' hp ht1) (by positivity)
    _ = _ := by ring

end Irregular
