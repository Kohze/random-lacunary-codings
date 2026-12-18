import BalancedMask
import Drawdown
import Mathlib.Data.Nat.Log

open MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Irregular

/-- A proportional prefix count differs from its real-valued target by
    less than one, with the sign fixed by rounding down. -/
theorem proportional_error (m : ℕ → ℕ) (k r : ℕ) :
    (proportional m k r : ℝ) ≤ (r:ℝ)*((m k:ℝ)/(2:ℝ)^k) ∧
    (r:ℝ)*((m k:ℝ)/(2:ℝ)^k) < (proportional m k r : ℝ) + 1 := by
  have hp : 0 < (2:ℕ)^k := by positivity
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor
  · exact_mod_cast Nat.div_mul_le_self (r * m k) (2^k)
  · have h : r * m k < (proportional m k r + 1) * 2^k := by
      have hd := Nat.div_add_mod (r*m k) (2^k)
      have hu := Nat.mod_lt (r*m k) hp
      unfold proportional
      rw [Nat.succ_mul, Nat.mul_comm _ (2^k)]
      omega
    exact_mod_cast h

/-- Count starting immediately after the preceding dyadic endpoint. -/
def blockCount (m : ℕ → ℕ) (i t : ℕ) :=
  (observationCount (balancedMask m) t : ℝ) -
    observationCount (balancedMask m) (2^(i-1))

theorem blockCount_endpoint (m : ℕ → ℕ) (hm : ∀ k, m k ≤ 2^k)
    {i : ℕ} (hi : 1 ≤ i) : blockCount m i (2^i) = (m (i-1) : ℝ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  unfold blockCount
  rw [balanced_endpoint m k (hm k), Nat.cast_add, Nat.succ_sub_one]
  ring

private theorem suffix_count (m : ℕ → ℕ) (hm : ∀ k, m k ≤ 2^k)
    {k t : ℕ} (hr : 3/8 ≤ (m k : ℝ)/(2:ℝ)^k) (ha : 2^k < t) (hb : t ≤ 2^(k+1)) :
    3/8 * ((2:ℝ)^(k+1) - t) ≤ blockCount m (k+1) (2^(k+1)) - blockCount m (k+1) t := by
  let r := t - 2^k
  have hh : t = 2^k + r := by unfold r; omega
  have hs : r ≤ 2^k := by rw [pow_succ] at hb; omega
  have hp : blockCount m (k+1) t = (proportional m k r : ℝ) := by
    unfold blockCount
    rw [Nat.add_sub_cancel, hh, balanced_prefix m k (hm k) r hs, Nat.cast_add]
    ring
  have ht : (t:ℝ) = (2:ℝ)^k + r := by exact_mod_cast hh
  have hd : (r:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hs
  have he : (2:ℝ)^k * ((m k:ℝ)/(2:ℝ)^k) = m k := by field_simp
  rw [hp, blockCount_endpoint m hm (by omega), Nat.add_sub_cancel, pow_succ]
  linarith only [ht, he, (proportional_error m k r).1, mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hd)]

theorem balanced_suffix (m : ℕ → ℕ) (hm : ∀ k, m k ≤ 2^k)
    {I : ℝ} (hI : 0 < I) (h : ∀ᶠ k : ℕ in atTop, 3/8 ≤ (m k : ℝ)/(2:ℝ)^k) :
    ∀ᶠ i : ℕ in atTop, ∀ t : ℕ, 2^(i-1) < t → t ≤ 2^i →
      (I/4 + I/8)*((2:ℝ)^i - t) - 0 ≤ I*(blockCount m i (2^i) - blockCount m i t) := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  filter_upwards [eventually_gt_atTop n] with i hi t ha hb
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hu := suffix_count m hm (hn k (by omega)) ha hb
  rw [Nat.succ_eq_add_one]
  linarith only [mul_le_mul_of_nonneg_left hu hI.le]

theorem balanced_drawdown (m : ℕ → ℕ) (hm : ∀ k, m k ≤ 2^k)
    {I : ℝ} (hI : 0 < I) (τ : ℝ) (h : ∀ᶠ k : ℕ in atTop, 3/8 ≤ (m k : ℝ)/(2:ℝ)^k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂canonicalWalk, ∀ᶠ i : ℕ in atTop, ∀ t : ℕ,
      2^(i-1) < t → t ≤ 2^i →
      I*blockCount m i t - I/4*(t:ℝ) - τ*streamWalk 1 ω t ≤
        I*blockCount m i (2^i) - I/4*(2:ℝ)^i - τ*streamWalk 1 ω (2^i) + C*((i:ℝ)+1) :=
  walk_drawdown (blockCount m) I (I/4) τ (show 0 < I/8 by positivity) (balanced_suffix m hm hI h)

/-- Dyadic endpoint discrepancy after the initial n blocks. -/
private theorem endpoint_discrepancy (m : ℕ → ℕ) (hm : ∀ k, m k ≤ 2^k)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : ∀ k ≥ n, |(m k:ℝ)/(2:ℝ)^k - 1/2| < ε)
    {k : ℕ} (hk : n ≤ k) :
    |(observationCount (balancedMask m) (2^k):ℝ) - (2:ℝ)^k/2| ≤
      |(observationCount (balancedMask m) (2^n):ℝ) - (2:ℝ)^n/2| + ε * (2:ℝ)^k := by
  induction k, hk using Nat.le_induction with
  | base => exact le_add_of_nonneg_right (by positivity)
  | succ k hk ih =>
    have h : |(m k:ℝ) - (2:ℝ)^k/2| ≤ ε * (2:ℝ)^k := by
      have h := mul_le_mul_of_nonneg_right (hn k hk).le (show 0 ≤ (2:ℝ)^k by positivity)
      have he : (m k:ℝ) - (2:ℝ)^k/2 = ((m k:ℝ)/(2:ℝ)^k - 1/2) * (2:ℝ)^k := by
        field_simp
      rw [he, abs_mul, abs_of_nonneg (show 0 ≤ (2:ℝ)^k by positivity)]
      exact h
    rw [balanced_endpoint m k (hm k), Nat.cast_add, pow_succ]
    have he (x y z : ℝ) : x+y-z*2/2 = (x-z/2)+(y-z/2) := by ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    linarith only [ih,h]

/-- Dyadic block densities tending to one half give ordinary density one
    half. The single incomplete piece costs less than one rounded count. -/
theorem balanced_density (m : ℕ → ℕ) (hm : ∀ k, m k ≤ 2^k)
    (hlim : Tendsto (fun k => (m k:ℝ)/(2:ℝ)^k) atTop (𝓝 (1/2))) :
    Tendsto (fun t : ℕ => (observationCount (balancedMask m) t : ℝ) / t) atTop (𝓝 (1/2)) := by
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε hε
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hlim (ε/2) (by positivity))
  simp only [Real.dist_eq] at hn
  let C := |(observationCount (balancedMask m) (2^n):ℝ) - (2:ℝ)^n/2|
  have htends : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2^n), htends.eventually (eventually_gt_atTop ((C+1)/(ε/2)))]
    with t ht hc
  have hp : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hp' : 0 < (t:ℝ) := by positivity
  have hc' := (div_lt_iff₀ (by positivity : 0 < ε/2)).mp hc
  let k := Nat.log 2 t
  have hnk : n ≤ k := Nat.le_log_of_pow_le (by decide) ht
  have hb : 2^k ≤ t := Nat.pow_log_le_self _ hp.ne'
  have hu : t < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) t
  let r := t - 2^k
  have hs : t = 2^k+r := by unfold r; omega
  have hr : r ≤ 2^k := by rw [pow_succ] at hu; omega
  have hh : (t:ℝ) = (2:ℝ)^k + r := by exact_mod_cast hs
  have hcount : observationCount (balancedMask m) t =
      observationCount (balancedMask m) (2^k) + proportional m k r := by
    rw [hs, balanced_prefix m k (hm k) r hr]
  have hbase := endpoint_discrepancy m hm (by positivity : 0 < ε/2) hn hnk
  have hv := mul_le_mul_of_nonneg_left (hn k hnk).le (Nat.cast_nonneg (α := ℝ) r)
  have hv' : |(r:ℝ) * ((m k:ℝ)/(2:ℝ)^k - 1/2)| ≤ (r:ℝ) * (ε/2) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)]
    exact hv
  obtain ⟨hlo,hhi⟩ := proportional_error m k r
  obtain ⟨ha,hb'⟩ := abs_le.mp hv'
  obtain ⟨ha',hb''⟩ := abs_le.mp hbase
  rw [Real.dist_eq, abs_lt, hcount, Nat.cast_add]
  unfold C at hc'
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hp']
    linarith only [hc', ha, ha', hhi, hh, congrArg (fun x : ℝ => x*ε) hh]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hp']
    linarith only [hc', hb', hb'', hlo, hh, congrArg (fun x : ℝ => x*ε) hh]

end Irregular
