import HistoryRates
import HistoryNoise

open Filter Real Finset
open scoped Topology
noncomputable section
namespace Irregular

/-- The envelope through all past dates, with arbitrary centering θ.
    A finite maximum covers the initial dates before the envelope holds. -/
theorem general_counts (q : Resets) (O : Set ℕ) {θ C : ℝ} (hc : 1 ≤ C)
    (ho : ∀ᶠ t : ℕ in atTop, |(observationCount O t:ℝ)-θ*t| ≤ C*√(t:ℝ)*roughRate t) :
    ∀ᶠ i in atTop, ∀ t : ℕ, t ≤ q.s i →
      |(observationCount O t:ℝ)-θ*t| ≤ C*(q.s i:ℝ)^(3/5:ℝ) := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((ho.and rough_rate_eventually).and (eventually_gt_atTop 0))
  obtain ⟨j,_,hj⟩ := exists_max_image (range (n+1))
    (fun t => |(observationCount O t:ℝ)-θ*t|) (by simp)
  have hs : Tendsto q.s atTop atTop := tendsto_atTop_mono q.mono.id_le tendsto_id
  have hl : Tendsto (fun i => (q.s i:ℝ)^(3/5:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/5)).comp
      (tendsto_natCast_atTop_atTop.comp hs)
  filter_upwards [hl.eventually (eventually_ge_atTop |(observationCount O j:ℝ)-θ*j|)] with i hi t ht
  by_cases hnt : n ≤ t
  · obtain ⟨⟨hu,_,hr⟩,ht'⟩ := hn t hnt
    have hp : 0 < (t:ℝ) := by positivity
    have hC := zero_le_one.trans hc
    have hrate : roughRate t ≤ (t:ℝ)^(1/10:ℝ) := by
      apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity)
      rw [← Real.rpow_mul_natCast hp.le,
        show (1/10:ℝ)*((5:ℕ):ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
      exact hr
    calc
      _ ≤ C*√(t:ℝ)*roughRate t := hu
      _ ≤ C*√(t:ℝ)*(t:ℝ)^(1/10:ℝ) := by gcongr
      _ = C*(t:ℝ)^(3/5:ℝ) := by
        rw [mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hp]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hp.le (by exact_mod_cast ht) (by norm_num)) hC
  · exact ((hj t (mem_range.mpr (by omega))).trans hi).trans
      (le_mul_of_one_le_left (by positivity) hc)

/-- At least dyadic growth absorbs a linear number of history terms.
    The exponent gap is exactly 1/15. -/
theorem general_absorb (q : Resets) (hdy : ∀ᶠ i : ℕ in atTop, 2^i ≤ q.s i) (B : ℝ) :
    ∀ᶠ i : ℕ in atTop, ((i:ℝ)+1)*B*(q.s i:ℝ)^(3/5:ℝ) ≤ (q.s i:ℝ)^(2/3:ℝ) := by
  let r := (2:ℝ)^(1/15:ℝ)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by norm_num)
  have ht : Tendsto (fun i : ℕ => 2*|B| * ((i:ℝ)/r^i)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1 hr).const_mul (2*|B|)
  filter_upwards [hdy, eventually_ge_atTop 1, ht.eventually (gt_mem_nhds zero_lt_one)]
    with i hd hi hu
  have hp : 0 < (q.s i:ℝ) := by exact_mod_cast (block_bounds q i).1
  have hi' : 1 ≤ (i:ℝ) := by exact_mod_cast hi
  have hr' := zero_lt_one.trans hr
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hu
  have he : r^i = ((2:ℝ)^i)^(1/15:ℝ) := by
    unfold r
    rw [← Real.rpow_mul_natCast (by norm_num), mul_comm, Real.rpow_natCast_mul (by norm_num)]
  have hcoef : ((i:ℝ)+1)*B ≤ (q.s i:ℝ)^(1/15:ℝ) := by
    calc
      _ ≤ (2*(i:ℝ))*|B| := (mul_le_mul_of_nonneg_left (le_abs_self B) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
      _ = 2*|B| * (i:ℝ) := by ring
      _ ≤ r^i := hu.le
      _ ≤ _ := he.trans_le (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hd) (by norm_num))
  refine (mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ (q.s i:ℝ)^(3/5:ℝ))).trans_eq ?_
  rw [← Real.rpow_add hp]
  norm_num

end Irregular
