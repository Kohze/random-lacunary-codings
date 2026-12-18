import BalancedMask

open MeasureTheory Real Filter Finset
open scoped Topology
noncomputable section
namespace Irregular

/-- In block k the endpoint is 2^(k+1). Its desired drift deficit
    is the boundary height times the endpoint standard deviation. -/
def targetReal (I τ : ℝ) (z : ℕ → ℝ) (k : ℕ) :=
  (2:ℝ)^k / 2 - τ / I * √((2:ℝ)^(k+1)) * z (k+1)

def targetCount (I τ : ℝ) (z : ℕ → ℝ) (k : ℕ) := ⌊targetReal I τ z k⌋₊

theorem target_cap {I τ : ℝ} (hI : 0 < I) (hτ : 0 < τ) {z : ℕ → ℝ}
    (hz : ∀ i, 0 ≤ z i) (k : ℕ) : targetCount I τ z k ≤ 2^k := by
  apply Nat.floor_le_of_le
  push_cast
  unfold targetReal
  have h := hz (k+1)
  exact (sub_le_self _ (by positivity)).trans (half_le_self (by positivity))

theorem endpoint_root (k : ℕ) :
    √((2:ℝ)^(k+1)) = (√2)^k * √2 := by
  rw [← pow_succ]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity),← pow_mul,mul_comm (k+1),pow_mul,Real.sq_sqrt (by norm_num)]

theorem height_sublinear {z : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i)
    (hb : ∀ i, z i ≤ 2*√(log (i:ℝ))) :
    Tendsto (fun k : ℕ => z (k+1) / (√2)^k) atTop (𝓝 0) := by
  have hr : 1 < √2 := by norm_num [Real.lt_sqrt]
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 1 hr).const_mul 4
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun k => div_nonneg (hz _) (by positivity)) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [pow_one,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (hb _).trans ?_
  push_cast
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hh : √(log ((k:ℝ)+1)) ≤ k := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [Real.log_le_sub_one_of_pos (show 0 < (k:ℝ)+1 by positivity)]⟩
  linarith

theorem target_density (I τ : ℝ) {z : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i)
    (hb : ∀ i, z i ≤ 2*√(log (i:ℝ))) :
    Tendsto (fun k => (targetCount I τ z k : ℝ) / (2:ℝ)^k) atTop (𝓝 (1/2)) := by
  have h := (height_sublinear hz hb).const_mul (τ/I*√2)
  have ht : Tendsto (fun k => targetReal I τ z k / (2:ℝ)^k) atTop (𝓝 (1/2)) := by
    have ht' := (tendsto_const_nhds (x := (1:ℝ)/2) (f := (atTop : Filter ℕ))).sub h
    rw [mul_zero,sub_zero] at ht'
    refine ht'.congr' (Eventually.of_forall fun k => ?_)
    dsimp only [targetReal]
    rw [endpoint_root]
    have he : (2:ℝ)^k = ((√2)^k)^2 := by rw [← pow_mul,mul_comm,pow_mul,Real.sq_sqrt (by norm_num)]
    rw [he]
    field_simp
  have hh : Tendsto (fun k : ℕ => 1/(2:ℝ)^k) atTop (𝓝 0) := by
    simp only [one_div]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop
  have ht' := ht.sub hh
  rw [sub_zero] at ht'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht' ht ?_ ?_
  · filter_upwards with k
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le) (by positivity)
  filter_upwards [ht.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with k hk
  have hp : 0 < targetReal I τ z k := by
    by_contra! hp
    exact (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg hp (by positivity : (0:ℝ) ≤ 2^k))) hk
  exact div_le_div_of_nonneg_right (Nat.floor_le hp.le) (by positivity)

end Irregular
