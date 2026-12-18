import Mathlib.Analysis.PSeries

open Filter Real Finset
noncomputable section
namespace Irregular

variable {epoch : ℕ → ℕ} {B : ℕ}

/-- Bounded multiplicity of each epoch suffices, with no order constraint. -/
theorem summable_of_epoch_bound
    (hB : ∀ (S : Finset ℕ) (k : ℕ), (S.filter fun j => epoch j = k).card ≤ B)
    {f g : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (hs : Summable f)
    (hg : ∀ i, 0 ≤ g i) (hle : ∀ i, g i ≤ f (epoch i)) : Summable g := by
  refine summable_of_sum_le (c := (B:ℝ) * ∑' k, f k) hg ?_
  intro S
  have him : ∀ j ∈ S, epoch j ∈ S.image epoch :=
    fun _ hj => mem_image_of_mem epoch hj
  apply (sum_le_sum (s := S) (fun i _ => hle i)).trans
  rw [← sum_fiberwise_of_maps_to' him f]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum (S.image epoch) (fun k _ => hf k)) (Nat.cast_nonneg B))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hB S k)) (hf k)

/-- Every fixed initial segment of epochs is eventually left behind. -/
theorem tendsto_epoch_atTop
    (hB : ∀ (S : Finset ℕ) (k : ℕ), (S.filter fun j => epoch j = k).card ≤ B) :
    Tendsto epoch atTop atTop := by
  have h : Summable fun i => (1/2:ℝ) ^ epoch i :=
    summable_of_epoch_bound hB (fun _ => by positivity)
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
      (fun _ => by positivity) (fun _ => le_rfl)
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [h.tendsto_atTop_zero.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < (1/2:ℝ)^k))] with i hi
  by_contra! hlt
  exact hi.not_ge (pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt.le)

/-- Any strict power saving over the square-root scale gives a summable
    normalized margin across boundedly many tests at each dyadic epoch. -/
theorem summable_epoch_margin_of_lt_half
    (hB : ∀ (S : Finset ℕ) (k : ℕ), (S.filter fun j => epoch j = k).card ≤ B)
    {m σ : ℕ → ℝ} {c p : ℝ} (hc : 0 < c) (hp : p < 1/2)
    (hm0 : ∀ i, 0 ≤ m i)
    (hm : ∀ i, m i ≤ (2:ℝ) ^ ((epoch i : ℝ) * p))
    (hσ : ∀ i, c * √((2:ℝ)^(epoch i+1)) ≤ σ i) :
    Summable fun i => m i / σ i := by
  let r := (2:ℝ) ^ (p - 1/2)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hσ' (i : ℕ) : c * √((2:ℝ)^(epoch i)) ≤ σ i := by
    apply le_trans _ (hσ i)
    apply mul_le_mul_of_nonneg_left _ hc.le
    exact Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
  have hpos (i : ℕ) : 0 < σ i := lt_of_lt_of_le (by positivity) (hσ' i)
  refine summable_of_epoch_bound hB (f := fun k => r ^ k / c)
    (fun _ => by positivity) ((summable_geometric_of_lt_one hr.le hr').div_const c)
    (fun i => div_nonneg (hm0 i) (hpos i).le) ?_
  intro i
  calc
    _ ≤ (2:ℝ) ^ ((epoch i : ℝ) * p) / (c * √((2:ℝ)^epoch i)) :=
      div_le_div₀ (by positivity) (hm i) (by positivity) (hσ' i)
    _ = r ^ epoch i / c := by
      unfold r
      rw [mul_comm c, ← div_div, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_sub (by norm_num),
        ← Real.rpow_mul_natCast (by norm_num), ← mul_sub, mul_comm (epoch i : ℝ)]

theorem summable_epoch_margin
    (hB : ∀ (S : Finset ℕ) (k : ℕ), (S.filter fun j => epoch j = k).card ≤ B)
    {m σ : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hm : ∀ i, m i = (2:ℝ) ^ ((epoch i : ℝ) * (9/20)))
    (hσ : ∀ i, c * √((2:ℝ)^(epoch i+1)) ≤ σ i) :
    Summable fun i => m i / σ i :=
  summable_epoch_margin_of_lt_half hB hc (by norm_num : (9:ℝ)/20 < 1/2)
    (fun i => by rw [hm i]; positivity) (fun i => (hm i).le) hσ

end Irregular
