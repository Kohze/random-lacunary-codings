import ResetBlocks
import Mathlib.Analysis.PSeries

open Filter Real
open scoped Topology
noncomputable section
namespace Irregular

private theorem log_small :
    ∀ᶠ i : ℕ in atTop, 128 * log (i:ℝ) ≤ √(i:ℝ) := by
  have h : Tendsto (fun i : ℕ => log (i:ℝ)^2 / (i:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,one_mul,add_zero] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0,
    h.eventually (gt_mem_nhds (show (0:ℝ) < 1/128^2 by norm_num))] with i hi hh
  have h' := (div_lt_iff₀ (show 0 < (i:ℝ) by positivity)).mp hh
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith

/-- Absorb the loss of one unit when rounding down. -/
private theorem rounded_growth {r d : ℝ} (hr : 1 ≤ r) (hd : 1 ≤ d)
    (hb : 2*d ≤ √r) :
    r * √r ≤ (⌊r^2/d⌋₊:ℝ) ∧ (⌊r^2/d⌋₊:ℝ) ≤ r^2 := by
  have hp := zero_lt_one.trans_le hr
  have hq := zero_lt_one.trans_le hd
  have he : 2 * (r * √r) ≤ r^2/d := by
    rw [le_div_iff₀ hq]
    calc
      _ = (r*√r) * (2*d) := by ring
      _ ≤ (r*√r) * √r := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = r^2 := by rw [mul_assoc,← sq, Real.sq_sqrt hp.le,sq]
  have hi := one_le_mul_of_one_le_of_one_le hr (Real.one_le_sqrt.mpr hr)
  refine ⟨by linarith [Nat.lt_floor_add_one (r^2/d)], ?_⟩
  exact (Nat.floor_le (by positivity : 0 ≤ r^2/d)).trans (div_le_self (sq_nonneg _) hd)

private theorem loglog_growth (q : Resets)
    (hrec : ∀ᶠ i : ℕ in atTop, q.s (i+1) = ⌊(q.s i:ℝ)^2 / (64*log (i:ℝ))⌋₊) :
    ∀ᶠ i : ℕ in atTop,
      log (log (q.s i:ℝ)) + log (3/2) ≤ log (log (q.s (i+1):ℝ)) ∧
      log (log (q.s (i+1):ℝ)) ≤ log (log (q.s i:ℝ)) + 1 := by
  have ht : Tendsto (fun i : ℕ => log (i:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hrec,log_small,ht.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 1] with i hr hi hl hip
  have hs : (i:ℝ) ≤ q.s i := Nat.cast_le.mpr (q.mono.id_le i)
  have hs' : 1 < (q.s i:ℝ) := lt_of_lt_of_le (by exact_mod_cast hip) hs
  have h := rounded_growth hs'.le (show 1 ≤ 64*log (i:ℝ) by linarith)
    ((show 2*(64*log (i:ℝ)) ≤ √(i:ℝ) by linarith).trans (sqrt_le_sqrt hs))
  rw [hr]
  have hp := zero_lt_one.trans hs'
  have hx := Real.log_le_log (by positivity) h.1
  have hy := Real.log_le_log (lt_of_lt_of_le (by positivity) h.1) h.2
  rw [Real.log_mul hp.ne' (Real.sqrt_pos.mpr hp).ne',Real.log_sqrt hp.le] at hx
  rw [Real.log_pow,Nat.cast_ofNat] at hy
  have hz := Real.log_pos hs'
  constructor
  · rw [← Real.log_mul hz.ne' (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith)
  · have he : log (2:ℝ) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have hu := Real.log_le_log (lt_of_lt_of_le (by positivity) hx) hy
    rw [Real.log_mul (by norm_num) hz.ne'] at hu
    linarith

private theorem affine_recursion {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ i : ℕ in atTop, f i + c ≤ f (i+1) ∧ f (i+1) ≤ f i + 1) :
    ∀ᶠ i : ℕ in atTop, √(i:ℝ) ≤ f i ∧ f (i+1) ≤ (i:ℝ)^2 := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp h
  have hh (i : ℕ) (hi : m ≤ i) :
      f m + ((i:ℝ)-m)*c ≤ f i ∧ f i ≤ f m + ((i:ℝ)-m) := by
    induction i, hi using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      rw [Nat.cast_succ]
      constructor <;> linarith [hm i hi]
  have ht : Tendsto (fun i : ℕ => √(i:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop m,ht.eventually (eventually_ge_atTop (2/c)),
      ht.eventually (eventually_ge_atTop (m*c-f m)),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_ge_atTop (max 2 (f m - m + 1)))] with i hi h₁ h₂ h₃
  have h₄ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mp h₁) (sqrt_nonneg (i:ℝ))
  rw [← mul_assoc,← sq,Real.sq_sqrt (by positivity)] at h₄
  have hu : 2 ≤ (i:ℝ) ∧ f m - m + 1 ≤ (i:ℝ) := max_le_iff.mp h₃
  exact ⟨by linarith [(hh i hi).1],by nlinarith [(hh i hi).2, (hm i hi).2]⟩

/-- The rounded reset recursion forces at least dyadic growth. On each
whole block the triple logarithm of physical time is comparable to
the logarithm of the block index. -/
theorem reset_growth (q : Resets)
    (hrec : ∀ᶠ i : ℕ in atTop, q.s (i+1) = ⌊(q.s i:ℝ)^2 / (64*log (i:ℝ))⌋₊) :
    ∀ᶠ i : ℕ in atTop, 2^i ≤ q.s i ∧ ∀ t : ℕ, q.s i ≤ t → t ≤ lastDate q i →
      log (i:ℝ)/2 ≤ log (log (log (t:ℝ))) ∧ log (log (log (t:ℝ))) ≤ 2*log (i:ℝ) := by
  have h := affine_recursion (f := fun i => log (log (q.s i:ℝ)))
    (Real.log_pos (by norm_num : (1:ℝ) < 3/2)) (loglog_growth q hrec)
  filter_upwards [h,log_small,eventually_gt_atTop 1] with i hi hl hi'
  have hp : 1 < (i:ℝ) := by exact_mod_cast hi'
  have hp' := zero_lt_one.trans hp
  have hs : 1 < (q.s i:ℝ) := hp.trans_le (Nat.cast_le.mpr (q.mono.id_le i))
  have hlog := Real.log_pos hs
  have hlow : log (i:ℝ) ≤ √(i:ℝ) := by linarith [Real.sqrt_nonneg (i:ℝ)]
  have hl' : (i:ℝ) ≤ log (q.s i:ℝ) :=
    (Real.log_le_log_iff hp' hlog).mp (hlow.trans hi.1)
  constructor
  · have hd : (2:ℝ)^i ≤ q.s i := by
      apply (Real.log_le_log_iff (by positivity) (zero_lt_one.trans hs)).mp
      rw [Real.log_pow]
      exact (mul_le_of_le_one_right hp'.le
        (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])).trans hl'
    exact_mod_cast hd
  intro t ht hu
  have ht' : (q.s i:ℝ) ≤ t := Nat.cast_le.mpr ht
  have hu' : (t:ℝ) ≤ q.s (i+1) := Nat.cast_le.mpr (hu.trans (Nat.sub_le _ _))
  have ht0 := (zero_lt_one.trans hs).trans_le ht'
  have hlo := Real.log_le_log hlog (Real.log_le_log (zero_lt_one.trans hs) ht')
  have hlo' := hi.1.trans hlo
  have hhi := Real.log_le_log (Real.log_pos (hs.trans_le ht')) (Real.log_le_log ht0 hu')
  have hsq := Real.sqrt_pos.mpr hp'
  have hb := Real.log_le_log hsq hlo'
  rw [Real.log_sqrt hp'.le] at hb
  have hc := Real.log_le_log (hsq.trans_le hlo') (hhi.trans hi.2)
  rw [Real.log_pow,Nat.cast_ofNat] at hc
  exact ⟨hb,hc⟩

end Irregular
