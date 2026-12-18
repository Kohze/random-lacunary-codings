import ResetBlocks
import Mathlib.Analysis.PSeries

open Filter Real Finset
open scoped Topology
noncomputable section
namespace Irregular

/-- A fixed positive quadratic reset coefficient, allowing arbitrary
initial blocks. Positivity of c is assumed explicitly in the estimates. -/
def quadraticResets (q : Resets) (c : ℝ) :=
  ∀ᶠ i : ℕ in atTop, q.s (i+1) = ⌊c * (q.s i:ℝ)^2 / log (i:ℝ)⌋₊

private theorem scaled_log_small {K : ℝ} (hK : 0 < K) :
    ∀ᶠ i : ℕ in atTop, K * log (i:ℝ) ≤ √(i:ℝ) := by
  have h : Tendsto (fun i : ℕ => log (i:ℝ)^2 / (i:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,one_mul,add_zero] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0,
    h.eventually (gt_mem_nhds (show (0:ℝ) < 1/K^2 by positivity))] with i hi hh
  have h' := (div_lt_iff₀ (show 0 < (i:ℝ) by positivity)).mp hh
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hh' := (lt_div_iff₀ (sq_pos_of_pos hK)).mp (by
    simpa only [div_mul_eq_mul_div, one_mul] using h' : log (i:ℝ)^2 < i/K^2)
  rw [mul_comm]
  exact hh'.le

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

theorem general_sqrt_growth (q : Resets) {c : ℝ} (hc : 0 < c) (hr : quadraticResets q c) :
    ∀ᶠ i : ℕ in atTop, (q.s i:ℝ) * √(q.s i:ℝ) ≤ (q.s (i+1):ℝ) ∧
      (q.s (i+1):ℝ) ≤ (q.s i:ℝ)^2 := by
  have ht : Tendsto (fun i : ℕ => log (i:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hr,scaled_log_small (by positivity : (0:ℝ) < 2/c),
    ht.eventually (eventually_ge_atTop c)] with i hrec hs hl
  have h₁ : 1 ≤ (q.s i:ℝ) := by exact_mod_cast (block_bounds q i).1
  have h₂ : (i:ℝ) ≤ q.s i := Nat.cast_le.mpr (q.mono.id_le _)
  have hd : 1 ≤ log (i:ℝ)/c := (one_le_div hc).mpr hl
  have hb : 2*(log (i:ℝ)/c) ≤ √(q.s i:ℝ) := by
    rw [← mul_div_assoc, ← div_mul_eq_mul_div]
    exact hs.trans (sqrt_le_sqrt h₂)
  rw [hrec, show c*(q.s i:ℝ)^2 / log (i:ℝ) = (q.s i:ℝ)^2 / (log (i:ℝ)/c) by
    rw [div_div_eq_mul_div, mul_comm]]
  exact rounded_growth h₁ hd hb

private theorem loglog_growth (q : Resets) {c : ℝ} (hc : 0 < c) (hr : quadraticResets q c) :
    ∀ᶠ i : ℕ in atTop,
      log (log (q.s i:ℝ)) + log (3/2) ≤ log (log (q.s (i+1):ℝ)) ∧
      log (log (q.s (i+1):ℝ)) ≤ log (log (q.s i:ℝ)) + 1 := by
  filter_upwards [general_sqrt_growth q hc hr,eventually_gt_atTop 1] with i h hip
  have hs : (i:ℝ) ≤ q.s i := Nat.cast_le.mpr (q.mono.id_le i)
  have hs' : 1 < (q.s i:ℝ) := lt_of_lt_of_le (by exact_mod_cast hip) hs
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
theorem general_growth (q : Resets) {c : ℝ} (hc : 0 < c) (hr : quadraticResets q c) :
    ∀ᶠ i : ℕ in atTop, 2^i ≤ q.s i ∧ ∀ t : ℕ, q.s i ≤ t → t ≤ lastDate q i →
      log (i:ℝ)/2 ≤ log (log (log (t:ℝ))) ∧ log (log (log (t:ℝ))) ≤ 2*log (i:ℝ) := by
  have h := affine_recursion (f := fun i => log (log (q.s i:ℝ)))
    (Real.log_pos (by norm_num : (1:ℝ) < 3/2)) (loglog_growth q hc hr)
  filter_upwards [h,scaled_log_small (by norm_num : (0:ℝ) < 1),eventually_gt_atTop 1] with i hi hl hi'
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
  have hu'' := Real.log_le_log (hsq.trans_le hlo') (hhi.trans hi.2)
  rw [Real.log_pow,Nat.cast_ofNat] at hu''
  exact ⟨hb,hu''⟩


/-- Two-sided scale comparison accounting for the floor and the
one-date subtraction in the definition of the last date. -/
theorem general_size (q : Resets) {c : ℝ} (hc : 0 < c) (hr : quadraticResets q c) :
    ∀ᶠ i : ℕ in atTop, √(log (i:ℝ))*√(lastDate q i:ℝ) ≤ √c*(q.s i:ℝ) ∧
      √c*(q.s i:ℝ) ≤ 2*√(log (i:ℝ))*√(lastDate q i:ℝ) := by
  filter_upwards [hr,eventually_gt_atTop 1] with i hrec hi
  have hl : 0 < log (i:ℝ) := Real.log_pos (by exact_mod_cast hi)
  have hn : 1 ≤ (lastDate q i:ℝ) := by
    exact_mod_cast (block_bounds q i).1.trans_le (block_bounds q i).2
  have he : (lastDate q i:ℝ) + 1 = (q.s (i+1):ℝ) := by
    rw [lastDate,Nat.cast_sub (block_bounds q (i+1)).1,Nat.cast_one,sub_add_cancel]
  have h₁ : (lastDate q i:ℝ) ≤ c*(q.s i:ℝ)^2/log (i:ℝ) := by
    refine (le_add_of_nonneg_right zero_le_one).trans ?_
    rw [he,hrec]
    exact Nat.floor_le (by positivity)
  have h₂ : c*(q.s i:ℝ)^2/log (i:ℝ) ≤ 4*(lastDate q i:ℝ) := by
    have hf := Nat.lt_floor_add_one (c*(q.s i:ℝ)^2/log (i:ℝ))
    rw [← hrec,← he] at hf
    linarith
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt hl.le,Real.sq_sqrt hc.le,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith only [(le_div_iff₀ hl).mp h₁]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hl.le,Real.sq_sqrt hc.le,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith only [(div_le_iff₀ hl).mp h₂]

theorem general_late_size (q : Resets) {c : ℝ} (hc : 0 < c) (hr : quadraticResets q c)
    {K : ℝ} (hk : 1 ≤ K) :
    ∀ᶠ i : ℕ in atTop, K*(q.s i:ℝ) ≤ lastDate q i := by
  have ht : Tendsto (fun i : ℕ => √(i:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [general_sqrt_growth q hc hr,ht.eventually (eventually_ge_atTop (2*K))]
    with i hs hi
  have hp : 1 ≤ (q.s i:ℝ) := by exact_mod_cast (block_bounds q i).1
  have h₁ : K+1 ≤ √(q.s i:ℝ) := (show K+1 ≤ 2*K by linarith).trans (hi.trans (sqrt_le_sqrt (Nat.cast_le.mpr (q.mono.id_le _))))
  have h₂ := (mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hp)).trans hs.1
  rw [lastDate,Nat.cast_sub (block_bounds q (i+1)).1,Nat.cast_one]
  linarith

private lemma previous_power {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^5 ≤ y) :
    √x * √y ≤ y^(3/5:ℝ) := by
  apply le_of_pow_le_pow_left₀ (n := 10) (by decide) (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast hy,
    show (3/5:ℝ)*((10:ℕ):ℝ) = ((6:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have h₁ : (√x)^10 = x^5 := by rw [show (10:ℕ) = 2*5 by decide,pow_mul,Real.sq_sqrt hx]
  have h₂ : (√y)^10 = y^5 := by rw [show (10:ℕ) = 2*5 by decide,pow_mul,Real.sq_sqrt hy]
  rw [h₁,h₂,pow_succ' y 5]
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- The preceding block is eventually long and its start is smaller
than the next reset's three-fifths scale, up to a fixed constant. -/
theorem general_start (q : Resets) {c : ℝ} (hc : 0 < c) (hr : quadraticResets q c) :
    ∀ᶠ j in atTop, j ∈ longBlocks q (j+1) ∧
      (q.s j:ℝ) ≤ (2/√c)*(q.s (j+1):ℝ)^(3/5:ℝ) := by
  have ht : Tendsto (fun j : ℕ => log (j:ℝ)^5 / (j:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,one_mul,add_zero] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 5 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [general_size q hc hr,general_late_size q hc hr (by norm_num : (1:ℝ) ≤ 2),
    ht.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 1] with j hs hgap hj hp
  have hp' : 1 < (j:ℝ) := by exact_mod_cast hp
  have h₁ : log (j:ℝ)^5 ≤ j := by
    simpa only [one_mul] using ((div_lt_iff₀ (zero_lt_one.trans hp')).mp hj).le
  have h₂ : (j:ℝ) ≤ q.s (j+1) := Nat.cast_le.mpr ((Nat.le_succ j).trans (q.mono.id_le _))
  have h₃ : (lastDate q j:ℝ) ≤ q.s (j+1) := Nat.cast_le.mpr (Nat.sub_le _ _)
  constructor
  · refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self _),?_⟩
    linarith [mul_le_mul_of_nonneg_right q.small.le (Nat.cast_nonneg (α := ℝ) (lastDate q j)),
      Nat.cast_nonneg (α := ℝ) (lastDate q j)]
  · rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hc),mul_comm _ (√c)]
    refine hs.2.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h₃) (sqrt_nonneg _)).trans
      (previous_power (log_pos hp').le (by positivity) (h₁.trans h₂))

end Irregular
