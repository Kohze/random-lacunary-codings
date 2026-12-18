import EqualTotals

open Real Finset Filter
open scoped Topology
noncomputable section
namespace Irregular

def wideFactor : ℝ := 100000000

/-- Off the late band the rough count discrepancy can absorb only
a fixed fraction of the reset drift. -/
theorem early_rough (q : Resets)
    (hrec : ∀ᶠ i : ℕ in atTop, q.s (i+1) = ⌊(q.s i:ℝ)^2 / (64*log (i:ℝ))⌋₊)
    (O : Set ℕ) (ho : halfEnvelope O) :
    ∀ᶠ i in atTop, ∀ t : ℕ, q.s i ≤ t → t ≤ lastDate q i →
      t ∉ lateBand wideFactor (lastDate q i) →
      4*((observationCount O t:ℝ)-1/2*t) ≤ (q.s i:ℝ)/4 := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp ho
  filter_upwards [reset_size q hrec,reset_growth q hrec,eventually_ge_atTop T,
    eventually_gt_atTop 1] with i hs hg hi hp t ht hn hout
  have h₁ : 1 ≤ t := (block_bounds q i).1.trans_le ht
  have hh : wideFactor * (t:ℝ) < lastDate q i := lt_of_not_ge
    (fun h => hout (mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,hn⟩,h⟩))
  have hw : 10000*√(t:ℝ) ≤ √(lastDate q i:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _)]
    unfold wideFactor at hh
    linarith
  have hl : 0 ≤ log (i:ℝ) := Real.log_nonneg (by exact_mod_cast hp.le)
  have hu : roughRate t ≤ 2*√(log (i:ℝ)) := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt hl]
    exact ⟨by positivity,by linarith [(hg.2 t ht hn).2]⟩
  have hd := (abs_le.mp (hT t ((hi.trans (q.mono.id_le i)).trans ht))).2
  linarith only [hd, mul_le_mul_of_nonneg_left hu (sqrt_nonneg (t:ℝ)),
    mul_le_mul_of_nonneg_right hw (sqrt_nonneg (log (i:ℝ))),hs.1,
    mul_nonneg (sqrt_nonneg (t:ℝ)) (sqrt_nonneg (log (i:ℝ)))]

private lemma history_power {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^5 ≤ y) :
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
theorem history_start (q : Resets)
    (hrec : ∀ᶠ i : ℕ in atTop, q.s (i+1) = ⌊(q.s i:ℝ)^2 / (64*log (i:ℝ))⌋₊) :
    ∀ᶠ j in atTop, j ∈ longBlocks q (j+1) ∧
      (q.s j:ℝ) ≤ 16*(q.s (j+1):ℝ)^(3/5:ℝ) := by
  have ht : Tendsto (fun j : ℕ => log (j:ℝ)^5 / (j:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,one_mul,add_zero] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 5 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [reset_size q hrec,reset_late_size q hrec (by norm_num : (1:ℝ) ≤ 2),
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
  · refine hs.2.1.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h₃) (sqrt_nonneg _)).trans
      (history_power (log_pos hp').le (by positivity) (h₁.trans h₂))

end Irregular
