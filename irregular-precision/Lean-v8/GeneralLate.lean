import GeneralGrowth
import LateCriterion

open Real Filter Finset
noncomputable section
namespace Irregular

/-- For every fixed late-band width the current prefix eventually
satisfies the physical length cutoff throughout that band. -/
theorem general_eligible (q : Resets) {c : ℝ} (hc : 0 < c) (hr : quadraticResets q c)
    {K : ℝ} (hk : 1 ≤ K) :
    ∀ᶠ i in atTop, ∀ t ∈ lateBand K (lastDate q i),
      q.s i ≤ t ∧ t ≤ lastDate q i ∧ q.δ*(t:ℝ) ≤ (t:ℝ)+1-q.s i := by
  filter_upwards [general_late_size q hc hr (by linarith : 1 ≤ 2*K)] with i hi t ht
  have ⟨_,htn,hh,_⟩ := band_bounds hk ht
  have h : 2*(q.s i:ℝ) ≤ t := le_of_mul_le_mul_left
    (by linarith only [hi,hh] : K*(2*(q.s i:ℝ)) ≤ K*t) (by linarith)
  have hn := Nat.cast_nonneg (α := ℝ) t
  exact ⟨Nat.cast_le (α := ℝ) |>.mp (by linarith),htn,
    by linarith [mul_le_mul_of_nonneg_right q.small.le hn]⟩

theorem general_rates (q : Resets)
    {c : ℝ} (hc : 0 < c) (hr : quadraticResets q c)
    {K : ℝ} (hK : 1 ≤ K) :
    ∀ᶠ i : ℕ in atTop, ∀ t ∈ lateBand K (lastDate q i),
      q.s i ≤ t ∧ t ≤ lastDate q i ∧ 2^(i-1) ≤ t ∧
      1 ≤ roughRate t ∧ roughRate t ≤ 2*√(log (i:ℝ)) ∧ roughRate t ≤ √(t:ℝ) ∧
      (q.s i:ℝ) ≤ (4*K/√c)*√(t:ℝ)*roughRate t := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp rough_rate_eventually
  filter_upwards [general_growth q hc hr,general_size q hc hr,general_eligible q hc hr hK,
    lateBand_tendsto q hK T,eventually_gt_atTop 1] with i hg hs hu he hi t ht
  have hKp := zero_lt_one.trans_le hK
  have hnt := (mem_filter.mp ht).2
  obtain ⟨ht₁,ht₂,_⟩ := hu t ht
  have hr : 1 ≤ roughRate t ∧ roughRate t ^ 5 ≤ √(t:ℝ) := hT t (he t ht)
  refine ⟨ht₁,ht₂,(Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le i 1)).trans
    (hg.1.trans ht₁),hr.1,?_,?_,?_⟩
  · have hp : 0 < log (i:ℝ) := Real.log_pos (by exact_mod_cast hi)
    unfold roughRate
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt hp.le]
    exact ⟨by positivity,by linarith [(hg.2 t ht₁ ht₂).2]⟩
  · exact (pow_one (roughRate t)).symm.le.trans
      ((pow_le_pow_right₀ hr.1 (by decide : 1 ≤ 5)).trans hr.2)
  · have h₁ : √(log (i:ℝ)) ≤ 2 * roughRate t := by
      apply Real.sqrt_le_iff.mpr
      unfold roughRate at *
      have hp : 0 ≤ log (i:ℝ) := Real.log_nonneg (by exact_mod_cast hi.le)
      rw [mul_pow,Real.sq_sqrt (show 0 ≤ log (log (log (t:ℝ))) by
        linarith [(hg.2 t ht₁ ht₂).1])]
      exact ⟨by positivity,by linarith [(hg.2 t ht₁ ht₂).1]⟩
    have h₂ : √(lastDate q i:ℝ) ≤ K * √(t:ℝ) := by
      rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity)]
      have hh : K ≤ K^2 := by nlinarith
      exact ⟨by positivity,hnt.trans (mul_le_mul_of_nonneg_right hh (by positivity))⟩
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hc),
      mul_comm _ (√c)]
    refine hs.2.trans ?_
    calc
      _ ≤ 2*(2*roughRate t)*(K*√(t:ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂
          (by positivity) (by have := hr.1; positivity)
      _ = _ := by ring

/-- The finite Gaussian crossing test on the late band is equivalent
to the deterministic occupied-cell series, for either sign of the
allowed barrier error. -/
theorem general_late_criterion (q : Resets)
    {c : ℝ} (hc : 0 < c) (hr : quadraticResets q c)
    (O : Set ℕ) (I d a : ℝ) {τ θ C K : ℝ}
    (hτ : 0 < τ) (hθ : 0 ≤ θ) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hO : ∀ᶠ t : ℕ in atTop, |(observationCount O t:ℝ)-θ*t| ≤ C*√(t:ℝ)*roughRate t)
    (e : ℕ → ℕ → ℝ) (he : ∀ᶠ i in atTop, ∀ t ∈ lateBand K (lastDate q i),
      |e i t| ≤ (q.s i:ℝ)^(2/3:ℝ)) :
    (Summable fun i => blockChance (observationCount O) (q.s i-1) a τ
      (lateBand K (lastDate q i))
      (fun t => roughThreshold (observationCount O) I θ d (q.s i) t + e i t)) ↔
    Summable (fun i => lateCost K (observationCount O) I (√(a^2*θ+τ^2)) θ d
      (q.s i) (lastDate q i)) := by
  refine rough_block_test (observationCount O) (observationCount_mono O)
    (observationCount_le O) q.s (fun i => lateBand K (lastDate q i)) I d a hτ hθ
    (le_max_of_le_left hC : 1 ≤ max C (4*K/√c)) hK e (lateBand_tendsto q hK) ?_
  filter_upwards [general_rates q hc hr hK,late_band_eventually q hK hO,he] with i hi ho hh t ht
  obtain ⟨_,htu,_,hr,_,_,hs⟩ := hi t ht
  refine ⟨fun w hw => (Nat.cast_le.mpr htu).trans (mem_filter.mp hw).2,
    hs.trans ?_,(ho t ht).trans ?_,hh t ht⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (sqrt_nonneg _)) (zero_le_one.trans hr)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (sqrt_nonneg _)) (zero_le_one.trans hr)

/-- Stability at the inverse iterated-logarithm scale for any two masks
with the same rough envelope and the prescribed reset growth. -/
theorem general_cost_stability (q : Resets)
    {c : ℝ} (hc : 0 < c) (hr : quadraticResets q c)
    (O U : Set ℕ) (d : ℝ) {I σ θ C K : ℝ}
    (hI : 0 ≤ I) (hσ : 0 < σ) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hO : ∀ᶠ t : ℕ in atTop, |(observationCount O t:ℝ)-θ*t| ≤ C*√(t:ℝ)*roughRate t)
    (hU : ∀ᶠ t : ℕ in atTop, |(observationCount U t:ℝ)-θ*t| ≤ C*√(t:ℝ)*roughRate t)
    (hgap : ∀ᶠ t : ℕ in atTop,
      |(observationCount O t:ℝ)-observationCount U t| ≤ C*√(t:ℝ)/roughRate t) :
    Summable (fun i => lateCost K (observationCount O) I σ θ d (q.s i) (lastDate q i)) ↔
    Summable (fun i => lateCost K (observationCount U) I σ θ d (q.s i) (lastDate q i)) := by
  let B := max C (|d| * (4*K/√c))
  have hB : C ≤ B := le_max_left _ _
  refine critical_clock_stability (fun i => lateBand K (lastDate q i))
    (observationCount U) (observationCount O) (fun i => d*q.s i) (θ := θ)
    hσ hI ((zero_le_one.trans hC).trans hB) ?_
  filter_upwards [general_rates q hc hr hK,
    late_band_eventually q hK (hO.and (hU.and hgap))] with i hi hn t ht
  obtain ⟨_,_,_,hr,_,_,hs⟩ := hi t ht
  obtain ⟨ho,hu,hg⟩ := hn t ht
  have htp := (band_bounds hK ht).1
  have hr₀ := zero_lt_one.trans_le hr
  have hc := mul_le_mul_of_nonneg_right hB (sqrt_nonneg (t:ℝ))
  have hw := mul_le_mul_of_nonneg_right hc hr₀.le
  refine ⟨htp,hr₀,?_,ho.trans hw,hu.trans hw,
    hg.trans (div_le_div_of_nonneg_right hc hr₀.le)⟩
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (q.s i))]
  have hv := mul_le_mul_of_nonneg_left hs (abs_nonneg d)
  rw [← mul_assoc,← mul_assoc] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right _ _) (sqrt_nonneg _)) hr₀.le)

end Irregular
