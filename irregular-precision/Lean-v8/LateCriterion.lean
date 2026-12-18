import SpikeRates
import SpikeSeries

open Real Filter Finset
noncomputable section
namespace Irregular

theorem late_band_eventually (q : Resets) {K : ℝ} (hK : 1 ≤ K) {P : ℕ → Prop}
    (h : ∀ᶠ t in atTop, P t) :
    ∀ᶠ i in atTop, ∀ t ∈ lateBand K (lastDate q i), P t := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  filter_upwards [lateBand_tendsto q hK T] with i hi t ht using hT t (hi t ht)

/-- The finite Gaussian crossing test on the late band is equivalent
to the deterministic occupied-cell series, for either sign of the
allowed barrier error. -/
theorem late_criterion (q : Resets)
    (hrec : ∀ᶠ i : ℕ in atTop, q.s (i+1) = ⌊(q.s i:ℝ)^2 / (64*log (i:ℝ))⌋₊)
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
    (le_max_of_le_left hC : 1 ≤ max C (32*K)) hK e (lateBand_tendsto q hK) ?_
  filter_upwards [spike_rates q hrec hK,late_band_eventually q hK hO,he] with i hi ho hh t ht
  obtain ⟨_,htu,_,hr,_,_,hs⟩ := hi t ht
  refine ⟨fun w hw => (Nat.cast_le.mpr htu).trans (mem_filter.mp hw).2,
    hs.trans ?_,(ho t ht).trans ?_,hh t ht⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (sqrt_nonneg _)) (zero_le_one.trans hr)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (sqrt_nonneg _)) (zero_le_one.trans hr)

/-- Stability at the inverse iterated-logarithm scale for any two masks
with the same rough envelope and the prescribed reset growth. -/
theorem late_cost_stability (q : Resets)
    (hrec : ∀ᶠ i : ℕ in atTop, q.s (i+1) = ⌊(q.s i:ℝ)^2 / (64*log (i:ℝ))⌋₊)
    (O U : Set ℕ) (d : ℝ) {I σ θ C K : ℝ}
    (hI : 0 ≤ I) (hσ : 0 < σ) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hO : ∀ᶠ t : ℕ in atTop, |(observationCount O t:ℝ)-θ*t| ≤ C*√(t:ℝ)*roughRate t)
    (hU : ∀ᶠ t : ℕ in atTop, |(observationCount U t:ℝ)-θ*t| ≤ C*√(t:ℝ)*roughRate t)
    (hgap : ∀ᶠ t : ℕ in atTop,
      |(observationCount O t:ℝ)-observationCount U t| ≤ C*√(t:ℝ)/roughRate t) :
    Summable (fun i => lateCost K (observationCount O) I σ θ d (q.s i) (lastDate q i)) ↔
    Summable (fun i => lateCost K (observationCount U) I σ θ d (q.s i) (lastDate q i)) := by
  let B := max C (|d| * (32*K))
  have hB : C ≤ B := le_max_left _ _
  refine critical_clock_stability (fun i => lateBand K (lastDate q i))
    (observationCount U) (observationCount O) (fun i => d*q.s i) (θ := θ)
    hσ hI ((zero_le_one.trans hC).trans hB) ?_
  filter_upwards [spike_rates q hrec hK,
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
