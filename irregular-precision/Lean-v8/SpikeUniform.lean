import SpikeGlobal
import SpikeRates
import SpikeRealize

open Filter Real Finset
noncomputable section
namespace Irregular

def spikeProfile (q : Resets) (O : Set ℕ) (τ : ℝ) (z : ℕ → ℝ) : Prop :=
  ∀ᶠ i in atTop, ∀ t : ℕ, q.s i ≤ t → t ≤ lastDate q i →
    observationCount O t = spikeCount (lastDate q i / 2)
      (spikeWidth (4*τ) τ τ (q.s i) (lastDate q i / 2) (z i)) t

/-- Uniform envelope on every late date. Outside the late band the count
    equals the integer half-rate baseline, with an error less than one. -/
theorem spike_rough (q : Resets)
    (hrec : ∀ᶠ i : ℕ in atTop, q.s (i+1) = ⌊(q.s i:ℝ)^2 / (64*log (i:ℝ))⌋₊)
    (O : Set ℕ) {τ : ℝ} (hτ : 0 < τ) (z : ℕ → ℝ)
    (hz : ∀ᶠ i in atTop, 2 ≤ z i ∧ z i ≤ 2*√(log (i:ℝ)))
    (hprofile : spikeProfile q O τ z) :
    ∀ᶠ t : ℕ in atTop, |(observationCount O t : ℝ)-1/2*t| ≤
      129*√(t:ℝ)*roughRate t := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp rough_rate_eventually
  apply eventually_blocks q
  unfold spikeProfile at hprofile
  filter_upwards [spike_rates q hrec (by norm_num : (1:ℝ) ≤ 4), spike_geometry q hrec,
    hz, hprofile, eventually_ge_atTop n] with i hi hg hzi hpi hin t ht hu
  have ht0 := (block_bounds q i).1.trans_le ht
  rw [hpi t ht hu]
  by_cases hl : t ∈ lateBand 4 (lastDate q i)
  · obtain ⟨_,_,_,hr,_,_,hs⟩ := hi t hl
    have he := spike_envelope hτ (lastDate q i / 2) (q.s i) t ht0 hr
      (by norm_num : (1:ℝ) ≤ 32*4) (zero_le_two.trans hzi.1) hs
    norm_num at he
    exact he
  rw [spike_early hg hτ hzi.1 hzi.2 hu hl]
  have hr : 1 ≤ roughRate t := (hn t (hin.trans ((q.mono.id_le i).trans ht))).1
  have hu' : 1 ≤ √(t:ℝ) * roughRate t :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by exact_mod_cast ht0)) hr
  have hf := Nat.floor_le (show 0 ≤ (t:ℝ)/2 by positivity)
  have hf' := Nat.lt_floor_add_one ((t:ℝ)/2)
  rw [abs_le]
  constructor <;> linarith only [hu',hf,hf']

/-- The masks agree exactly on the early part of each sufficiently late
    block. On the remaining dates use the pointwise allowance at that date. -/
theorem spike_uniform_gap (q : Resets)
    (hrec : ∀ᶠ i : ℕ in atTop, q.s (i+1) = ⌊(q.s i:ℝ)^2 / (64*log (i:ℝ))⌋₊)
    (O U : Set ℕ) {τ : ℝ} (hτ : 0 < τ) {A : ℕ → ℝ} (g : HarmonicGroups A)
    (hA : Tendsto A atTop atTop)
    (hz : ∀ᶠ i in atTop, 2 ≤ lowHeight g i ∧ lowHeight g i ≤ 2*√(log (i:ℝ)))
    (hw : ∀ᶠ i in atTop, 2 ≤ highHeight g i ∧ highHeight g i ≤ 2*√(log (i:ℝ)))
    (hO : spikeProfile q O τ (lowHeight g)) (hU : spikeProfile q U τ (highHeight g)) :
    ∀ᶠ t : ℕ in atTop, |(observationCount O t:ℝ)-observationCount U t| ≤
      2*A t*√(t:ℝ)/roughRate t := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hA.eventually (eventually_ge_atTop 1))
  apply eventually_blocks q
  unfold spikeProfile at hO hU
  filter_upwards [spike_rates q hrec (by norm_num : (1:ℝ) ≤ 4), spike_geometry q hrec,
    hz, hw, hO, hU, eventually_ge_atTop n] with i hi hg hzi hwi ho hu hin t ht ht'
  have ht0 := (block_bounds q i).1.trans_le ht
  have ha := hn t (hin.trans ((q.mono.id_le i).trans ht))
  rw [ho t ht ht', hu t ht ht']
  by_cases hl : t ∈ lateBand 4 (lastDate q i)
  · obtain ⟨_,_,he,hr,hlog,hr',_⟩ := hi t hl
    have hp : lastDate q i ≤ 4*t := by exact_mod_cast (mem_filter.mp hl).2
    exact spike_gap g hτ i (lastDate q i / 2) (q.s i) t ht0 he (by omega) hr hlog hr' ha
  rw [spike_early hg hτ hzi.1 hzi.2 ht' hl, spike_early hg hτ hwi.1 hwi.2 ht' hl,
    sub_self, abs_zero]
  have ha' : 0 ≤ A t := zero_le_one.trans ha
  unfold roughRate
  positivity

end Irregular
