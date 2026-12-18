import SpikeSeries
import SpikeRealize
import SpikeRates

open Real Filter Finset
noncomputable section
namespace Irregular

theorem height_envelopes {A : ℕ → ℝ} (g : HarmonicGroups A) :
    (∀ᶠ i in atTop, 2 ≤ lowHeight g i ∧ lowHeight g i ≤ 2*√(log (i:ℝ))) ∧
    (∀ᶠ i in atTop, 2 ≤ highHeight g i ∧ highHeight g i ≤ 2*√(log (i:ℝ))) := by
  have ht : Tendsto (fun i : ℕ => log (i:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ha : ∀ᶠ i in atTop, 2 ≤ lowHeight g i ∧ 2 ≤ highHeight g i := by
    filter_upwards [ht.eventually (eventually_ge_atTop 4)] with i hi
    have hb : 2 ≤ √(log (i:ℝ)) := Real.le_sqrt_of_sq_le (by linarith)
    unfold lowHeight highHeight
    split
    · have hc := Real.le_sqrt_of_sq_le (by linarith : (2:ℝ)^2 ≤ 4*log (i:ℝ))
      exact ⟨hc,hc⟩
    exact ⟨hb.trans (height_ge_sqrt_log (by linarith) le_rfl),
      hb.trans (height_ge_sqrt_log (by linarith) (by positivity))⟩
  exact ⟨ha.mono fun i h => ⟨h.1,lowHeight_le g i⟩,ha.mono fun i h => ⟨h.2,highHeight_le g i⟩⟩

/-- Comparison to a prescribed tail sequence for every fixed band K ≥ 3. -/
theorem spike_target (q : Resets)
    (hrec : ∀ᶠ i : ℕ in atTop, q.s (i+1) = ⌊(q.s i:ℝ)^2 / (64*log (i:ℝ))⌋₊)
    (O : Set ℕ) {τ : ℝ} (hτ : 0 < τ) (z : ℕ → ℝ)
    (hz : ∀ᶠ i in atTop, 2 ≤ z i ∧ z i ≤ 2*√(log (i:ℝ)))
    (ho : ∀ᶠ i in atTop, ∀ t : ℕ, q.s i ≤ t → t ≤ lastDate q i →
        observationCount O t = spikeCount (lastDate q i / 2)
          (spikeWidth (4*τ) τ τ (q.s i) (lastDate q i / 2) (z i)) t)
    {K : ℝ} (hK : 3 ≤ K) :
    Summable (fun i => lateCost K (observationCount O) (4*τ) τ (1/2) τ (q.s i) (lastDate q i)) ↔
    Summable (fun i => normalTail (z i)) := by
  let f := fun i => lateCost K (observationCount O) (4*τ) τ (1/2) τ (q.s i) (lastDate q i)
  obtain ⟨C,_,h⟩ := spike_block_cost hK
  have ha : ∀ᶠ i in atTop, normalTail (z i) ≤ C*f i ∧ f i ≤ C*normalTail (z i) := by
    filter_upwards [hz,ho,spike_geometry q hrec,spike_rates q hrec
      (by linarith : 1 ≤ K)] with i hi hh hg hr
    exact h _ _ _ _ _ _ _ hg hτ hi.1 hi.2 (fun t ht => hh t (hr t ht).1 (hr t ht).2.1)
  constructor
  · intro hs
    refine Summable.of_norm_bounded_eventually (hs.mul_left C) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [ha] with i hi
    rw [Real.norm_of_nonneg (normalTail_nonneg _)]
    exact hi.1
  intro hs
  refine Summable.of_norm_bounded_eventually (hs.mul_left C) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [ha] with i hi
  have h0 : 0 ≤ f i := by
    unfold f lateCost gaussianCells cellMass
    exact Finset.sum_nonneg fun _ _ => normalTail_nonneg _
  rw [Real.norm_of_nonneg h0]
  exact hi.2

end Irregular
