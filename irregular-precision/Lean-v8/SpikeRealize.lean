import ResetSize
import SpikeGeometry
import TailGroups

open Filter Real
noncomputable section
namespace Irregular

theorem spike_geometry (q : Resets)
    (hrec : ∀ᶠ i : ℕ in atTop, q.s (i+1) = ⌊(q.s i:ℝ)^2 / (64*log (i:ℝ))⌋₊) :
    ∀ᶠ i : ℕ in atTop,
      SpikeGeometry (q.s i) (lastDate q i) (lastDate q i / 2) (√(log (i:ℝ))) := by
  have hr : Tendsto (fun i : ℕ => √(log (i:ℝ))) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [reset_size q hrec, hr.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop 2] with i hi hr' hi'
  have hn : 2 ≤ lastDate q i := hi'.trans ((q.mono.id_le i).trans (block_bounds q i).2)
  refine ⟨hr',hi.2.2,hi.1,hi.2.1,?_,by omega⟩
  exact_mod_cast (by omega : lastDate q i ≤ 3 * (lastDate q i / 2))

/-- A single deterministic observation set realizes the specified spikes.
    Before the geometric conditions hold, the count follows the half-rate
    baseline, preserving the endpoint constraints at every reset. -/
theorem spike_realize (q : Resets)
    (hrec : ∀ᶠ i : ℕ in atTop, q.s (i+1) = ⌊(q.s i:ℝ)^2 / (64*log (i:ℝ))⌋₊)
    {τ : ℝ} (hτ : 0 < τ) (z : ℕ → ℝ)
    (hz : ∀ᶠ i in atTop, 2 ≤ z i ∧ z i ≤ 2*√(log (i:ℝ))) :
    ∃ O : Set ℕ,
      (∀ i, observationCount O (q.s i) = ⌊(q.s i:ℝ)/2⌋₊ ∧
        observationCount O (lastDate q i) = ⌊(lastDate q i:ℝ)/2⌋₊) ∧
      ∀ᶠ i in atTop, ∀ t : ℕ, q.s i ≤ t → t ≤ lastDate q i →
        observationCount O t = spikeCount (lastDate q i / 2)
          (spikeWidth (4*τ) τ τ (q.s i) (lastDate q i / 2) (z i)) t := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((spike_geometry q hrec).and hz)
  let p := fun i => if n ≤ i then lastDate q i / 2 else q.s i
  let w := fun i => if n ≤ i then spikeWidth (4*τ) τ τ (q.s i) (p i) (z i) else 0
  have h (i : ℕ) : q.s i ≤ p i ∧ p i ≤ lastDate q i ∧
      2*w i ≤ (p i:ℝ)-q.s i ∧ 2*w i ≤ (lastDate q i:ℝ)-p i := by
    by_cases hi : n ≤ i
    · obtain ⟨g,ha,hb⟩ := hn i hi
      simpa only [p,w,ite_eq_left hi] using (spike_width_bounds g hτ ha hb).2.2
    · have hb := (block_bounds q i).2
      have hb' : (q.s i:ℝ) ≤ lastDate q i := by exact_mod_cast hb
      simp only [p,w,ite_eq_right hi,mul_zero,sub_self,le_refl,true_and]
      exact ⟨hb,sub_nonneg.mpr hb'⟩
  obtain ⟨O,ho,he⟩ := spike_mask q p w h
  refine ⟨O,he,?_⟩
  filter_upwards [eventually_ge_atTop n] with i hi t ht hu
  simpa only [p,w,ite_eq_left hi] using ho i t ht hu

end Irregular
