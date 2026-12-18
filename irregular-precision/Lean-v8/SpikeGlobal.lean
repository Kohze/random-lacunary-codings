import SpikeGap
import SpikeGeometry

open Filter Real Finset
noncomputable section
namespace Irregular

/-- The first block ending at or after t contains t. The conclusion
    starts at the reset where the blockwise hypothesis first holds. -/
theorem eventually_blocks (q : Resets) {P : ℕ → Prop}
    (h : ∀ᶠ i in atTop, ∀ t : ℕ, q.s i ≤ t → t ≤ lastDate q i → P t) :
    ∀ᶠ t in atTop, P t := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (q.s n)] with t ht
  have hex : ∃ i, t ≤ lastDate q i :=
    ⟨t, (q.mono.id_le _).trans (block_bounds q t).2⟩
  have hlast := Nat.find_spec hex
  have hidx : n ≤ Nat.find hex := by
    by_contra! hl
    exact (block_order q hl).not_ge (ht.trans hlast)
  refine hn _ hidx t ?_ hlast
  cases hi : Nat.find hex with
  | zero => exact (q.mono.monotone (Nat.zero_le n)).trans ht
  | succ i =>
    have hp := Nat.find_min hex (by omega : i < Nat.find hex)
    unfold lastDate at hp
    omega

/-- The support of a spike lies in the late band. This includes the
    unobserved date zero and allows a center rounded down to an integer. -/
theorem spike_early {s n : ℕ} {r τ z : ℝ} (g : SpikeGeometry s n (n/2) r)
    (hτ : 0 < τ) (hz : 2 ≤ z) (hu : z ≤ 2*r) {t : ℕ} (ht : t ≤ n)
    (he : t ∉ lateBand 4 n) :
    spikeCount (n/2) (spikeWidth (4*τ) τ τ s (n/2) z) t = ⌊(t:ℝ)/2⌋₊ := by
  have hsmall : 4*(t:ℝ) ≤ n := by
    by_cases h : t = 0
    · simp [h]
    · exact (lt_of_not_ge fun hn => he (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,ht⟩,hn⟩)).le
  apply spikeCount_outside
  apply (spike_width_bounds g hτ hz hu).2.1.trans
  apply le_trans _ (neg_le_abs _)
  linarith only [g.left, (spike_sizes g).2.2.1, hsmall, Nat.cast_nonneg (α := ℝ) s]

/-- Equality of cumulative counts at every block end also gives equality
    of the block increments, including the initial block beginning at one. -/
theorem block_count_eq (q : Resets) (O U : Set ℕ) (h0 : q.s 0 = 1)
    (he : ∀ i, observationCount O (lastDate q i) = observationCount U (lastDate q i))
    (i : ℕ) :
    observationCount O (lastDate q i) - observationCount O (q.s i - 1) =
      observationCount U (lastDate q i) - observationCount U (q.s i - 1) := by
  have hs : observationCount O (q.s i - 1) = observationCount U (q.s i - 1) := by
    cases i with
    | zero => simp [h0, observationCount]
    | succ j => exact he j
  rw [hs, he]

end Irregular
