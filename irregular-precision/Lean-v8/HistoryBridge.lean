import ScoreEvent
import HistoryRates
import HistoryNoise
import EarlyRough
import EarlyCrossing

open Real Filter MeasureTheory Finset
noncomputable section
namespace Irregular

def noisyHistory (q : Resets) (i : ℕ) :=
  {x | ∃ t : ℕ, t ≤ q.s i ∧ (q.s i:ℝ)^(3/5:ℝ) < |streamWalk 1 x t|}

def earlyError (q : Resets) (i : ℕ) :=
  {x | ∃ t : ℕ, 0 < t ∧ t ≤ lastDate q i ∧ (q.s i:ℝ)/2 < -streamWalk 1 x t}

def resetError (q : Resets) (i : ℕ) := (q.s i:ℝ)^(2/3:ℝ)

def roughRecurrence (q : Resets) :=
  ∀ᶠ i : ℕ in atTop, q.s (i+1) = ⌊(q.s i:ℝ)^2 / (64*log (i:ℝ))⌋₊

theorem past_accurate (q : Resets) (hr : roughRecurrence q)
    (O : Set ℕ) (ho : halfEnvelope O) {τ : ℝ} (ht : 0 < τ) (hg : ∀ j, q.g j = τ*j) :
    ∀ᶠ i in atTop, ∀ x, x ∉ noisyHistory q i →
      |historyShift q (observationCount O) τ x i| ≤ resetError q i := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (history_start q hr)
  filter_upwards [eventually_ge_atTop (m+1), history_counts q O ho,
    history_absorb q ht] with i hi hn ha x hx
  have hw (t : ℕ) (h : t ≤ q.s i) :
      |streamWalk 1 x t| ≤ (q.s i:ℝ)^(3/5:ℝ) :=
    le_of_not_gt fun hh => hx ⟨t,h,hh⟩
  apply le_trans _ ha.1
  cases i with
  | zero => omega
  | succ j =>
    obtain ⟨hj,hs⟩ := hm j (by omega)
    exact history_interval q O ht hg x j hj (Real.one_le_rpow
      (by exact_mod_cast ((block_bounds q (j+1)).1 : 1 ≤ q.s (j+1))) (by norm_num)) hs hn hw

theorem late_eligible (q : Resets) (hr : roughRecurrence q) {K : ℝ} (hk : 1 ≤ K) :
    ∀ᶠ i in atTop, ∀ t ∈ lateBand K (lastDate q i),
      q.s i ≤ t ∧ t ≤ lastDate q i ∧ q.δ*(t:ℝ) ≤ (t:ℝ)+1-q.s i := by
  filter_upwards [reset_late_size q hr (by linarith : 1 ≤ 2*K)] with i hi t ht
  have ⟨_,htn,hh,_⟩ := band_bounds hk ht
  have h : 2*(q.s i:ℝ) ≤ t := le_of_mul_le_mul_left
    (by linarith only [hi,hh] : K*(2*(q.s i:ℝ)) ≤ K*t) (by linarith)
  have hn := Nat.cast_nonneg (α := ℝ) t
  exact ⟨Nat.cast_le (α := ℝ) |>.mp (by linarith),htn,
    by linarith [mul_le_mul_of_nonneg_right q.small.le hn]⟩

theorem score_sandwich (q : Resets) (hr : roughRecurrence q) (O : Set ℕ)
    (ho : halfEnvelope O) {τ K : ℝ} (ht : 0 < τ) (hg : ∀ j, q.g j = τ*j)
    (hK : wideFactor ≤ K) :
    ∀ᶠ i in atTop,
      lateEvent q O τ K (fun i _ => resetError q i) i ⊆ noisyHistory q i ∪ scoreBlock q O τ i ∧
      scoreBlock q O τ i ⊆ noisyHistory q i ∪ earlyError q i ∪
        lateEvent q O τ K (fun i _ => -resetError q i) i := by
  have hk : 1 ≤ K := le_trans (by unfold wideFactor; norm_num) hK
  filter_upwards [past_accurate q hr O ho ht hg,late_eligible q hr hk,
    history_absorb q ht,early_rough q hr O ho] with i hi hl ha he
  constructor
  · rintro x ⟨t,ht',h⟩
    by_cases hx : x ∈ noisyHistory q i
    · exact Or.inl hx
    obtain ⟨h₁,h₂,h₃⟩ := hl t ht'
    refine Or.inr ((block_event_iff q O τ i x).mpr ⟨t,h₁,h₂,h₃,?_⟩)
    linarith only [h,(abs_le.mp (hi x hx)).1]
  intro x hx
  by_cases hn : x ∈ noisyHistory q i
  · exact Or.inl (Or.inl hn)
  obtain ⟨t,h₁,h₂,_,h⟩ := (block_event_iff q O τ i x).mp hx
  have hd := (abs_le.mp (hi x hn)).2
  by_cases hu : t ∈ lateBand K (lastDate q i)
  · refine Or.inr ⟨t,hu,?_⟩
    linarith only [h,hd]
  have hh : t ∉ lateBand wideFactor (lastDate q i) := by
    intro hv
    obtain ⟨hm,hv'⟩ := mem_filter.mp hv
    exact hu (mem_filter.mpr ⟨hm,hv'.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _))⟩)
  refine Or.inl (Or.inr ⟨t,(block_bounds q i).1.trans_le h₁,h₂,?_⟩)
  apply lt_of_mul_lt_mul_left _ ht.le
  unfold roughThreshold at h
  unfold resetError at hd
  linarith only [hd,ha.2,h,mul_le_mul_of_nonneg_left (he t h₁ h₂ hh) ht.le]

end Irregular
