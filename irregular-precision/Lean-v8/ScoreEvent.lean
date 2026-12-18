import PreviousProfit
import WindowCharge

open Real MeasureTheory Filter Finset
noncomputable section
namespace Irregular

def scoreBlock (q : Resets) (O : Set ℕ) (τ : ℝ) (i : ℕ) :=
  {x | ∃ u : Eligible q, u.val.2 = i ∧ 0 < maskValue q O (4*τ) 0 (2*τ) τ u x}

theorem block_event_iff (q : Resets) (O : Set ℕ) (τ : ℝ) (i : ℕ) (x : ℕ → ℝ) :
    x ∈ scoreBlock q O τ i ↔
      ∃ t : ℕ, q.s i ≤ t ∧ t ≤ lastDate q i ∧ q.δ*(t:ℝ) ≤ (t:ℝ)+1-q.s i ∧
        roughThreshold (observationCount O) (4*τ) (1/2) τ (q.s i) t <
          historyShift q (observationCount O) τ x i - τ*streamWalk 1 x t := by
  let N := observationCount O
  let H := fun j => ∑ k ∈ longBlocks q j, pastProfit q N τ x k
  let Y := fun j t => simpleGain N q τ j t - simpleScale τ x t
  have hval (u : Eligible q) : maskValue q O (4*τ) 0 (2*τ) τ u x =
      H u.val.2 + peak (exactCalendar q u).test.J (Y u.val.2) := by
    simp only [maskValue,walkTrace,clockTrace,observed,Real.sqrt_zero,zero_mul,add_zero]
    rfl
  have hiff (t : ℕ) : 0 < H i + Y i t ↔
      roughThreshold N (4*τ) (1/2) τ (q.s i) t <
        historyShift q N τ x i - τ*streamWalk 1 x t := by
    unfold H Y simpleGain simpleScale roughThreshold historyShift
    constructor <;> intro h <;> linarith only [h]
  constructor
  · rintro ⟨u,hu,h⟩
    rw [hval,hu] at h
    obtain ⟨t,ht,he⟩ := peak_witness (exactCalendar q u).test.J (Y i)
    rw [he] at h
    obtain ⟨hm,_,_,hd⟩ := mem_filter.mp (show t ∈ eligibleTimes q u.val from ht)
    rw [hu] at hm hd
    exact ⟨t,(mem_Icc.mp hm).1,(mem_Icc.mp hm).2,hd,(hiff t).mp h⟩
  rintro ⟨t,hl,hu,hd,h⟩
  obtain ⟨u,hk,ht⟩ := date_eligible q hl hu hd
  refine ⟨u,hk,?_⟩
  rw [hval,hk]
  exact ((hiff t).mpr h).trans_le
    (add_le_add_right (le_peak (exactCalendar q u).test.J (Y i) ht) _)

theorem eventual_no_hits {E : ℕ → Set (ℕ → ℝ)}
    (h : Summable fun i => canonicalWalk.real (E i)) :
    ∀ᵐ x ∂canonicalWalk, ∀ᶠ i in atTop, x ∉ E i := by
  have hs := h.tsum_ofReal_ne_top
  simp only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hs
  exact ae_eventually_notMem hs

/-- The margin alternative allows an almost-sure argument in the hard
    direction. Summability of the union-bound costs is not required. -/
theorem block_event_test (q : Resets) (O : Set ℕ) {τ : ℝ} (ht : 0 < τ) :
    Summable (maskedMass q O (4*τ) 0 (2*τ) τ) ↔
      ∀ᵐ x ∂canonicalWalk, ∀ᶠ i in atTop, x ∉ scoreBlock q O τ i := by
  constructor
  · intro hs
    exact eventual_no_hits (block_charge q O hs)
  intro he
  by_contra hn
  obtain ⟨x,hx,ha⟩ := (he.and (masked_gaussian_alternative q O (4*τ) 0 (2*τ) ht)).exists
  obtain ⟨u,hu,hh⟩ := ((ha.2 hn).and_eventually ((eligible_block_tendsto q).eventually hx)).exists
  rw [selection_iff] at hu
  exact hh ⟨u,rfl,lt_trans (by unfold resetBuffer; positivity) hu⟩

def lateEvent (q : Resets) (O : Set ℕ) (τ K : ℝ) (e : ℕ → ℕ → ℝ) (i : ℕ) :=
  {x | ∃ t ∈ lateBand K (lastDate q i),
    roughThreshold (observationCount O) (4*τ) (1/2) τ (q.s i) t + e i t <
      -(τ*streamWalk 1 x t)}

theorem late_event_measure (q : Resets) (O : Set ℕ) (τ K : ℝ) (e : ℕ → ℕ → ℝ) (i : ℕ) :
    canonicalWalk.real (lateEvent q O τ K e i) = lateCrossing q O τ K e i := by
  simp only [lateEvent,lateCrossing,blockChance,blockMotion,zero_mul,zero_sub]

end Irregular
