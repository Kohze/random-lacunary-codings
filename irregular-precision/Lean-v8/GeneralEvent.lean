import WindowCharge
import BlockCells
import RoughTest

open MeasureTheory Filter Finset Real
noncomputable section
namespace Irregular

def generalBlock (q : Resets) (O : Set ℕ) (I v χ τ : ℝ) (i : ℕ) :=
  {x | ∃ u : Eligible q, u.val.2 = i ∧ 0 < maskValue q O I v χ τ u x}

def generalProfit (q : Resets) (N : ℕ → ℕ) (I a χ τ : ℝ) (x : ℕ → ℝ) (k : ℕ) :=
  profit (blockWindow q k) (fun t => observed N I a (streamWalk 0 x) t -
    observed N I a (streamWalk 0 x) (q.s k-1))
    (fun t => χ*t + τ*streamWalk 1 x t) (q.g (lastDate q k+1))

def generalShift (q : Resets) (N : ℕ → ℕ) (I a χ τ d : ℝ) (x : ℕ → ℝ) (i : ℕ) :=
  (∑ k ∈ longBlocks q i, generalProfit q N I a χ τ x k) + d*q.s i - I*N (q.s i-1)

/-- The eligible crossing in a block is exactly a threshold crossing
    with a random shift from completed blocks. The current information
    increment, unlike the scale process, starts just before the reset. -/
theorem general_event_iff (q : Resets) (O : Set ℕ) (I v χ τ d θ : ℝ) (hc : I*θ = χ)
    (i : ℕ) (x : ℕ → ℝ) :
    x ∈ generalBlock q O I v χ τ i ↔
      ∃ t : ℕ, q.s i ≤ t ∧ t ≤ lastDate q i ∧ q.δ*(t:ℝ) ≤ (t:ℝ)+1-q.s i ∧
        roughThreshold (observationCount O) I θ d (q.s i) t <
          generalShift q (observationCount O) I (√v) χ τ d x i +
            blockMotion (observationCount O) (q.s i-1) (√v) τ t x := by
  let N := observationCount O
  let H := fun j => ∑ k ∈ longBlocks q j, generalProfit q N I (√v) χ τ x k
  let F := observed N I (√v) (streamWalk 0 x)
  let Y := fun j t => F t - F (q.s j - 1) - (χ*t + τ*streamWalk 1 x t)
  have hval (u : Eligible q) : maskValue q O I v χ τ u x =
      H u.val.2 + peak (exactCalendar q u).test.J (Y u.val.2) := rfl
  have hiff (t : ℕ) (hl : q.s i ≤ t) : 0 < H i + Y i t ↔
      roughThreshold N I θ d (q.s i) t <
        generalShift q N I (√v) χ τ d x i + blockMotion N (q.s i-1) (√v) τ t x := by
    unfold H Y F observed roughThreshold generalShift blockMotion
    rw [min_eq_left ((Nat.sub_le _ _).trans hl)]
    constructor <;> intro h <;> linarith only [h, congrArg (fun y : ℝ => y*t) hc]
  constructor
  · rintro ⟨u,hu,h⟩
    rw [hval,hu] at h
    obtain ⟨t,ht,he⟩ := peak_witness (exactCalendar q u).test.J (Y i)
    rw [he] at h
    obtain ⟨hm,_,_,hd⟩ := mem_filter.mp (show t ∈ eligibleTimes q u.val from ht)
    rw [hu] at hm hd
    obtain ⟨ha,hb⟩ := mem_Icc.mp hm
    exact ⟨t,ha,hb,hd,(hiff t ha).mp h⟩
  rintro ⟨t,hl,hu,hd,h⟩
  obtain ⟨u,hk,ht⟩ := date_eligible q hl hu hd
  refine ⟨u,hk,?_⟩
  rw [hval,hk]
  exact ((hiff t hl).mpr h).trans_le
    (add_le_add_right (le_peak (exactCalendar q u).test.J (Y i) ht) _)

/-- Charge the union of events in each block to its eligible windows.
    For the converse, the Gaussian margin theorem supplies infinitely
    many positive scores if the series diverges. -/
theorem general_event_test (q : Resets) (O : Set ℕ) (I v χ : ℝ) {τ : ℝ} (ht : 0 < τ) :
    Summable (maskedMass q O I v χ τ) ↔
      ∀ᵐ x ∂canonicalWalk, ∀ᶠ i in atTop, x ∉ generalBlock q O I v χ τ i := by
  constructor
  · intro hs
    have hu := (block_charge q O hs).tsum_ofReal_ne_top
    simp only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hu
    exact ae_eventually_notMem hu
  intro he
  by_contra hn
  obtain ⟨x,hx,ha⟩ := (he.and (masked_gaussian_alternative q O I v χ ht)).exists
  obtain ⟨u,hu,hh⟩ := ((ha.2 hn).and_eventually ((eligible_block_tendsto q).eventually hx)).exists
  rw [selection_iff] at hu
  exact hh ⟨u,rfl,lt_trans (by unfold resetBuffer; positivity) hu⟩

end Irregular
