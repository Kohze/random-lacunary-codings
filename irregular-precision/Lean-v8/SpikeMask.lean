import BalancedMask

open Finset
open scoped Classical
noncomputable section
namespace Irregular

/-- Floor the entire count after adding a triangular perturbation. -/
def spikeCount (p : ℕ) (w : ℝ) (t : ℕ) :=
  ⌊(t:ℝ)/2 + max 0 (w - |(t:ℝ) - p|/2)⌋₊

theorem spikeCount_base (p : ℕ) (w : ℝ) (t : ℕ) :
    ⌊(t:ℝ)/2⌋₊ ≤ spikeCount p w t :=
  Nat.floor_mono (le_add_of_nonneg_right (le_max_left _ _))

theorem spikeCount_outside (p : ℕ) (w : ℝ) (t : ℕ) (h : 2*w ≤ |(t:ℝ)-p|) :
    spikeCount p w t = ⌊(t:ℝ)/2⌋₊ := by
  rw [spikeCount, max_eq_left (by linarith : w - |(t:ℝ)-p|/2 ≤ 0), add_zero]

theorem spikeCount_nonpos (p : ℕ) {w : ℝ} (hw : w ≤ 0) (t : ℕ) :
    spikeCount p w t = ⌊(t:ℝ)/2⌋₊ :=
  spikeCount_outside p w t (by linarith [abs_nonneg ((t:ℝ)-p)])

/-- The tent slopes are bounded in absolute value by 1/2. Adding the
    base slope gives a nondecreasing count with unit increments at most. -/
theorem spikeCount_step (p : ℕ) (w : ℝ) (t : ℕ) :
    spikeCount p w t ≤ spikeCount p w (t+1) ∧
    spikeCount p w (t+1) ≤ spikeCount p w t + 1 := by
  let f := fun x : ℝ => max 0 (w - |x-p|/2)
  have h (x y : ℝ) (hxy : |x-y| ≤ 1) : f x ≤ f y + 1/2 := by
    have h' := abs_abs_sub_abs_le (y-(p:ℝ)) (x-(p:ℝ))
    rw [sub_sub_sub_cancel_right, abs_sub_comm y x] at h'
    have hu := (abs_le.mp (h'.trans hxy)).2
    refine max_le ?_ ?_
    · exact add_nonneg (le_max_left _ _) (by norm_num)
    · have hf : w - |y-p|/2 ≤ f y := le_max_right _ _
      linarith
  change ⌊(t:ℝ)/2 + f t⌋₊ ≤ ⌊((t+1:ℕ):ℝ)/2 + f (t+1:ℕ)⌋₊ ∧
    ⌊((t+1:ℕ):ℝ)/2 + f (t+1:ℕ)⌋₊ ≤ ⌊(t:ℝ)/2 + f t⌋₊ + 1
  rw [Nat.cast_add, Nat.cast_one]
  constructor
  · apply Nat.floor_mono
    linarith [h t (t+1) (by rw [show (t:ℝ)-(t+1) = -1 by ring]; norm_num)]
  · have hn : 0 ≤ (t:ℝ)/2 + f t := add_nonneg (by positivity) (le_max_left _ _)
    rw [← Nat.floor_add_one hn]
    apply Nat.floor_mono
    linarith [h (t+1) t (by simp)]

/-- Every integer count with initial value zero and unit increments is
    realized by observing exactly the dates where the count increases. -/
theorem mask_of_count (F : ℕ → ℕ) (h0 : F 0 = 0)
    (h : ∀ t, F t ≤ F (t+1) ∧ F (t+1) ≤ F t + 1) :
    ∃ O : Set ℕ, ∀ t, observationCount O t = F t := by
  let O := {t : ℕ | F (t-1) < F t}
  refine ⟨O,?_⟩
  intro t
  induction t with
  | zero => simp [observationCount,h0]
  | succ t ih =>
    rw [observation_succ, ih, show t+1 ∈ O ↔ F t < F (t+1) by simp [O]]
    have := h t
    split <;> omega

/-- At each date at most one profile rises above the base. Taking the
    pointwise maximum therefore joins all blocks, retaining the base on
    an arbitrary initial gap before the first reset. -/
theorem spike_mask (q : Resets) (p : ℕ → ℕ) (w : ℕ → ℝ)
    (h : ∀ i, q.s i ≤ p i ∧ p i ≤ lastDate q i ∧
      2*w i ≤ (p i:ℝ)-q.s i ∧ 2*w i ≤ (lastDate q i:ℝ)-p i) :
    ∃ O : Set ℕ,
      (∀ i t, q.s i ≤ t → t ≤ lastDate q i →
        observationCount O t = spikeCount (p i) (w i) t) ∧
      ∀ i, observationCount O (q.s i) = ⌊(q.s i:ℝ)/2⌋₊ ∧
        observationCount O (lastDate q i) = ⌊(lastDate q i:ℝ)/2⌋₊ := by
  let f := fun i t => spikeCount (p i) (w i) t
  have hout (i t : ℕ) (ht : t ≤ q.s i ∨ lastDate q i ≤ t) : f i t = ⌊(t:ℝ)/2⌋₊ := by
    apply spikeCount_outside
    obtain ⟨_,_,ha,hb⟩ := h i
    rcases ht with ht|ht
    · linarith [neg_le_abs ((t:ℝ)-p i), show (t:ℝ) ≤ q.s i by exact_mod_cast ht]
    · linarith [le_abs_self ((t:ℝ)-p i), show (lastDate q i:ℝ) ≤ t by exact_mod_cast ht]
  have htop (i t : ℕ) (hs : q.s i ≤ t) (he : t ≤ lastDate q i) (j : ℕ) : f j t ≤ f i t := by
    rcases lt_trichotomy j i with hj|rfl|hj
    · rw [hout j t (Or.inr ((block_order q hj).le.trans hs))]
      exact spikeCount_base _ _ _
    · exact le_rfl
    · rw [hout j t (Or.inl (he.trans (block_order q hj).le))]
      exact spikeCount_base _ _ _
  have hmax (t : ℕ) : ∃ i, ∀ j, f j t ≤ f i t := by
    by_cases ht : ∃ i, q.s i ≤ t ∧ t ≤ lastDate q i
    · obtain ⟨i,hs,he⟩ := ht
      exact ⟨i,htop i t hs he⟩
    · refine ⟨0,fun j => ?_⟩
      rw [hout j t (by by_contra! hh; exact ht ⟨j,by omega,by omega⟩)]
      exact spikeCount_base _ _ _
  choose a ha using hmax
  let F := fun t => f (a t) t
  have h0 : F 0 = 0 := by
    unfold F
    rw [hout _ _ (Or.inl (Nat.zero_le _))]
    norm_num
  have hstep (t : ℕ) : F t ≤ F (t+1) ∧ F (t+1) ≤ F t + 1 := by
    exact ⟨(spikeCount_step (p (a t)) (w (a t)) t).1.trans (ha (t+1) _),
      (spikeCount_step (p (a (t+1))) (w (a (t+1))) t).2.trans
        (Nat.add_le_add_right (ha t _) 1)⟩
  obtain ⟨O,hO⟩ := mask_of_count F h0 hstep
  have heq (i t : ℕ) (hs : q.s i ≤ t) (he : t ≤ lastDate q i) :
      observationCount O t = f i t := (hO t).trans (le_antisymm (htop i t hs he _) (ha t i))
  refine ⟨O,heq,fun i => ?_⟩
  have hi := (block_bounds q i).2
  exact ⟨(heq i _ le_rfl hi).trans (hout i _ (Or.inl le_rfl)),
    (heq i _ hi le_rfl).trans (hout i _ (Or.inr le_rfl))⟩

end Irregular
