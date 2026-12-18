import MaskedSeries
import DriftBudget

open MeasureTheory Real Finset Filter
open scoped Classical
noncomputable section
namespace Irregular

theorem observation_succ (O : Set ℕ) (t : ℕ) :
    observationCount O (t+1) = observationCount O t + if t+1 ∈ O then 1 else 0 := by
  have h : Icc 1 (t+1) = insert (t+1) (Icc 1 t) := by
    ext j
    simp only [mem_Icc,mem_insert]
    omega
  unfold observationCount
  rw [h,filter_insert]
  split_ifs with ht
  · rw [card_insert_of_notMem (by simp)]
  · simp

/-- Block k covers the physical dates 2^k+1,...,2^(k+1). -/
def proportional (m : ℕ → ℕ) (k r : ℕ) := r * m k / 2^k

def balancedMask (m : ℕ → ℕ) : Set ℕ :=
  {t | ∃ k : ℕ, 2^k < t ∧ t ≤ 2^(k+1) ∧
    proportional m k (t-2^k-1) < proportional m k (t-2^k)}

theorem unique_dyadic_block {t i j : ℕ} (ha : 2^i < t) (hb : t ≤ 2^(i+1))
    (hc : 2^j < t) (hd : t ≤ 2^(j+1)) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (hc.not_ge (hb.trans (Nat.pow_le_pow_right (by decide) h)))
  · exact h
  · exact False.elim (ha.not_ge (hd.trans (Nat.pow_le_pow_right (by decide) h)))

theorem proportional_step (m : ℕ → ℕ) (k r : ℕ) (hm : m k ≤ 2^k) :
    proportional m k r ≤ proportional m k (r+1) ∧
      proportional m k (r+1) ≤ proportional m k r + 1 := by
  unfold proportional
  rw [Nat.succ_mul]
  have hp : 0 < (2:ℕ)^k := by positivity
  refine ⟨Nat.div_le_div_right (Nat.le_add_right _ _), ?_⟩
  refine (Nat.div_le_div_right (Nat.add_le_add_left hm (r*m k))).trans ?_
  rw [Nat.add_div_right _ hp]

theorem balanced_prefix (m : ℕ → ℕ) (k : ℕ) (hm : m k ≤ 2^k) (r : ℕ)
    (hr : r ≤ 2^k) :
    observationCount (balancedMask m) (2^k+r) =
      observationCount (balancedMask m) (2^k) + proportional m k r := by
  induction r with
  | zero => simp [proportional]
  | succ r ih =>
    have hb : 2^k+r+1 ≤ (2:ℕ)^(k+1) := by rw [pow_succ]; omega
    have h : 2^k+r+1 ∈ balancedMask m ↔ proportional m k r < proportional m k (r+1) := by
      have he : 2^k+r+1-2^k = r+1 := by omega
      constructor
      · rintro ⟨j,ha,hb',hc⟩
        obtain rfl := unique_dyadic_block (i := k) (by omega) hb ha hb'
        simpa only [he,Nat.add_sub_cancel] using hc
      · intro h'
        exact ⟨k,by omega,hb,by simpa only [he,Nat.add_sub_cancel] using h'⟩
    have hh := proportional_step m k r hm
    rw [← Nat.add_assoc,observation_succ,ih (by omega),if_congr h rfl rfl]
    split_ifs <;> omega

theorem balanced_endpoint (m : ℕ → ℕ) (k : ℕ) (hm : m k ≤ 2^k) :
    observationCount (balancedMask m) (2^(k+1)) =
      observationCount (balancedMask m) (2^k) + m k := by
  rw [pow_succ, Nat.mul_two, balanced_prefix m k hm _ le_rfl, proportional,
    Nat.mul_div_cancel_left _ (by positivity)]

end Irregular
