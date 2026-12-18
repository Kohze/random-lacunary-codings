import Mathlib.Analysis.PSeries

open Finset
noncomputable section
namespace Irregular

/-- An eligible date in each block, indexed by the dyadic epoch of that
    date. Disjointness is needed only between tests in the same epoch. -/
structure EpochGeometry (epoch s t : ℕ → ℕ) (δ : ℝ) : Prop where
  pos : 0 < δ
  small : δ < 1/4
  starts : ∀ i, s i ≤ t i
  lower : ∀ i, 2^(epoch i) ≤ t i
  upper : ∀ i, t i < 2^(epoch i+1)
  eligible : ∀ i, δ * (t i : ℝ) ≤ (t i : ℝ) + 1 - s i
  disjoint : ∀ i j, epoch i = epoch j → i ≠ j →
    Disjoint (Icc (s i) (t i)) (Icc (s j) (t j))


variable {epoch s t : ℕ → ℕ} {δ : ℝ}

/-- Count occupied dates in a dyadic epoch. The bound holds uniformly over
    finite selections, with no monotonicity required of the enumeration. -/
theorem EpochGeometry.bound (h : EpochGeometry epoch s t δ) (S : Finset ℕ) (k : ℕ) :
    (S.filter (fun j => epoch j = k)).card ≤ ⌊2/δ⌋₊ := by
  let A := S.filter (fun j => epoch j = k)
  let W := fun i => Icc (s i) (t i)
  have he {i : ℕ} (hi : i ∈ A) : epoch i = k := (mem_filter.mp hi).2
  have hd : (A : Set ℕ).PairwiseDisjoint W :=
    fun i hi j hj hij => h.disjoint i j ((he hi).trans (he hj).symm) hij
  have hu : A.biUnion W ⊆ range (2^(k+1)) := by
    intro n hn
    obtain ⟨i,hi,hw⟩ := mem_biUnion.mp hn
    rw [mem_range, ← he hi]
    exact lt_of_le_of_lt (mem_Icc.mp hw).2 (h.upper i)
  have hc := card_le_card hu
  rw [card_biUnion hd, card_range] at hc
  have hw (i : ℕ) (hi : i ∈ A) : δ * (2:ℝ)^k ≤ ((W i).card:ℝ) := by
    dsimp [W]
    rw [Nat.card_Icc, Nat.cast_sub (Nat.le_succ_of_le (h.starts i)),
      Nat.cast_succ, ← he hi]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast h.lower i) h.pos.le).trans
      (h.eligible i)
  have hsum : (A.card:ℝ) * δ * (2:ℝ)^k ≤ 2 * (2:ℝ)^k := by
    calc
      _ = ∑ _i ∈ A, δ * (2:ℝ)^k := by rw [sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ i ∈ A, ((W i).card:ℝ) := sum_le_sum hw
      _ ≤ (2:ℝ)^(k+1) := by exact_mod_cast hc
      _ = _ := pow_succ' _ _
  exact Nat.le_floor ((le_div_iff₀ h.pos).mpr
    (le_of_mul_le_mul_right hsum (by positivity)))

/-- The final floor(δ 2^epoch) observations lie entirely within the block. -/
theorem EpochGeometry.fresh_start (h : EpochGeometry epoch s t δ) (i : ℕ) :
    s i ≤ t i - ⌊δ * (2:ℝ)^(epoch i)⌋₊ + 1 := by
  have hp := h.pos
  have hf : (⌊δ * (2:ℝ)^(epoch i)⌋₊ : ℝ) + s i ≤ (t i : ℝ) + 1 := by
    apply (le_sub_iff_add_le).mp
    exact (Nat.floor_le (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (by exact_mod_cast h.lower i) hp.le).trans (h.eligible i))
  have hn : ⌊δ * (2:ℝ)^(epoch i)⌋₊ + s i ≤ t i + 1 := by exact_mod_cast hf
  omega

/-- An epoch at least two steps earlier ends before the fresh segment. -/
theorem EpochGeometry.fresh_after (h : EpochGeometry epoch s t δ) (i : ℕ) {j : ℕ}
    (hj : j+2 ≤ epoch i) :
    2^(j+1) ≤ t i - ⌊δ * (2:ℝ)^(epoch i)⌋₊ := by
  have hp := h.pos
  have hf := Nat.floor_le (show 0 ≤ δ * (2:ℝ)^(epoch i) by positivity)
  have hu := mul_le_mul_of_nonneg_right h.small.le (show 0 ≤ (2:ℝ)^(epoch i) by positivity)
  have hsize : 2 * (⌊δ * (2:ℝ)^(epoch i)⌋₊ : ℝ) ≤ (2:ℝ)^(epoch i) := by linarith
  have hn : 2 * ⌊δ * (2:ℝ)^(epoch i)⌋₊ ≤ 2^(epoch i) := by exact_mod_cast hsize
  have hj' : (2:ℕ)^(j+2) ≤ 2^(epoch i) := Nat.pow_le_pow_right (by decide) hj
  rw [pow_succ] at hj'
  have ht := h.lower i
  omega


end Irregular
