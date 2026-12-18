import SparseResets

open Real Filter Finset
noncomputable section
namespace Irregular

def longAt (q : Resets) (i : ℕ) :=
  q.δ * (lastDate q i : ℝ) ≤ (lastDate q i : ℝ) + 1 - (q.s i : ℝ)

theorem kept_bracket (q : Resets) (i : ℕ) :
    ∃ k, keepIndex q k ≤ i ∧ i < keepIndex q (k+1) := by
  have he : ∃ j, i < keepIndex q j := ⟨i+1,Nat.lt_of_succ_le ((keep_strict q).id_le _)⟩
  have hh := Nat.find_spec he
  cases h : Nat.find he with
  | zero => rw [h,keepIndex] at hh; omega
  | succ k =>
    rw [h] at hh
    exact ⟨k,le_of_not_gt (Nat.find_min he (show k < Nat.find he by omega)),hh⟩

theorem consecutive_of_long (q : Resets) {k : ℕ} (h : longAt (sparseResets q) k) :
    keepIndex q (k+1) = keepIndex q k + 1 := by
  by_contra hn
  have ht := (block_bounds (sparseResets q) k).2
  exact (merge_short q k hn).not_ge ((mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr ht) q.pos.le).trans h)

theorem original_long_kept (q : Resets) {i : ℕ} (hi : longAt q i) :
    ∃ k, keepIndex q k = i ∧ keepIndex q (k+1) = i+1 := by
  obtain ⟨k,hk,hk'⟩ := kept_bracket q i
  have h : keepIndex q (k+1) = keepIndex q k + 1 := by
    by_contra hn
    have hs : (sparseResets q).s k ≤ q.s i := q.mono.monotone hk
    have hn' : lastDate q i ≤ lastDate (sparseResets q) k :=
      Nat.sub_le_sub_right (q.mono.monotone hk') 1
    have hs' : ((sparseResets q).s k:ℝ) ≤ q.s i := by exact_mod_cast hs
    have hl : (lastDate q i:ℝ) ≤ lastDate (sparseResets q) k := by exact_mod_cast hn'
    have hb : ((sparseResets q).s k:ℝ) ≤ lastDate q i :=
      hs'.trans (Nat.cast_le.mpr (block_bounds q i).2)
    unfold longAt at hi
    linarith only [hi,merge_short q k hn,hl,hs',mul_le_mul_of_nonneg_left hb q.pos.le]
  exact ⟨k,by omega,by omega⟩

theorem kept_last (q : Resets) {k : ℕ} (h : keepIndex q (k+1) = keepIndex q k + 1) :
    lastDate (sparseResets q) k = lastDate q (keepIndex q k) := by
  change q.s (keepIndex q (k+1)) - 1 = _
  rw [h]
  rfl

theorem kept_long_iff (q : Resets) (k : ℕ) :
    longAt (sparseResets q) k ↔ longAt q (keepIndex q k) := by
  have eq (h : keepIndex q (k+1) = keepIndex q k + 1) :
      longAt (sparseResets q) k ↔ longAt q (keepIndex q k) := by
    unfold longAt
    rw [kept_last q h]
    rfl
  refine ⟨fun hl => (eq (consecutive_of_long q hl)).mp hl,fun hl => ?_⟩
  obtain ⟨j,hj,hj'⟩ := original_long_kept q hl
  have := (keep_strict q).injective hj
  subst j
  exact (eq hj').mpr hl

theorem long_image (q : Resets) (k : ℕ) :
    (longBlocks (sparseResets q) k).image (keepIndex q) = longBlocks q (keepIndex q k) := by
  ext i
  simp only [mem_image,longBlocks,mem_filter,mem_range]
  constructor
  · rintro ⟨j,⟨hj,h⟩,rfl⟩
    exact ⟨keep_strict q hj,(kept_long_iff q j).mp h⟩
  rintro ⟨hi,h⟩
  obtain ⟨j,rfl,_⟩ := original_long_kept q (i:=i) h
  exact ⟨j,⟨(keep_strict q).lt_iff_lt.mp hi,(kept_long_iff q j).mpr h⟩,rfl⟩

end Irregular
