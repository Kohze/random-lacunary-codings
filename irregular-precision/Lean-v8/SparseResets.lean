import ResetSeries
open Filter Real Finset
noncomputable section
namespace Irregular

theorem beyond_exists (q : Resets) (i : ℕ) :
    ∃ j, (1+q.δ/2)*(q.s i:ℝ) ≤ (q.s j:ℝ) := by
  exact ((tendsto_natCast_atTop_atTop.comp q.mono.tendsto_atTop).eventually
    (eventually_ge_atTop ((1+q.δ/2)*(q.s i:ℝ)))).exists

open scoped Classical in
def beyond (q : Resets) (i : ℕ) := Nat.find (beyond_exists q i)

def leap (q : Resets) (i : ℕ) := max (i+1) (beyond q i - 1)

/-- Take the last reset strictly below the multiplicative threshold,
    or keep the very next reset if that would make no progress. -/
def keepIndex (q : Resets) : ℕ → ℕ
  | 0 => 0
  | k+1 => leap q (keepIndex q k)

theorem leap_gt (q : Resets) (i : ℕ) : i < leap q i :=
  Nat.lt_of_succ_le (le_max_left _ _)

theorem keep_strict (q : Resets) : StrictMono (keepIndex q) :=
  strictMono_nat_of_lt_succ fun _ => leap_gt q _

def sparseResets (q : Resets) : Resets where
  s := q.s ∘ keepIndex q
  g := q.g
  δ := q.δ
  pos := q.pos
  small := q.small
  first := q.first
  mono := q.mono.comp (keep_strict q)

theorem two_step_growth (q : Resets) (k : ℕ) :
    (1+q.δ/2)*((sparseResets q).s k:ℝ) ≤ ((sparseResets q).s (k+2):ℝ) := by
  classical
  have h₁ : beyond q (keepIndex q k) - 1 ≤ keepIndex q (k+1) := le_max_right _ _
  have h₂ : keepIndex q (k+1) < keepIndex q (k+2) := leap_gt q _
  have h₃ : beyond q (keepIndex q k) ≤ keepIndex q (k+2) := by omega
  have h : (1+q.δ/2)*(q.s (keepIndex q k):ℝ) ≤ (q.s (beyond q (keepIndex q k)):ℝ) :=
    Nat.find_spec (beyond_exists q _)
  exact h.trans (Nat.cast_le.mpr (q.mono.monotone h₃))

theorem merge_short (q : Resets) (k : ℕ)
    (h : keepIndex q (k+1) ≠ keepIndex q k + 1) :
    (lastDate (sparseResets q) k:ℝ) + 1 - ((sparseResets q).s k:ℝ) <
      q.δ * ((sparseResets q).s k:ℝ) := by
  classical
  have hh : keepIndex q (k+1) < beyond q (keepIndex q k) := by
    rw [keepIndex,leap] at h ⊢
    omega
  have h₁ : (q.s (keepIndex q (k+1)):ℝ) < (1+q.δ/2)*(q.s (keepIndex q k):ℝ) :=
    lt_of_not_ge (Nat.find_min (beyond_exists q (keepIndex q k)) hh)
  have hp := (block_bounds (sparseResets q) (k+1)).1
  have he : lastDate (sparseResets q) k + 1 = (sparseResets q).s (k+1) := by
    unfold lastDate
    omega
  have he' : (lastDate (sparseResets q) k:ℝ)+1 = (q.s (keepIndex q (k+1)):ℝ) := by
    rw [← Nat.cast_add_one,he]
    rfl
  rw [he']
  change _ - (q.s (keepIndex q k):ℝ) < q.δ * (q.s (keepIndex q k):ℝ)
  have hpos : 0 < (q.s (keepIndex q k):ℝ) := Nat.cast_pos.mpr (block_bounds q _).1
  nlinarith [q.pos]

end Irregular
