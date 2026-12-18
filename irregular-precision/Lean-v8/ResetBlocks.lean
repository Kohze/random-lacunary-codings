import WindowSchedule

open Filter Real Finset
noncomputable section
namespace Irregular

/-- The reset schedule is indexed from zero, physical times from one.
    Only the analytic restrictions used in the Gaussian calculation are imposed. -/
structure Resets where
  s : ℕ → ℕ
  g : ℕ → ℝ
  δ : ℝ
  pos : 0 < δ
  small : δ < 1/4
  first : 0 < s 0
  mono : StrictMono s

def lastDate (q : Resets) (k : ℕ) := q.s (k+1) - 1

theorem block_bounds (q : Resets) (k : ℕ) : 0 < q.s k ∧ q.s k ≤ lastDate q k := by
  have h : q.s k < q.s (k+1) := q.mono (Nat.lt_succ_self k)
  exact ⟨q.first.trans_le (q.mono.monotone (Nat.zero_le k)), by unfold lastDate; omega⟩

theorem block_order (q : Resets) {i k : ℕ} (h : i < k) : lastDate q i < q.s k := by
  have h' : q.s (i+1) ≤ q.s k := q.mono.monotone (Nat.succ_le_of_lt h)
  have hh := (block_bounds q k).1
  unfold lastDate
  omega

def longBlocks (q : Resets) (k : ℕ) :=
  (range k).filter fun i => q.δ * (lastDate q i : ℝ) ≤
    (lastDate q i : ℝ) + 1 - (q.s i : ℝ)

def blockWindow (q : Resets) (k : ℕ) : Window :=
  ⟨Icc (q.s k) (lastDate q k), ⟨q.s k, mem_Icc.mpr ⟨le_rfl,(block_bounds q k).2⟩⟩⟩

/-- An index consists of a dyadic epoch and a block number. -/
def eligibleTimes (q : Resets) (u : ℕ × ℕ) :=
  ((blockWindow q u.2).times).filter fun t : ℕ =>
    2^u.1 ≤ t ∧ t < 2^(u.1+1) ∧ q.δ * (t:ℝ) ≤ (t:ℝ) + 1 - (q.s u.2 : ℝ)

abbrev Eligible (q : Resets) := {u : ℕ × ℕ // (eligibleTimes q u).Nonempty}

def exactCalendar (q : Resets) (u : Eligible q) : Calendar :=
  { test := { K := longBlocks q u.val.2
              W := blockWindow q
              J := ⟨eligibleTimes q u.val,u.property⟩
              G := fun k => q.g (lastDate q k + 1) }
    prev := fun k => q.s k - 1
    start := q.s u.val.2 - 1 }

def firstTest (q : Resets) (u : Eligible q) := (eligibleTimes q u.val).min' u.property

theorem firstTest_spec (q : Resets) (u : Eligible q) :
    (q.s u.val.2 ≤ firstTest q u ∧ firstTest q u ≤ lastDate q u.val.2) ∧
    2^u.val.1 ≤ firstTest q u ∧ firstTest q u < 2^(u.val.1+1) ∧
    q.δ * (firstTest q u : ℝ) ≤ (firstTest q u : ℝ) + 1 - (q.s u.val.2 : ℝ) := by
  have h : firstTest q u ∈ eligibleTimes q u.val := min'_mem _ _
  exact ⟨mem_Icc.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩

theorem eligible_long (q : Resets) (u : Eligible q) :
    q.δ * (lastDate q u.val.2 : ℝ) ≤ (lastDate q u.val.2 : ℝ) + 1 - (q.s u.val.2 : ℝ) := by
  obtain ⟨⟨_,ht⟩,_,_,he⟩ := firstTest_spec q u
  have h : (firstTest q u : ℝ) ≤ lastDate q u.val.2 := by exact_mod_cast ht
  nlinarith [q.small]

theorem reset_profile (q : Resets) (u : Eligible q) :
    DyadicProfile (exactCalendar q u) u.val.1 (fun k => (lastDate q k : ℝ)) (√(1-q.δ)) := by
  have hs := q.small
  have ht := firstTest_spec q u
  have bound : ∀ t : ℕ, t < 2^(u.val.1+1) → (t:ℝ) ≤ 2 * (2:ℝ)^u.val.1 := by
    intro t h
    rw [← pow_succ']
    exact_mod_cast h.le
  constructor
  · intro i _ k hk hik
    have h := (mem_filter.mp (show k ∈ longBlocks q u.val.2 from hk)).2
    have hi : (lastDate q i : ℝ) + 1 ≤ q.s k := by
      exact_mod_cast Nat.succ_le_of_lt (block_order q hik)
    rw [← sqrt_mul (by linarith)]
    apply sqrt_le_sqrt
    linarith
  · intro k hk
    have h := mem_range.mp (mem_filter.mp (show k ∈ longBlocks q u.val.2 from hk)).1
    exact bound _ ((block_order q h).trans_le ht.1.1 |>.trans ht.2.2.1)
  · intro k _ t ht'
    apply Nat.cast_le.mpr
    rcases mem_insert.mp ht' with h|h
    · rw [h]
      exact (Nat.sub_le _ _).trans (block_bounds q k).2
    · exact (mem_Icc.mp h).2
  · intro t ht'
    apply bound
    rcases mem_insert.mp ht' with h|h
    · rw [h]
      exact ((Nat.sub_le _ _).trans ht.1.1).trans_lt ht.2.2.1
    · exact (mem_filter.mp (show t ∈ eligibleTimes q u.val from h)).2.2.1

end Irregular
