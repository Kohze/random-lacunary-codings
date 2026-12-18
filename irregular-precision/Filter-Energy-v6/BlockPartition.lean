import FilterChain

open MeasureTheory Finset
noncomputable section
namespace Irregular
namespace FilterChain

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]
    (d : FilterChain p q κ)

private theorem starts_increase : StrictMono d.s := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [d.start]
  exact Nat.lt_succ_of_le (d.block k).hsn

theorem block_before {k i : ℕ} (h : k < i) : d.n k < d.s i := by
  have hs := d.starts_increase.monotone (show k+1 ≤ i from h)
  rw [d.start] at hs
  exact hs

private theorem block_split (i : ℕ) {t : ℕ} (ht : d.s (i+1) ≤ t) :
    Icc (d.s 0) t = Icc (d.s 0) (d.n i) ∪ Icc (d.s (i+1)) t := by
  have h₀ := d.starts_increase.monotone (Nat.zero_le (i+1))
  rw [d.start] at ht h₀ ⊢
  ext j
  simp only [mem_union,mem_Icc]
  omega

/-- Includes both the current prefix and all earlier complete blocks. -/
theorem block_cover (i : ℕ) {t : ℕ} (ht : t ∈ Icc (d.s i) (d.n i))
    (j : ℕ) (hj : j ∈ Icc (d.s 0) t) :
    ∃ k ≤ i, j ∈ Icc (d.s k) (d.n k) := by
  induction i generalizing t with
  | zero => exact ⟨0,le_rfl,Icc_subset_Icc le_rfl (mem_Icc.mp ht).2 hj⟩
  | succ i ih =>
    rw [d.block_split i (mem_Icc.mp ht).1,mem_union] at hj
    rcases hj with h|h
    · obtain ⟨k,hk,he⟩ := ih (mem_Icc.mpr ⟨(d.block i).hsn,le_rfl⟩) h
      exact ⟨k,hk.trans (Nat.le_succ _),he⟩
    exact ⟨i+1,le_rfl,Icc_subset_Icc le_rfl (mem_Icc.mp ht).2 h⟩

/-- Exact factorization without any division, including zero factors. -/
theorem block_product (i : ℕ) {t : ℕ} (ht : t ∈ Icc (d.s i) (d.n i)) (h : ℕ → ℝ) :
    (∏ j ∈ Icc (d.s 0) t, h j) =
      (∏ k ∈ range i, ∏ j ∈ Icc (d.s k) (d.n k), h j) *
        ∏ j ∈ Icc (d.s i) t, h j := by
  induction i generalizing t with
  | zero => simp
  | succ i ih =>
    have hd : Disjoint (Icc (d.s 0) (d.n i)) (Icc (d.s (i+1)) t) := by
      refine disjoint_left.mpr fun j hj hk => ?_
      exact (d.block_before (Nat.lt_succ_self i)).not_ge
        ((mem_Icc.mp hk).1.trans (mem_Icc.mp hj).2)
    rw [d.block_split i (mem_Icc.mp ht).1,prod_union hd,
      ih (mem_Icc.mpr ⟨(d.block i).hsn,le_rfl⟩),prod_range_succ]

end FilterChain
end Irregular
