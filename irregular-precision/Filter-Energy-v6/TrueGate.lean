import ChainGate
open MeasureTheory Real Finset
open scoped Classical
noncomputable section
namespace Irregular
namespace FilterChain
variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]
    (d : FilterChain p q κ)

def logSafe (r : ℕ → ℤ) (i t : ℕ) (w : Record A) (u : ℝ) : Prop :=
  ∀ j ∈ Icc (d.s i) t, (∑ k ∈ Icc (d.s i) j, log ((d.block i).L w.1 u k (w.2 k))) ≤
    budgetCap ((d.block i).V w.1) (historyCharge r i) j

def blockWeight (i t : ℕ) (w : Record A) (u : ℝ) :=
  through ((d.block i).L w.1) (d.s i) t (u,w.2)

theorem gate_zero (r : ℕ → ℤ) (i t : ℕ) (w : Record A) (u : ℝ)
    (hz : d.blockWeight i t w u = 0) :
    d.gate r i t w u = 0 := by
  unfold gate cutDensity Set.indicator
  split
  · exact (one_mul _).trans hz
  rfl

theorem gate_zero_factor (r : ℕ → ℤ) (i t : ℕ) (w : Record A) (u : ℝ)
    (hz : ∃ j ∈ Icc (d.s i) t, (d.block i).L w.1 u j (w.2 j) = 0) :
    d.gate r i t w u = 0 := by
  obtain ⟨j,hj,he⟩ := hz
  apply d.gate_zero
  unfold blockWeight through testLikelihood
  exact prod_eq_zero hj he

/-- Equality of weighted gates, including paths carrying zero likelihood. -/
theorem gate_eq (r : ℕ → ℤ) (i : ℕ) {t : ℕ} (ht : t ∈ Icc (d.s i) (d.n i))
    (w : Record A) (u : ℝ) :
    d.gate r i t w u = if d.logSafe r i t w u then d.blockWeight i t w u else 0 := by
  by_cases hz : d.blockWeight i t w u = 0
  · rw [d.gate_zero r i t w u hz,hz,ite_self]
  have hp (j : ℕ) (hj : j ∈ Icc (d.s i) t) : 0 < (d.block i).L w.1 u j (w.2 j) := by
    have hh := ((d.block i).hn w.1 u j
      (Icc_subset_Icc le_rfl (mem_Icc.mp ht).2 hj) (w.2 j)).1
    refine lt_of_le_of_ne hh fun he => hz ?_
    unfold blockWeight through testLikelihood
    exact prod_eq_zero hj he.symm
  have he : (u,w.2) ∈ survived ((d.block i).L w.1) (d.s i) t
      (budgetCap ((d.block i).V w.1) (historyCharge r i)) ↔ d.logSafe r i t w u :=
    survived_iff (z:=(u,w.2)) (L:=(d.block i).L w.1) hp
  unfold gate cutDensity blockWeight
  by_cases hs : d.logSafe r i t w u
  · rw [Set.indicator_of_mem (he.mpr hs), ite_eq_left hs, one_mul]
  rw [Set.indicator_of_notMem (mt he.mp hs),ite_eq_right hs]

end FilterChain
end Irregular
