import LiveRecord
open MeasureTheory Real Finset
noncomputable section
namespace Irregular
namespace FilterChain
variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]
    (d : FilterChain p q κ)

/-- At a partial block only the completed classes are used in the charge. -/
theorem jointLive_prefix (i : ℕ) {t : ℕ} (ht : t ∈ Icc (d.s i) (d.n i))
    (z : Scales × ℝ) (y y' : Letters A) (hy : ∀ j ∈ Icc (d.s 0) t, y j = y' j) :
    ((z,y) ∈ d.jointLive i t ↔ (z,y') ∈ d.jointLive i t) := by
  have hlo (k : ℕ) : d.s 0 ≤ d.s k := by
    rcases k.eq_zero_or_pos with h|h
    · rw [h]
    exact (d.block 0).hsn.trans (d.block_before h).le
  have hhi (k : ℕ) (hk : k < i) : d.n k ≤ t :=
    (d.block_before hk).le.trans (mem_Icc.mp ht).1
  have hsum (k j : ℕ) (hj : j ≤ t) :
      (∑ a ∈ Icc (d.s k) j, log ((d.block k).L z.1 (d.coord k z.1 z.2) a (y a))) =
      (∑ a ∈ Icc (d.s k) j, log ((d.block k).L z.1 (d.coord k z.1 z.2) a (y' a))) := by
    refine sum_congr rfl fun a ha => ?_
    rw [hy a (Icc_subset_Icc (hlo k) hj ha)]
  have hr (k : ℕ) (hk : k < i) :
      d.realized (z.1,y) z.2 k = d.realized (z.1,y') z.2 k := by
    unfold realized
    apply congrArg Int.ceil
    apply sup'_congr _ rfl
    intro j hj
    exact congrArg (· - max ((d.block k).V z.1 j - (d.block k).G) 0)
      (hsum k j ((mem_Icc.mp hj).2.trans (hhi k hk)))
  have hc (k : ℕ) (hk : k ≤ i) :
      historyCharge (d.realized (z.1,y) z.2) k = historyCharge (d.realized (z.1,y') z.2) k := by
    unfold historyCharge
    refine sum_congr rfl fun a ha => ?_
    rw [hr a ((mem_range.mp ha).trans_le hk)]
  have hs (k : ℕ) (hk : k ≤ i) (m : ℕ) (hm : m ≤ t) :
      d.logSafe (d.realized (z.1,y) z.2) k m (z.1,y) (d.coord k z.1 z.2) ↔
      d.logSafe (d.realized (z.1,y') z.2) k m (z.1,y') (d.coord k z.1 z.2) := by
    unfold logSafe
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    dsimp only
    rw [hsum k j ((mem_Icc.mp hj).2.trans hm),hc k hk]
  exact and_congr (forall_congr' fun k => forall_congr' fun hk =>
    hs k (le_of_lt hk) _ (hhi k hk)) (hs i le_rfl t le_rfl)

end FilterChain
end Irregular
