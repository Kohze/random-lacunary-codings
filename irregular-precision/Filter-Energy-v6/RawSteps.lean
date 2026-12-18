import TotalProfile
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
variable {ι : Type*} (d : FilterChain p q κ)

variable {S : ℕ → Finset ℤ}

theorem raw_sum (hc : d.Covers S) (i t : ℕ) (x : Scales) (y : Letters A) (z : ℝ) :
    d.rawTotal i t x y z = ∑ w ∈ classWords i S, d.rawTerm i t w x y z := by
  apply tsum_eq_sum
  intro w hw
  simp [rawTerm,cutDensity,Set.indicator,d.profile_outside hc w hw]

theorem raw_nonneg (i : ℕ) {t : ℕ} (ht : t ∈ Icc (d.s i) (d.n i))
    (x : Scales) (y : Letters A) (z : ℝ) : 0 ≤ d.rawTotal i t x y z :=
  tsum_nonneg fun w => cut_nonneg _ _ _ ((d.profile (extendWord w) i).nonneg x y)
    (L:=(d.block i).L x) (fun u j hj a =>
      ((d.block i).hn x u j (Icc_subset_Icc le_rfl (mem_Icc.mp ht).2 hj) a).1) (z,y)

theorem raw_step (hc : d.Covers S) (i : ℕ) {t : ℕ} (ht : t ∈ Ico (d.s i) (d.n i))
    (x : Scales) (y : Letters A) (z : ℝ) :
    d.rawTotal i (t+1) x y z ≤ d.rawTotal i t x y z * (d.block i).L x z (t+1) (y (t+1)) := by
  rw [d.raw_sum hc,d.raw_sum hc,sum_mul]
  apply sum_le_sum
  intro w _
  exact cut_update (mem_Ico.mp ht).1 _ ((d.profile (extendWord w) i).nonneg x y)
    (L:=(d.block i).L x) (fun u j hj a =>
      ((d.block i).hn x u j (Icc_subset_Icc le_rfl (mem_Ico.mp ht).2 hj) a).1) (z,y)

def incomingTotal (S : ℕ → Finset ℤ) (i : ℕ) (x : Scales) (y : Letters A) (z : ℝ) :=
  ∑ w ∈ classWords i S, (d.profile (extendWord w) i).f x y z

theorem raw_first (hc : d.Covers S) (i : ℕ) (x : Scales) (y : Letters A) (z : ℝ) :
    d.rawTotal i (d.s i) x y z ≤
      d.incomingTotal S i x y z * (d.block i).L x z (d.s i) (y (d.s i)) := by
  rw [d.raw_sum hc,incomingTotal,sum_mul]
  apply sum_le_sum
  intro w _
  have hp := (d.profile (extendWord w) i).nonneg x y z
  have hl := ((d.block i).hn x z (d.s i) (mem_Icc.mpr ⟨le_rfl,(d.block i).hsn⟩) (y (d.s i))).1
  unfold rawTerm cutDensity
  simp only [Set.indicator,through,testLikelihood,Icc_self,prod_singleton]
  split
  · exact le_rfl
  exact mul_nonneg hp hl

end FilterChain
end Irregular
