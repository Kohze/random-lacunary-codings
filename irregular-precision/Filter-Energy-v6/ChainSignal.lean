import LiveRecord
import SeedTilt
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
variable {ι : Type*} (d : FilterChain p q κ)

variable {C : ℝ}

def Calibrated : Prop :=
  ∀ i x u, ∀ j ∈ Icc (d.s i) (d.n i), (∫ a, (d.block i).L x u j a ∂q j) = 1

variable {d} (b : Budget d ι C)

def Budget.signal (z : Scales × ℝ) (j : ℕ) (a : A) :=
  if d.s 0 ≤ j then (d.block (b.i j)).L z.1 (d.coord (b.i j) z.1 z.2) j a else 1

theorem Budget.signal_measurable (j : ℕ) :
    Measurable (fun z : (Scales × ℝ) × A => b.signal z.1 j z.2) := by
  by_cases hj : d.s 0 ≤ j
  · simp only [Budget.signal,ite_eq_left hj]
    exact ((d.block (b.i j)).hl j).comp (((measurable_fst.comp measurable_fst).prodMk
      ((d.coord_measurable (b.i j)).comp measurable_fst)).prodMk measurable_snd)
  simp only [Budget.signal,ite_eq_right hj]
  exact measurable_const

theorem Budget.signal_nonneg (z : Scales × ℝ) (j : ℕ) (a : A) :
    0 ≤ b.signal z j a := by
  unfold Budget.signal
  split
  next h => exact ((d.block (b.i j)).hn z.1 _ j (b.ht j h) a).1
  exact zero_le_one

theorem Budget.signal_mean (hc : d.Calibrated) (z : Scales × ℝ) (j : ℕ) :
    (∫ a, b.signal z j a ∂q j) = 1 := by
  by_cases h : d.s 0 ≤ j
  · simp only [Budget.signal,ite_eq_left h]
    exact hc _ _ _ j (b.ht j h)
  simp [Budget.signal,h]

def Budget.letters (z : Scales × ℝ) (j : ℕ) :=
  (q j).withDensity (fun a => ENNReal.ofReal (b.signal z j a))

theorem Budget.letters_prob (hc : d.Calibrated) (z : Scales × ℝ) (j : ℕ) :
    IsProbabilityMeasure (b.letters z j) := by
  have he := b.signal_mean hc z j
  have hi : Integrable (b.signal z j) (q j) := by
    by_contra hn
    exact zero_ne_one ((integral_undef hn).symm.trans he)
  constructor
  rw [Budget.letters,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (b.signal_nonneg z j)),
    he,ENNReal.ofReal_one]

theorem Budget.signal_block (i j : ℕ) (hj : j ∈ Icc (d.s i) (d.n i)) (z : Scales × ℝ) :
    b.signal z j = (d.block i).L z.1 (d.coord i z.1 z.2) j := by
  have h : d.s 0 ≤ j := by
    apply le_trans _ (mem_Icc.mp hj).1
    cases i with
    | zero => exact le_rfl
    | succ i => exact (d.block 0).hsn.trans (d.block_before (Nat.succ_pos i)).le
  have he := d.index_unique (b.ht j h) hj
  subst i
  funext a
  simp only [Budget.signal,ite_eq_left h]

theorem Budget.signal_product (i : ℕ) {t : ℕ} (ht : t ∈ Icc (d.s i) (d.n i))
    (w : Record A) (u : ℝ) :
    (∏ j ∈ Icc (d.s 0) t, b.signal (w.1,u) j (w.2 j)) = d.trueWeight i t w u := by
  rw [d.block_product i ht,trueWeight]
  congr 1
  · apply prod_congr rfl
    intro k _
    exact prod_congr rfl (fun j hj => congrFun (b.signal_block k j hj _) _)
  exact prod_congr rfl (fun j hj => congrFun (b.signal_block i j
    (Icc_subset_Icc le_rfl (mem_Icc.mp ht).2 hj) _) _)

end FilterChain
end Irregular
