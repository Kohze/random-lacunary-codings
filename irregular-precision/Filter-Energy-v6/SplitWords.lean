import TotalProfile
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

theorem split_words {i : ℕ} (S : ℕ → Finset ℤ) (F : (Fin (i+1) → ℤ) → ℝ) :
    (∑ w ∈ classWords (i+1) S, F w) =
    ∑ w ∈ classWords i S, ∑ r ∈ S i, F (Fin.snoc w r) := by
  rw [← sum_product' ]
  apply sum_bij' (fun w _ => (Fin.init w,w (Fin.last i))) (fun z _ => Fin.snoc z.1 z.2)
  · intro w hw
    simp only [classWords,Fintype.mem_piFinset] at hw
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => hw j.castSucc,hw _⟩
  · intro z hz
    obtain ⟨hw,hr⟩ := mem_product.mp hz
    apply Fintype.mem_piFinset.mpr
    intro j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa using hr
    simpa using Fintype.mem_piFinset.mp hw k
  · intro w _
    exact Fin.snoc_init_self w
  · intro z _
    simp
  · intro w _
    rw [Fin.snoc_init_self]

theorem extend_snoc {i : ℕ} (w : Fin i → ℤ) (r : ℤ) :
    (∀ j < i, extendWord (Fin.snoc w r) j = extendWord w j) ∧
    extendWord (Fin.snoc w r) i = r := by
  constructor
  · intro j hj
    rw [extendWord,extendWord,dite_eq_left (Nat.lt_succ_of_lt hj),dite_eq_left hj]
    change (Fin.snoc w r : Fin (i+1) → ℤ) (Fin.castSucc ⟨j,hj⟩) = _
    rw [Fin.snoc_castSucc]
  rw [extendWord,dite_eq_left (Nat.lt_succ_self i)]
  change (Fin.snoc w r : Fin (i+1) → ℤ) (Fin.last i) = _
  simp

end Irregular
