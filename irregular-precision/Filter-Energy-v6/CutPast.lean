import FreshLetter
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A B : Type*}

def UsesThrough {C : Type*} (t : ℕ) (F : (ℕ → B) → C) : Prop :=
  ∀ x x', (∀ i, i ≤ t → x i = x' i) → F x = F x'

theorem cut_past {s t : ℕ} (f : (ℕ → B) → ℝ → ℝ)
    (L : (ℕ → B) → ℝ → ℕ → A → ℝ) (b : (ℕ → B) → ℕ → ℝ)
    (hf : UsesThrough t f)
    (hl : ∀ i ∈ Icc s t, UsesThrough t (fun x u => L x u i))
    (hb : ∀ i ∈ Icc s t, UsesThrough t (fun x => b x i))
    (x x' : ℕ → B) (y y' : ℕ → A)
    (hx : ∀ i, i ≤ t → x i = x' i)
    (hy : ∀ i, i ≤ t → y i = y' i) (u : ℝ) :
    cutDensity (f x) (L x) s t (b x) (u,y) =
      cutDensity (f x') (L x') s t (b x') (u,y') := by
  have ht (j : ℕ) (hj : j ≤ t) :
      through (L x) s j (u,y) = through (L x') s j (u,y') := by
    unfold through testLikelihood
    apply prod_congr rfl
    intro i hi
    have hi' := Icc_subset_Icc le_rfl hj hi
    have h : L x u i = L x' u i := congrFun (hl i hi' x x' hx) u
    simp only [h,hy i (mem_Icc.mp hi').2]
  have he : (u,y) ∈ survived (L x) s t (b x) ↔
      (u,y') ∈ survived (L x') s t (b x') := by
    unfold survived
    simp only [Set.mem_ofPred_eq]
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    rw [ht j (mem_Icc.mp hj).2,show b x j = b x' j from hb j hj x x' hx]
  by_cases h : (u,y) ∈ survived (L x) s t (b x)
  · simp only [cutDensity,Set.indicator_of_mem h,Set.indicator_of_mem (he.mp h),ht t le_rfl,hf x x' hx]
  simp only [cutDensity,Set.indicator_of_notMem h,Set.indicator_of_notMem (mt he.mpr h)]

end Irregular
