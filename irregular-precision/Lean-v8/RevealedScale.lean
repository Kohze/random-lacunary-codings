import SparseCount
import ProjectedComparison

open Filter MeasureTheory ProbabilityTheory Finset Real
open scoped Classical Topology
noncomputable section
namespace Irregular

/-- The revealed scale is the actual sum with exactly the retained
    reset multipliers omitted. Fine and discarded reset dates are visible. -/
theorem revealed_error {Ω : Type*} (q : Resets) (A : ℕ → Ω → ℝ) (ω : Ω) {M : ℝ}
    (hm : 0 ≤ M) (ha : ∀ j : ℕ, 1 ≤ j → |A j ω| ≤ M) (t : ℕ) :
    |maskedSum A (hiddenDates q)ᶜ ω t - maskedSum A Set.univ ω t| ≤
      M * sparseRate q * log (2+(t:ℝ)) := by
  have he : maskedSum A (hiddenDates q) ω t + maskedSum A (hiddenDates q)ᶜ ω t =
      maskedSum A Set.univ ω t := by
    unfold maskedSum
    simp only [Set.mem_compl_iff,Set.mem_univ,filter_true]
    exact sum_filter_add_sum_filter_not (Icc 1 t) (fun j => j ∈ hiddenDates q) (fun j => A j ω)
  rw [← he,show ∀ a b : ℝ, b-(a+b) = -a from fun a b => by ring,abs_neg]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (fun j hj => ha j (mem_Icc.mp (mem_filter.mp hj).1).1)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm _ M,mul_assoc]
  exact mul_le_mul_of_nonneg_left (sparse_date_count q t) hm

end Irregular
