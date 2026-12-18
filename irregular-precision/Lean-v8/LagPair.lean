import ScoreTest

open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular

theorem dyadic_factor : 1 ≤ 2 * (1 / √2) ∧ 1 / √2 < 1 := by
  have h : 1 < √2 := by norm_num [Real.lt_sqrt]
  have h' : √2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
  have hp : 0 < √2 := by positivity
  rw [← mul_div_assoc,mul_one]
  exact ⟨(le_div_iff₀ hp).mpr ((one_mul _).trans_le h'), (div_lt_iff₀ hp).mpr (h.trans_eq (one_mul _).symm)⟩

variable {Ω : Type*} [MeasurableSpace Ω]

theorem lag_from_ordered (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℕ → Set Ω) (epoch : ℕ → ℕ) (C : ℝ)
    (far : ∀ i j, epoch i + 2 ≤ epoch j →
      let g := epoch j - epoch i
      μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j) ≤
        C * ((1+(g:ℝ)) * (1/√2)^g) * √(μ.real (E i) * μ.real (E j))) (i j : ℕ) :
    let d := (epoch i - epoch j) + (epoch j - epoch i)
    μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j) ≤
      (max 1 C * ((1+(d:ℝ)) * (1/√2)^d)) * √(μ.real (E i) * μ.real (E j)) := by
  intro d
  suffices h : μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j) ≤
      (if d < 2 then 1 else C * ((1+(d:ℝ)) * (1/√2)^d)) *
      √(μ.real (E i) * μ.real (E j)) by
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    split_ifs with hd
    · apply one_le_mul_of_one_le_of_one_le (le_max_left _ _)
      rcases (show d = 0 ∨ d = 1 by omega) with h0|h1
      · simp [h0]
      · simpa [h1,one_add_one_eq_two] using dyadic_factor.1
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  split_ifs with hd
  · rw [one_mul]
    refine (sub_le_self _ (mul_nonneg measureReal_nonneg measureReal_nonneg)).trans ?_
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul (measureReal_mono Set.inter_subset_left)
      (measureReal_mono Set.inter_subset_right) measureReal_nonneg measureReal_nonneg
  · by_cases hij : epoch i + 2 ≤ epoch j
    · rw [show d = epoch j - epoch i from by unfold d; omega]
      exact far i j hij
    · rw [show d = epoch i - epoch j from by unfold d; omega,
        Set.inter_comm, mul_comm (μ.real (E i))]
      exact far j i (by unfold d at hd; omega)

end Irregular
