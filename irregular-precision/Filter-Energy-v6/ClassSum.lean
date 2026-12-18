import FilterData

open MeasureTheory Finset
noncomputable section
namespace Irregular

/-- Aggregation is valid even for overlapping classes on a common
    coordinate space. No orthogonality or independence is assumed. -/
theorem class_sum_bound {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (I : Finset ι) (f : ι → Ω → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ i ∈ I, Measurable (f i))
    (hi : ∀ i ∈ I, Integrable (fun x => f i x ^ 2) μ)
    (he : ∀ i ∈ I, (∫ x, f i x ^ 2 ∂μ) ≤ B) :
    Integrable (fun x => (∑ i ∈ I, f i x)^2) μ ∧
      (∫ x, (∑ i ∈ I, f i x)^2 ∂μ) ≤ (I.card:ℝ)^2 * B := by
  let H := fun x => (I.card:ℝ) * ∑ i ∈ I, f i x ^ 2
  have hH : Integrable H μ := (integrable_finsetSum _ hi).const_mul _
  have hle (x : Ω) : (∑ i ∈ I, f i x)^2 ≤ H x := by
    have h : (∑ i ∈ I, f i x)^2 ≤ (∑ _i ∈ I, (1:ℝ)) * ∑ i ∈ I, f i x ^ 2 :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul I (fun _ _ => zero_le_one)
        (fun _ _ => sq_nonneg _) (fun _ _ => by rw [one_mul])
    simpa only [H,sum_const,nsmul_eq_mul,mul_one] using h
  have hs : Integrable (fun x => (∑ i ∈ I, f i x)^2) μ := by
    refine hH.mono' ((Finset.measurable_fun_sum I hm).pow_const 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hle x
  refine ⟨hs,(integral_mono hs hH hle).trans ?_⟩
  unfold H
  rw [integral_const_mul,integral_finsetSum _ hi]
  have hb : (∑ i ∈ I, ∫ x, f i x ^ 2 ∂μ) ≤ (I.card:ℝ)*B := by
    simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum he)
  rw [sq,mul_assoc]
  rw [mul_comm (I.card:ℝ) (∑ i ∈ I, ∫ x, f i x ^ 2 ∂μ),mul_comm (I.card:ℝ) ((I.card:ℝ)*B)]
  exact mul_le_mul hb le_rfl (by positivity) (mul_nonneg (Nat.cast_nonneg _) hB)

def classWords (i : ℕ) (S : ℕ → Finset ℤ) : Finset (Fin i → ℤ) :=
  Fintype.piFinset (fun j : Fin i => S j.val)

theorem classWords_card (i : ℕ) (S : ℕ → Finset ℤ) :
    (classWords i S).card = ∏ j ∈ Finset.range i, (S j).card := by
  rw [classWords,Fintype.card_piFinset]
  exact Fin.prod_univ_eq_prod_range (fun j => (S j).card) i

theorem classWords_zero (S : ℕ → Finset ℤ) : (classWords 0 S).card = 1 := by
  simp [classWords_card]

theorem classWords_empty {i j : ℕ} (S : ℕ → Finset ℤ) (hj : j < i) (he : S j = ∅) :
    classWords i S = ∅ := by
  rw [← Finset.card_eq_zero,classWords_card]
  exact prod_eq_zero (mem_range.mpr hj) (by simp [he])

end Irregular
