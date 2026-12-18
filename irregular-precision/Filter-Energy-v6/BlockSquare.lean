import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

open MeasureTheory Finset
noncomputable section
namespace Irregular

/-- A starting term and the subsequent increments have a common square
    integral bound. The measure need not be finite. -/
theorem block_square {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {Y A : Ω → ℝ} {Z : ℕ → Ω → ℝ} {s n : ℕ} {B : ℝ}
    (hb : 0 ≤ B) (hy : Measurable Y)
    (hd : ∀ᵐ ω ∂μ, 0 ≤ Y ω ∧ Y ω ≤ A ω + ∑ j ∈ Ico s n, |Z j ω|)
    (ha : Integrable (fun ω => A ω ^ 2) μ) (ha' : (∫ ω, A ω ^ 2 ∂μ) ≤ B)
    (hz : ∀ j ∈ Ico s n, Integrable (fun ω => Z j ω ^ 2) μ)
    (hz' : ∀ j ∈ Ico s n, (∫ ω, Z j ω ^ 2 ∂μ) ≤ B) :
    Integrable (fun ω => Y ω ^ 2) μ ∧ (∫ ω, Y ω ^ 2 ∂μ) ≤ (((n-s:ℕ):ℝ)+1)^2 * B := by
  let S := insert n (Ico s n)
  let U (j : ℕ) (ω : Ω) := if j = n then A ω else |Z j ω|
  have hn : n ∉ Ico s n := by simp
  have hcard : (S.card:ℝ) ≤ ((n-s:ℕ):ℝ)+1 := by
    unfold S
    rw [card_insert_of_notMem hn,Nat.card_Ico]
    simp
  have hu : ∀ j ∈ S, Integrable (fun ω => U j ω ^ 2) μ ∧ (∫ ω, U j ω ^ 2 ∂μ) ≤ B := by
    intro j hj
    rcases mem_insert.mp hj with rfl|h
    · simpa only [U,ite_true] using And.intro ha ha'
    · simpa only [U,ite_eq_right (mem_Ico.mp h).2.ne,sq_abs] using And.intro (hz j h) (hz' j h)
  have hu' := fun j hj => (hu j hj).1
  let T (ω : Ω) := (S.card:ℝ) * ∑ j ∈ S, U j ω ^ 2
  have hi : Integrable T μ := (integrable_finsetSum _ hu').const_mul _
  have hm : (fun ω => Y ω ^ 2) ≤ᵐ[μ] T := by
    filter_upwards [hd] with ω hω
    have he : ∑ j ∈ S, U j ω = A ω + ∑ j ∈ Ico s n, |Z j ω| := by
      unfold S
      rw [sum_insert hn,show U n ω = A ω by simp [U]]
      exact congrArg (A ω + ·) (sum_congr rfl fun j hj => ite_eq_right (mem_Ico.mp hj).2.ne)
    apply (pow_le_pow_left₀ hω.1 (hω.2.trans_eq he.symm) 2).trans
    have hc : (∑ j ∈ S, U j ω)^2 ≤ (∑ _j ∈ S, (1:ℝ)) * ∑ j ∈ S, U j ω ^ 2 :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun _ _ => zero_le_one)
        (fun _ _ => sq_nonneg _) (fun _ _ => by rw [one_mul])
    simpa only [sum_const,nsmul_eq_mul,mul_one] using hc
  have hy' : Integrable (fun ω => Y ω ^ 2) μ := by
    refine hi.mono' (hy.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hm] with ω h
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Y ω))]
  refine ⟨hy',(integral_mono_ae hy' hi hm).trans ?_⟩
  unfold T
  rw [integral_const_mul,integral_finsetSum _ hu']
  calc
    _ ≤ (S.card:ℝ) * ∑ _j ∈ S, B := mul_le_mul_of_nonneg_left
      (sum_le_sum (fun j hj => (hu j hj).2)) (Nat.cast_nonneg _)
    _ = (S.card:ℝ)^2 * B := by rw [sum_const,nsmul_eq_mul,← mul_assoc,sq]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) hb

end Irregular
